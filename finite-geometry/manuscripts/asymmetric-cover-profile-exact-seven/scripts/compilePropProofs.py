import argparse
import hashlib
import json
import os
import re
import shutil
import subprocess
import tempfile
import time
from concurrent.futures import ThreadPoolExecutor, as_completed
from pathlib import Path

HEADER_STRUCTS = """set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 0

namespace {name}
structure P8 : Type 1 where
  x0 : Prop
  x1 : Prop
  x2 : Prop
  x3 : Prop
  x4 : Prop
  x5 : Prop
  x6 : Prop
  x7 : Prop

structure T8 (α : Type 1) : Type 1 where
  x0 : α
  x1 : α
  x2 : α
  x3 : α
  x4 : α
  x5 : α
  x6 : α
  x7 : α
"""


def parseCnf(path):
    numVars = 0
    numClauses = 0
    clauses = []
    cur = []
    dupOrigCount = 0
    for rawLine in path.read_text(encoding="ascii").splitlines():
        line = rawLine.strip()
        if not line or line.startswith("c"):
            continue
        if line.startswith("p"):
            parts = line.split()
            numVars = int(parts[2])
            numClauses = int(parts[3])
            continue
        for tok in line.split():
            val = int(tok)
            if val == 0:
                dedup = list(dict.fromkeys(cur))
                if len(dedup) != len(cur):
                    dupOrigCount += 1
                clauses.append(dedup)
                cur = []
            else:
                cur.append(val)
    assert not cur and len(clauses) == numClauses, f"CNF mismatch in {path}"
    assert dupOrigCount == 0, f"Duplicate literals in original CNF {path}: {dupOrigCount}"
    return numVars, clauses


def parseLrat(path):
    tokens = path.read_text(encoding="ascii").split()
    steps = []
    pos = 0
    while pos < len(tokens):
        stepId = int(tokens[pos])
        pos += 1
        if tokens[pos] == "d":
            pos += 1
            while int(tokens[pos]) != 0:
                pos += 1
            pos += 1
        else:
            lits = []
            while int(tokens[pos]) != 0:
                lits.append(int(tokens[pos]))
                pos += 1
            pos += 1
            hints = []
            while int(tokens[pos]) != 0:
                hints.append(int(tokens[pos]))
                pos += 1
            pos += 1
            steps.append((stepId, lits, hints))
    assert steps and steps[-1][1] == [], f"Missing empty clause in {path}"
    return steps


def formatClause(lits, varFmt):
    if not lits:
        return "False"
    parts = [f"({varFmt(abs(l))} -> False)" if l > 0 else varFmt(abs(l)) for l in lits]
    return " -> ".join(parts) + " -> False"


def buildVarTree(sortedVars):
    n = len(sortedVars)
    assert n >= 1
    depth = 1
    while 8 ** depth < n:
        depth += 1
    varsType = "P8"
    for _ in range(depth - 1):
        varsType = f"T8 ({varsType})" if " " in varsType else f"T8 {varsType}"

    varAccess = {}
    for i, v in enumerate(sortedVars):
        digits = [(i // (8 ** k)) % 8 for k in range(depth - 1, -1, -1)]
        varAccess[v] = "V." + ".".join(f"x{d}" for d in digits)

    def pack(items, level):
        if level == 1:
            padded = items + ["False"] * (8 - len(items))
            return "⟨" + ", ".join(padded) + "⟩"
        span = 8 ** (level - 1)
        groups = [items[j * span : (j + 1) * span] for j in range(8)]
        return "⟨" + ", ".join(pack(g, level - 1) for g in groups) + "⟩"

    varsPack = pack([f"p{v}" for v in sortedVars], depth)
    return varsType, varAccess, varsPack


def buildOrigTree(sortedOrig, clauseMap, varAccess):
    m = len(sortedOrig)
    assert m >= 1
    curItems = [(f"c{oid}", formatClause(clauseMap[oid], varAccess.__getitem__)) for oid in sortedOrig]
    structLines = []
    level = 1

    while len(curItems) > 8:
        nextItems = []
        for gIdx in range(0, len(curItems), 8):
            chunk = curItems[gIdx : gIdx + 8]
            sName = f"G{level}_{gIdx // 8}"
            structLines.append(f"structure {sName} (V : Vars) : Prop where")
            for k, (_, ty) in enumerate(chunk):
                structLines.append(f"  x{k} : {ty}")
            packExpr = "⟨" + ", ".join(val for val, _ in chunk) + "⟩"
            nextItems.append((packExpr, f"{sName} V"))
        curItems = nextItems
        level += 1

    structLines.append("structure Orig (V : Vars) : Prop where")
    for k, (_, ty) in enumerate(curItems):
        structLines.append(f"  x{k} : {ty}")
    origPack = "⟨" + ", ".join(val for val, _ in curItems) + "⟩"

    origAccess = {}
    for i, oid in enumerate(sortedOrig):
        digits = [(i // (8 ** k)) % 8 for k in range(level - 1, -1, -1)]
        origAccess[oid] = "O." + ".".join(f"x{d}" for d in digits)

    return structLines, origAccess, origPack


def emitStructuredLean(name, cnfPath, lratPath, outPath):
    _, origClauses = parseCnf(cnfPath)
    steps = parseLrat(lratPath)
    numOrig = len(origClauses)
    clauseMap = {idx: cl for idx, cl in enumerate(origClauses, 1)}

    stepRecords = []
    rawUnitCount = 0
    for stepId, rawLits, hints in steps:
        assert stepId not in clauseMap, f"Duplicate clause id {stepId} in {lratPath}"
        cl = list(dict.fromkeys(rawLits))
        clauseMap[stepId] = cl

        known = {}
        argNames = []
        tautInfo = None
        for idx, l in enumerate(cl):
            an = f"a{idx}"
            argNames.append(an)
            if l in known:
                tautInfo = (an, l, known[l])
                break
            known[-l] = an

        if tautInfo is not None:
            stepRecords.append((stepId, cl, argNames, "taut", tautInfo))
            continue

        unitOps = []
        conflict = None
        unitIdx = 0
        for hid in hints:
            hcl = clauseMap[hid]
            sat = False
            unset = None
            multiUnset = False
            for l in hcl:
                if l in known:
                    sat = True
                    break
                if -l not in known:
                    if unset is None:
                        unset = l
                    elif unset != l:
                        multiUnset = True
                        break
            if sat:
                continue
            assert not multiUnset, f"Non-unit hint {hid} at step {stepId} in {lratPath}"
            if unset is None:
                conflict = (hid, hcl, [(hl, known[-hl]) for hl in hcl])
                break
            un = f"u{unitIdx}"
            unitIdx += 1
            rawUnitCount += 1
            unitOps.append((unset, un, hid, hcl, [(hl, known[-hl]) for hl in hcl if hl != unset]))
            known[unset] = un
        assert conflict is not None, f"No conflict at step {stepId} in {lratPath}"

        liveLocal = {ref for _, ref in conflict[2]}
        keptOps = []
        for op in reversed(unitOps):
            _, un, _, _, args = op
            if un in liveLocal:
                keptOps.append(op)
                for _, ref in args:
                    liveLocal.add(ref)
        keptOps.reverse()
        stepRecords.append((stepId, cl, argNames, "rup", (keptOps, conflict)))

    finalStepId = stepRecords[-1][0]
    liveSteps = {finalStepId}
    for stepId, _, _, kind, payload in reversed(stepRecords):
        if stepId not in liveSteps or kind != "rup":
            continue
        keptOps, conflict = payload
        if conflict[0] > numOrig:
            liveSteps.add(conflict[0])
        for _, _, hid, _, _ in keptOps:
            if hid > numOrig:
                liveSteps.add(hid)

    keptRecords = [r for r in stepRecords if r[0] in liveSteps]
    usedVars = set()
    usedOrig = set()
    keptUnitCount = 0
    for _, cl, _, kind, payload in keptRecords:
        for l in cl:
            usedVars.add(abs(l))
        if kind == "rup":
            keptOps, conflict = payload
            keptUnitCount += len(keptOps)
            cHid, cHcl, _ = conflict
            if cHid <= numOrig:
                usedOrig.add(cHid)
            for l in cHcl:
                usedVars.add(abs(l))
            for _, _, hid, hcl, _ in keptOps:
                if hid <= numOrig:
                    usedOrig.add(hid)
                for l in hcl:
                    usedVars.add(abs(l))

    sortedVars = sorted(usedVars)
    sortedOrig = sorted(usedOrig)
    assert sortedVars and sortedOrig, f"Empty live vars/orig in {lratPath}"

    varsType, varAccess, varsPack = buildVarTree(sortedVars)
    origStructLines, origAccess, origPack = buildOrigTree(sortedOrig, clauseMap, varAccess)

    def clauseRef(hid):
        return origAccess[hid] if hid <= numOrig else f"s{hid} V O"

    lines = [HEADER_STRUCTS.format(name=name).rstrip(), f"abbrev Vars : Type 1 := {varsType}", ""]
    lines.extend(origStructLines)
    lines.append("")

    for stepId, cl, argNames, kind, payload in keptRecords:
        sig = formatClause(cl, varAccess.__getitem__)
        if kind == "taut":
            an, lit, prev = payload
            expr = f"{an} {prev}" if lit > 0 else f"{prev} {an}"
        else:
            keptOps, conflict = payload
            cHid, _, cArgs = conflict
            argsStr = " ".join(ref for _, ref in cArgs)
            expr = f"{clauseRef(cHid)} {argsStr}".rstrip()
            for unset, un, hid, hcl, args in reversed(keptOps):
                argDict = dict(args)
                ref = clauseRef(hid)
                if unset > 0:
                    callArgs = [f"(fun {un} => {expr})" if hl == unset else argDict[hl] for hl in hcl]
                    expr = f"{ref} " + " ".join(callArgs)
                else:
                    if len(hcl) == 1:
                        rhs = ref
                    else:
                        callArgs = ["hp" if hl == unset else argDict[hl] for hl in hcl]
                        rhs = f"fun hp => {ref} " + " ".join(callArgs)
                    expr = f"(have {un} : {varAccess[abs(unset)]} -> False := {rhs}; {expr})"

        body = f"  fun {' '.join(argNames)} => {expr}" if argNames else f"  {expr}"
        lines.append(f"theorem s{stepId} (V : Vars) (O : Orig V) : {sig} :=")
        lines.append(body)

    lines.append("")
    lines.append("theorem unsat")
    for i in range(0, len(sortedVars), 16):
        lines.append("    (" + " ".join(f"p{v}" for v in sortedVars[i : i + 16]) + " : Prop)")
    for oid in sortedOrig:
        rawSig = formatClause(clauseMap[oid], lambda v: f"p{v}")
        lines.append(f"    (c{oid} : {rawSig})")
    lines.append("    : False :=")
    lines.append(f"  let V : Vars := {varsPack}")
    lines.append(f"  let O : Orig V := {origPack}")
    lines.append(f"  s{finalStepId} V O")
    lines.append(f"end {name}")
    lines.append(f"#print axioms {name}.unsat")

    text = "\n".join(lines) + "\n"
    for forbidden in ("sorry", "admit", "native_decide", "axiom ", "opaque "):
        assert forbidden not in text, f"Forbidden token {forbidden!r} in generated {outPath}"
    outPath.write_text(text, encoding="utf-8")

    return {
        "name": name,
        "steps": len(keptRecords),
        "rawSteps": len(stepRecords),
        "rawUnits": rawUnitCount,
        "keptUnits": keptUnitCount,
        "usedVars": sortedVars,
        "usedOrig": sortedOrig,
        "bytes": outPath.stat().st_size,
    }


def resolveLeanBin():
    found = shutil.which("lean")
    if found:
        return found
    fallback = Path.home() / ".elan" / "bin" / "lean"
    return str(fallback) if fallback.exists() else "lean"


def sha256File(path):
    h = hashlib.sha256()
    with open(path, "rb") as fh:
        for chunk in iter(lambda: fh.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def stripAxiomLine(outPath, name):
    needle = f"#print axioms {name}.unsat\n"
    text = outPath.read_text(encoding="utf-8")
    if text.endswith(needle):
        outPath.write_text(text[: -len(needle)], encoding="utf-8")


def verifyOne(task, workDir=None, leanBin=None, stripAxioms=False, timeoutSec=150, maxRssMib=6500.0):
    name = task["name"]
    cnfPath = workDir / task["cnfRel"] if isinstance(task["cnfRel"], str) else task["cnfRel"]
    lratPath = workDir / task["lratRel"] if isinstance(task["lratRel"], str) else task["lratRel"]
    outPath = task["outPath"]
    meta = emitStructuredLean(name, cnfPath, lratPath, outPath)
    resolvedLean = leanBin or resolveLeanBin()

    t0 = time.perf_counter()
    proc = subprocess.Popen(
        [resolvedLean, str(outPath)],
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        text=True,
    )
    deadline = t0 + timeoutSec
    peakVmRss = 0.0
    while True:
        pid, status, ru = os.wait4(proc.pid, os.WNOHANG)
        if pid != 0:
            dt = time.perf_counter() - t0
            rc = os.waitstatus_to_exitcode(status)
            out = proc.stdout.read()
            err = proc.stderr.read()
            rssMib = ru.ru_maxrss / 1024.0
            expectedAxiomLine = f"'{name}.unsat' does not depend on any axioms"
            ok = rc == 0 and expectedAxiomLine in out and not err.strip()
            if ok and stripAxioms:
                stripAxiomLine(outPath, name)
                meta["bytes"] = outPath.stat().st_size
            result = {
                **task,
                "cnfRel": str(task["cnfRel"]),
                "lratRel": str(task["lratRel"]),
                "outPath": str(outPath),
                "ok": ok,
                "rc": rc,
                "timeSec": round(dt, 2),
                "peakRssMib": round(rssMib, 1),
                "steps": meta["steps"],
                "rawSteps": meta["rawSteps"],
                "keptUnits": meta["keptUnits"],
                "varCount": len(meta["usedVars"]),
                "origCount": len(meta["usedOrig"]),
                "usedVars": meta["usedVars"],
                "usedOrig": meta["usedOrig"],
                "bytes": meta["bytes"],
                "axioms": "none" if expectedAxiomLine in out else out.strip()[:300],
                "stderr": err.strip()[:500],
                "cnfSha256": sha256File(cnfPath),
                "lratSha256": sha256File(lratPath),
                "leanSha256": sha256File(outPath),
            }
            tag = "OK" if ok else "FAIL"
            print(
                f"[{tag}] {name:14s} {dt:5.2f}s {rssMib:6.1f} MiB "
                f"steps={meta['steps']:4d}/{meta['rawSteps']:4d} u={meta['keptUnits']:6d} "
                f"v={len(meta['usedVars']):3d} o={len(meta['usedOrig']):3d} {meta['bytes']/1024:7.1f} KiB",
                flush=True,
            )
            if not ok:
                print(f"  stdout: {out.strip()[:400]}", flush=True)
                print(f"  stderr: {err.strip()[:400]}", flush=True)
            return result
        try:
            for line in Path(f"/proc/{proc.pid}/status").read_text(encoding="ascii").splitlines():
                if line.startswith("VmRSS:"):
                    peakVmRss = max(peakVmRss, int(line.split()[1]) / 1024.0)
                    break
        except OSError:
            pass
        if peakVmRss >= maxRssMib:
            proc.kill()
            os.wait4(proc.pid, 0)
            raise RuntimeError(f"RSS abort on {name}: {peakVmRss:.1f} MiB")
        if time.perf_counter() >= deadline:
            proc.kill()
            os.wait4(proc.pid, 0)
            raise RuntimeError(f"Timeout >{timeoutSec}s on {name} (peakVmRss={peakVmRss:.1f} MiB)")
        time.sleep(0.05)


def selfTests(leanBin=None, stripAxioms=False):
    with tempfile.TemporaryDirectory() as tmp:
        tp = Path(tmp)
        # Exercises tautology pruning, duplicate derived literal, unset>0, and derived unit conflict.
        c1 = tp / "e.cnf"
        l1 = tp / "e.lrat"
        c1.write_text("p cnf 3 4\n1 2 0\n-1 0\n-2 3 0\n-3 0\n", encoding="ascii")
        l1.write_text("5 1 -1 0 0\n6 2 2 0 1 2 0\n7 -2 0 3 4 0\n8 0 6 7 0\n", encoding="ascii")
        r1 = verifyOne({"name": "ToyEdge", "cnfRel": c1, "lratRel": l1, "outPath": tp / "ToyEdge.lean"}, leanBin=leanBin, stripAxioms=stripAxioms, timeoutSec=30)
        assert r1["ok"] and r1["steps"] == 3 and r1["rawSteps"] == 4, r1

        # Exercises depth-2 Vars (9 > 8), depth-2 Orig (10 > 8), and len(hcl)==1 unset<0 units.
        c2 = tp / "d2.cnf"
        l2 = tp / "d2.lrat"
        cnfLines = ["p cnf 9 10", "1 2 3 4 5 6 7 8 9 0"] + [f"-{i} 0" for i in range(1, 10)]
        c2.write_text("\n".join(cnfLines) + "\n", encoding="ascii")
        l2.write_text("11 0 2 3 4 5 6 7 8 9 10 1 0\n", encoding="ascii")
        r2 = verifyOne({"name": "ToyDepth2", "cnfRel": c2, "lratRel": l2, "outPath": tp / "ToyDepth2.lean"}, leanBin=leanBin, stripAxioms=stripAxioms, timeoutSec=30)
        assert r2["ok"] and r2["varCount"] == 9 and r2["origCount"] == 10, r2
    print("Self-tests passed: ToyEdge (pruning/taut/dup) + ToyDepth2 (T8/G1/neg-unit)", flush=True)


def lratToTask(row, lratRel, workDir, outDir):
    mBase = re.fullmatch(r"stage3Out/base_p(\d+)_(\d+)\.trim\.lrat", lratRel)
    if mBase:
        idx, tag = mBase.group(1), mBase.group(2)
        cnfRel = f"stage2Out/p{idx}_{tag}.cnf"
        name = f"ProofP{idx}Base"
    else:
        mOptL = re.fullmatch(r"stage3Out/opt_p(\d+)_(\d+)_L(\d+)\.trim\.lrat", lratRel)
        if mOptL:
            idx, tag, li = mOptL.group(1), mOptL.group(2), mOptL.group(3)
            cnfRel = f"stage3Out/opt_p{idx}_{tag}_L{li}.cnf"
            name = f"ProofP{idx}L{li}"
        else:
            mOptW = re.fullmatch(r"stage3Out/opt_p(\d+)_(\d+)\.trim\.lrat", lratRel)
            if not mOptW:
                raise ValueError(f"Unrecognized LRAT path: {lratRel}")
            idx, tag = mOptW.group(1), mOptW.group(2)
            cnfRel = f"stage2Out/p{idx}_{tag}.cnf"
            name = f"ProofP{idx}OptW6"

    assert (workDir / cnfRel).is_file(), f"Missing CNF {cnfRel}"
    assert (workDir / lratRel).is_file(), f"Missing LRAT {lratRel}"
    return {
        "name": name,
        "profileIdx": row["idx"],
        "profile": row["profile"],
        "route": row["route"],
        "cnfRel": cnfRel,
        "lratRel": lratRel,
        "outPath": outDir / f"{name}.lean",
    }


def main():
    parser = argparse.ArgumentParser(description="Compile trimmed LRAT proofs into standalone Lean 4 modules and verify them.")
    parser.add_argument("--work-dir", required=True, help="Directory containing stage2Out/ and stage3Out/.")
    parser.add_argument("--out-dir", required=True, help="Output directory for ProofP*.lean modules and manifest.json.")
    parser.add_argument("--hybrid-json", default=None, help="Path to hybridSelection.json (default: <work-dir>/stage3Out/hybridSelection.json).")
    parser.add_argument("--lean-bin", default=None, help="Path to Lean binary (default: search PATH / ~/.elan/bin/lean).")
    parser.add_argument("--strip-axioms", action="store_true", help="Strip trailing #print axioms line from each ProofP*.lean after verification succeeds.")
    parser.add_argument("--self-test-only", action="store_true", help="Run built-in self-tests and exit.")
    args = parser.parse_args()

    workDir = Path(args.work_dir)
    outDir = Path(args.out_dir)
    outDir.mkdir(parents=True, exist_ok=True)
    leanBin = args.lean_bin or resolveLeanBin()

    selfTests(leanBin=leanBin, stripAxioms=args.strip_axioms)
    if args.self_test_only:
        return

    hybridPath = Path(args.hybrid_json) if args.hybrid_json else workDir / "stage3Out" / "hybridSelection.json"
    hybrid = json.loads(hybridPath.read_text(encoding="utf-8"))
    tasks = []
    skipped = []
    for row in hybrid["profiles"]:
        if row["route"] == "edgeLemma":
            skipped.append(row["idx"])
            continue
        for lratRel in row["lratPaths"]:
            tasks.append(lratToTask(row, lratRel, workDir, outDir))

    assert len(skipped) == 8, f"Expected 8 edgeLemma skips, got {len(skipped)}"
    assert len(tasks) == 32, f"Expected 32 LRAT tasks, got {len(tasks)}"
    assert len({t["name"] for t in tasks}) == 32, "Duplicate Lean module names"

    tStart = time.perf_counter()
    heavyTask = next(t for t in tasks if t["name"] == "ProofP03Base")
    print(f"\nBenchmarking heaviest proof first: {heavyTask['name']}", flush=True)
    heavyRes = verifyOne(heavyTask, workDir=workDir, leanBin=leanBin, stripAxioms=args.strip_axioms, timeoutSec=150)
    if not heavyRes["ok"]:
        raise SystemExit(f"Aborted: {heavyTask['name']} failed verification")

    resultsByName = {heavyRes["name"]: heavyRes}
    remaining = [t for t in tasks if t["name"] != heavyTask["name"]]
    workers = 2 if heavyRes["peakRssMib"] >= 1500.0 else 4
    print(f"\nRunning remaining {len(remaining)} proofs with workers={workers}", flush=True)

    with ThreadPoolExecutor(max_workers=workers) as ex:
        futs = [ex.submit(verifyOne, t, workDir, leanBin, args.strip_axioms, 150) for t in remaining]
        for fut in as_completed(futs):
            res = fut.result()
            resultsByName[res["name"]] = res
            if not res["ok"]:
                raise SystemExit(f"Aborted: {res['name']} failed verification")

    orderedResults = [resultsByName[t["name"]] for t in tasks]
    totalWall = time.perf_counter() - tStart
    totalCpuSum = sum(r["timeSec"] for r in orderedResults)
    maxRss = max(r["peakRssMib"] for r in orderedResults)
    totalSteps = sum(r["steps"] for r in orderedResults)
    totalUnits = sum(r["keptUnits"] for r in orderedResults)
    totalBytes = sum(r["bytes"] for r in orderedResults)

    manifest = {
        "leanBin": leanBin,
        "skippedProfiles": skipped,
        "proofCount": len(orderedResults),
        "totalWallSec": round(totalWall, 2),
        "totalSumSec": round(totalCpuSum, 2),
        "maxPeakRssMib": round(maxRss, 1),
        "totalSteps": totalSteps,
        "totalUnits": totalUnits,
        "totalLeanBytes": totalBytes,
        "proofs": orderedResults,
    }
    manifestPath = outDir / "manifest.json"
    manifestPath.write_text(json.dumps(manifest, indent=2), encoding="utf-8")
    print(
        f"\nALL 32/32 VERIFIED (0 axioms) | wall={totalWall:.2f}s sum={totalCpuSum:.2f}s "
        f"maxRss={maxRss:.1f} MiB steps={totalSteps} units={totalUnits} "
        f"lean={totalBytes / 1048576:.2f} MiB"
    )
    print(f"Wrote {manifestPath}")


if __name__ == "__main__":
    main()
