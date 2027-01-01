import argparse
import itertools
import json
import subprocess
import tempfile
import time
from pathlib import Path

from stage1Profiles import findProfiles
from stage2Probe import CnfBuilder, isSatisfiableWithAssignment


def runSelfTests(lratTool):
    with tempfile.TemporaryDirectory() as tmp:
        tmpPath = Path(tmp)
        cnf = tmpPath / "toy.cnf"
        good = tmpPath / "good.lrat"
        bad = tmpPath / "bad.lrat"
        cnf.write_text("p cnf 1 2\n1 0\n-1 0\n", encoding="ascii")
        good.write_text("3 0 1 2 0\n", encoding="ascii")
        bad.write_text("3 0 1 0\n", encoding="ascii")
        rGood = subprocess.run([lratTool, "check", str(cnf), str(good)], capture_output=True, text=True)
        assert rGood.returncode == 0 and "HAS_RAT=0" in rGood.stdout, rGood.stdout + rGood.stderr
        rBad = subprocess.run([lratTool, "check", str(cnf), str(bad)], capture_output=True, text=True)
        assert rBad.returncode == 1, "Expected broken LRAT to fail!"

        # Test trimming when a clause used in step 4 appears again after conflict in step 5.
        skipCnf = tmpPath / "skip.cnf"
        skipIn = tmpPath / "skip.lrat"
        skipOut = tmpPath / "skip.trim.lrat"
        skipCnf.write_text("p cnf 2 3\n1 0\n2 0\n-1 -2 0\n", encoding="ascii")
        skipIn.write_text("4 -2 0 1 3 0\n5 0 2 4 1 0\n", encoding="ascii")
        rSkipTrim = subprocess.run([lratTool, "trim", str(skipCnf), str(skipIn), str(skipOut)], capture_output=True, text=True)
        assert rSkipTrim.returncode == 0 and "HAS_RAT=0" in rSkipTrim.stdout, rSkipTrim.stdout + rSkipTrim.stderr
        assert "5 0 2 4 0" in skipOut.read_text(encoding="ascii").splitlines()
        rSkipReplay = subprocess.run([lratTool, "check", str(skipCnf), str(skipOut)], capture_output=True, text=True)
        assert rSkipReplay.returncode == 0 and "HAS_RAT=0" in rSkipReplay.stdout, rSkipReplay.stdout + rSkipReplay.stderr

        # Test RAT verification with blocked clause 1 (-1 2) legally omitted under trail [1=-1, 2=1].
        ratCnf = tmpPath / "rat.cnf"
        ratGood = tmpPath / "ratGood.lrat"
        ratBad = tmpPath / "ratBad.lrat"
        ratCnf.write_text("p cnf 4 6\n-1 2 0\n-1 -3 0\n3 -4 0\n3 4 0\n-3 -4 0\n-3 4 0\n", encoding="ascii")
        ratGood.write_text("7 1 -2 0 -2 5 6 0\n8 -3 0 5 6 0\n9 0 8 3 4 0\n", encoding="ascii")
        ratBad.write_text("7 1 -2 0 -1 0\n8 -3 0 5 6 0\n9 0 8 3 4 0\n", encoding="ascii")
        rRatGood = subprocess.run([lratTool, "check", str(ratCnf), str(ratGood)], capture_output=True, text=True)
        assert rRatGood.returncode == 0 and "HAS_RAT=1" in rRatGood.stdout, rRatGood.stdout + rRatGood.stderr
        rRatBad = subprocess.run([lratTool, "check", str(ratCnf), str(ratBad)], capture_output=True, text=True)
        assert rRatBad.returncode == 1 and "unchecked active RAT clause 2" in rRatBad.stderr, rRatBad.stdout + rRatBad.stderr

    # Exhaustively verify S_7 orbit coverage of our canonical bottom-layer layouts.
    allPerms = list(itertools.permutations(range(7)))

    def applyPerm(word, perm):
        out = 0
        for bit in range(7):
            if (word >> bit) & 1:
                out |= 1 << perm[bit]
        return out

    def orbitSet(seeds):
        orbits = set()
        for seed in seeds:
            for perm in allPerms:
                mapped = tuple(sorted(applyPerm(w, perm) for w in seed))
                orbits.add(mapped)
        return orbits

    w1 = [w for w in range(128) if w.bit_count() == 1]
    w2 = [w for w in range(128) if w.bit_count() == 2]
    w3 = [w for w in range(128) if w.bit_count() == 3]

    layouts0012 = [(3, 14, 112), (3, 28, 112)]
    orb0012 = orbitSet(layouts0012)
    for u in w2:
        for v1, v2 in itertools.combinations(w3, 2):
            if (u | v1 | v2) == 127:
                assert tuple(sorted((u, v1, v2))) in orb0012, (u, v1, v2)

    layouts0021 = [(3, 12, 112)]
    orb0021 = orbitSet(layouts0021)
    for u1, u2 in itertools.combinations(w2, 2):
        for v in w3:
            if (u1 | u2 | v) == 127:
                assert tuple(sorted((u1, u2, v))) in orb0021, (u1, u2, v)

    layouts0102 = [(1, 14, 112)]
    orb0102 = orbitSet(layouts0102)
    for s in w1:
        for v1, v2 in itertools.combinations(w3, 2):
            if (s | v1 | v2) == 127:
                assert tuple(sorted((s, v1, v2))) in orb0102, (s, v1, v2)

    # Verify FG030 code7 satisfies the Layout-2 CNF for its own profile after relabeling.
    code7 = {6, 47, 49, 53, 59, 75, 87, 92, 103, 104, 114, 125, 126, 127}
    profile7 = (0, 0, 1, 2, 4, 4, 2, 1)
    matchPerm = None
    for perm in allPerms:
        if tuple(sorted(applyPerm(w, perm) for w in (6, 49, 104))) == (3, 28, 112):
            matchPerm = perm
            break
    assert matchPerm is not None
    mappedCode7 = {applyPerm(w, matchPerm) for w in code7}
    builder = buildBottomLayoutCnf(profile7, layouts0012[1])
    fixed = {w + 1: (w in mappedCode7) for w in range(128)}
    assert isSatisfiableWithAssignment(builder.numVars, builder.clauses, fixed)
    print("Self-tests passed: lratTool (RUP/bad/skipHint/ratGood/ratBad), S_7 layouts exhaustive, FG030 code7 satisfies Layout 2")


def buildBottomLayoutCnf(profile, fixedBottom):
    builder = CnfBuilder(128)
    for target in range(128):
        targetWeight = target.bit_count()
        covers = [
            word + 1
            for word in range(128)
            if (target & word) == target and word.bit_count() - targetWeight <= 2
        ]
        builder.addClause(covers)

    fixedSet = set(fixedBottom)
    builder.addClause([128])
    for word in range(127):
        if word.bit_count() <= 3:
            builder.addClause([word + 1] if word in fixedSet else [-(word + 1)])

    for weight in (4, 5, 6):
        layerLits = [word + 1 for word in range(128) if word.bit_count() == weight]
        builder.addEquals(layerLits, profile[weight])
    return builder


def countLines(path):
    with open(path, "rb") as fh:
        return sum(1 for _ in fh)


def verifyAndTrim(lratTool, cnfPath, rawLrat, trimLrat):
    rTrim = subprocess.run([lratTool, "trim", str(cnfPath), str(rawLrat), str(trimLrat)], capture_output=True, text=True)
    if rTrim.returncode != 0:
        raise RuntimeError(f"Trim/verify failed on {rawLrat}: {rTrim.stderr.strip()}")
    rReplay = subprocess.run([lratTool, "check", str(cnfPath), str(trimLrat)], capture_output=True, text=True)
    if rReplay.returncode != 0:
        raise RuntimeError(f"Replay check failed on {trimLrat}: {rReplay.stderr.strip()}")
    hasRat = "HAS_RAT=1" in rReplay.stdout
    return {
        "hasRat": hasRat,
        "rawLines": countLines(rawLrat),
        "rawBytes": rawLrat.stat().st_size,
        "trimLines": countLines(trimLrat),
        "trimBytes": trimLrat.stat().st_size,
    }


def solveWithCadical(cadical, baseFlags, plainFlags, lratTool, cnfPath, rawLrat, trimLrat):
    start = time.perf_counter()
    res = subprocess.run([cadical, *baseFlags, str(cnfPath), str(rawLrat)], capture_output=True, text=True)
    if res.returncode != 20:
        raise RuntimeError(f"CaDiCaL exited {res.returncode} on {cnfPath}")
    info = verifyAndTrim(lratTool, cnfPath, rawLrat, trimLrat)
    mode = "default"
    if info["hasRat"] and plainFlags is not None:
        altRaw = rawLrat.with_suffix(".plain.lrat")
        altTrim = trimLrat.with_suffix(".plain.lrat")
        resAlt = subprocess.run([cadical, *plainFlags, str(cnfPath), str(altRaw)], capture_output=True, text=True)
        if resAlt.returncode == 20:
            altInfo = verifyAndTrim(lratTool, cnfPath, altRaw, altTrim)
            if not altInfo["hasRat"]:
                altRaw.replace(rawLrat)
                altTrim.replace(trimLrat)
                info = altInfo
                mode = "plain-RUP"
            else:
                altRaw.unlink(missing_ok=True)
                altTrim.unlink(missing_ok=True)
    info["sec"] = round(time.perf_counter() - start, 3)
    info["mode"] = mode
    return info


def main():
    parser = argparse.ArgumentParser(description="Trim baseline LRAT proofs and generate optimized/pinned UNSAT certificates.")
    parser.add_argument("--lrat-tool", default="./lratTool", help="Path to compiled lratTool binary.")
    parser.add_argument("--cadical", default="cadical", help="Path to CaDiCaL binary.")
    parser.add_argument("--stage2-dir", default="stage2Out", help="Directory with baseline .cnf and .lrat files.")
    parser.add_argument("--stage3-dir", default="stage3Out", help="Output directory for trimmed and optimized proofs.")
    args = parser.parse_args()

    lratTool = args.lrat_tool
    cadical = args.cadical
    helpText = subprocess.run([cadical, "--help"], capture_output=True, text=True).stdout
    baseFlags = ["--lrat", "--no-binary"]
    if "--no-factor" in helpText:
        baseFlags.append("--no-factor")
    plainFlags = ["--plain", *baseFlags] if "--plain" in helpText else None

    runSelfTests(lratTool)
    _, profiles = findProfiles(13)
    baseDir = Path(args.stage2_dir)
    outDir = Path(args.stage3_dir)
    outDir.mkdir(parents=True, exist_ok=True)

    print("\n--- Step 2: Auditing and trimming all 37 baseline proofs ---")
    baseRawLines = 0
    baseRawBytes = 0
    baseTrimLines = 0
    baseTrimBytes = 0
    baseRatCount = 0
    for idx, profile in enumerate(profiles):
        tag = "".join(str(x) for x in profile)
        cnfPath = baseDir / f"p{idx:02d}_{tag}.cnf"
        rawLrat = baseDir / f"p{idx:02d}_{tag}.lrat"
        trimLrat = outDir / f"base_p{idx:02d}_{tag}.trim.lrat"
        info = verifyAndTrim(lratTool, cnfPath, rawLrat, trimLrat)
        baseRawLines += info["rawLines"]
        baseRawBytes += info["rawBytes"]
        baseTrimLines += info["trimLines"]
        baseTrimBytes += info["trimBytes"]
        if info["hasRat"]:
            baseRatCount += 1
    print(
        f"Baseline verified: 37/37 OK | RAT files: {baseRatCount}/37 | "
        f"Raw: {baseRawLines} lines ({baseRawBytes / 1048576:.2f} MiB) -> "
        f"Trimmed: {baseTrimLines} lines ({baseTrimBytes / 1048576:.2f} MiB)"
    )

    print("\n--- Step 3 & 4: Optimized proof suite (skip 8 edge-lemma + pin w<=3) ---")
    layoutMap = {
        (0, 0, 1, 2): [(3, 14, 112), (3, 28, 112)],
        (0, 0, 2, 1): [(3, 12, 112)],
        (0, 1, 0, 2): [(1, 14, 112)],
    }

    entries = []
    skippedEdge = 0
    optLines = 0
    optBytes = 0
    optRatFiles = 0
    optTotalSec = 0.0

    for idx, profile in enumerate(profiles):
        tag = "".join(str(x) for x in profile)
        if profile[2] <= 1 and profile[3] == 3 and profile[4] == 2:
            skippedEdge += 1
            print(f"[p{idx:02d}] {profile} SKIP (exact edge-packing lemma)")
            entries.append({"profile": profile, "kind": "edgeLemma"})
            continue

        key = profile[:4]
        if key in layoutMap:
            for li, fixedBottom in enumerate(layoutMap[key]):
                cnfPath = outDir / f"opt_p{idx:02d}_{tag}_L{li}.cnf"
                rawLrat = outDir / f"opt_p{idx:02d}_{tag}_L{li}.raw.lrat"
                trimLrat = outDir / f"opt_p{idx:02d}_{tag}_L{li}.trim.lrat"
                builder = buildBottomLayoutCnf(profile, fixedBottom)
                builder.writeDimacs(cnfPath)
                info = solveWithCadical(cadical, baseFlags, plainFlags, lratTool, cnfPath, rawLrat, trimLrat)
                optLines += info["trimLines"]
                optBytes += info["trimBytes"]
                optTotalSec += info["sec"]
                if info["hasRat"]:
                    optRatFiles += 1
                print(
                    f"[p{idx:02d}-L{li}] {profile} UNSAT {info['sec']:5.3f}s {info['mode']:9s} "
                    f"RAT={int(info['hasRat'])} trim={info['trimLines']:5d} lines ({info['trimBytes'] / 1024:6.1f} KiB)"
                )
                entries.append({"profile": profile, "kind": f"layout{li}", **info})
        else:
            cnfPath = baseDir / f"p{idx:02d}_{tag}.cnf"
            trimLrat = outDir / f"opt_p{idx:02d}_{tag}.trim.lrat"
            rawLrat = outDir / f"opt_p{idx:02d}_{tag}.raw.lrat"
            info = solveWithCadical(cadical, baseFlags, plainFlags, lratTool, cnfPath, rawLrat, trimLrat)
            optLines += info["trimLines"]
            optBytes += info["trimBytes"]
            optTotalSec += info["sec"]
            if info["hasRat"]:
                optRatFiles += 1
            print(
                f"[p{idx:02d}-w6] {profile} UNSAT {info['sec']:5.3f}s {info['mode']:9s} "
                f"RAT={int(info['hasRat'])} trim={info['trimLines']:5d} lines ({info['trimBytes'] / 1024:6.1f} KiB)"
            )
            entries.append({"profile": profile, "kind": "w6Fixed", **info})

    summary = {
        "baseRawLines": baseRawLines,
        "baseRawBytes": baseRawBytes,
        "baseTrimLines": baseTrimLines,
        "baseTrimBytes": baseTrimBytes,
        "baseRatCount": baseRatCount,
        "skippedEdge": skippedEdge,
        "optProofCount": len(entries) - skippedEdge,
        "optRatFiles": optRatFiles,
        "optTrimLines": optLines,
        "optTrimBytes": optBytes,
        "optTotalSec": round(optTotalSec, 3),
        "entries": entries,
    }
    Path(outDir / "loopReport.json").write_text(json.dumps(summary, indent=2), encoding="ascii")

    print("\n=== SCOREBOARD ===")
    print(f"Baseline raw     : {baseRawLines:7d} lines  ({baseRawBytes / 1048576:6.2f} MiB)  RAT={baseRatCount}/37")
    print(f"Baseline trimmed : {baseTrimLines:7d} lines  ({baseTrimBytes / 1048576:6.2f} MiB)  RAT={baseRatCount}/37")
    print(
        f"Optimized trimmed: {optLines:7d} lines  ({optBytes / 1048576:6.2f} MiB)  "
        f"RAT={optRatFiles}/{len(entries) - skippedEdge}  skipped={skippedEdge}  solve={optTotalSec:.2f}s"
    )
    if optLines > 0:
        print(f"Compression ratio: {baseRawLines / optLines:.1f}x fewer lines, {baseRawBytes / optBytes:.1f}x fewer bytes")


if __name__ == "__main__":
    main()
