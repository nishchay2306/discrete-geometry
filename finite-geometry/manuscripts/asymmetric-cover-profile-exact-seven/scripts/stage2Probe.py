import argparse
import shutil
import subprocess
import sys
import time
from pathlib import Path

from stage1Profiles import findProfiles


class CnfBuilder:
    def __init__(self, numVars):
        self.numVars = numVars
        self.clauses = []

    def newVar(self):
        self.numVars += 1
        return self.numVars

    def addClause(self, lits):
        self.clauses.append(tuple(lits))

    def addAtMost(self, lits, bound):
        m = len(lits)
        if bound < 0:
            self.addClause([])
            return
        if bound >= m:
            return
        if bound == 0:
            for lit in lits:
                self.addClause([-lit])
            return
        # s[i][j] holds when at least j + 1 of lits[0..i] are true.
        rows = [[self.newVar() for _ in range(min(i + 1, bound))] for i in range(m - 1)]
        self.addClause([-lits[0], rows[0][0]])
        for i in range(1, m):
            if i < m - 1:
                self.addClause([-lits[i], rows[i][0]])
                for j in range(min(i, bound)):
                    self.addClause([-rows[i - 1][j], rows[i][j]])
                for j in range(1, min(i + 1, bound)):
                    self.addClause([-lits[i], -rows[i - 1][j - 1], rows[i][j]])
            if i >= bound:
                self.addClause([-lits[i], -rows[i - 1][bound - 1]])

    def addAtLeast(self, lits, bound):
        m = len(lits)
        if bound <= 0:
            return
        if bound > m:
            self.addClause([])
            return
        if bound == m:
            for lit in lits:
                self.addClause([lit])
            return
        # t[i][j] implies at least j + 1 of lits[0..i] are true.
        rows = [[self.newVar() for _ in range(min(i + 1, bound))] for i in range(m)]
        self.addClause([-rows[0][0], lits[0]])
        for i in range(1, m):
            self.addClause([-rows[i][0], rows[i - 1][0], lits[i]])
            for j in range(1, min(i, bound)):
                self.addClause([-rows[i][j], rows[i - 1][j], rows[i - 1][j - 1]])
                self.addClause([-rows[i][j], rows[i - 1][j], lits[i]])
            if i < bound:
                self.addClause([-rows[i][i], rows[i - 1][i - 1]])
                self.addClause([-rows[i][i], lits[i]])
        self.addClause([rows[m - 1][bound - 1]])

    def addEquals(self, lits, target):
        self.addAtMost(lits, target)
        self.addAtLeast(lits, target)

    def writeDimacs(self, path):
        with open(path, "w", encoding="ascii") as out:
            out.write(f"p cnf {self.numVars} {len(self.clauses)}\n")
            for clause in self.clauses:
                out.write(" ".join(str(lit) for lit in clause) + " 0\n")


def buildProfileCnf(profile):
    builder = CnfBuilder(128)
    for target in range(128):
        targetWeight = target.bit_count()
        covers = [
            word + 1
            for word in range(128)
            if (target & word) == target and word.bit_count() - targetWeight <= 2
        ]
        builder.addClause(covers)

    # Fix all-ones and move the a6 missing coordinates of weight-6 words to 0..a6-1.
    builder.addClause([128])
    for bitPos in range(7):
        word = 127 ^ (1 << bitPos)
        builder.addClause([word + 1] if bitPos < profile[6] else [-(word + 1)])

    for weight in range(6):
        layerLits = [word + 1 for word in range(128) if word.bit_count() == weight]
        builder.addEquals(layerLits, profile[weight])
    return builder


def isSatisfiableWithAssignment(numVars, clauses, fixed):
    assignment = dict(fixed)

    def unitPropagate(trail):
        changed = True
        while changed:
            changed = False
            for clause in clauses:
                unassigned = None
                satisfied = False
                unsetCount = 0
                for lit in clause:
                    var = abs(lit)
                    if var in assignment:
                        if assignment[var] == (lit > 0):
                            satisfied = True
                            break
                    else:
                        unassigned = lit
                        unsetCount += 1
                        if unsetCount > 1:
                            break
                if satisfied:
                    continue
                if unsetCount == 0:
                    return False
                if unsetCount == 1:
                    var = abs(unassigned)
                    assignment[var] = unassigned > 0
                    trail.append(var)
                    changed = True
        return True

    def search():
        trail = []
        if not unitPropagate(trail):
            for var in trail:
                del assignment[var]
            return False
        nextVar = None
        for var in range(1, numVars + 1):
            if var not in assignment:
                nextVar = var
                break
        if nextVar is None:
            return True
        for val in (True, False):
            assignment[nextVar] = val
            if search():
                return True
            del assignment[nextVar]
        for var in trail:
            del assignment[var]
        return False

    return search()


def runSelfTests():
    for target in range(6):
        builder = CnfBuilder(5)
        builder.addEquals([1, 2, 3, 4, 5], target)
        for mask in range(32):
            fixed = {i + 1: bool((mask >> i) & 1) for i in range(5)}
            got = isSatisfiableWithAssignment(builder.numVars, builder.clauses, fixed)
            want = mask.bit_count() == target
            assert got == want, f"addEquals failed for target={target}, mask={mask}"

    # Verify FG030 code7 satisfies the CNF under its own profile (missing w=6 bits are 0 and 1).
    code7 = {6, 47, 49, 53, 59, 75, 87, 92, 103, 104, 114, 125, 126, 127}
    profile7 = (0, 0, 1, 2, 4, 4, 2, 1)
    builder7 = buildProfileCnf(profile7)
    fixed7 = {w + 1: (w in code7) for w in range(128)}
    assert isSatisfiableWithAssignment(builder7.numVars, builder7.clauses, fixed7)
    print("Self-tests passed: addEquals exact on 0..5, FG030 code7 satisfies CNF")


def detectCadical(explicitBin=None):
    binary = explicitBin if explicitBin is not None else shutil.which("cadical")
    if binary is None or not Path(binary).is_file():
        return None, []
    helpText = subprocess.run(
        [binary, "--help"], capture_output=True, text=True, check=False
    ).stdout
    extraFlags = ["--lrat", "--no-binary"]
    if "--no-factor" in helpText:
        extraFlags.append("--no-factor")
    return binary, extraFlags


def main():
    parser = argparse.ArgumentParser(description="Generate baseline DIMACS CNFs and optionally solve with CaDiCaL.")
    parser.add_argument("--cadical", default=None, help="Path to CaDiCaL binary (default: search PATH).")
    parser.add_argument("--out-dir", default="stage2Out", help="Output directory for .cnf and .lrat files.")
    args = parser.parse_args()

    runSelfTests()
    _, profiles = findProfiles(13)
    outDir = Path(args.out_dir)
    outDir.mkdir(parents=True, exist_ok=True)

    cadicalBin, extraFlags = detectCadical(args.cadical)
    if cadicalBin is None:
        print("cadical not found. Generating all 37 .cnf files only.")
    else:
        print(f"Using {cadicalBin} with flags: {' '.join(extraFlags)}")

    totalSec = 0.0
    totalLines = 0
    totalBytes = 0
    maxLines = (0, None)

    for idx, profile in enumerate(profiles):
        tag = "".join(str(x) for x in profile)
        cnfPath = outDir / f"p{idx:02d}_{tag}.cnf"
        lratPath = outDir / f"p{idx:02d}_{tag}.lrat"
        builder = buildProfileCnf(profile)
        builder.writeDimacs(cnfPath)

        if cadicalBin is None:
            print(f"[{idx:02d}] {profile} vars={builder.numVars} clauses={len(builder.clauses)}")
            continue

        start = time.perf_counter()
        res = subprocess.run(
            [cadicalBin, *extraFlags, str(cnfPath), str(lratPath)],
            capture_output=True,
            text=True,
            check=False,
        )
        elapsed = time.perf_counter() - start
        totalSec += elapsed

        if res.returncode == 10:
            print(f"ALERT: SAT model found for profile {profile}!")
            print(res.stdout)
            sys.exit(1)
        if res.returncode != 20:
            print(f"ERROR: cadical exited {res.returncode} on {profile}")
            print(res.stdout)
            print(res.stderr)
            sys.exit(res.returncode)

        sizeBytes = lratPath.stat().st_size
        with open(lratPath, "rb") as fh:
            lineCount = sum(1 for _ in fh)
        totalBytes += sizeBytes
        totalLines += lineCount
        if lineCount > maxLines[0]:
            maxLines = (lineCount, profile)
        print(
            f"[{idx:02d}] {profile} UNSAT  {elapsed:6.3f}s  "
            f"vars={builder.numVars:3d} cls={len(builder.clauses):4d}  "
            f"lrat={lineCount:6d} lines ({sizeBytes / 1024:7.1f} KiB)"
        )

    if cadicalBin is not None:
        print(
            f"\nAll 37 UNSAT. Total time: {totalSec:.2f}s | "
            f"Total LRAT: {totalLines} lines ({totalBytes / (1024 * 1024):.2f} MiB) | "
            f"Hardest: {maxLines[1]} ({maxLines[0]} lines)"
        )


if __name__ == "__main__":
    main()
