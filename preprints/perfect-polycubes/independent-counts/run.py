"""Recount maximum-volume polycubes by exhaustive generation and compare with counts.txt.

Usage: python3 run.py [--full] [--workers N]
Default: d = 3 to n = 10 and d = 4 to n = 8.  --full: d = 3 to n = 12 and d = 4 to n = 10.
Needs a C compiler (set CC to choose one; default gcc).
"""
import argparse
import os
import subprocess
import tempfile
import time
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction
from math import factorial
from pathlib import Path

HERE = Path(__file__).resolve().parent
PARTS = 200


def expected():
    table = {}
    for line in (HERE / "counts.txt").read_text().splitlines():
        if line and not line.startswith("#"):
            d, n, shapes, volume, classes = line.split()
            table[int(d), int(n)] = int(shapes), Fraction(volume), int(classes)
    return table


def count(program, d, n, workers):
    def part(k):
        out = subprocess.run([program, str(n), str(k), str(PARTS)],
                             capture_output=True, text=True, check=True).stdout
        return [int(x) for x in out.split()]
    with ThreadPoolExecutor(workers) as pool:
        rows = list(pool.map(part, range(PARTS if n > 5 else 1)))
    best = max(r[1] for r in rows)
    classes = Fraction(sum(r[2] for r in rows if r[1] == best), 2 ** d * factorial(d))
    if classes.denominator != 1:
        raise SystemExit("stabiliser sum is not divisible by the group order")
    return sum(r[0] for r in rows), Fraction(best, factorial(d)), int(classes)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--full", action="store_true")
    parser.add_argument("--workers", type=int, default=max(1, (os.cpu_count() or 2) * 3 // 4))
    args = parser.parse_args()
    table, bad = expected(), 0
    with tempfile.TemporaryDirectory() as folder:
        for d, last in ((3, 12), (4, 10)) if args.full else ((3, 10), (4, 8)):
            program = str(Path(folder) / f"enumerate{d}.exe")
            subprocess.run([os.environ.get("CC", "gcc"), "-O3", f"-DD={d}", "-o", program,
                            str(HERE / "enumerate.c")], check=True)
            for n in range(1, last + 1):
                start = time.time()
                got = count(program, d, n, args.workers)
                ok = got == table[d, n]
                bad += not ok
                print(f"d={d} n={n:2d} shapes={got[0]} max_volume={got[1]} classes={got[2]} "
                      f"{'ok' if ok else 'MISMATCH'} ({time.time() - start:.0f}s)", flush=True)
    print(f"{bad} mismatches")
    raise SystemExit(bad > 0)


if __name__ == "__main__":
    main()
