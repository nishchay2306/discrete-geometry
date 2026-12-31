# Exhaustive recount of maximum-volume polycubes

This is an independent finite check of the counts in [Paper 008](../paper.pdf), for question [K01](../../../QUESTIONS.md#k01). Every polycube of each size is generated and its convex hull volume is computed exactly. The program does not use the tree criterion or its counting formula.

The numbers below count the polycubes of maximum hull volume up to translation, coordinate permutations and reflections.

| n | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 |
|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| d = 3 | 1 | 1 | 1 | 2 | 9 | 31 | 48 | 260 | 532 | 381 | 2035 | 3652 |
| d = 4 | 1 | 1 | 1 | 2 | 3 | 27 | 165 | 561 | **854** | **8240** | | |

All 20 entries in the paper's table are reproduced. The two bold values are not in the paper's table. For these sizes `count(9, 4)` and `count(10, 4)` in the paper's own [check.py](../check.py) return the same numbers, so the tree criterion and the exhaustive listing agree there too.

The [monograph](https://arxiv.org/abs/2612.18485v1), printed page 125, reports exhaustive listing for d = 3, n ≤ 8 and d = 4, n ≤ 6. It obtained its larger entries by generating only perfect polycubes.

## Run

From this directory, with Python 3.9 or later (standard library only) and a C compiler:

```sh
python3 -B run.py          # d = 3 to n = 10, d = 4 to n = 8
python3 -B run.py --full   # d = 3 to n = 12, d = 4 to n = 10
```

Each line should end in `ok` and the last line should be `0 mismatches`. With 12 workers on a 16-thread machine, the first command took about 12 seconds and the second about 12 minutes. Set `CC` to choose a compiler other than `gcc`. There is no random choice and no time limit.

## Files

- [enumerate.c](enumerate.c) generates polycubes up to translation with Redelmeier's algorithm. It uses the identity vol(conv C + [0,1]^d) = Σ_J vol(conv C_J), summed over coordinate projections, and computes each term in integers. Classes are counted from stabiliser orders.
- [run.py](run.py) compiles it, splits the work and compares the results with the table.
- [counts.txt](counts.txt) lists, for each d and n, the number of polycubes up to translation, the maximum volume and the number of classes. The d = 3 shape counts equal [OEIS A001931](https://oeis.org/A001931).

## Limits

This is evidence for the listed sizes only. It does not prove the tree criterion or test larger n or d. It compares the number of maximisers, not the criterion shape by shape. The projection identity is used, not reproved. No priority is claimed for the two added values.

## Credit

Contributed by Nishchay Singh. Claude (Anthropic), working in Claude Code, proposed the check, wrote the code and text, and ran the full recount.
