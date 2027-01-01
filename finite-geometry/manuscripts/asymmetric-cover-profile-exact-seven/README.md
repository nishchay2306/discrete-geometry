# A Lean verification of $D(7,2)=14$ for radius-two binary asymmetric covering codes

**Author:** Dabru Anikait  
**Problem:** F40 (Binary asymmetric covering). Partial formal verification: length 7 closed, lengths 8 and 9 not established in this work.  
**Directory:** `finite-geometry/manuscripts/asymmetric-cover-profile-exact-seven/`  
**Repository:** `https://github.com/pragyaangaur/discrete-geometry`  
**Toolchain:** Lean 4.36.0

## Summary of results

This work formally verifies a previously reported value rather than discovering a new mathematical bound. Contribution 40 of Kurz's research supplement reports $D(7,2) = 14$ and $D(8,2) = 23$. Earlier, Cooper, Ellis, and Kahng (2002, Table 1) tabulated the bounds 13-15, 20-25, and 32-46 for $K^+(n,2)$ at lengths 7, 8, and 9.

Building on FG030 (`FiniteGeometry.AsymmetricCover`) without modifying it, this follow-up proves $D(7,2) \ge 14$ unconditionally inside the Lean 4.36.0 kernel. Combined with FG030's explicit 14-word witness (`upper7`), this verifies $D(7,2) = 14$ and tightens the unconditional Lean-verified lower bounds at lengths 8 and 9:

| Length $n$ | CEK (2002) | Before (FG030) | After this work | Status |
| :--- | :--- | :--- | :--- | :--- |
| 7 | 13-15 | 13-14 | **14 (exact)** | Closed |
| 8 | 20-25 | 20-23 | **22-23** | Not established in this work ($D(8,2) \ge 23$ unproved) |
| 9 | 32-46 | 33-40 | **35-40** | Not established in this work |

Note on CEK (2002): Table 1 labels the quantity $K^+(n,R)$ and attaches a subscript `e` to `13-15` at $(n,R)=(7,2)$. Confirm the subscript legend and the exact equivalence between $K^+(n,2)$ and downward radius-two covering in the CEK text if citing those entries beyond background context.

A stronger length-9 bound is proved separately as a conditional implication:

* **Conditional:** $D(8,2) \ge 23 \implies D(9,2) \ge 36$ (`lower9_from8`), dropping the previous $D(7,2) \ge 14$ hypothesis from FG030. In Lean, `lower9_from8` quantifies `B : Finset ι` and `D : Finset (Finset ι)` over the same finite type `ι` as `A`, which is equivalent to $D(8,2) \ge 23$ (proved in `paper.tex`).

The 14-word witness `upper7` from FG030 has bitmasks `{6, 47, 49, 53, 59, 75, 87, 92, 103, 104, 114, 125, 126, 127}` and weight profile `(0,0,1,2,4,4,2,1)`.

## Claim-to-artifact map

All module paths below are relative to `lean/DiscreteGeometry/` unless noted otherwise.

| Claim | Lean declaration | Module / source |
| :--- | :--- | :--- |
| All $|C| \le 13$ profiles at $n=7$ eliminated | `profile_cases_13` | `FiniteGeometry/AsymmetricCoverExact.lean` |
| $D(7,2) \ge 14$ on $\mathrm{Fin}\,7$ | `lower7_fin7` | `FiniteGeometry/AsymmetricCoverExact.lean` |
| $D(7,2) \ge 14$ for arbitrary $|A|=7$ | `lower7_exact` | `FiniteGeometry/AsymmetricCoverExact.lean` |
| Exact minimum $D(7,2) = 14$ | `minimum7` | `FiniteGeometry/AsymmetricCoverExact.lean` (uses `upper7` from FG030) |
| $D(8,2) \ge 22$ | `lower8_exact` | `FiniteGeometry/AsymmetricCoverExact.lean` (uses `lower8_from7` from FG030) |
| $D(9,2) \ge 35$ | `lower9_exact` | `FiniteGeometry/AsymmetricCoverExact.lean` (uses `lower9_from7` from FG030) |
| $D(8,2) \ge 23 \implies D(9,2) \ge 36$ | `lower9_from8` | `FiniteGeometry/AsymmetricCoverExact.lean` (uses `lower9_conditional` from FG030) |
| Transfer from arbitrary $|A|=7$ to $\mathrm{Fin}\,7$ | `covers_fin7_of_card_eq` | `FiniteGeometry/AsymmetricCoverBridge.lean` |
| 37-profile classification at $n=7$, $|C| \le 13$ | `classify_profile_fin7` | `FiniteGeometry/AsymmetricCoverCore.lean` |
| Profile helper definitions and bounds | `IsProfile`, `layer_le_choose`, `weight6_overlap_ineq` | `FiniteGeometry/AsymmetricCoverCore.lean` |
| Edge-lemma elimination (8 profiles) | `no_cover_edge_lemma` | `FiniteGeometry/AsymmetricCoverEdge.lean` |
| Private wrapper applying edge lemma inside `profile_cases_13` | `elim_edge` (private) | `FiniteGeometry/AsymmetricCoverExact.lean` |
| Layout-pinning reductions (Lemma 2(1)-(3)) | `layout_0012`, `layout_0021`, `layout_0102` | `FiniteGeometry/AsymmetricCoverEdge.lean` |
| 32 UNSAT certificate modules | `unsat_P*` (listed below) | `FiniteGeometry/AsymmetricCoverUnsat.lean` and `FiniteGeometry/AsymmetricCoverProofs/ProofP*.lean` |
| FG030 inequalities, exact values $D(3,2)$ to $D(6,2)$, witness, and reductions | `upper7`, `lower8_from7`, `lower9_from7`, `lower9_conditional` | `FiniteGeometry/AsymmetricCover.lean` (FG030, unmodified) |
| Axiom audit (871 declarations total) | `#print axioms` | `FiniteGeometryAxioms.lean` |

### Proof route breakdown (37 surviving profiles for $n=7$, $|C| \le 13$)

| Lean route | `paper.tex` label | Profiles | Cert. modules | Lean lines | Lean bytes | Declarations |
| :--- | :--- | :--- | :--- | ---: | ---: | :--- |
| `edgeLemma` | *Edge* | 8 (`p07`-`p09`, `p29`-`p31`, `p34`, `p35`) | 0 | 0 | 0 | `no_cover_edge_lemma` |
| `opt_L0L1` | *Pin-2* | 3 (`p00`-`p02`) | 6 (2 branches each) | 6,444 | 2,630,822 | `unsat_P00L0`, `unsat_P00L1`, `unsat_P01L0`, `unsat_P01L1`, `unsat_P02L0`, `unsat_P02L1` |
| `opt_L0` | *Pin-1* | 6 (`p14`-`p16`, `p22`-`p24`) | 6 (1 branch each) | 6,219 | 2,139,032 | `unsat_P14L0`-`unsat_P16L0`, `unsat_P22L0`-`unsat_P24L0` |
| `base_w6` | *Unp.* | 12 (`p03`-`p06`, `p17`-`p20`, `p25`-`p28`) | 12 (unpinned) | 43,749 | 32,136,230 | `unsat_P03Base`-`unsat_P06Base`, `unsat_P17Base`-`unsat_P20Base`, `unsat_P25Base`-`unsat_P28Base` |
| `opt_w6` | *Unp.* | 8 (`p10`-`p13`, `p21`, `p32`, `p33`, `p36`) | 8 (unpinned) | 17,747 | 9,993,180 | `unsat_P10OptW6`-`unsat_P13OptW6`, `unsat_P21OptW6`, `unsat_P32OptW6`, `unsat_P33OptW6`, `unsat_P36OptW6` |
| **Total** | | **37** | **32** | **74,159** | **46,899,264** | `profile_cases_13` |

* **Checked-in Lean modules (32 `ProofP*.lean` files):** 74,159 lines and 46,899,264 bytes. The pre-strip generator output is 74,191 lines and 46,900,304 bytes. Stripping the 32 trailing `#print axioms` lines after verification removes 32 lines and 1,040 bytes.
* **Intermediate trimmed pure-RUP LRAT files (32 files):** 34,694 lines and 4,355,540 bytes, down from 250,035 lines and 38,845,251 bytes for all 37 baseline trimmed profiles. The largest single LRAT file is `base_p03_00124231.trim.lrat` (5,467 lines, 765,464 bytes).

## Certificate generation pipeline

Each residual profile is encoded in DIMACS CNF format. The first 128 variables represent codeword membership for subsets $c \subseteq [7]$, indexed by $1 + \sum_{i \in c} 2^i$. The first 128 clauses enforce downward radius-two coverage of every target $x \subseteq [7]$, with one positive clause per target over all supersets $c \supseteq x$ satisfying $|c \setminus x| \le 2$. Auxiliary variables and additional clauses encode the fixed weight-profile cardinalities and symmetry-breaking constraints.

For reference, the baseline instance `p00_00123331.cnf` contains 651 variables (128 codeword variables and 523 auxiliary variables) and 1,176 clauses (128 covering clauses and 1,048 remaining constraint clauses). For the three *Pin-2* profiles, Lemma 2(1) splits each case into two subproblems by fixing three low-weight codewords. For the six *Pin-1* profiles, Lemma 2(2)-(3) fixes three low-weight codewords in a single subproblem. For the 20 *Unp.* profiles, two unpinned certificate runs (`base_w6` and `opt_w6`) were generated and the smaller trimmed proof certificate was kept for each profile.

CaDiCaL emits LRAT unsatisfiability traces (`--lrat --no-binary`, default mode, `RAT=0/36`) that `lratTool.cpp` trims and `compilePropProofs.py` translates into standalone Lean 4 modules under `FiniteGeometry/AsymmetricCoverProofs/`. No external solver or LRAT checker is trusted by the final theorem, and `native_decide` is not used. In the inspected module `ProofP10OptW6.lean`, variables sit in a three-level 8-ary record (`Vars := T8 (T8 P8)`, giving $8^3 = 512$ `Prop` slots), clauses are grouped in blocks of eight (`G1_0`, `G1_1`, ...) in continuation-passing form, and options are set to `autoImplicit false`, `maxRecDepth 20000`, and `maxHeartbeats 0` so the Lean 4 kernel checks the proof terms directly.

The certificate-generation pipeline is vendored under `finite-geometry/manuscripts/asymmetric-cover-profile-exact-seven/scripts/`:

* `stage1Profiles.py`: enumerates the 37 candidate weight profiles at $n=7$, $|C|=13$ (0 survivors at $|C|=12$)
* `stage2Probe.py`: builds the baseline DIMACS CNF encodings and optionally solves them with CaDiCaL (`--cadical`, `--out-dir`)
* `runLoop.py`: generates the pinned/optimized CNFs, runs CaDiCaL and `lratTool`, and writes trimmed pure-RUP LRAT files (`--lrat-tool`, `--cadical`, `--stage2-dir`, `--stage3-dir`)
* `lratTool.cpp`: independent C++17 LRAT checker and trimmer (standard library only)
* `compilePropProofs.py`: translates trimmed LRAT files into standalone Lean 4 proof modules and verifies them with Lean (`--work-dir`, `--out-dir`, `--hybrid-json`, `--lean-bin`, `--strip-axioms`)
* `hybridSelection.json`: snapshot of the 32 selected LRAT routes and intermediate line/byte counts

Certificate-generation toolchain: **CaDiCaL 3.1.1** (commit `601d873c26b9061c6f35a5a39d59a18ed175010e`), invoked with `--lrat --no-binary`. **Python 3.10+** (standard library only, uses `int.bit_count()`). **C++17** (`g++ -O3 -std=c++17 -o lratTool lratTool.cpp`). `compilePropProofs.py` uses Linux-specific `os.wait4` and `/proc/<pid>/status` for peak-RSS monitoring.

## Files modified / added in the repository

* **Modified:**
  * `README.md` (Community papers entry)
  * `PAPERS.md` (Community papers entry)
  * `lean/DiscreteGeometry/FiniteGeometry.lean`
  * `lean/DiscreteGeometry/FiniteGeometryAxioms.lean`
  * `finite-geometry/verification.json` (`axiom_reports`: `864` -> `871`, adding the 7 public endpoints)
* **Added:**
  * `lean/DiscreteGeometry/FiniteGeometry/AsymmetricCoverCore.lean`
  * `lean/DiscreteGeometry/FiniteGeometry/AsymmetricCoverBridge.lean`
  * `lean/DiscreteGeometry/FiniteGeometry/AsymmetricCoverEdge.lean`
  * `lean/DiscreteGeometry/FiniteGeometry/AsymmetricCoverUnsat.lean`
  * `lean/DiscreteGeometry/FiniteGeometry/AsymmetricCoverExact.lean`
  * `lean/DiscreteGeometry/FiniteGeometry/AsymmetricCoverProofs/` (32 `ProofP*.lean` modules)
  * `finite-geometry/manuscripts/asymmetric-cover-profile-exact-seven/paper.tex`
  * `finite-geometry/manuscripts/asymmetric-cover-profile-exact-seven/paper.pdf` (build output from `paper.tex`)
  * `finite-geometry/manuscripts/asymmetric-cover-profile-exact-seven/README.md`
  * `finite-geometry/manuscripts/asymmetric-cover-profile-exact-seven/CITATION.bib`
  * `finite-geometry/manuscripts/asymmetric-cover-profile-exact-seven/scripts/` (`stage1Profiles.py`, `stage2Probe.py`, `runLoop.py`, `lratTool.cpp`, `compilePropProofs.py`, `hybridSelection.json`)

FG030 (`lean/DiscreteGeometry/FiniteGeometry/AsymmetricCover.lean` and `finite-geometry/manuscripts/asymmetric-cover-profiles/`) is unmodified.

## Replay commands

Verify the checked-in Lean proof modules and repository audits from the repository root:

```bash
cd lean/DiscreteGeometry
lake build FiniteGeometry
lake env lean FiniteGeometryAxioms.lean > /tmp/axioms.log
cd ../..
python3 scripts/check_axioms.py lean/DiscreteGeometry/FiniteGeometryAxioms.lean /tmp/axioms.log
python3 scripts/audit_finite_geometry.py
bash scripts/check_finite_geometry.sh
```

`bash scripts/check_finite_geometry.sh` runs `lake build FiniteGeometry`, the forbidden-token scan, `lake env lean FiniteGeometryAxioms.lean`, and `scripts/check_axioms.py` together.

Regenerate the 32 `ProofP*.lean` certificate modules from scratch (requires Linux, system Python 3.10+ with no virtual environment or third-party packages, `g++`, CaDiCaL 3.1.1, and Lean 4.36.0):

```bash
WORK=/tmp/f40-replay
SCRIPTS=finite-geometry/manuscripts/asymmetric-cover-profile-exact-seven/scripts
mkdir -p "$WORK"
g++ -O3 -std=c++17 -o "$WORK/lratTool" "$SCRIPTS/lratTool.cpp"
python3 "$SCRIPTS/stage1Profiles.py"
python3 "$SCRIPTS/stage2Probe.py" --cadical /path/to/cadical --out-dir "$WORK/stage2Out"
python3 "$SCRIPTS/runLoop.py" --lrat-tool "$WORK/lratTool" --cadical /path/to/cadical --stage2-dir "$WORK/stage2Out" --stage3-dir "$WORK/stage3Out"
python3 "$SCRIPTS/compilePropProofs.py" --work-dir "$WORK" --out-dir "$WORK/leanProofs" --hybrid-json "$SCRIPTS/hybridSelection.json" --strip-axioms
```

Pass `--lean-bin /path/to/lean` if `lean` is not on `PATH` or in `~/.elan/bin/lean`. Expected output: `stage1Profiles.py` reports 0 survivors at `M=12` and 37 at `M=13`. `runLoop.py` trims 37/37 baseline proofs (`250,035` lines) and 36/36 optimized proofs (`125,711` lines, `RAT=0/36`, 8 skipped via `edgeLemma`). `hybridSelection.json` records the 32-file hybrid subset (`34,694` lines, `4,355,540` bytes) consumed by `compilePropProofs.py`.

Build the manuscript PDF from this directory:

```bash
cd finite-geometry/manuscripts/asymmetric-cover-profile-exact-seven
tectonic paper.tex
```

## Verification scope and limitations

All seven public declarations (`profile_cases_13`, `lower7_fin7`, `lower7_exact`, `minimum7`, `lower8_exact`, `lower9_exact`, `lower9_from8`) depend exclusively on `[propext, Classical.choice, Quot.sound]`. Transitive axiom traversal covers the companion modules and all 32 certificate modules under `AsymmetricCoverProofs/`.

This work formally verifies a previously reported value ($D(7,2) = 14$) rather than discovering a new mathematical bound. The Lean theorems establish the bounds relative to the `Covers` definition in `FiniteGeometry.AsymmetricCover`.

This is not a systematic literature check. Only three sources were consulted: Cooper, Ellis, and Kahng (2002), FG030, and Contribution 40 of Kurz's research supplement. No priority claim is made.

Contribution 40 reports $D(7,2) = 14$ and $D(8,2) = 23$. The computational method used there was not inspected from the supplement text, and only the length-7 value is verified inside the Lean 4 kernel here. The hypothesis $D(8,2) \ge 23$ in `lower9_from8` is unproved, and the exact values of $D(8,2)$ and $D(9,2)$ are not established in this work.

## Top-level module SHA-256 checksums

Per-module SHA-256 checksums for the 32 `ProofP*.lean` files are not listed here. Top-level Lean module checksums:

* `AsymmetricCover.lean` (FG030): `24017c261cc93311f43c73937a68e85984caaf7cb687599132d8c1e6db232a48`
* `AsymmetricCoverCore.lean`: `cf00393350d84cfb90b12292e8376299b16f831d5cdf803c6a9ef6500a30f24c`
* `AsymmetricCoverBridge.lean`: `43e03dca0099965d47bb2a14a17de7658238b5a94f28f6f07814b943b793b68f`
* `AsymmetricCoverEdge.lean`: `153e310d72906126e6f6dab918384e4cea9e38cb44a79418b1820fe20bcc9a02`
* `AsymmetricCoverUnsat.lean`: `70801ba5f85410cb61fe7d3eaaa3fb930b545019e0144f66aa47e53ed566a124`
* `AsymmetricCoverExact.lean`: `404e1e95ebe7c1526bfc538de53b51668ce8cc6ad23cf8b29d1852cea20195fe`

## Citation

Matches `CITATION.bib`:

```bibtex
@unpublished{anikait2026asymmetricexact7,
  author = {Dabru, Anikait},
  title  = {A Lean verification of $D(7,2)=14$ for radius-two binary asymmetric covering codes},
  year   = {2026},
  note   = {Follow-up formalization to FG030}
}
```

## References

* Cooper, J. N., Ellis, R. B., and Kahng, A. B. (2002). *Asymmetric binary covering codes*. J. Combin. Theory Ser. A, 100(2), 232-249. doi:10.1006/jcta.2002.3290, arXiv:math/0309081.
* Gaur, P. (2026). *Formal Weight-Profile Bounds and Small Binary Asymmetric Covering Codes*. Research manuscript, FG030.
* Kurz, S., et al. (2026). *Forty-Two Problems in Finite Geometry and Codes*. Research supplement, Contribution 40, pp. 173-174.

## AI assistance disclosure

AI assistance was used in designing proof reductions, writing Lean formalization scripts, and drafting documentation. All theorem statements, definitions, and proof artifacts were verified by the Lean 4.36.0 kernel checks listed above.
