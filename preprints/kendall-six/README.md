# A singular Kendall coset matrix for the partition (2,2,2)

[Paper 195](paper.pdf) · [TeX](paper.tex) · [Lean proof](../../lean/DiscreteGeometry/DiscreteGeometry/KendallSix.lean) · [Exact check](verify.py) · [Literature search](LITERATURE.md)

The matrix in [Abdollahi et al., Conjecture 3.8](https://arxiv.org/pdf/2303.02349v1#page=9) is singular at the first permitted prime, 3. The proof gives a signed sum of eight matching indicators. Its value on 001212 is −1. Adding its value on a word to its values after the five adjacent swaps always gives zero. Even a swap of equal letters contributes.

This rules out the proposed invertibility argument. It leaves the general perfect-code question open. The earlier [FG032](../../finite-geometry/manuscripts/kendall-eleven/) treats a distinct seven-symbol distance problem.

## Verification

From the repository root with Python 3.9+, elan and Mathlib's cache available, run

```sh
python3 preprints/kendall-six/verify.py
(cd lean/DiscreteGeometry && lake build DiscreteGeometry.KendallSix)
LEAN_NUM_THREADS=1 bash scripts/check_lean.sh
(cd preprints/kendall-six && tectonic paper.tex)
```

The Python script checks the table, all 720 representatives, 90 cosets, the kernel vector and rank 89 by integer elimination. The proof of singularity does not require the exact rank.

The namespace is `DiscreteGeometry.KendallSix`. The subgroup `young` preserves every pair. The theorem `same_coset` identifies equality of right cosets with equality of all block labels. The definitions `act`, `rho` and `M` use the quotient itself. The lemma `row` identifies the action of a permutation matrix. Theorems `nonzero` and `kernel` give an actual nonzero integer vector in the kernel. The main result `determinant_zero` uses only `propext`, `Classical.choice` and `Quot.sound`.

The preliminary [Formal Conjectures submission](https://github.com/google-deepmind/formal-conjectures/pull/12908) verifies the word identity. This repository also formalizes its application to the coset matrix. OpenAI Codex assisted with discovery, writing and verification under Pragyaan Gaur's direction. Independent review is pending.
