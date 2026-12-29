# Literature check for Paper 195

Checked 29 December 2026 UTC. The search found no earlier explicit disproof of the matrix assertion. Priority remains uncertain.

## Exact claim checked

[Abdollahi et al., arXiv:2303.02349v1](https://arxiv.org/pdf/2303.02349v1#page=9), Lemma 2.13, Proposition 3.6 and Conjecture 3.8. The authors report a software check including 3. At 3 the Young subgroup preserves three pairs. The matrix counts generators with multiplicity. In spectral language the sum of the five swaps has eigenvalue −1, or the corresponding unweighted path interchange Laplacian has eigenvalue 6 on the coset space.

The [journal record](https://doi.org/10.1007/s12095-023-00642-6) gives volume 15, pages 891–903. Crossref listed no correction relationship. The statement and page references in the paper refer specifically to the public preprint. I could not verify the full journal text against it.

## Search trail

- Screened the nine citing records returned by [OpenAlex](https://api.openalex.org/works?filter=cites:W4381615030) by title and subject. Semantic Scholar returned two overlapping records under both the DOI and arXiv ID. The other topics included Hamming distance, generalized Kendall metrics, lower bounds, DNA storage and signed Young actions for the Cayley and Hamming metrics. This was a citation screen, not a full-text examination of every record.
- Checked the closest follow-ups in detail, including [Parvaresh et al.](https://arxiv.org/abs/2406.06029) and [Abiad et al.](https://arxiv.org/abs/2611.14819). Bounds for permutation codes do not by themselves determine the kernel of this quotient matrix.
- Checked the earlier [Buzaglo–Etzion result](https://doi.org/10.1109/TIT.2015.2424701) on length six. Nonexistence of a perfect code is compatible with failure of this matrix test.
- Searched by author, arXiv ID, conjecture number, perfect Kendall codes, invertibility, Young subgroup, adjacent transpositions, permutahedron spectra, multislice, path interchange and Schreier graphs. [Decamp et al.](https://arxiv.org/abs/1907.13412) give related spectral machinery. Results for the entire symmetric group need not give a vector on these particular cosets.
- [Formal Conjectures PR 10382](https://github.com/google-deepmind/formal-conjectures/pull/10382) states the code consequence. [PR 12908](https://github.com/google-deepmind/formal-conjectures/pull/12908) is our own preliminary disclosure and supplies no independent evidence of priority.

Unindexed notes, spectral tables, later corrections and equivalent formulations may be missing. No first-discovery claim is made.
