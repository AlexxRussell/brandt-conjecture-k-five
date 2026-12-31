# The Binding Number of K5-Free Graphs

**Author:** Alexander J. D. Russell ([ORCID 0009-0005-1759-4460](https://orcid.org/0009-0005-1759-4460))  
**Date:** 31 December 2026  
**GitHub Release:** [v1.0.0](https://github.com/AlexxRussell/brandt-conjecture-k-five/releases/tag/v1.0.0)  
**Zenodo DOI:** [`10.5281/zenodo.25823168`](https://doi.org/10.5281/zenodo.25823168)

## Summary

We prove that every finite nonempty simple K5-free graph G satisfies bind(G) <= 3, with equality attained by every balanced complete 4-partite graph K_{m,m,m,m} (m >= 1) and every join A_j v A_j (j >= 2) of two copies of the Andrasfai graph A_j. More generally, for every nonnegative real vertex weighting of G there exist nonempty (possibly overlapping) sets X, Y with no edge between them satisfying 3|X| + |Y| >= |V(G)|; equivalently, every finite nonempty graph H with alpha(H) <= 4 satisfies M_3(H) >= |V(H)|. This resolves the sole remaining case k = 5 of Brandt's conjecture, completing the classification across all k >= 3. The proof also establishes the sharp weighted K4-free bound 3|X| + |Y| >= (4/3)|V(G)| (M_3(H) >= (4/3)|V(H)| for alpha(H) <= 3).

## Repository Layout

- `paper/brandt-conjecture-k-five.tex` and `paper/brandt-conjecture-k-five.pdf`: archival manuscript (31 December 2026, 15 pages A4).
- `CITATION.cff`, `ZENODO_METADATA.json`, `SHA256SUMS`, `LICENSE`: citation metadata and digests.
- `lean/`: pure-Init stock Lean 4.37.1 (`module` mode) formalization (`10,799` lines across ten files: `BrandtK5/{Defs,RW,Anti7Data,Anti7,Sun,Rank3,BadIndices,Sharpness,Rank4}.lean` and `AuditBrandtK5.lean`), `build.sh`, `crosscheck.sh`, `axioms.txt`, and `receipt.json`. All 21 exported theorems depend strictly on `propext`, `Classical.choice`, and `Quot.sound`, verified with `leanchecker -v --fresh AuditBrandtK5` (36 s) and `nanoda_bin` (4,531 declarations, zero errors).
- `verify/`: standalone Python standard-library verifier (`check.py`), exact dual certificates (`anti7_dual.json`, `sun_dual.json`), and recorded output (`report.json`).

## Acknowledgements and Use of Automated Tools

Automated reasoning tools and large language models were used to assist with proof search, computational verification, manuscript preparation, and formalization. All mathematical definitions, arguments, and statements remain the sole responsibility of the author. All mathematical claims and finite dual certificates were independently replayed in exact rational arithmetic and checked by the unmodified stock Lean 4.37.1 kernel, `leanchecker`, and `nanoda_bin`.

## Licensing

The manuscript and explanatory prose are licensed under CC-BY-4.0. Original verification code and companion data are licensed under the MIT License (see `LICENSE`).
