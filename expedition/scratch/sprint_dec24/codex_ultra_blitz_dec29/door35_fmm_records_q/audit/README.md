# Public upper bounds for exact matrix multiplication

The 2026-12-29 snapshot in [pins.json](pins.json) records the retrieval time, 12 Git commits, 18 exact source URLs and SHA-256 hashes. The two mutable Lille pages are also archived. The Lille page version is a site identifier. The separate Sedoglavic digest has its own Git commit.

[ranks.csv](ranks.csv) covers all 680 unordered triples between 2 and 16, including the 455 with all dimensions at least 4. Its first seven columns give the sorted format and the least upper bounds found in these sources for Z, Q, F2 and C before our own closure calculations. The [additional witnesses](extra/README.md) and one unverified PR count are included conservatively in the supplement columns. Blank source columns denote missing entries. [permutations.csv.gz](permutations.csv.gz) repeats each comparison for all six axis orders, retaining repeats when dimensions coincide. The symmetry follows from cyclic relabeling and reversal with transposition of the matrix multiplication trace tensor.

[extracted.csv.gz](extracted.csv.gz) retains the input observations with source tags. The supplementary columns prefixed with `lit_` use [literature/ranks.csv](../literature/ranks.csv) and its [observations](../literature/observations.csv). These bounds are published claims. Their inclusion in the comparison does not certify the source tensors or prove optimality.

- Perminov's 680 rows agree with both the rank summaries and the per-scheme minima in `schemes/status.json`. The `odd_F2` column uses the LCM of denominators of the recorded exact rational coefficients. Only odd LCMs allow this direct reduction.
- Ternary schemes qualify for Z. Integer schemes give upper bounds over Q, C and F2. Rational schemes also give bounds over C.
- Lille's index covers 666 triples in range and omits nonsquare 2×2×k entries. The digest covers 680. Both are untagged, and each bound must have an equal or better Q bound from a tagged source. He's list covers 10 in-range shapes and has no 9×13×16 row.
- Each MMC column takes the lower of its own imported and derived ranks for the indicated domain. For 9×13×16, MMC's imported count is 1,167 across the four domains and the Q derived count is 1,188. Credit for the Orly index belongs to Aviv Orly and for the Witteveen table to [MerlijnW70](https://github.com/MerlijnW70/fmm-schemes). Both are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The extraction retains the small-format rank data only.

Run these commands from the project root. The first reconstructs the comparisons offline. The second fetches the 16 immutable GitHub files, checks their hashes and the two Lille archives, and reproduces the primary extraction. The third makes a new primary snapshot using current HEADs and the local supplements. A fresh prior-art audit also requires updating that supplement.

```sh
export CUDA_VISIBLE_DEVICES=""
python -I -B audit/pin_tables.py
python -I -B -W error audit/pin_tables.py --refetch
python -I -B audit/pin_tables.py --live audit/new-snapshot
```
