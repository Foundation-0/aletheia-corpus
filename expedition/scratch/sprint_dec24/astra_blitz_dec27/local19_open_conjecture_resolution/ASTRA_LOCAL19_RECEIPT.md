# 116 strict lower bounds for Hamming covering codes

27 December 2026

The proof bounds the number of words needed to cover an entire Hamming space.
It allows arbitrary centres and counts matches among three free coordinates.
One inequality gives 116 improvements over the largest values in the sources checked.
Of these, 47 raise the previous lower bound by at least 10%.

| Quantity | Previous | Proved |
| --- | ---: | ---: |
| $K_5(9,3)$ | 354 | 355 |
| $K_{17}(8,4)$ | 1,464 | 1,866 |
| $K_{21}(8,2)$ | 3,343,629 | 3,635,595 |
| $K_{21}(8,4)$ | 3,288 | 4,212 |

The comparisons cover all 58 lower bounds in Marosi's Table 2, four in
Gijswijt and Polak's Table 3, and 54 entries retaining Kéri's values.
Only the first example above is also in the live Leaps in Bounds range.
No claim of exact minima, publication priority or external acceptance is made.

- [Proof and reproduction](deliverable/README.md)
- [All 116 bounds and weights](deliverable/data/bounds.tsv)
- [Sources](deliverable/evidence/sources.json) and [comparisons](deliverable/evidence/baselines.json)
- [Lean source](deliverable/lean/Cubes.lean) and [verification log](deliverable/evidence/lean.txt)

Independent C++ and Python checks passed. All three Python modes agreed.
Both programs rejected four corrupted inputs. The search reproduced all weights.

Lean 4.37.1 imported only `Init`. The build and fresh checker passed.
The two general results and all 116 instances have no axiom dependencies.
The strict README check reported zero failures and zero warnings.
All 20 files passed `sha256sum -c SHA256SUMS` after build products were removed.

The SHA-256 digest of `deliverable/SHA256SUMS` is
`654f9d4db9332ac943697ec63cfda464a9c4665e2994f9ba94b3512f274d328c`.
