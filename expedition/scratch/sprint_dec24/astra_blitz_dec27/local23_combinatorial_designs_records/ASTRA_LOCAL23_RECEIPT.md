# Twelve smaller difference triangle sets

On 27 December 2026, twelve explicit families improved the smallest published scopes I found. Six reductions are by two units and six by one.

| Gaps per ruler | Rows in order | Earlier scopes | New scopes |
|---:|---|---|---|
| 6 | 6, 7, 8, 9, 10, 11, 13 | 144, 170, 196, 221, 247, 273, 322 | 143, 169, 194, 219, 245, 271, 320 |
| 7 | 9, 10, 11, 13, 14 | 317, 351, 391, 461, 498 | 316, 350, 389, 460, 497 |

The [comparisons](deliverable/FINDINGS.md) use the journal table after checking the [December updates](deliverable/sources.json). The later lists cover other cells. Optimality and priority over unindexed work remain open.

* Deterministic C++17 replay reproduced all 121 rulers byte for byte. The checks covered 2,940 positive differences.

* Two independent Python programs passed all three modes. All 1,092 tests rejected the 156 damaged inputs.

* Lean 4.37.1 with only `Init` proved all twelve bounds. The build and fresh check of `Triangles` each exited 0. All fifteen axiom reports were empty.

* All 30 manifest entries matched on disk and in the archive. The strict prose checks passed without warnings.

[Archive](difference-triangle-sets.zip) · [Instructions](deliverable/README.md) · [Proof](deliverable/lean/Triangles.lean) · [Verification](deliverable/verification.txt)

Archive SHA-256

```text
07875d14ae4fa2fe7b949f868fe2fc9f11f8a0c33e2192c70232fea8f6e27cc9
```
