# Erdős 364 and 885
Branch `feat/erdos-open-solves-wave3` · commit `c07df55725c672b7fe96b4b8aa8f8576a317cb11`
Scope checked 19 December 2026 against Formal Conjectures `60dd0304d3e9e7d560af31db24091e2caacd1ab5`.
* [#364](https://www.erdosproblems.com/364) · Unconditional proof of the open spacing variant, including unequal gaps. The consecutive integer question is separate.
* `Erdos364.joint_radical`, `Erdos364.powerful_span`, `Erdos364.erdos_364.variants.strong`.
* [#885](https://www.erdosproblems.com/885) · Unconditional sharp thresholds. [Guillabert](https://github.com/max-otc/crx-erdos-885) already proved the universal disproof.
* `Erdos885.uniform_superelliptic_encard_le`, `Erdos885.square_of_difference`, `Erdos885.three_shifts`.
* `Erdos885.common_differences`, `Erdos885.order_le`, `Erdos885.not_erdos_885`, `Erdos885.four_differences`.
* `Erdos885.two_rows_unbounded`, `Erdos885.three_columns_unbounded`.
Lean 4.36.0 with warnings as errors. All twelve reports use only `propext`, `Classical.choice` and `Quot.sound`.
Ordinary replay passed on all three modules. Fresh replay passed on Sharpness and is running on the other two modules. All three exact arithmetic runs passed.
## SHA-256
```
d6019bfacdc64535f9779afde8d97348d0e1853566fd6ccd7040feeae2e81792  Erdos364.lean
301fdf6baf888825f310500c4f9d4399722d7727c1120108d49359277e1fddf6  Erdos885.lean
1dc306ea2452ca2f0ef9bf8be3833d64935801558fe2b7ad2806a74d1b00f871  Sharpness.lean
298ad93fe8ed7a5073f3d0b086789368448c3cc6e8554bddc4a30e77c42540bb  oracle.py
a6b27f07a952764aeaf1337bbdd93f8bcdf17e3d4f1338c7a90d57ff3db5c5e3  verify.sh
655f565b2074c9ab183153151f3865e0d4f8518dc2abaea16ea4ef688ecabeb5  README.md
4e752b4b123505f04df7d520a15a16f33b6f2bd1d00db6e2e3b2dd6496aa34a9  PR_BODY.md
36353f8057adf679f2b12d45372b88506dbcf0820060ec3f5e4c59c0ceb8fbd1  HEADLINER_ENTRIES.json
```
