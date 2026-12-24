# Verification log

Yan et al. supply the source theorems. The [Lean register](../audit_code.md) identifies the checked part and the explicit local tightening. The [model register](../linked_context.md) describes the implementation, its upstream tests and the limits of the replay. The transport proof is a mathematical derivation in the report. The finite probes check its combinatorial preconditions. They do not solve 2,048 floating-point convex programmes. The historical and social claims remain hypotheses.

## Frozen comparisons and changes

1. The [initial plan](../cartography/frontier_portals.md) predates the six-draw and three agent pilots. Its digest is in [prereg.sha256](prereg.sha256). No model fitting, random seeds or fitted tolerances enter.
2. The first transport implementation applied an equal-load non-vacuity check to mixed margins. Their proper subset sums are disjoint. The correction preserves the equal-load check and adds a no-ties check for both mixed orders.
3. The second implementation initially used the wrong singular vector with each contraction in the tangent projection. The first receipt comparison failed. The corrected formula is $u_i(u^\top Z)_j+(Zv)_iv_j-u_i(u^\top Zv)v_j$. The deliberate reversal in the negative controls fails again.
4. The [asymmetric four-label test](parity-plan.md) reproduces a known target disclosed before the independent implementation. The sixteen-label example is exploratory. The signed chain and the full subset sum agree. A separate four-label flat target agrees by three computations.
5. The [enlargement](extension-plan.md) predates its run. The immediate-only uniqueness prediction failed. The first implementation counted the stronger successor condition alone. A separate output-only counter was added to measure the original prediction directly. Both blocked states emit identical current rewards and violation flags for every action. They differ after changing permission. Two partitions survive the output test and one survives the successor test. The original prediction stays rejected.
6. [Seven changed programmes](negative_controls.sh) were run under optimisation and warnings-as-errors. Each must fail for its named reason. The reset change is made on the depleted branch only to isolate the potential inequality. [Results](controls.txt) are recorded separately. These selected mutations test the displayed mechanisms, without a claim of exhaustive mutation testing.

## Reproduction

Run from the directory containing the reports.

```bash
sha256sum -c SHA256SUMS
./replay.sh
./verification/negative_controls.sh
```

The replay checks the plan digests, exits on any process failure and compares standard output with the saved receipts under three isolated modes. Plain, optimised and warnings-as-errors runs use CPython 3.14.8 and standard-library integers and fractions. There are no bare assertions. The first projection uses a one-dimensional normal complement, the second uses the two rank-one tangent projections. Transport is checked by tables, cuts and slot matchings. Rectangle integrals are compared with ordered paths. Reward discrepancies are counted by a finite recurrence. The parity endpoint uses two distinct integer recursions.

The source audit and its command sequence are independent of this replay. Mathlib and CSLib are trusted imports. No Lean proof of the arbitrary-field appendix, the mask criterion or a general theory of agency is claimed. All finite numeric verdicts apply only to the specified inputs and gates.
