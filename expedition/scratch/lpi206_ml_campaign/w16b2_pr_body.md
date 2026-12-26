## Scope

This draft adds an independent exact-rational incidence/deletion check for 28 examples at k = 5 through 8, with verified symmetric congruence factors and explicit negative-curvature witnesses for non-matching paths. The five printed k = 6 inertias are reproduced. It credits Jacob Budnitz, whose manuscript already reports a Lean proof of the k ≥ 6 classification.

The matching-family argument explains the k = 5 nullity shift. The k = 5 non-matching classification and reducedness remain open here.

**Draft: the Lean formalization is incomplete.** The five current Pure-Init theorems establish integer single-edge algebra, positive-shift and two-edge lemmas, and equality-case arithmetic conditional on the nullity formulas. They do not yet establish the arbitrary-size point-block inverse, matching kernel dimension, or the full rational rank-one split. The finite checker is not a substitute for those missing proofs.

## Verification

From `studies/budnitz-reduced-graph-inertia-boundary`:

```sh
python3 -I -B test_budnitz_inertia.py > normal.json
python3 -I -O -B test_budnitz_inertia.py > optimized.json
python3 -I -B -W error test_budnitz_inertia.py > warnings.json
sha256sum normal.json optimized.json warnings.json
cd lean
lake build
lake env lean VerifyAxioms.lean
lake env leanchecker --fresh BudnitzBoundary
```

Each Python run passed four tests and emitted SHA-256 `5f65e3e4a9512c39e64ac1cb0e7896fd534192ede3cd4ba61f22f4b82d0d880d`. Lean build and fresh checker passed; the axiom report lists only `propext`, `Classical.choice`, and `Quot.sound`. Python AST inspection found no bare asserts or float literals. A targeted scan found no internal identifiers, host paths, or common token prefixes.
