# Tripod and reflection proof receipt

- Commit `ebc313429acb02b5fd753e9feb50570a21f1b644` on `feat/tripod-schur-reflection-wall`, DCO signed, local only.
- The module build passed with warnings as errors. All imports are from Init.
- The audit checked 125 of 125 theorems, including 24 additions in Part E.
- The axiom set is `{propext, Classical.choice, Quot.sound}`. No sorry, axiom declarations or native_decide.
- `leanchecker --fresh Math0.TripodSchurReflectionWall` exited 0 in 43.761 seconds wall time.
- Verifier stdout matched byte for byte under `-I -B`, `-I -O -B` and `-I -B -W error`.
- SHA-256 `140f8ed48ce8e57a6917908a2a3998a3779021d32e1ba698dd88e553b2ebd015`
- `lossless_coverage_gate` checked 21 records from one T0 source with provenance required.
- `PUBLISHED_MATCHED=5 EXPLICITLY_ACCOUNTED=16 SILENTLY_DROPPED=0`
- The local ledger, accounting and audit logs are in `lean/.lake/tripod-audit/`.
- The apros duplicate check passed for the note and PR body with 0 failure(s), 0 warning(s).
