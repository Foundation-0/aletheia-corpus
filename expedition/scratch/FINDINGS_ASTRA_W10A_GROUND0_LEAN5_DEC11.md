# Lean 4.36.0 verification for `exact-cert-foundations-5-lean`

Branch `feat/exact-cert-foundations-5-lean` is clean, one local commit above `de1bd1826a76b8f09186680edc5bdcfc4a9e5969`. No push.
Commit `235bca01333eb96f645e67a227afedc1efad14ef`

| Module | Public theorems with `[]` |
| --- | ---: |
| ArakawaCoriolisFluidCore | 216 |
| MuonAdamWOptimizerCore | 179 |
| BooleanFourierBentCore | 169 |
| ContinuedFracPellJacobiCore | 181 |
| KrawtchoukMacWilliamsCore | 177 |
| **Total** | **922** |

- 862 domain results and 60 shared arithmetic results bring hosted `[]` from 8,851 to 9,773.
- `lake build` passed with zero warnings. All 922 live axiom reports matched the manifest byte for byte.
- All 922 public and 52 private theorems have empty axiom sets. All 567 Prop arguments were used.
- `leanchecker --fresh` passed 6/6, including `VerifyAxioms`.
- `verify_ledger.py` passed with identical output under `-I -B`, `-I -O -B` and `-I -B -W error`.
- `aletheia audit-check` PASS for the repository and package. WEIGHTS=0, 0 host paths, 0 secrets, 0 `__pycache__` directories.
- The cubic defect uses `4q² − p²`. At `p=2, q=1` the proposed plus sign gives 72 for a zero defect.
