# Lean 4.36.0 verification for `exact-cert-foundations-4-lean`

Branch `feat/exact-cert-foundations-4-lean` is clean, one local commit above `6ced7669632bf24a4f26cd2edc3afd3ba4c214e3`. No push.
Commit `de1bd1826a76b8f09186680edc5bdcfc4a9e5969`

| Module | Public theorems with `[]` |
| --- | ---: |
| KalmanJosephSchurCore | 198 |
| TransferMatrixChebyshevCore | 148 |
| ShamirLagrangeVandermondeCore | 135 |
| StokesLorentzMhdCore | 135 |
| ZeroShardFlashRingCore | 142 |
| **Total** | **758** |

- 698 domain results and 60 shared lemmas bring the hosted `[]` count from 8,093 to 8,851.
- `lake build` passed with zero warnings. All 758 live axiom reports matched the manifest byte for byte.
- All 758 public and 59 private proofs have empty axiom sets. All 452 Prop arguments were used.
- `leanchecker --fresh` passed 6/6, including `VerifyAxioms`.
- `verify_ledger.py` passed with identical output under `-I -B`, `-I -O -B` and `-I -B -W error`.
- `aletheia audit-check` PASS for the repository and package. WEIGHTS=0, 0 host paths, 0 secrets, 0 `__pycache__` directories.
