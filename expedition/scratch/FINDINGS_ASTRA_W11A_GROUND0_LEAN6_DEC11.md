# Lean 4.36.0 verification for `exact-cert-foundations-6-lean`

Branch `feat/exact-cert-foundations-6-lean` is clean, one local commit above `235bca01333eb96f645e67a227afedc1efad14ef`. No push.
Commit `a7731dc44c19877f3447c111096a50f2acd761c2`

| Module | Public theorems with `[]` |
| --- | ---: |
| LorentzSchwarzschildRelativityCore | 245 |
| WelchSuperpositionGaLoreGqaCore | 181 |
| HodgeSimplicialCohomologyCore | 176 |
| PlasmaWaveguideQuantumSpinCore | 191 |
| DirichletCyclotomicCatalanCore | 179 |
| **Total** | **972** |

- 910 domain results and 62 shared results bring hosted `[]` from 9,773 to 10,745.
- `lake build` passed with zero warnings. All 972 live axiom reports matched the manifest byte for byte.
- All 972 public and 45 private theorems have empty axiom sets. All 476 Prop arguments were used.
- `leanchecker --fresh` passed 6/6, including `VerifyAxioms`.
- `verify_ledger.py` passed with identical output under `-I -B`, `-I -O -B` and `-I -B -W error`.
- `aletheia audit-check` PASS for the repository and package. WEIGHTS=0, 0 host paths, 0 secrets, 0 `__pycache__` directories.
