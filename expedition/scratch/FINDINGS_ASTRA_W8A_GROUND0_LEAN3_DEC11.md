# Lean 4.36.0 verification for `exact-cert-foundations-3-lean`

Branch `feat/exact-cert-foundations-3-lean` is clean, one local commit ahead of `fca94c0c00eae81804931906c86dd68188d77342`. No push.
Commit `6ced7669632bf24a4f26cd2edc3afd3ba4c214e3`

| Module | Public theorems with `[]` |
| --- | ---: |
| OnlineSoftmaxMonoidCore | 183 |
| SpeculativeCouplingCore | 117 |
| SymplecticStiffPadeCore | 120 |
| TropicalMatroidDualityCore | 109 |
| MicroscalingCodingCore | 134 |
| **Total** | **663** |

- 603 domain results and 60 shared lemmas bring the hosted `[]` count from 7,430 to 8,093.
- `lake build` passed with zero warnings. All 663 live axiom reports matched the manifest.
- Proof audit passed for 663 public and 75 private theorems. All 378 Prop arguments were used.
- `leanchecker --fresh` passed 6/6, including `VerifyAxioms`.
- `verify_ledger.py` passed with identical output under `-I -B`, `-I -O -B` and `-I -B -W error`.
- `aletheia audit-check` PASS. Zero errors, host paths, secrets or `__pycache__` directories. WEIGHTS=0.
