# Lean 4.36.0 verification for `exact-cert-foundations-7-lean`
Clean local branch `feat/exact-cert-foundations-7-lean`, one commit above `a7731dc44c19877f3447c111096a50f2acd761c2`. No push.
Commit `580a84779d420c76e3ee79ac949fc3e0937a319d`

| Module | Public `[]` | Private `[]` | Used Prop binders |
| --- | ---: | ---: | ---: |
| NetworkFlowMatchingOrderCore | 267 | 36 | 292 |
| FlashDecodingDeltaNetMoDCore | 196 | 0 | 96 |
| PolytopeEhrhartPartitionFieldsCore | 228 | 21 | 241 |
| ShallowWaterBoltzmannPhaseCore | 199 | 8 | 119 |
| QuantumHallHydrogenHarmonicOpticsCore | 197 | 4 | 166 |
| **Total** | **1,087** | **69** | **914** |

- Hosted `[]` increased from 10,745 to **11,832** across 39 packages. Wave 7 includes 1,025 domain and 62 shared results.
- Locked `lake build` passed with zero warnings. All 914 Prop binders were used. All 1,156 proofs have empty axiom sets.
- `lake env lean VerifyAxioms.lean` matched all 1,087 manifest entries byte for byte.
- Manifest SHA-256 `0ea0557870aec7cf2e0e85c3ab61e93e57fe59c6fadfdda12d9b800a7cd5e62a`
- `leanchecker --fresh` passed with RC=0 for all five modules and VerifyAxioms (6/6).
- `verify_ledger.py` passed identically under `python3 -I -B`, `python3 -I -O -B` and `python3 -I -B -W error`.
- `aletheia audit-check` passed at both roots. WEIGHTS=0, zero host paths, secrets, internal IDs and bytecode caches.
- Separate text scan found zero model or vendor names in additions. Inherited provenance and older package documentation contain names.
