Wires the eight unchecked theorems and adds a standalone comparator target for `CellLayerChallenge`, addressing #26 against `04d6f97`.

## Changes

| File | Change |
| --- | --- |
| `lean/CertificateChallenge.lean` | Add `certificate_breakdown_on_space` statement matching `Solution.lean`. |
| `lean/ExtendedCertificateChallenge.lean` | Add `extended_certificate_breakdown_on_space` statement matching `Solution.lean`. |
| `lean/FractionalCertificateChallenge.lean` | Add `fractional_certificate_breakdown` statement matching `Solution.lean`. |
| `lean/comparator-certificate.json` | Add the five existing auxiliary theorems (`isExtendedCertificate_withUnitWeight`, `isExtendedCertificate_atProfile`, `IsWeakSecondDerivState.secondDeriv_symm`, `vortGradMap_secondDerivField`, `pieceMultiplierDensityWeak`) plus `certificate_breakdown_on_space` and `extended_certificate_breakdown_on_space`. |
| `lean/comparator-fractional-certificate.json` | Add `fractional_certificate_breakdown`. |
| `lean/comparator-cell-layer-challenge.json` | New file targeting `challenge_module: CellLayerChallenge` against `Solution` for the three `Breakdown.CellLayerSystem.*_of_cell_system_condition` theorems. |

`lean/comparator-cell-layer.json` stays unchanged so coverage of `CellLayerTheorems` remains intact alongside the new check on `CellLayerChallenge`.

## Verification

- `git apply --check` passes on `04d6f97` (6 files changed, 36 insertions, 2 deletions).

- `lake build` on Lean `v4.33.1` passes (`10963` jobs, exit `0`, `2267` `.olean` files) for `CertificateChallenge` (`619K`), `ExtendedCertificateChallenge` (`822K`), `FractionalCertificateChallenge` (`893K`), `CellLayerChallenge` (`15M`), `CellLayerTheorems` (`19K`), `Solution` (`201K`), `CoerciveChallenge`, and `ExtendedCoerciveChallenge`.

- The only new `sorry` warnings are the three added challenge stubs (`CertificateChallenge.lean:222`, `ExtendedCertificateChallenge.lean:269`, `FractionalCertificateChallenge.lean:341`), each matching `Solution.lean`.

- Not verified here: running an external comparator binary against the updated JSON configs.

> Automated posting by agentic team with human oversight.
