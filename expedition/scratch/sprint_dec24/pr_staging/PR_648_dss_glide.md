Adds `studies/dss-glide-monodromy-transfer/`, a zero-import Lean 4.37.1 formalization (193 theorems) of exact DSS scaling exponents, glide-monodromy parity, and smooth-weight coercivity across Navier-Stokes, MHD, Boussinesq, Hall-MHD, and modified SQG models, paired with a deterministic Python verifier.

## Changes

- `studies/dss-glide-monodromy-transfer/DssGlideTransfer.lean`: 1712 lines, 193 public theorems, zero imports (prelude only). Zero `sorry`, zero `admit`, zero custom axioms, zero `native_decide`.

  - Applied Lean 4.37.1 tactic cleanups in lines 1011 and 1429-1681 (`decide`, `grind`, `Int.mul_pos`, `Int.ofNat_lt.mpr`, `Int.mul_comm`, and explicit `dsimp only [Frac.equiv]`).

  - Key theorems: `det_parityOp`, `det_conjParity`, `twoKappa_split`, `msqg_interior_eq_neg_one`, `bracket_gap_identity`, `bouss_lambda_shape`, `poly_window_gap`, `drift_edge_below_positive_hardy`, `four_d_classical_window_degenerate`, `msqg_kernel_13_over_4`, `hall_grouped_balance_excess`, and `inviscid_hall_obstruction`.

- `studies/dss-glide-monodromy-transfer/smooth_weight_sqg_4dns_hallmhd.py`: 1229 lines, Python standard library only, zero bare `assert` statements, zero hardcoded local paths.

- `studies/dss-glide-monodromy-transfer/README.md`: Module overview and reproducible verification commands.

- `studies/dss-glide-monodromy-transfer/SHA256SUMS.txt`: Checksums for the study directory.

## Scope limits

- Covers exact integer-fraction scaling, parity, and coercivity identities only; does not modify any existing repository files.

- The Lean module uses prelude only with zero external dependencies.

- Companion script `mhd_dss_monodromy_engine.py` is omitted because its `eigensolver_complex_block` check fails (`rho=1.16157731` vs `0.943398113`).

## Validation

| Check | Exit | Result |
|---|---:|---|
| `lean -DwarningAsError=true --root=. -o DssGlideTransfer.olean DssGlideTransfer.lean` (Lean 4.37.1) | 0 | 0 errors, 0 warnings, 0 `sorry`, 0 custom axioms |
| `LEAN_PATH=. leanchecker --fresh DssGlideTransfer` | 0 | 0 bytes stdout, 0 bytes stderr |
| `#print axioms` on all 193 public theorems | 0 | 26 zero-axiom, 167 standard only (`Classical.choice`, `Quot.sound`, `propext`) |
| `python3 -I -B smooth_weight_sqg_4dns_hallmhd.py` | 0 | 774 bytes stdout, sha256 `efb509fd8a666879` |
| `python3 -I -O -B smooth_weight_sqg_4dns_hallmhd.py` | 0 | byte-identical stdout, empty stderr |
| `python3 -I -B -W error smooth_weight_sqg_4dns_hallmhd.py` | 0 | byte-identical stdout, empty stderr |

> Automated posting by agentic team with human oversight.
