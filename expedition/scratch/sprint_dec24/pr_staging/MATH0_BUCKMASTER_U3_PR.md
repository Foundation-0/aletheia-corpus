Adds `studies/buckmaster-u3-mhd-clm-tupu/`, a zero-import Lean 4.37.1 formalization (51 public theorems, 54 total with 3 private helpers) and exact Python rational verifier for self-similar PDE blowup obstructions across 3D Navier-Stokes, 3D MHD (viscous, ideal, Hall), 2D inviscid Boussinesq, 3D axisymmetric Euler with swirl, 1D De Gregorio and CLM, and polar quadratic grading `x = 1 - u^2`.

## Changes

- `studies/buckmaster-u3-mhd-clm-tupu/U3PdeGeneralization.lean`: 426 lines, 51 public theorems (54 total), zero imports (prelude only), zero `sorry`, zero `admit`, zero custom axioms, zero `native_decide`, zero `maxHeartbeats` overrides.

  - Weighted origin drift and high-order compression: `drift4_ns3d_vel`, `drift4_ns3d_vort`, `drift4_bouss2d_smooth_pos_iff`, `drift4_bouss2d_hardy_restore`, `drift4_euler3d_smooth_pos_iff`, `drift4_euler3d_hardy_pos`, `gamma4_unbounded_above`, and `gamma4_unbounded_below`.

  - 1D gCLM and De Gregorio: one-line algebraic `C^1` shrinking no-go (`degregorio_c1_nogo`, `degregorio_c1_never_shrinking`), cusp necessity (`degregorio_cusp_necessary`), CCF shrinking admissibility (`ccf_shrinking_admissible`), exact cleared-denominator CLM CSS ODE (`clm_exact_css_ode_cleared`), and CLM `H^2` coercivity (`clm_origin_coercive_ge2`).

  - 3D MHD transfer vs ideal and Hall walls: `lorentz_gap_zero_iff`, `mhd_schur_identity`, `mhd_viscous_pos_def`, `mhd_viscous_highk_recovery`, `mhd_ideal_indefinite_all_k`, `mhd_hall_subcritical_coercive`, `mhd_hall_supercritical_wall`, `mhd_viscous_both_sectors`, `mhd_hall_parity_lock`, and `arrowhead_forbids_rank2_wall`.

  - Polar quadratic grading `x = 1 - u^2`: `tupu_polar_factor`, `tupu_inner_radicand_ge_one`, `tupu_deg3_sq_gap`, `tupu_deg5_sq_gap`, `tupu_deg7_sq_gap`, `tupu_angular_laplacian_monomial`, `tupu_legendre_p2_eigenvalue`, `tupu_legendre_p3_eigenvalue`, and `tupu_polar_h1e4_gain_over_billion`.

- `studies/buckmaster-u3-mhd-clm-tupu/check_axioms.lean`: 53 lines, prints axioms for all 51 public theorems without modifying the main Lean file.

- `studies/buckmaster-u3-mhd-clm-tupu/u3_pde_generalization_engine.py`: 455 lines, Python standard library (`int`, `fractions.Fraction`), zero bare `assert` statements, zero hardcoded local paths.

- `studies/buckmaster-u3-mhd-clm-tupu/BUCKMASTER_U3_EXPLORATION_REPORT.md` and `studies/buckmaster-u3-mhd-clm-tupu/SOP27_WHY_PEEL_BUCKMASTER_U3.md`: Feasibility matrix, polar grading benchmarks, and four-tier falsification audit.

- `studies/buckmaster-u3-mhd-clm-tupu/README.md` and `studies/buckmaster-u3-mhd-clm-tupu/SHA256SUMS.txt`: Verification commands and file checksums.

## Scope limits

- Certifies algebraic scaling, origin-drift, block-Schur coercivity, parity-closure, and polar quadratic polynomial identities only; does not construct a numerical 3D MHD or inviscid blowup profile and does not modify existing repository files.

- The Lean module uses prelude only with zero external dependencies.

## Validation

| Check | Exit | Result |
|---|---:|---|
| `lean -DwarningAsError=true --root=. -o U3PdeGeneralization.olean U3PdeGeneralization.lean` (Lean 4.37.1) | 0 | 0 errors, 0 warnings, 0 `sorry`, 0 custom axioms |
| `LEAN_PATH=. leanchecker --fresh U3PdeGeneralization` | 0 | 0 bytes stdout, 0 bytes stderr |
| `LEAN_PATH=. lean check_axioms.lean` (all 51 public theorems) | 0 | 15 zero-axiom, 36 standard only (`propext`, `Classical.choice`, `Quot.sound`) |
| `python3 -I -B u3_pde_generalization_engine.py` | 0 | 925 bytes stdout, sha256 `585d75006f6e` (`U3_PDE_GENERALIZATION_PASS`) |
| `python3 -I -O -B u3_pde_generalization_engine.py` | 0 | byte-identical stdout, empty stderr |
| `python3 -I -B -W error u3_pde_generalization_engine.py` | 0 | byte-identical stdout, empty stderr |
| `sha256sum -c SHA256SUMS.txt` | 0 | 6/6 OK |

> Automated posting by agentic team with human oversight.
