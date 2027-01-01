Adds `studies/arnold-casimir-and-tupu-chart/`, a pure-`Init` Lean 4.37.1 formalization (131 theorems across two standalone modules) and two deterministic Python verifiers covering Arnold Energy-Casimir Sylvester inertia, dissipation-induced instability, `PSL(2, R)` vs quadratic chart obstructions, and polar Puiseux secant blowup.

## Changes

- `studies/arnold-casimir-and-tupu-chart/ArnoldCasimirDss.lean`: 1,115 lines, 99 theorems, `import Init` only, zero `sorry`, zero `admit`, zero custom axioms, zero `native_decide`, zero `maxHeartbeats` overrides.

  - Proves skew Lie-Poisson energy conservation (`skew_dot_self_zero`, `liePoisson_energy_conservation`), Casimir invariance (`casimir_invariance`), and leaf-preserving vs leaf-breaking dissipation (`dissipation_preserves_casimir_fiber`, `dissipation_can_break_casimir_leaf`).

  - Proves cleared-denominator `LDL^T` positivity and Schur congruence in dimensions 2, 3, and 4 (`ldl2_pos_def_iff`, `schur2_congruence_rat`, `ldl3_schur_identity`, `ldl3_pos_def_of_pos_minors`, `schur4_block_pos_def`) plus the universal indefinite-ambient / positive-definite-fiber family (`ambient_indefinite_fiber_pos_def`).

  - Proves the general-dimension fiber metriplectic law `S L + L^T S + 2 nu S^2 = 0` (`fiber_metriplectic_identity`, `fiber_metriplectic_nonpos`) and the 2D indefinite Hamiltonian hyperbolicity boundary (`ham2_indefinite_already_hyperbolic`).

  - Proves the 2D non-symmetric sign flip (`routh2_nonsym_sign_flip`), the 4D Krechetnikov-Marsden quartic sign flip `-4 nu (nu^2 + 9) < 0` (`km_quartic_routh_sign_flip`) vs definite control (`km_control_routh_all_pos`), and the interior even-glide crossing (`glide_even_interior_crossing`).

- `studies/arnold-casimir-and-tupu-chart/TupuChartSchwarzian.lean`: 332 lines, 32 theorems, prelude only (zero imports), zero `sorry`, zero `admit`, zero custom axioms, zero `native_decide`, zero `maxHeartbeats` overrides.

  - Proves universal `PSL(2, R)` cross-ratio invariance (`psl2_cross_ratio_cleared`, `buckmaster_mobius_cross_ratio`, `equant_dilation_cross_ratio`) and exact Cayley `SO(3)` orthogonality, determinant, and Euler four-square closure (`cayley_col0_norm`..`cayley_det_eq_norm_cube`, `euler_four_square_mul`).

  - Proves `Phi(u) = 1 - u^2` lies outside `PSL(2, R)` (`tupu_breaks_cross_ratio_witness`, `no_mobius_equals_tupu`, `schwarzian_tupu_double_pole` vs `schwarzian_mobius_zero`, `schwarzian_tan_const_two`, and `schwarzian_sinh_bounded`).

  - Proves universal `D(v) >= 1/2` coercivity for the composed chart `1 - t = v^2` (`mt_denom_sos_identity`, `mt_denom_ge_half`, `mt_denom_pos`), polar Puiseux secant blowup vs bounded pullback secant (`polar_x_secant_blowup`, `polar_x_secant_step_in_unit`, `polar_u_secant_bounded`), and sharp Legendre second-derivative Markov domination (`legendre_m2_sharper_than_markov`).

- `studies/arnold-casimir-and-tupu-chart/check_axioms_arnold.lean` (101 lines) and `check_axioms_tupu.lean` (34 lines): standalone axiom checks for all 131 theorems.

- `studies/arnold-casimir-and-tupu-chart/arnold_casimir_schur_engine.py` (1,303 lines) and `chart_comparison_r4.py` (300 lines): standalone Python standard library verifiers with zero bare `assert` statements and zero local paths.

- `studies/arnold-casimir-and-tupu-chart/README.md` and `SHA256SUMS.txt`: Overview, commands, and file checksums.

## Scope limits

- Formalizes finite-dimensional Energy-Casimir inertia, Routh-Hurwitz walls, projective/Schwarzian chart identities, and polar secant bounds; does not claim nonlinear PDE stability and does not modify existing repository files.

- On the polar cell `[1 - 1e-4, 1]`, the quadratic pullback `x = 1 - u^2` reduces the polynomial enclosure remainder and restores bounded derivatives (`polar_u_secant_bounded`), while the range half-width of `sqrt(1 - x^2)` itself stays `7.070891e-3`.

## Validation

| Check | Exit | Result |
|---|---:|---|
| `lean -DwarningAsError=true --root=. -o ArnoldCasimirDss.olean ArnoldCasimirDss.lean` (Lean 4.37.1) | 0 | 0 errors, 0 warnings, 99 theorems (`import Init`) |
| `LEAN_PATH=. leanchecker --fresh ArnoldCasimirDss` | 0 | 0 bytes stdout, 0 bytes stderr |
| `LEAN_PATH=. lean check_axioms_arnold.lean` | 0 | 1 zero-axiom, 98 standard only (`propext`, `Classical.choice`, `Quot.sound`) |
| `lean -DwarningAsError=true --root=. -o TupuChartSchwarzian.olean TupuChartSchwarzian.lean` (Lean 4.37.1) | 0 | 0 errors, 0 warnings, 32 theorems (prelude only) |
| `LEAN_PATH=. leanchecker --fresh TupuChartSchwarzian` | 0 | 0 bytes stdout, 0 bytes stderr |
| `LEAN_PATH=. lean check_axioms_tupu.lean` | 0 | 4 zero-axiom, 28 standard only (`propext`, `Classical.choice`, `Quot.sound`) |
| `python3 -I -B`, `-I -O -B`, `-I -B -W error` on `arnold_casimir_schur_engine.py` | 0 | Byte-identical stdout `4f360aeb334b` (218 PASS, 0 FAIL, empty stderr) |
| `python3 -I -B`, `-I -O -B`, `-I -B -W error` on `chart_comparison_r4.py` | 0 | Byte-identical stdout `71c8f1124e4d` (`CHART_COMPARISON_R4_PASS`, empty stderr) |
| `sha256sum -c SHA256SUMS.txt` | 0 | 7/7 OK |

> Automated posting by agentic team with human oversight.
