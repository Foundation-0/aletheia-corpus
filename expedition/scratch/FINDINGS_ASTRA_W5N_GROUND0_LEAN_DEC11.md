# Exact certificate foundations

- Repo `[REDACTED_SECRET:unix_home_path]/Projects/astra-w5n-ground0-lean`
- Branch `feat/exact-cert-foundations-lean` from local `origin/main` at `fe1284d`
- Commit `c5f0c5be72641c7e043c7f2d68efeea1a84aff28` · clean tree · local only
- Package `packages/exact-cert-foundations-lean` · Lean 4.36.0 · Init only · no dependencies
- 400 public theorems, 400 literal `[]` axiom sets, 0 private. Includes 82 shared arithmetic and 318 domain results.
- Lean proof-term audit found 0 unused Prop binders among 289.
- Locked `lake build` RC=0 without warnings. Live VerifyAxioms output matched the manifest byte for byte.
- Locked `leanchecker --fresh` RC=0 on all five modules and VerifyAxioms (6/6). Peak observed checker RSS 590736 KiB.
- `verify_ground0.py` PASS, 9929 checks, 0 findings. All 307 SHA256SUMS entries passed.
- `verify_lean_packages.py` PASS across 33 packages in static mode and with `--build` for the new package.
- Both scripts produced identical output under all three CI Python modes. The CI matrix covers all 33 packages.

| Module | Count | Selected theorems |
| --- | ---: | --- |
| SymplecticCore | 169 | symplectic_iff_det, symplectic4_iff_bracket, rotation4_symplectic, verlet_energy_steps, midpoint_area_steps, euler_growth |
| UltrametricCore | 62 | isosceles, ball_dichotomy, fixed_point_unique, padic_mul, polynomial_hensel |
| TransportCouplingCore | 59 | kantorovich_weak_duality, complementary_optimality, maximal_coupling, zero_tv_error, wrong_redraw_exact_iff |
| ContextualityInfoCore | 47 | magic_tight, mermin_bound, ghz_eigenvalue, chsh_bound, tsirelson_sos, chi_square_data_processing |
| AttentionMonoidCore | 63 | shifted_partition, rope_relative_position, eviction_identity, normalised_eviction_bound, eviction_sharp |

The wrong-redraw bias numerator is `D min(pᵢ,qᵢ) − α pᵢ` over `D²`. It vanishes everywhere for `p=(2,0), q=(1,1)` despite intermediate acceptance.
