# Closure Receipt: `fix-p400-r1` (`EXP-P400-BECKMANN-BBP-EXACT` R1 Audit Remediation)

- **Target:** `$HOME/Projects/expedition/studies/p400_beckmann_bbp_exact/`
- **Git Commit:** `9e961d4` (on top of `b49b920`; prereg lock commit `e03438a` & `PREREGISTRATION.md` untouched, `sha256:3f4f2169efdedb8ce0cae5752ffdebe993560f1f13ba4e3f672794e5bb3f5cb6`)
- **Audit Source:** `$HOME/Projects/expedition/verification/reports/AUDIT_P400_BECKMANN_BBP_R1.md`
- **Closure Status:** **`3/3` P1 CLOSED | `12/12` P2 CLOSED** (CPU-only, `CUDA_VISIBLE_DEVICES=""`, `0` GPU launches, `0` edits to `PREREGISTRATION.md`)

## 1. Finding-by-Finding Closure Map

### P1 Findings (`3/3` Closed)
- **P1-1 (`KG_A_EXACT_Q` Hodge orthogonality & Dirichlet Pythagoras):** Added fail-closed `verify_hodge_identities` / `verify_dirichlet_pythagoras` inside `verify_hodge_cycle_subtraction`, exposed `all_b_dot_grad_tau_eq_neg1`, `all_hodge_orthogonal`, `all_dirichlet_pythagoras_exact`, `all_cycle_cost_drop_positive`, and `evaluate_kg_a` in `verify_p400.py`, wired all clauses into `KG_A_EXACT_Q` & `overall_pass`, and added R5 negative controls (`R5-19`, `R5-20`) + unit tests.
- **P1-2 (`Spec.lean` `beckmann_cycle_subtraction_strict_improvement`):** Added `IsBoundedSignAligned`, `intAbs_sub_lt_of_sign_aligned_lt_twice` (sharp `|c| < 2|f|`), `intAbs_sub_lt_of_bounded_sign_aligned_ne_zero`, and `intAbs_sub_le_of_bounded_sign_aligned` in `Spec.lean`, strengthening `beckmann_cycle_subtraction_strict_improvement` to genuinely derive `|f - c| <= |f|` and strict `<` from bounded sign-aligned cycle conditions (`c = 0` or `intSign c = intSign f` with `|c| <= |f|` and `exists p, p.c != 0`) without assuming pointwise drop.
- **P1-3 (`KG_B_BENCHMARK` & `overall_pass` exact-Q trajectory gating):** Enforced `require_ok` on `all_gap_exact` (`BBP_GAP_IDENTITY_MISMATCH`) and `all_overlap_in_unit_interval` (`BBP_OVERLAP_OUT_OF_BOUNDS`) inside `verify_exact_q_bbp_trajectory`, added `evaluate_kg_b_exact_q`, wired `KG_B_EXACT_Q` into both `KG_B_BENCHMARK` and `overall_pass`, and added R5 negative controls (`R5-21`, `R5-22`) + faulty-oracle unit tests.

### P2 Findings (`12/12` Closed)
- **P2-1:** Updated `REPORT.md` theorem-partition counts to exact `Spec.lean` counts (`31` core + `30` Part A + `21` Part B = `82` total).
- **P2-2:** Added `_parse_float_finite` to `loads_strict_json` rejecting overflow (`1e999`, `-1e999`) and non-zero mantissa underflow (`1e-999`, `-1e-999`) with `JSON_NONFINITE_FLOAT` (`R5-23` + unit tests).
- **P2-3:** Fixed primed-name axiom regex (`^'([^\s]+)'`) preserving trailing `'`, added character-by-character nested-comment/string/char-aware Lean lexer (`_strip_lean_comments_and_strings` + `extract_lean_theorem_sections`) enforcing 1:1 `Spec.lean` theorem-set equality, passed `--fresh` to `leanchecker`, and hardened subprocess execution with timeouts, sanitized `GIT_*` env, and `(OSError, SubprocessError)` wrapping.
- **P2-4:** Added input symmetry check (`BBP_ASYMMETRIC_MATRIX`), parameter validation (`max_sweeps >= 1`, `tol > 0`), and post-sweep convergence check (`BBP_JACOBI_NOT_CONVERGED`) to `symmetric_eigenvalues` in `bbp_early_stop.py`.
- **P2-5:** Removed unused `_hF` from `beckmann_optimal_of_tight_dual`, added `IsUnitLipschitzOnGraph`, `SupportedOnEdges`, and `beckmann_optimal_on_graph_of_tight_dual` proving graph-wide global `L^1` optimality over all feasible flows supported on `E`, and clarified `REPORT.md` scope.
- **P2-6:** Clarified `Spec.lean` (`bbp_noise_inflation_reabsorption` docstring & header) and `REPORT.md` to state monotone supercritical decay toward the bulk edge (`theta >= s`), boundary sticking at `theta = s` (`bbp_subcritical_sticking_boundary`), and computational verification of subcritical bulk sticking (`theta < s`); `PREREGISTRATION.md` untouched.
- **P2-7:** Added `verify_report_parity` and `--check-report REPORT.md` CLI gate in `verify_p400.py` verifying theorem counts, PREREG SHA-256, all 5 Part A rows, all exact-Q trajectory scalars, all 7 Part B arm rows, and R5 counts.
- **P2-8:** Added `_validate_graph_inputs` (non-empty unique strict-int vertices, endpoints in `V`, no self-loops), length parity (`BECKMANN_LENGTH_MISMATCH`), potential completeness (`BECKMANN_MISSING_POTENTIAL`), and `nu_val > 0` (`HODGE_NONPOSITIVE_CONDUCTANCE`, `R5-24`) across Part A functions.
- **P2-9:** Wrapped `float(value)` in `_require_finite_number` (`bbp_early_stop.py`) to convert `OverflowError` on huge ints (`10**400`) to `BBPGateError`.
- **P2-10:** Updated `_expect_refusal` to catch `Exception` and map unexpected exceptions (`KeyError`/`TypeError`/`OverflowError`/etc.) to `R5_WRONG_REFUSAL_CODE`.
- **P2-11:** Scaled `gram_eigenvalues` negative-eigenvalue clamp by `max(1.0, abs(raw_eigs[0]))` and expanded `test_p400.py` to raise `bbp_early_stop.py` mutation kill rate from `24.0%` (`12/50`) to **`100.0%` (`59/59`)**.
- **P2-12:** Wired `((not live_lean) or kg_lean_live)` into `overall_pass` via `compute_kill_gates` and updated `REPORT.md` telemetry to honest host-dependent bounds (`wall_s ~18-20s` static / `~116s` live-lean `--fresh`, `max_rss_kb <= 65 MB`).

## 2. Mandatory Re-Verification Gate Receipts

- **Live Lean `4.36.0`:** `lake build` (`0` warnings, `RC=0`), `lake env leanchecker --fresh Spec` (`RC=0`), `lake env leanchecker --fresh VerifyAxioms` (`RC=0`), `#print axioms` exact 1:1 `82/82` theorems (`31` core + `30` Part A + `21` Part B; `11` zero-axiom, `5` `[propext]`, `66` `[propext, Quot.sound]`, `0` `Classical.choice`/`sorryAx`/`ofReduceBool`/`trustCompiler`).
- **`verify_p400.py --live-lean --write-results results.json --check-report REPORT.md`:** `RC=0`, `wall_s=115.679`, `max_rss_kb=63288`, `overall_pass=True` (`KG_A_EXACT_Q=True`, `KG_B_EXACT_Q=True`, `KG_B_BENCHMARK=True`, `KG_R5_CONTROLS=True`, `KG_LEAN_LIVE=True`), `24/24` R5 controls, `results.json` `sha256:9b9721bc640731a25100f03ed0a7c3ee5cfd0239738dcd1b0bf304540c59fbcf`.
- **`3x -I -B` Parity (`-I -B`, `-I -O -B`, `-I -B -W error`):**
  - `verify_p400.py --check-report REPORT.md`: **BIT-IDENTICAL** `sha256:0ce66e5bae5a42d8c70a27abac89d61ec3e5c62d993f3cff2ea87dd4ccfa3e24` (`wall_s=18.205..19.864`, `max_rss_kb=63804..64244`, `r4=1/1`).
  - `test_p400.py`: **BIT-IDENTICAL** `sha256:4b1b884b080b6bb35dd4089120faa2da8cbae737a10cb5231a122ac5808d7b18`.
- **Mutation Testing (`aletheia mutate --test-cmd "python3 -I -B test_p400.py" --workers 2`):**
  - `verify_p400.py`: **`90/90` killed (`100.0%`)**, `0` survived, `truncated=False`, `null_mutant=passed`.
  - `bbp_early_stop.py`: **`59/59` killed (`100.0%`)**, `0` survived, `truncated=False`, `null_mutant=passed`.
- **`aletheia audit-check` (both default & `--scripts verify_p400.py`, `--safety-scan --include-host-hygiene --prereg-check --lean-audit --allow-project-import Spec --strict-ancestors`):** **`PASS` (`0` findings)**, `r4=1/1`, `lean_files=2 (0 findings)`, `ELF=0`, `PYCACHE=0`, `CRLF=0`, `SYMLINK=0`, `LAKE=0`.

## 3. Updated Study SHA-256 Manifest (`14` Files)

| File | Lines | Bytes | SHA-256 |
| :--- | :---: | :---: | :--- |
| `PREREGISTRATION.md` *(untouched)* | 93 | 12,650 | `3f4f2169efdedb8ce0cae5752ffdebe993560f1f13ba4e3f672794e5bb3f5cb6` |
| `Spec.lean` | 1,412 | 59,783 | `b919407743e183d4822d7a8f74e15238745b3d3c0e67abc5051ff23bb070ef7f` |
| `VerifyAxioms.lean` | 84 | 3,600 | `dc93b7dc24b982fc590c4aed79d84c8150f64ea99c38590927e4e6133e5c0291` |
| `bbp_early_stop.py` | 687 | 24,648 | `4e73e5047ed0e0505362e41ebba45bf06374b57a9c1572dd49a7c5c9ec458dff` |
| `verify_p400.py` | 1,763 | 63,005 | `3577db12b5e290b0a3a8658cc3a16d92c7cb212c23c550f8da7b5d4f5bb1e3f7` |
| `test_p400.py` | 1,151 | 49,646 | `23b229c312348ba0400abbccf37b503de8d622f829391a021866bff87298cafc` |
| `results.json` | 467 | 13,143 | `9b9721bc640731a25100f03ed0a7c3ee5cfd0239738dcd1b0bf304540c59fbcf` |
| `REPORT.md` | 117 | 15,975 | `7479a4dfa6b2466b921dba4b5cece7f34b614ceb1c67c65eaf387105cac53f34` |
| `verification/AUDIT_LOG.md` | 6 | 1,688 | `c5a448c4c4b6b59a5d3d4cf865eb9cac9b0b575d7d361b7f773227e308041478` |
