# Receipt: `EXP-P400-BECKMANN-BBP-EXACT` (`exp-p400-beckmann-bbp`)

- **Timestamp (UTC):** `2026-12-03`
- **Study Directory:** `$HOME/Projects/expedition/studies/p400_beckmann_bbp_exact/`
- **Law-4 Novelty Classification:** **`N1`** (clean-room Pure-`Init` Lean 4.36.0 formalization + exact-Q primal-dual / Hodge / BBP verifier + zero-dependency `G10_BBP` module for `wc-spec` Round 05; CPU-only, `CUDA_VISIBLE_DEVICES=""`, `0` GPU launches, `0` bytes from `license: null` quarantined repos).
- **Git Preregistration DAG:**
  - `plan_commit`: `e03438a24ef888f8caddae66a5587794f363ff4a` (`PREREGISTRATION.md`, `cartography/frontier_portals.md`)
  - `data_commit`: `b49b920b5f92960be4d0c7a11a0b70124d16f6e1` (`Spec.lean`, `VerifyAxioms.lean`, `bbp_early_stop.py`, `verify_p400.py`, `test_p400.py`, `results.json`, `REPORT.md`, `verification/AUDIT_LOG.md`)
  - `PREREGISTRATION.md` SHA-256: `3f4f2169efdedb8ce0cae5752ffdebe993560f1f13ba4e3f672794e5bb3f5cb6`

## 1. Pure-`Init` Lean 4.36.0 Verification (`78/78` Theorems)
- **Files:** `Spec.lean` (`618bdb07877f7d44a533cc504f76a86ff4315aee3fe94f522f89fcb18fa0fe4a`), `VerifyAxioms.lean` (`77f7fd9234d018209ebb6efdb2d9645e778a25850a335c0c5d3124fa4f915042`), `lakefile.toml` (`0` packages), `lake-manifest.json` (`"packages": []`).
- **Live Kernel & Independent Checker:** `lake build RC=0`, `leanchecker Spec RC=0`, `leanchecker VerifyAxioms RC=0`.
- **Axiom Footprint (`#print axioms` across all `78/78` theorems):**
  - `11` zero-axiom theorems, `5` `[propext]`, `62` `[propext, Quot.sound]`.
  - **`0`** `Classical.choice`, **`0`** `sorryAx`, **`0`** `Lean.ofReduceBool`, **`0`** `Lean.trustCompiler`.
- **Coverage:**
  - **Part A (`26` theorems + `30` sum/order lemmas):** Discrete incidence adjoint `beckmann_adjoint_eq`, conservation obstruction `div_sum_zero` / `beckmann_impossibility_of_mass_mismatch`, discrete Hodge orthogonality `hodge_orthogonality_grad_ker_div`, weighted Hodge–Dirichlet Pythagoras `hodge_dirichlet_pythagoras` (`P400 v4` App. C `Prop 4`), scaled/unit weak duality `beckmann_weak_duality_{scaled,unit}`, complementary slackness `beckmann_complementary_slackness_{scaled,unit}_iff`, hitting-time saturation `b . grad tau = -1` (`beckmann_hitting_time_saturation_iff`), global `L^1` optimality `beckmann_optimal_of_tight_dual`, strict cycle-subtraction cost drop `beckmann_cycle_subtraction_strict_improvement`, and 3 multi-cycle strong-duality/curl witnesses.
  - **Part B (`22` theorems):** Cleared-denominator integer & arbitrary-rational (`theta = p/q`, `s = a/b`) BBP supercritical separation `(1+theta)(theta+s^2) - theta(1+s)^2 = (theta-s)^2`, subcritical sticking boundary, strict supercritical monotonicity, derivative/overlap positivity `1 - gamma/theta^2 > 0 <-> theta^2 > gamma`, strict `(0, 1)` left/right singular-vector overlap bounds & monotonicity, inverse-BBP discriminant factorization `(rho-1-s^2)^2 - 4s^2 = (rho-(1+s)^2)(rho-(1-s)^2)`, and exact noise-inflation outlier decay `bbp_noise_inflation_reabsorption`.

## 2. Exact-Q & Synthetic 149-Step LoRA Benchmark Verdicts
- **Part A (`KG_A_EXACT_Q = PASS`):** `5/5` exact-Q (`fractions.Fraction`) multi-cycle graphs (`path_6` `25/6`, `cycle_6` `15/4`, `grid_3x3` `32/5`, `bridge_two_cycles` `55/6`, `prism_6` `23/6`) verified with `duality_gap == 0` and exact `b . grad tau = -1` on every active edge; `4/4` cyclic graphs verified with `<grad phi, c> == 0`, strict `L^1` cost drop on curl subtraction (`-5/2`, `-1`, `-7/3`, `-1`), and exact weighted Dirichlet Pythagoras.
- **Part B (`KG_B_BENCHMARK = PASS`):**
  - Exact-Q trajectory (`T=150`, `s=1/2`, `gamma=1/4`, `lambda_+=9/4`): `150/150` exact gap identity, peak at step `9` (`theta=300/77`), bulk reabsorption at step `82` (`81` supercritical / `69` subcritical).
  - Synthetic 149-step LoRA overfitting benchmark (`m=32, n=64, r=3`, zero-dep `bbp_early_stop.py`):
    - `lora_overfit_gaussian`: `train_loss 0.9738 -> 0.0602` (fails!), `G10_BBP` stops at step `40` (`t_peak=35`, oracle `t_val*=30`), `val_err=0.258010` vs step `149` `11.755098` (**`45.6x` lower MSE**, ratio `0.021949`).
    - `lora_overfit_heavy_tail` (`t_6`): `G10_BBP` stops at step `40` (`t_peak=35`, oracle `t_val*=29`), `val_err=0.258717` vs step `149` `12.005688` (**`46.4x` lower MSE**, ratio `0.021550`).
    - **Matched Nulls (`5/5` zero false triggers):** `null_pure_mp_seed1..3`, `null_shuffled_spectrum`, and `null_rank0_memorization` -> `0` false arms, `0` false stops.
  - **Honest Scope:** Synthetic CPU LoRA simulation; live `wc-spec` Round 05 GPU telemetry should feed `torch.linalg.svdvals(delta_W)` into `BBPEarlyStoppingGate.update_from_singular_values(...)` to calibrate against live Qwen/LoRA spectra.

## 3. Verification Gates & SHA-256 Inventory
- **R5 Negative Controls:** `18/18` (`R5-01`..`R5-18`) exact refusal codes PASS.
- **`aletheia mutate` (`verify_p400.py`):** `35/35` killed (**`100.0%`**, `0` survived, `truncated=False`, `null_mutant=passed`).
- **`3x -I -B` Bit-Identical Parity (`verify_p400.py`):** `-I -B`, `-I -O -B`, `-I -B -W error` bit-identical (`sha256:e9c5f014b8f34a178014a3bea657c702f9231899e5b6a1e270790f413837d17c`, `max_rss_kb ~60 MB` to `stderr`, `r4=1/1`).
- **`aletheia audit-check`:** `PASS` (`0` findings across `14` files, `r4=1/1`, `--safety-scan`, `--prereg-check`, `--lean-audit --allow-project-import Spec`, `--strict-unseeded`, `--strict-ancestors`, `AUDIT_LOG` `1` row `VERIFIED N1`, `ELF=0`, `PYCACHE=0`, `.lake` cleaned).
- **Artifact SHA-256s:**
  - `PREREGISTRATION.md`: `3f4f2169efdedb8ce0cae5752ffdebe993560f1f13ba4e3f672794e5bb3f5cb6`
  - `Spec.lean`: `618bdb07877f7d44a533cc504f76a86ff4315aee3fe94f522f89fcb18fa0fe4a`
  - `VerifyAxioms.lean`: `77f7fd9234d018209ebb6efdb2d9645e778a25850a335c0c5d3124fa4f915042`
  - `bbp_early_stop.py`: `f6fa7003611b22f028e87adc26dbd633310471ab1cc498c513253a1877c50115`
  - `verify_p400.py`: `1c1b30d981b115baa41bc53a58c3319bc467895a3316838b44992e25d58107ab`
  - `test_p400.py`: `aa7744c96851db8faca9850f429289688d9f58f7de471fb47ca2f99110372574`
  - `results.json`: `95dd993fdcdd5923ebf5c00e1546ae9ac1c00e84358cfc3a2ae2121691726092`
  - `REPORT.md`: `c124db74359f4847fd46cd60a05743961e6a278801a216d95754512f348be8f3`
  - `verification/AUDIT_LOG.md`: `0c84afe03f87cd132c5cd2ebe389b0ad7fa888736bad00e0f231888110ca174f`
