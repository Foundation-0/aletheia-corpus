# Wave A Private R3 Final P1 Remediation Receipt (`P0=0 | P1=10 -> 0`)

- **Worker:** `fix-wave-a-r3`
- **Date (UTC):** `2026-12-04T22:15Z`
- **Source Audit:** `$HOME/Projects/expedition/verification/reports/AUDIT_WAVE_A_R2_DEC04.md` (`NEEDS-FIX`, `P0=0 | P1=10 | P2=10`)
- **Governance & Guardrails:** Live `isPrivate==true` verified pre-push via standalone `gh repo view` on both `Foundation-0/wc-opti` and `Foundation-0/wc-spec`; standalone `git -C ... push origin main` (`SOP-20`); strict CPU-only (`CUDA_VISIBLE_DEVICES=""`, `0` GPU touch), `WEIGHTS=0`, `PYTHONDONTWRITEBYTECODE=1`, `PYCACHE=0`, `.lake=0`, `SYMLINKS=0`, `0` bare `assert`s, `0` host paths, `0` secrets; `wc-showcase#1` & all public repos strictly untouched.

## Pushed Commits (`[PRE-AUDIT / R3-HARDENED]`, `isPrivate==true` Verified Live)

| Repo | `isPrivate` (Live Pre-Push) | Parent SHA | Pushed `main` SHA | Files Changed |
|---|---|---|---|---:|
| `Foundation-0/wc-opti` | **`true`** | `b13265b3759143f60bcbc73ab6535d618c713a4a` | **`0adba21dab86fe6230a12f72694504665ed42242`** | `18` |
| `Foundation-0/wc-spec` | **`true`** | `99f4845030afe5c004c1653b4433149040ac3c5e` | **`9d3823ed7bd69afad6c1cb181296b3f1f25ad01c`** | `3` |

## Complete 10/10 P1 Closure Matrix (`9` `wc-opti` + `1` `wc-spec`)

| R2 ID | Repo | Exact Fix Applied | Verified Evidence |
|---|---|---|---|
| **`P1-1`** | `wc-opti` | Fixed `probe_fp4_cayley_bent4.py:555` (`dk[t]` -> `dk[s]`), added `run_gradcheck_fd` (32 coords/layer across all 6 weight matrices `W_Q,W_K,W_V,W_O,W_1,W_2`), added 6-matrix + unit-scale Gaussian `W_K` gradcheck to `test_dec04_detreduce_gate0.py`, re-ran Probe 2 honestly, updated `HUNT_LIVE_PROBES.md` (Tables 2A/2B, §2.5, SHA `a64f7403...`, `13,003` AST nodes) & `COMPENDIUM`, re-pinned `SHA256SUMS`. | Central-FD (`eps=1e-6`): **`worst_abs = 3.64e-11`, `worst_rel = 3.64e-11` (< `1e-6`)**; **`W_K max\|g\| = 8.1681e-03`** (`W_K[0,0]` ana `-7.374503e-04` vs FD `-7.374504e-04`, err `3.27e-11`); `test_dec04_detreduce_gate0.py` `3x -I` bit-exact `PASS` (`cayley_gradcheck_all6_passed: true`, `cayley_gradcheck_wk_stress_passed: true`). |
| **`P1-2`** | `wc-opti` | Updated `verify_harmonic_gauge_e8.py:565` to pass `copy_function=shutil.copy` + `_make_writable_tree(tmp_root)` (`0o700` dirs / `0o600` files) inside `tempfile.TemporaryDirectory()`, fixed docstring R5 count (`6` -> `7`), re-pinned `SHA256SUMS`. | Verified directly inside a `chmod -R a-w` (`0444`/`0555`) read-only directory across all 3 `-I` modes (`--self-test`): **`RC=0`, `3/3` bit-exact** (`2,005 B`, `sha256[:16] = e06bb7fe2a650202`, `7/7` R5 caught). |
| **`P1-3`** | `wc-opti` | Synced `GRAND_CONVERGENCE_DEC04_COMPENDIUM.md` across all 17 artifact entries & §3–§5: replaced all stale pre-R2 SHA-256 prefixes with exact live SHA-256s, removed all `scratch/` paths in favor of live repo paths, updated Lean count `19` -> `25` public (`18` domain + `7` `listSum_*`, `888410dc`) & decoupled Module-5 numbers, and added `verify_compendium_digests()` in `verify_grand_convergence_s5.py`. | `verify_grand_convergence_s5.py` confirms **`0` `scratch/` hits** and **`15/15` live SHA-256 digest matches** on disk. |
| **`P1-4`** | `wc-opti` | Relabeled `GRAND_CONVERGENCE_FUSION.md` (`:23,116-121`) and `COMPENDIUM` (`:44,171,176,178`) from `"4/4 PROVEN"` `2×2` to **`3/3 PROVEN 2×2` (`synergy_2x2` Pairs 1, 3, 4) + `1` Two-Arm Gauge Comparison** (Pair 2, `M-+ = N/A`, reporting `M++ - M+- = -0.825` explicitly); replaced phantom `4.3e-13`/`4.28e-13` with exact verified JSON values (`5.62e-13` `Arm5` primary / `2.94e-13` `10..14` / `9.11e-13` `20..24`). | Reconciled 1-to-1 against `grand_convergence_fusion_results.json` (`synergy_2x2`) and `grand_fusion_law2b_rescue_results.json`. |
| **`P1-5`** | `wc-opti` | Updated `GRAND_CONVERGENCE_FUSION.md` (`:24,152`), `COMPENDIUM`, and `INDEX.md` from `kn_df0 <= 5.1e-7` to **`kn_df0 <= 6.3e-7`** (`5.54e-7` `0..4`, `6.29e-7` `10..14`, `5.96e-7` `20..24`, all `< 1e-6`), and enforced `kn_df0 < 1e-6` in `verify_grand_convergence_s5.py`. | Verifier reports exact `s5_arm5_max_kn_df0 = 6.288290023803711e-07 < 1e-6`. |
| **`P1-6`** | `wc-opti` | Added `("rot", "rot_rel_pred_drift")` to `_aggregate_law2b_split` in `probe_grand_convergence_fusion.py:2455-2468`, regenerated `grand_fusion_law2b_rescue_results.json` via `--rescue-only` (`det_sha256: d734be08bbff21910040c1814935191bb67b02f219e3d8c4ad9e5b5f88d2df9c`, identical `primary_gmean=0.584385` & `fresh_20_24_gmean=0.491738`), and enforced `len(vals_rot)==5`, mean parity, & `vs_s0_rot_wins == 5` across all 3 splits in `verify_grand_convergence_s5.py` (+ R5-9 negative control). | `vals_rot` & `vs_s0_rot_wins = 5` (`p = 0.0625`) persisted on disk for every arm across `0..4`, `10..14`, & `20..24` (`Arm3` `20..24` `vals_rot = [6.68e-14, 1.5436e-12, 4.653e-13, 7.855e-13, 9.798e-13]`). |
| **`P1-7`** | `wc-opti` | Reconciled `FLORA_MYCO_CAVE.md:17,97,99` from `4,296` -> **`4,488`** params (`router 24×8+8 = 200` + `8 × (24×16+16+16×8+8) = 4,288`), updated `COMPENDIUM`, and enforced `matched_params == 4488` in `verify_grand_convergence_s5.py`. | Verifier reports `flora_f1_matched_params = 4488`, matching `flora_myco_results.json:232` and `TopKMoE` (`probe_flora_myco.py:566-578`). |
| **`P1-8`** | `wc-opti` | Fixed `WILD_EVO_TOURNAMENT.md:110` (`OpB_Purcell_Gauge` `0.147572`, `lr=0.300`) from `"Exact parity"` to `"Pre-steelman snapshot (post-steelman bio_locomotion: 0.016040, lr=0.01)"`. | Consistent with lines `:9,93,94,99,108` and `bio_locomotion_opt_results.json:385-387`. |
| **`P1-9`** | `wc-opti` | Added `--write-parity` to `probe_wild_evo_tournament.py` (`_check_existing_parity_cli`) + fail-closed `bio_json` in `main()`, stamped exact `"bio_baseline_parity_max_diff": {"L1_Nesterov": 0.0, "L2_AdamW_wd0": 0.0, "L2_Nesterov": 0.0}` into `wild_evo_tournament_results.json` (`sha256: 68e1d6a4...`), synced `WILD_EVO_TOURNAMENT.md:7-8`, and enforced presence + live recomputation parity (`<= 1e-15`) + R5-8 negative control in `verify_grand_convergence_s5.py`. | `probe_wild_evo_tournament.py --verify-bio-parity` `3x -I` bit-exact `PASS` (`0.0` max diff); `verify_grand_convergence_s5.py` confirms stored key == live recomputed diff (`0.0`). |
| **`P1-10`** | `wc-spec` | Updated `probe_psychophysics_residual.py:1273-1287` (`run_module_5_nn_transfer_pilot` docstring) from coupled `^0.6` & `beta=0.60` to decoupled `-1.5*log1p(d) + 1.5*tanh(0.6*w.(y-x)) + (x^T J_4 y)/(1+0.15d)` & **`beta=0.55` fixed from LANL/Color Module 2b**, synced `INVERSE_PSYCHOPHYSICS_EXPEDITION.md:9` (`sha256: 19e0bb6f...`), and re-pinned `SHA256SUMS`. | `verify_inverse_psychophysics.py --live-lean --self-test` **`PASS`** (`25/25` Lean thms, `leanchecker --fresh RC=0`, `24/24` R5, `10/10` `SHA256SUMS`). |

## Probe 2 (`probe_fp4_cayley_bent4.py`) Post-Fix Gradcheck & Re-Run Summary

- **Gradcheck (`run_gradcheck_fd(seed=0, eps=1e-6, samples_per_layer=32)`):** All 6 matrices (`W_Q, W_K, W_V, W_O, W_1, W_2`) **PASS**: `worst_abs = 3.64e-11`, `worst_rel = 3.64e-11`; `W_K max|g| = 8.1681e-03`, `W_K[0,0]` analytic `-7.374503e-04` vs FD `-7.374504e-04` (`err = 3.27e-11`). Unit-scale Gaussian stress on `W_K` in `test_dec04_detreduce_gate0.py` also passes `< 1e-6` with `max|FD| > 1e-2`.
- **Re-Run Outcome (`236.53s` CPU, `seeds=0..4`, `60` steps):**
  - `int64 O(log B)` perm oracle: **`PASS`** (`1/20` unique digests, `0` ULP vs `20/20` FP32 `192` ULP & BF16 `2.00` abs).
  - **Regime A (`W4`):** `1_FP32_master` `0.0480±0.0104`; `2_NVFP4_RTN` `0.0678±0.0123`; `3_NVFP4_SR` `0.0487±0.0100`; `4_NVFP4_bent4_SR` `0.0490±0.0111` (`3/5 L, 0/5 W, 5/5 G` `FAIL`); `5a_Cayley_bent4_0EF` `0.0498±0.0103` (`2/5, 0/5, 3/5`, ortho `0.2902` `FAIL`); `5b_Cayley_bent4_EF8` `0.0472±0.0102` (`4/5, 0/5, 1/5`, ortho `0.3069` `FAIL`); `5c_bent4_int64_EF8` `0.0461±0.0099` (`4/5, 0/5, 0/5` `FAIL`, `+8b/p` EF).
  - **Regime B (`W4A4`):** `1_FP32_master` `0.0480±0.0104`; `2_NVFP4_RTN` `0.0679±0.0123`; `3_NVFP4_SR` `0.0491±0.0108`; `4_NVFP4_bent4_SR` `0.0491±0.0114` (`4/5 L, 0/5 W, 4/5 G` `FAIL`); `5a_Cayley_bent4_0EF` `0.0494±0.0117` (`4/5, 0/5, 3/5`, ortho `0.2885` `FAIL`); `5b_Cayley_bent4_EF8` `0.0471±0.0096` (`4/5, 0/5, 0/5`, ortho `0.3075` `FAIL`); `5c_bent4_int64_EF8` `0.0461±0.0095` (`5/5, 0/5, 0/5` `FAIL`, `+8b/p` EF).
  - High-level verdict unchanged and strengthened: `int64` reduction `PASS`, master-free Cayley/`bent_4`/`EF8` `FALSIFIED` on joint `(L, W, G)` + memory audit.

## Full Gate Verification Receipts

1. **`7/7` `SHA256SUMS` (`sha256sum -c`):** **`100% OK`** (`wc-opti`: `9/9` `dec04_detreduce_gate0`, `26/26` `dec04_grand_convergence_s5`, `4/4` `dec04_halo_rlvr_apollo_tsd`, `10/10` `dec04_harmonic_gauge_e8`; `wc-spec`: `16/16` `dec04_formal_governance_lean`, `10/10` `dec04_halo_rlvr_cure`, `10/10` `dec04_inverse_psychophysics`).
2. **`3x -I` Bit-Exact Parity (`-I -B`, `-I -O -B`, `-I -B -W error`):**
   - `wc-opti/experiments/dec04_detreduce_gate0/test_dec04_detreduce_gate0.py`: **`3/3` BIT-EXACT** (`1,117 B`, `e7c9e8e3bcadec43`)
   - `wc-opti/experiments/dec04_grand_convergence_s5/verify_grand_convergence_s5.py --self-test`: **`3/3` BIT-EXACT** (`3,646 B`, `9226a98996e89f88`, `9/9` R5, `15/15` compendium digests)
   - `wc-opti/experiments/dec04_harmonic_gauge_e8/verify_harmonic_gauge_e8.py --self-test` *(executed inside `chmod -R a-w` RO dir!)*: **`3/3` BIT-EXACT** (`2,005 B`, `e06bb7fe2a650202`)
   - `wc-opti/experiments/dec04_halo_rlvr_apollo_tsd/verify_apollo_rl_dynamics.py`: **`3/3` BIT-EXACT** (`9,453 B`, `e403963046d278ac`)
   - `wc-opti/experiments/dec04_grand_convergence_s5/probe_wild_evo_tournament.py --verify-bio-parity`: **`3/3` BIT-EXACT** (`0.0` max diff)
   - `wc-spec/experiments/dec04_halo_rlvr_cure/verify_apollo_rl_dynamics.py`: **`3/3` BIT-EXACT** (`9,453 B`, `e403963046d278ac`)
   - `wc-spec/experiments/dec04_formal_governance_lean/sop12_zero_drop/verify_sop12_formal.py --self-test`: **`3/3` BIT-EXACT** (`1,975 B`, `39d2695898982053`)
   - `wc-spec/experiments/dec04_formal_governance_lean/law2b_transform_rescue/verify_law2b_formal.py --self-test`: **`3/3` BIT-EXACT** (`2,161 B`, `b44b83d833e13566`)
   - `wc-spec/experiments/dec04_inverse_psychophysics/verify_inverse_psychophysics.py --self-test`: **`3/3` BIT-EXACT** (`2,184 B`, `d7d5f96aec5fabf6`)
3. **RO-Directory (`chmod -R a-w`) Execution:** **`4/4` PASS** (`verify_harmonic_gauge_e8.py --self-test`, `verify_grand_convergence_s5.py --self-test`, `test_dec04_detreduce_gate0.py`, `verify_inverse_psychophysics.py --self-test`).
4. **Live Lean `4.36.0` (`lake build RC=0` + `leanchecker --fresh RC=0`, Isolated Temp Copy, `.lake=0`):**
   - `wc-spec/.../sop12_zero_drop/verify_sop12_formal.py --live-lean --self-test`: **PASS** (`11/11 []`, `leanchecker --fresh RC=0`, `16/16` R5)
   - `wc-spec/.../law2b_transform_rescue/verify_law2b_formal.py --live-lean --self-test`: **PASS** (`11/11 []`, `leanchecker --fresh RC=0`, `17/17` R5)
   - `wc-spec/.../dec04_inverse_psychophysics/verify_inverse_psychophysics.py --live-lean --self-test`: **PASS** (`25/25`, `0` `Classical.choice`/`sorryAx`, `leanchecker --fresh RC=0`, `24/24` R5)
   - `wc-opti/lean` (`OptiEquiv`, `UniversalJerkConservation`, `VerifyUniversalJerkAxioms`): **PASS** (`lake build RC=0`, `leanchecker --fresh RC=0`)
   - `wc-spec/.../universal_jerk_conservation` (`UniversalJerkConservation`, `VerifyAxioms`): **PASS** (`lake build RC=0`, `leanchecker --fresh RC=0`)
5. **`aletheia audit-check --safety-scan --include-host-hygiene` (+ `--lean-audit`):** **`12/12` Wave A targets PASS** (`0` findings).
6. **Strict RFC-8259 JSON & Repo Hygiene:** **`18/18` JSONs clean** (`0` NaN/Inf/dup-key/`-0.0`/CRLF); `check_submission_readiness.py` **`PASS`** on both repos (`wc-opti`: `331` files, `12,478,589 B`, `errors=0`; `wc-spec`: `errors=0`); `PYCACHE=0`, `.lake=0`, `WEIGHTS=0`, `SYMLINKS=0`; clean `git status -s` in both repos.
