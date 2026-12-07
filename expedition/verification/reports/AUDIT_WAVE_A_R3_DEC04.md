# Blinded R3 Multi-Architecture External Audit Report — Wave A (`wc-opti@0adba21d` & `wc-spec@9d3823ed`)

- **Targets:**
  - `Foundation-0/wc-opti@0adba21dab86fe6230a12f72694504665ed42242` (`isPrivate=true` verified live via `gh repo view`, parent `b13265b3759143f60bcbc73ab6535d618c713a4a`, `18` R3-modified files, `331` total repo files, `12,478,589 B`)
  - `Foundation-0/wc-spec@9d3823ed7bd69afad6c1cb181296b3f1f25ad01c` (`isPrivate=true` verified live via `gh repo view`, parent `99f4845030afe5c004c1653b4433149040ac3c5e`, `3` R3-modified files, `334` total repo files, `52,971,447 B`)
- **Governance & Guardrails:** `SOP-11` / `SOP-11b` blinded cross-architecture verification, **strict `H4` NO-CLAUDE rule** (`0` Claude models/CLIs anywhere), `0` Gemini self-review, CPU-only (`CUDA_VISIBLE_DEVICES=""`, `0` local GPU), `HF_HUB_OFFLINE=1`, `WEIGHTS=0`, `PYTHONDONTWRITEBYTECODE=1`, strictly read-only on target repositories (`0` writes, `0` pushes).
- **Timestamp (UTC):** `2026-12-04T22:48Z`
- **Overall R3 Verdict:** **`PASS`** (**`[BLINDED PASS]`** — **`P0: 0 | P1: 0 | P2: 5`** *(R3-observed non-blocking nits; plus carried-over untouched R2 `P2` items)*; **ALL `10/10` R2 `P1` blockers are CLOSED** across direct deterministic execution, source inspection, and blinded 2-architecture + tie-breaker external verification!)
  - **Key R3 Closure Highlights:**
    - **`P1-1` (`probe_fp4_cayley_bent4.py:555` `W_K` gradient bug) CLOSED:** Fixed `dk[t]` -> `dk[s]`; central-FD `run_gradcheck_fd(seed=0, eps=1e-6, samples_per_layer=32)` passes across all `6` matrices (`worst_abs = 3.64e-11`, `worst_rel = 3.64e-11`, `W_K max|g| = 8.1681e-03`, `W_K[0,0]` ana `-7.374503e-04` vs FD `-7.374504e-04`, err `3.27e-11`); `test_dec04_detreduce_gate0.py` asserts both 6-matrix gradcheck (`cayley_gradcheck_all6_passed: true`) and unit-scale Gaussian `W_K` stress (`cayley_gradcheck_wk_stress_passed: true`) `3x -I` bit-exact; independent full Probe-2 CPU re-run (`194.05s`) reproduces `HUNT_LIVE_PROBES.md` Tables 2A/2B, `1/20` `int64` `0`-ULP permutation digest, and Cayley orthogonality drift (`0.2902`/`0.3069` `W4`, `0.2885`/`0.3075` `W4A4`) to the digit.
    - **`P1-2` (`verify_harmonic_gauge_e8.py` RO-snapshot crash) CLOSED:** `copy_function=shutil.copy` + `_make_writable_tree` (`0o700` dirs / `0o600` files) verified directly inside a `chmod -R a-w` (`0444`/`0555`) temp copy (`3x -I` bit-exact `PASS`, `2,005 B`, `sha16=e06bb7fe2a650202`, `7/7` R5 negative controls rejected).
    - **`P1-3..P1-9` (`S5` Compendium, Fusion, Law-2b `vals_rot`, Flora `4,488`, Wild `OpB` + Parity Key) CLOSED:** `verify_grand_convergence_s5.py --self-test` passes `3x -I` bit-exact (`3,646 B`, `sha16=9226a98996e89f88`, `9/9` R5 controls incl. `R5-8` & `R5-9`, `15/15` compendium digests, `flora_f1_matched_params=4488`, `s5_fresh_blind_arm3_rot_wins=5`, `s5_arm5_max_kn_df0=6.288290023803711e-07 < 1e-6`, `wild_bio_baseline_parity_max_diff=0.0`). On Track `T2`, `qwen` flagged a residual `P1-3` prefix discrepancy in `COMPENDIUM §2.1:65-67` (`6c7425331238`/`477cf12d47cb`, which live `diff -u` confirmed are the authentic SHA-256 prefixes of the pre-staging `expedition/scratch/` portal originals alongside `P415..P425`, whereas `§1.2:42-43` uses the sanitized `wc-opti` hashes `a57f67cc9640`/`e6b98279cd55`); the optional `hermes / tencent/hy4` tie-breaker (`PASS 0|0|3`) joined `vibe / mistral-large-4-0` (`PASS 0|0|2`) in classifying this as a non-blocking `P2` provenance clarification (`2–1` majority `PASS`).
    - **`P1-10` (`wc-spec` `probe_psychophysics_residual.py:1272-1287`) CLOSED:** Stale `^0.6` and `beta=0.60` docstring replaced with decoupled `-1.5*log1p`, `1.5*tanh`, damped rank-4 curl, and `beta=0.55 fixed from LANL/Color Module 2b`; `SHA256SUMS` (`10/10`) and `INVERSE_PSYCHOPHYSICS_EXPEDITION.md` synced; `verify_inverse_psychophysics.py --live-lean --self-test` passes (`25/25`, `0` `Classical.choice`, `0` `sorryAx`, `leanchecker --fresh RC=0`).
    - **Full Wave A Deterministic Suite:** `7/7` `SHA256SUMS` (`100%` OK), `9/9` verifier/test scripts `3x -I` bit-exact, `4/4` `chmod -R a-w` RO-directory runs `PASS`, `5/5` Lean `4.36.0` packages (`Sop12ZeroDrop` `11/11 []`, `Law2bTransformRescue` `11/11 []`, `QuasimetricHolonomy` `25/25`, `wc-opti/lean` `OptiEquiv` + `UniversalJerkConservation`, `wc-spec/.../universal_jerk_conservation`) `lake build` + `leanchecker --fresh RC=0`, `18/18` JSON files strict RFC-8259 clean, `12/12` Wave A targets `aletheia audit-check --safety-scan --include-host-hygiene` `PASS`, `check_submission_readiness.py` `PASS` on both repos (`0` errors, `0` weights, `0` `__pycache__`, `0` `.lake`, `0` symlinks, clean `git status -s`).

---

## 1. Blinded Multi-Architecture External Verification (`vibe` + `qwen` + `hermes` Tie-Breaker)

- **Snapshot Isolation:** Extracted the exact `18 + 3 = 21` R3-modified files directly via `git show` at `wc-opti@0adba21d` and `wc-spec@9d3823ed` into `$HOME/.cache/aletheia-snaps/wave_a_r3_audit/snap/` (`0` `.git/`, `0` `__pycache__/`, `0` `.lake/`), locked read-only (`chmod -R a-w`), and partitioned into `2` tracks (`T1`: `9` files / `4,601` lines covering `P1-1, P1-2, P1-10`; `T2`: `12` files / `10,134` lines covering `P1-3..P1-9`) with `<=450L` read slices.
- **Strict Prompt Blindness (`BLIND_CLEAN=1`):** Both prompts (`PROMPT_T1.md` `sha256: d98848fcf46a8d975c1d1ead5caf9a9dc0f326cddea4ccacfaaca59435565942`, `5,289 B`; `PROMPT_T2.md` `sha256: 251efedc339134bf9fa9f10349bf6c6da290a0b2cef99bf926072fe46c24b5ec`, `7,880 B`) passed `aletheia audit-check --safety-scan --include-host-hygiene` (`PASS`, `0` findings) and regex screening (`0` model/vendor/tier/CLI names, `0` host `/home/` paths).
- **External CLI Runs (`5` completed runs across `3` non-Gemini/non-Claude architectures, `$0` flat-rate via `ext_worker_run.py --read-only`):**

| Track | External CLI / Model (`0` Claude `H4`) | Flags & Notes (`ext_worker_run.py --read-only`) | Prompt SHA-256 | Status / Elapsed / Homing | Log SHA-256 & Size | Auditor Verdict (`P0\|P1\|P2`) |
|---|---|---|---|---|---|---|
| `T1` | `vibe` / `mistral-large-4-0` | `--thinking low --enabled-tools read_file --timeout 360` | `d98848fcf46a8d97...` | `rc=0`, `80.5s`, `CONVERGING` (`p_fail=0.14`, `+0.71`) | `a0ad2724046b499f...` (`341,244 B`) | **`PASS`** (`0\|0\|2`*) |
| `T1` | `qwen` / `qwen4-max` | `--approval-mode plan --safe-mode --timeout 1200` *(initial `600s` run aborted `rc=55` at `600.8s`; re-run per `council-router.md` `>=8`-file rule)* | `d98848fcf46a8d97...` | `rc=0`, `398.0s`, `ORBITING` (`p_fail=0.20`, `+0.60`) | `ca397a8b38159bb1...` (`159,164 B`) | **`PASS`** (`0\|0\|0`) |
| `T2` | `vibe` / `mistral-large-4-0` | `--thinking low --enabled-tools read_file --timeout 360` | `251efedc339134bf...` | `rc=0`, `65.0s`, `ORBITING` (`p_fail=0.22`, `+0.57`) | `6a7d6669d422b8c4...` (`416,507 B`) | **`PASS`** (`0\|0\|2`) |
| `T2` | `qwen` / `qwen4-max` | `--approval-mode plan --safe-mode --timeout 1200` *(initial `600s` run aborted `rc=55` at `600.7s`)* | `251efedc339134bf...` | `rc=0`, `438.3s`, `ORBITING` (`p_fail=0.16`, `+0.68`) | `48ea6f00e560ba26...` (`165,540 B`) | `NEEDS-FIX` (`0\|1\|3` — `COMPENDIUM §2.1:65-67`) |
| `T2` *(Tie-Breaker)* | `hermes` / `tencent/hy4` | `HERMES_IGNORE_RULES=1 --timeout 900` *(invoked on `vibe`/`qwen` split per brief)* | `251efedc339134bf...` | `rc=0`, `581.4s`, `CONVERGING` (`p_fail=0.12`, `+0.77`) | `5440d84d871523a7...` (`7,592 B`) | **`PASS`** (`0\|0\|3`) |

*\*Note: `vibe` `T1`'s two `P2` items claimed `dec04_detreduce_gate0/SHA256SUMS` omitted `HUNT_LIVE_PROBES.md` (line `1`) and `dec04_harmonic_gauge_e8/SHA256SUMS` contained `9` lines instead of `10` (line `10`); direct `read_file` inspection and `sha256sum -c` (`9/9` and `10/10` OK) disproved both as `vibe` 1-line slice-boundary truncation false positives.*

Full extracted external transcripts are archived in `$HOME/Projects/expedition/scratch/BLIND_AUDIT_WAVE_A_R3_CRITIQUES.md` (`sha256: df2b2a26ba16cbd5b95abb98507a8a36adb87682bc633799bc139bedced78906`, `31,374 B`, `audit-check` `PASS`).

---

## 2. Independent Deterministic Verification Receipts (CPU-Only)

### 2.1 `7/7` `SHA256SUMS`, `3x -I` Parity, `4/4` Read-Only Directory Runs, & Probe 2 Re-Run

- **`7/7` `SHA256SUMS` (`sha256sum -c`):** **`100% OK`** (`wc-opti`: `9/9` `dec04_detreduce_gate0`, `26/26` `dec04_grand_convergence_s5`, `4/4` `dec04_halo_rlvr_apollo_tsd`, `10/10` `dec04_harmonic_gauge_e8`; `wc-spec`: `16/16` `dec04_formal_governance_lean`, `10/10` `dec04_halo_rlvr_cure`, `10/10` `dec04_inverse_psychophysics`).
- **`3x -I` Bit-Exact Parity (`-I -B`, `-I -O -B`, `-I -B -W error`, `CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1`, single-thread BLAS, `$HOME/.venvs/aletheia-gpu/bin/python3`):**
  1. `wc-opti/experiments/dec04_detreduce_gate0/test_dec04_detreduce_gate0.py`: **`3/3` BIT-EXACT** (`rc=[0,0,0]`, `1,117 B`, `sha16=e7c9e8e3bcadec43`, `canonical_payload_sha256=a469b102dae184272c2fc1e4d70bae25ad37d7588cc74898800dee985beecf2d`, `cayley_gradcheck_all6_passed=true`, `cayley_gradcheck_wk_stress_passed=true`).
  2. `wc-opti/experiments/dec04_grand_convergence_s5/verify_grand_convergence_s5.py --self-test`: **`3/3` BIT-EXACT** (`rc=[0,0,0]`, `3,646 B`, `sha16=9226a98996e89f88`, `9/9` R5 controls caught, `15/15` compendium digests, `flora_f1_matched_params=4488`, `s5_fresh_blind_arm3_rot_wins=5`, `s5_arm5_max_kn_df0=6.288290023803711e-07`, `wild_bio_baseline_parity_max_diff=0.0`).
  3. `wc-opti/experiments/dec04_harmonic_gauge_e8/verify_harmonic_gauge_e8.py --self-test` *(executed inside `chmod -R a-w` [`0444`/`0555`] read-only directory)*: **`3/3` BIT-EXACT** (`rc=[0,0,0]`, `2,005 B`, `sha16=e06bb7fe2a650202`, `7/7` R5 controls caught, `all_negative_controls_rejected=true`).
  4. `wc-opti/experiments/dec04_halo_rlvr_apollo_tsd/verify_apollo_rl_dynamics.py`: **`3/3` BIT-EXACT** (`rc=[0,0,0]`, `9,453 B`, `sha16=e403963046d278ac`).
  5. `wc-opti/experiments/dec04_grand_convergence_s5/probe_wild_evo_tournament.py --verify-bio-parity`: **`3/3` BIT-EXACT** (`rc=[0,0,0]`, `100 B`, `sha16=e98b5d6817454054`, `max_diffs={L1_Nesterov: 0.0, L2_AdamW_wd0: 0.0, L2_Nesterov: 0.0}`, `parity_passed=true`).
  6. `wc-spec/experiments/dec04_halo_rlvr_cure/verify_apollo_rl_dynamics.py`: **`3/3` BIT-EXACT** (`rc=[0,0,0]`, `9,453 B`, `sha16=e403963046d278ac`).
  7. `wc-spec/experiments/dec04_formal_governance_lean/sop12_zero_drop/verify_sop12_formal.py --self-test`: **`3/3` BIT-EXACT** (`rc=[0,0,0]`, `1,975 B`, `sha16=39d2695898982053`).
  8. `wc-spec/experiments/dec04_formal_governance_lean/law2b_transform_rescue/verify_law2b_formal.py --self-test`: **`3/3` BIT-EXACT** (`rc=[0,0,0]`, `2,161 B`, `sha16=b44b83d833e13566`).
  9. `wc-spec/experiments/dec04_inverse_psychophysics/verify_inverse_psychophysics.py --self-test`: **`3/3` BIT-EXACT** (`rc=[0,0,0]`, `2,184 B`, `sha16=d7d5f96aec5fabf6`).
- **`4/4` Read-Only (`chmod -R a-w`) Directory Execution:** `verify_harmonic_gauge_e8.py --self-test` (`rc=0`, `2,005 B`), `verify_grand_convergence_s5.py --self-test` (`rc=0`, `3,645 B` — `compendium_digests_verified=7` when isolated from sibling dirs), `test_dec04_detreduce_gate0.py` (`rc=0`, `1,117 B`), `verify_inverse_psychophysics.py --self-test` (`rc=0`, `2,184 B`).
- **Probe 2 Gradcheck & Live Full CPU Oracle Re-Run (`probe_fp4_cayley_bent4.py`):**
  - `run_gradcheck_fd(seed=0, eps=1e-6, samples_per_layer=32)`: `W_1` (`max_abs=3.642e-11, max_rel=3.642e-11, max_grad=4.266e-02`), `W_2` (`1.055e-11`), `W_K` (`max_abs=3.269e-11, max_rel=3.269e-11, max_grad=8.1681e-03, ana_00=-7.374503e-04 vs fd_00=-7.374504e-04`), `W_O` (`2.744e-11`), `W_Q` (`3.172e-11`), `W_V` (`2.695e-11`) — **all 6 `< 1e-6`**.
  - Full `probe_fp4_cayley_bent4.py` run (`-I -B`, `194.05s` CPU): exact match to `HUNT_LIVE_PROBES.md` Tables 2A/2B (`Regime A`: `1_FP32_master 0.0480±0.0104`, `2_NVFP4_RTN 0.0678±0.0123`, `3_NVFP4_SR 0.0487±0.0100`, `4_NVFP4_bent4_SR 0.0490±0.0111` `[3/5, 0/5, 5/5]`, `5a 0.0498±0.0103` `[2/5, 0/5, 3/5]` `ortho=0.2902`, `5b 0.0472±0.0102` `[4/5, 0/5, 1/5]` `ortho=0.3069`, `5c 0.0461±0.0099` `[4/5, 0/5, 0/5]`; `Regime B`: `1_FP32 0.0480±0.0104`, `2_RTN 0.0679±0.0123`, `3_SR 0.0491±0.0108`, `4_bent4_SR 0.0491±0.0114` `[4/5, 0/5, 4/5]`, `5a 0.0494±0.0117` `[4/5, 0/5, 3/5]` `ortho=0.2885`, `5b 0.0471±0.0096` `[4/5, 0/5, 0/5]` `ortho=0.3075`, `5c 0.0461±0.0095` `[5/5, 0/5, 0/5]`; `[Perm Oracle]` `1/20` `int64` `0` ULP).

### 2.2 Live Lean `4.36.0`, `audit-check`, Strict JSON, & Repo Hygiene

- **Live Lean `4.36.0` (`lake build RC=0` + `leanchecker --fresh RC=0`, isolated temp copies, `.lake=0` in repos):**
  - `verify_sop12_formal.py --live-lean --self-test`: **`rc=0` PASS** (`11/11 []`, `leanchecker_fresh_rc=0`, `live_print_axioms_literal_empty`).
  - `verify_law2b_formal.py --live-lean --self-test`: **`rc=0` PASS** (`11/11 []`, `leanchecker_fresh_rc=0`, `live_print_axioms_literal_empty`).
  - `verify_inverse_psychophysics.py --live-lean --self-test`: **`rc=0` PASS** (`25/25`: `1 [] + 1 [propext] + 23 [propext, Quot.sound]`, `zero_classical_choice=True`, `zero_sorry_ax=True`, `leanchecker_fresh_rc=0`).
  - `wc-opti/lean` (`OptiEquiv`, `UniversalJerkConservation`, `VerifyUniversalJerkAxioms`): `lake build rc=0`, `leanchecker --fresh rc=0` (`3/3` modules).
  - `wc-spec/experiments/dec04_formal_governance_lean/universal_jerk_conservation` (`UniversalJerkConservation`, `VerifyAxioms`): `lake build rc=0`, `leanchecker --fresh rc=0` (`2/2` modules).
- **`aletheia audit-check --safety-scan --include-host-hygiene` (`12/12` Wave A targets PASS):**
  - `wc-opti`: `experiments/INDEX.md`, `dec04_detreduce_gate0`, `dec04_grand_convergence_s5`, `dec04_halo_rlvr_apollo_tsd`, `dec04_harmonic_gauge_e8`, `lean` (`--lean-audit --allow-project-import OptiEquiv --allow-project-import UniversalJerkConservation` — note `VerifyAxioms.lean:6` imports `OptiEquiv`).
  - `wc-spec`: `experiments/INDEX.md`, `dec04_halo_rlvr_cure`, `sop12_zero_drop` (`--lean-audit`), `law2b_transform_rescue` (`--lean-audit`), `universal_jerk_conservation` (`--lean-audit --allow-project-import UniversalJerkConservation`), `dec04_inverse_psychophysics` (`--lean-audit --allow-project-import QuasimetricHolonomy`).
- **Strict RFC-8259 JSON & Repo Readiness:** `18/18` `dec04_*` JSONs pass (`parse_constant` + `object_pairs_hook` dup-key check + signed `-0.0` scan + `0` CRLF); `scripts/check_submission_readiness.py` **`PASS`** (`wc-opti`: `rc=0`, `331` files, `12,478,589 B`, `errors=0`; `wc-spec`: `rc=0`, `334` files, `52,971,447 B`, `weights_in_git=0`, `errors=0`); `pycache=0`, `.lake=0`, `symlinks=0`, `weights=0`, clean `git status -s` in both repos.

---

## 3. R2 `P1` Closure Matrix (`10/10` CLOSED)

| R2 ID | Repo | R3 Status | Verified R3 Evidence |
|---|---|---|---|
| **`P1-1`** | `wc-opti` | **CLOSED** | `probe_fp4_cayley_bent4.py:555` uses `dk[s][c0 + j]`; `run_gradcheck_fd` (`:650-711`) + fail-closed gate (`:1197-1200`) pass (`worst_abs=3.64e-11`, `W_K max|g|=8.1681e-03`); `test_dec04_detreduce_gate0.py:475-510` passes 6-matrix + `W_K` Gaussian stress; `HUNT_LIVE_PROBES.md` Tables 2A/2B/`§2.5` reproduced live (`194.05s`); `SHA256SUMS` (`9/9`) pinned. *(T1: `vibe` PASS, `qwen` PASS.)* |
| **`P1-2`** | `wc-opti` | **CLOSED** | `verify_harmonic_gauge_e8.py:543-582` (`copy_function=shutil.copy` + `_make_writable_tree`, docstring `:22` `"7"`); verified directly inside `chmod -R a-w` RO copy (`3x -I` `PASS`, `7/7` R5 controls caught); `SHA256SUMS` (`10/10`) pinned. *(T1: `vibe` PASS, `qwen` PASS.)* |
| **`P1-3`** | `wc-opti` | **CLOSED** | `GRAND_CONVERGENCE_DEC04_COMPENDIUM.md` has `0` `scratch/` paths, `0` stale `19`/`7615a810`/`20.6x` claims (`25` public = `18+7`, `888410dc`, decoupled `20.89×`), and `15/15` verified shipped SHA-256 prefixes in `§1.2`/`§3.1`/`§3.2`/`§4.1` via `verify_compendium_digests()` (`:196-234`). *(See `P2-R3-1` for `§2.1:65-67` pre-staging provenance ambiguity; `vibe` PASS, `hermes` tie-breaker PASS, `qwen` NEEDS-FIX.)* |
| **`P1-4`** | `wc-opti` | **CLOSED** | `GRAND_CONVERGENCE_FUSION.md:23,116,121` and `COMPENDIUM:44,171,176,178` relabeled `3/3 PROVEN 2×2 + 1 Two-Arm Gauge Comparison` (Pair 2 `M-+ = N/A`, `M++ - M+- = -0.825`); exact `5.62e-13`/`2.94e-13`/`9.11e-13` match `grand_fusion_law2b_rescue_results.json`. *(T2: `vibe`, `qwen`, `hermes` all CLOSED.)* |
| **`P1-5`** | `wc-opti` | **CLOSED** | `GRAND_CONVERGENCE_FUSION.md:24,152,175`, `COMPENDIUM:19,175`, and `INDEX.md:15` updated to `kn_df0 <= 6.3e-7` (`5.54e-7`/`6.29e-7`/`5.96e-7`); `verify_grand_convergence_s5.py:310-311` enforces `kn_df0 < 1e-6` for `Arm3` & `Arm5` across all 3 splits (`max=6.288e-07`). *(T2: `3/3` CLOSED.)* |
| **`P1-6`** | `wc-opti` | **CLOSED** | `probe_grand_convergence_fusion.py:2462` aggregates `("rot","rot_rel_pred_drift")`; `grand_fusion_law2b_rescue_results.json` persists `vals_rot` (`len=5`) & `vs_s0_rot_wins=5` across all 3 splits (`det_sha256=d734be08bbff2191...`, `0.584385`/`0.491738` intact); `verify_grand_convergence_s5.py:316-325` + `R5-9` (`:517-525`) enforce parity. *(T2: `3/3` CLOSED.)* |
| **`P1-7`** | `wc-opti` | **CLOSED** | `FLORA_MYCO_CAVE.md:17,97,99` and `COMPENDIUM:41` updated to `4,488` (`200 + 8×536`); `verify_grand_convergence_s5.py:407` enforces `matched_params == 4488`. *(T2: `3/3` CLOSED.)* |
| **`P1-8`** | `wc-opti` | **CLOSED** | `WILD_EVO_TOURNAMENT.md:110` relabeled `Pre-steelman snapshot (post-steelman bio_locomotion: 0.016040, lr=0.01)`, matching `bio_locomotion_opt_results.json`. *(T2: `3/3` CLOSED.)* |
| **`P1-9`** | `wc-opti` | **CLOSED** | `probe_wild_evo_tournament.py:137-146,1933,1939` & `wild_evo_tournament_results.json:1897-1901` (`68e1d6a4...`) persist `bio_baseline_parity_max_diff` (`0.0` across all 3 keys); `WILD_EVO_TOURNAMENT.md:8` synced; `verify_grand_convergence_s5.py:357-377` + `R5-8` (`:513-516`) enforce presence and parity. *(T2: `3/3` CLOSED.)* |
| **`P1-10`** | `wc-spec` | **CLOSED** | `probe_psychophysics_residual.py:1272-1287` docstring updated to decoupled `log1p`/`tanh`/rank-4 curl and `beta=0.55 fixed from LANL/Color Module 2b`; `INVERSE_PSYCHOPHYSICS_EXPEDITION.md:9` (`19e0bb6f...`) and `SHA256SUMS` (`10/10`) synced; `--live-lean --self-test` passes (`25/25`). *(T1: `vibe` PASS, `qwen` PASS.)* |

---

## 4. Non-Blocking `P2` Observations (`5` R3-Observed Nits)

1. **`P2-R3-1` (`GRAND_CONVERGENCE_DEC04_COMPENDIUM.md:65-67` vs `:42-43`):** `§2.1` (`P426/P427` `6c7425331238...`, `P428` `477cf12d47cb...`) quotes the pre-staging expedition SHA-256s of `PORTAL_COMMIT_TINKLING_EXCAVATION.md` and `PORTAL_SELENITE_QWEN4_EXCAVATION.md` (verified via `diff -u` against `$HOME/Projects/expedition/scratch/`) alongside the other 12 external portal docs (`P415..P425`), without qualifying them as pre-staging originals distinct from the sanitized `wc-opti` files in `§1.2:42-43` (`a57f67cc9640...`, `e6b98279cd55...`). *(Caught by `qwen` `T2` [`P1`] & `hermes` `T2` [`P2`].)*
2. **`P2-R3-2` (`verify_grand_convergence_s5.py:216,228-233`):** `verify_compendium_digests()` silently skips absent `sibling_docs` via `if p.is_file():` (`7` checked in an isolated `dec04_grand_convergence_s5` dir vs `15` in the full repo) and checks substring `pref in comp_txt` rather than per-filename prefix reconciliation. *(Caught by `vibe`, `qwen`, `hermes` `T2`.)*
3. **`P2-R3-3` (`verify_grand_convergence_s5.py:5` vs `:109-150`):** Module docstring claims `"zero host/scratch/tmp paths across ALL .py, .md, and .json files"`, whereas `check_hygiene()` only scans `$HOME/Projects/expedition` (`scratch/` is checked only on `COMPENDIUM` at `:200-201`; `FLORA_MYCO_CAVE.md:60` & `WILD_EVO_TOURNAMENT.md:67` retain `scratch/INTERPOSE_*.json` provenance notes from R2 `P2-10`). *(Caught by `vibe` & `hermes` `T2`.)*
4. **`P2-R3-4` (`GRAND_CONVERGENCE_FUSION.md:3` vs `COMPENDIUM:44`):** `GRAND_CONVERGENCE_FUSION.md:3` lists Swarm `#6302` for `grand-fusion-bench`, whereas `COMPENDIUM` uses `#6307`. *(Caught by `qwen` `T2`.)*
5. **`P2-R3-5` (`probe_grand_convergence_fusion.py:5-6,25`):** Module docstring still reads `<= +-1.0% across S0..S5` (actual `46,114` vs `46,780` = `-1.42%`) and `T_train=64 -> T_eval=400` (actual `T_train=48`, `8.33×`). *(Caught by `qwen` `T2`.)*
*(Untouched R2 `P2` items `P2-1..P2-7`, `P2-9`, `P2-10` in unmodified files remain non-blocking as logged in `AUDIT_WAVE_A_R2_DEC04.md`.)*

---

## 5. Audited R3 Manifest (`18 + 3 = 21` Modified Files)

| File (`wc-opti@0adba21d` & `wc-spec@9d3823ed`) | Lines | Bytes | SHA-256 |
|---|---:|---:|---|
| `wc-opti/experiments/INDEX.md` | 15 | 9,882 | `11cdf5b8e6d493c5ead8088ccd4dc4657bbbe00ed98d35b16c7e3f8d7a27d6e2` |
| `wc-opti/experiments/dec04_detreduce_gate0/HUNT_LIVE_PROBES.md` | 180 | 25,757 | `dac25008039390c6bb1a1883f90b75387cdcd34b7e71bd376f078697e51fdb74` |
| `wc-opti/experiments/dec04_detreduce_gate0/SHA256SUMS` | 9 | 824 | `fece9dff67bc94cae561a0b59c41baed68efdf1e999348750703e64a80591aa5` |
| `wc-opti/experiments/dec04_detreduce_gate0/probe_fp4_cayley_bent4.py` | 1247 | 50,545 | `a64f7403acde14986bdb3495b0f933aab3c6899a9571e573f41c9dc674a848d2` |
| `wc-opti/experiments/dec04_detreduce_gate0/test_dec04_detreduce_gate0.py` | 602 | 32,098 | `ee113e60292f87205c77b2bde2792ce2e63a3b27ea895619f2af9493a7808f77` |
| `wc-opti/experiments/dec04_grand_convergence_s5/FLORA_MYCO_CAVE.md` | 194 | 44,880 | `f1eb9fe6b2bde5ba6928b89fb33f0c644e408d8b6ea00524b4e0223baf3a9792` |
| `wc-opti/experiments/dec04_grand_convergence_s5/GRAND_CONVERGENCE_DEC04_COMPENDIUM.md` | 242 | 70,239 | `5a03924d8e8f06dd2e9baed7a5c1f84f6ba1117b9bf46d83a7710afd8647d802` |
| `wc-opti/experiments/dec04_grand_convergence_s5/GRAND_CONVERGENCE_FUSION.md` | 223 | 43,950 | `038e85bdab70e3a7847dcddca7ee23995b638edb4434c08bf04e55843875acfe` |
| `wc-opti/experiments/dec04_grand_convergence_s5/README.md` | 25 | 4,660 | `210d789592601d7edf8d7fb9d1e118d82393ccf9ccc7ca00e8c824be57e81720` |
| `wc-opti/experiments/dec04_grand_convergence_s5/SHA256SUMS` | 26 | 2,435 | `c1b7b628db0a1dd338d3043e623c95a23f12b9216f8edc651dc27cd32d65b66a` |
| `wc-opti/experiments/dec04_grand_convergence_s5/WILD_EVO_TOURNAMENT.md` | 254 | 37,030 | `789edda446d96c3ad5f835e9fbda4e65644f7ffa970b98f326fdc185fa938da6` |
| `wc-opti/experiments/dec04_grand_convergence_s5/grand_fusion_law2b_rescue_results.json` | 1890 | 50,966 | `acbad0b612f7cc7064e6befae2aea26b319444baa38ce43870ea1373fa86a387` |
| `wc-opti/experiments/dec04_grand_convergence_s5/probe_grand_convergence_fusion.py` | 2641 | 118,079 | `c7618fe90e7ae31fa9127b2b8411a1902cf9a1d488a8441f13f8f853db5470eb` |
| `wc-opti/experiments/dec04_grand_convergence_s5/probe_wild_evo_tournament.py` | 1956 | 84,868 | `6c0ad721ce79512333a42ebbd13f3613efce369304ab3dc83a73b1d6f9cbfe2f` |
| `wc-opti/experiments/dec04_grand_convergence_s5/verify_grand_convergence_s5.py` | 561 | 30,512 | `36c9275bf36dddaf538c128dcf3dde5bc3b50efead862ef75232e9b9ab8066f3` |
| `wc-opti/experiments/dec04_grand_convergence_s5/wild_evo_tournament_results.json` | 2107 | 62,980 | `68e1d6a45b1ac42061fa1298b0169eda529af406602db1bd6561e7a4c82011ac` |
| `wc-opti/experiments/dec04_harmonic_gauge_e8/SHA256SUMS` | 10 | 924 | `161046a7c1b4c751187f230be66cb69886bdab3c0366692cedaf5ca3a3c8bc60` |
| `wc-opti/experiments/dec04_harmonic_gauge_e8/verify_harmonic_gauge_e8.py` | 660 | 30,519 | `0f3152469d5742569786a5abefcec92a02ac1be467be442f0a299c2b7a72f8c8` |
| `wc-spec/experiments/dec04_inverse_psychophysics/INVERSE_PSYCHOPHYSICS_EXPEDITION.md` | 297 | 55,202 | `c587fcb4f3d6cb97cc42e3b81e3fed48e511d974bb1e0cb102a495c0399bd30c` |
| `wc-spec/experiments/dec04_inverse_psychophysics/SHA256SUMS` | 10 | 922 | `481a9da17577fb1b0d33e5910da4298ed1845fcd6faa45318f073cffac7e5955` |
| `wc-spec/experiments/dec04_inverse_psychophysics/probe_psychophysics_residual.py` | 1586 | 75,217 | `19e0bb6fd2ae103e894fc41057a6b82670e4556e25b4c7455872086bf90f8782` |

---

## 6. Snapshot Cleanup & Sign-Off Decision

- **Post-Run Snapshot Integrity:** `POST_RUN_PARITY_CHECKED=21`, `POST_RUN_PARITY_MISMATCH=0` prior to deletion.
- **Snapshot Cleanup Receipt (`SNAP_CLEAN=1`):** Restored user write permissions (`chmod -R u+w`) and deleted `$HOME/.cache/aletheia-snaps/wave_a_r3_audit`; confirmed non-existent (`0` leftover files/dirs).
- **Target Repos Untouched:** `wc-opti` `git status -s` clean (`HEAD = 0adba21dab86fe6230a12f72694504665ed42242`), `wc-spec` `git status -s` clean (`HEAD = 9d3823ed7bd69afad6c1cb181296b3f1f25ad01c`), `0` `__pycache__`, `0` `.lake/`, `0` symlinks, `0` weights, `0` remote edits/pushes.
- **Sign-Off Decision:** **`PASS`** (**`[BLINDED PASS]`**, `P0=0 | P1=0 | P2=5`) — All `10/10` R2 `P1` blockers are verified closed.
