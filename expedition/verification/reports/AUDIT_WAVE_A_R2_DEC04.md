# Blinded R2 Multi-Architecture External Audit Report — Wave A (`wc-opti@b13265b3` & `wc-spec@99f48450`)

- **Targets:**
  - `Foundation-0/wc-opti@b13265b3759143f60bcbc73ab6535d618c713a4a` (`isPrivate=true` verified via `gh repo view`, parent `3f64fa7840f9`, `57` Wave A files vs `6ae8e0f10e4b`, `65,540` lines, `2,874,971 B`, manifest SHA-256 `e0c556d036b8651423dfeae62ff62056dadf94c590f1e4b7f518c6e1d3e1e566`)
  - `Foundation-0/wc-spec@99f4845030afe5c004c1653b4433149040ac3c5e` (`isPrivate=true` verified via `gh repo view`, parent `502ee6d485a2`, `40` Wave A files vs `3e388b45fdca`, `13,446` lines, `828,989 B`, manifest SHA-256 `53f08faba8b9d4fa23785e4b7b67a4ff9e128d16b13078adb6a3c16903bb8471`)
- **Governance & Guardrails:** `SOP-11` / `SOP-11b` blinded cross-architecture verification, **strict `H4` NO-CLAUDE rule** (`0` Claude models/CLIs anywhere — wave spans RLVR, quantization, and inference kernels), CPU-only (`CUDA_VISIBLE_DEVICES=""`, `0` local GPU), `WEIGHTS=0`, `PYTHONDONTWRITEBYTECODE=1`, strictly read-only on target repositories (`0` writes, `0` pushes).
- **Timestamp (UTC):** `2026-12-04T21:54Z`
- **Overall R2 Verdict:** **`NEEDS-FIX`** (**`P0: 0 | P1: 10 | P2: 10`** — **HOLD `[BLINDED PASS]` promotion**; both R1 `P0` blockers are **CLOSED**, `0` residual `P0`s remain, and core math/Lean/Gate-0/`S5` zero-peeking holdout `20..24` verified sound, yet `1` new `P1` backward-gradient bug in Probe 2 + `9` residual/schema/doc `P1` defects across `wc-opti` (`9`) and `wc-spec` (`1`) must be closed in R3).
  - **What IS Verified Sound in R2:**
    - **Zero Residual `P0`s:**
      - `P0-1` (`wc-spec` `--live-lean --self-test` short-circuit) **CLOSED**: `verify_sop12_formal.py`, `verify_law2b_formal.py`, and `verify_inverse_psychophysics.py` execute BOTH R5 self-tests AND live isolated Lean `4.36.0` replay (`lake build rc=0`, `leanchecker --fresh RC=0`, `11/11 []` + `11/11 []` + `25/25 [1 [], 1 [propext], 23 [propext, Quot.sound]]`), while `--self-test-only --live-lean` fails closed (`CONFLICTING_FLAGS`).
      - `P0-2` (`wc-opti` `S5` holdout selection leakage) **CLOSED**: `probe_grand_convergence_fusion.py:select_primary_winner_zero_peek(primary_0_4)` locks `3_InitPrePTQ_KN_lr008` (`0.584385`) strictly on `0..4`, evaluates once on fresh truly blind `20..24` (`0.491738` = `0.4917x`, `2.03x` vs `S0`, clean-Macro caveat `0.1482 vs 0.1573`), honestly attributes `SharedMoE` (`2_NoKN_Control`: `0.3880x` `10..14`, `0.4941x` `20..24`) vs `PostTrain-KN` (`0.3884x`/`0.4942x`, `7,173x–15,688x` `O(d)` drift tightening, `-32.3%` `0..4` / `-41.2%` `10..14` / `+4.4%` `20..24` `dPTQ4`), and `verify_grand_convergence_s5.py` R5-4 catches peeking override.
    - **All `4` Lean `4.36.0` Packages Live Verified:** `UniversalJerkConservation` (`wc-opti/lean` + `wc-spec/.../universal_jerk_conservation`, `8/8`: `1 [] + 7 [propext, Quot.sound]`), `OptiEquiv`, `QuasimetricHolonomy` (`25/25`, `0` `Classical.choice`, `0` `sorryAx`), `Sop12ZeroDrop` (`11/11 []`), `Law2bTransformRescue` (`11/11 []`), all `leanchecker --fresh RC=0`.
    - **Core Deterministic Suite & Hygiene:** `7/7` `SHA256SUMS` (`100%` OK), `18/18` JSON files strict RFC-8259 clean (`0` `NaN`/`Infinity`/`-0.0`/duplicate keys), `13/13` snapshot targets `audit-check --safety-scan --include-host-hygiene PASS`, `7/8` verifier/test scripts `3x -I` bit-exact directly on read-only snapshot + `verify_harmonic_gauge_e8.py` `3x -I` bit-exact on writable repo (`0cbe9d9f2ab7895a`), `probe_bio_locomotion_opt.py --ablations-only` exact `det_sha256` match (`5555f50bd43b018b`), `probe_wild_evo_tournament.py --verify-bio-parity` `0.00e+00` diff, `check_submission_readiness.py` `PASS` on both repos (`0` errors, `0` weights).
  - **Why `NEEDS-FIX` (`10` Verified `P1`s Across `wc-opti` [`9`] and `wc-spec` [`1`]):**
    1. **`P1-1` (`wc-opti` — New Critical Probe-2 Bug):** `probe_fp4_cayley_bent4.py:555` writes `dk[t]` instead of `dk[s]`, collapsing `grad W_K` identically to `~1e-14` (`analytic=-1.759e-15` vs `FD=0.3959` reproduced live) — `W_K` never trains in any Probe-2 arm (`HUNT_LIVE_PROBES.md` §2.1).
    2. **`P1-2` (`wc-opti` — R1 `P1-1` Residual):** `verify_harmonic_gauge_e8.py:565` `shutil.copytree` preserves `0444` modes on read-only snapshots, crashing `--self-test` (`PermissionError`, `RC=1` reproduced live).
    3. **`P1-3` (`wc-opti` — R1 `P1-8`/`P1-11`/`P1-7`/`P1-5` Residual):** `GRAND_CONVERGENCE_DEC04_COMPENDIUM.md:28-44,117-142,173` retains `9` stale pre-R2 SHA-256 prefixes, unresolvable `scratch/` links, and pre-R2 `19 Lean` / `7615a810` / `20.6x` figures (`:34,127,133`).
    4. **`P1-4` (`wc-opti` — Unmatched `S5` Synergy Claim):** `GRAND_CONVERGENCE_FUSION.md:23,121` & `COMPENDIUM:171,176,178` claim `"4/4 PROVEN"` `2×2` synergies with Pair 2 `M-+ = N/A`, absent from `grand_convergence_fusion_results.json:7137-7180` (`synergy_2x2`), plus phantom `"4.3e-13"` / `"4.28e-13"` value.
    5. **`P1-5` (`wc-opti` — False `kn_df0` Bound):** `GRAND_CONVERGENCE_FUSION.md:24,152` states `Arm5 kn_df0 <= 5.1e-7`, whereas all 3 splits in `grand_fusion_law2b_rescue_results.json` exceed it (`5.543e-7`, `6.288e-7`, `5.960e-7`).
    6. **`P1-6` (`wc-opti` — Unevidenced Per-Seed `rot` Win Claim):** `INDEX.md:15`, `dec04_grand_convergence_s5/README.md:9`, `GRAND_CONVERGENCE_FUSION.md:22,151`, and `COMPENDIUM:19` claim `"5/5 on bent_4 O(d) drift"` (`20..24`), while `_aggregate_law2b_split` (`:2455-2467`) omits `rot` (`vals_rot`/`vs_s0_rot_wins` absent from `grand_fusion_law2b_rescue_results.json:503-572`).
    7. **`P1-7` (`wc-opti` — Stale Flora Param Count):** `FLORA_MYCO_CAVE.md:17,97,99` quotes `4,296` params (`3×`) vs actual `4,488` (`flora_myco_results.json:232`, `probe_flora_myco.py:651-652`).
    8. **`P1-8` (`wc-opti` — False Arena 1B `OpB` Parity Label):** `WILD_EVO_TOURNAMENT.md:110` labels Arena 1B `OpB_Purcell_Gauge` (`0.147572`) `"Exact parity (0.147572)"`, whereas shipped `bio_locomotion_opt_results.json:385-387` is `0.016040` (`lr=0.01`).
    9. **`P1-9` (`wc-opti` — Code-vs-Receipt Schema Desync):** `probe_wild_evo_tournament.py:1935` unconditionally emits `"bio_baseline_parity_max_diff"`, absent from shipped `wild_evo_tournament_results.json`.
    10. **`P1-10` (`wc-spec` — R1 `P1-5` Stale Docstring):** `probe_psychophysics_residual.py:1275-1276, 1286` (`run_module_5_nn_transfer_pilot` docstring) still asserts pre-remediation coupled `||x_i-x_j||^0.6` and `"beta=0.60 fixed from LANL!"`, contradicting executable code (`:1313-1316, 1406`) and JSON/reports.

---

## 1. Blinded Multi-Architecture Provenance & Snapshot Isolation

- **Snapshot Isolation:** Extracted all `97` changed/added Wave A files (`57` `wc-opti` + `40` `wc-spec`) directly from `git show` at pinned commit SHAs into `$HOME/.cache/aletheia-snaps/wave_a_r2_audit/snap/` (`0` `.git/`, `0` `.lake/`, `0` `__pycache__/`), locked read-only (`chmod -R a-w`) prior to launching external CLIs, and partitioned into `4` tracks (`T1..T4`) with `<=450L` slice guides.
- **Strict Prompt Blindness (`BLIND_CLEAN=1`):** Prompts `PROMPT_T1..T4.md` contained zero model/vendor/tier/CLI names (`0` banned regex hits) and zero `/home/` paths (`aletheia audit-check --safety-scan --include-host-hygiene` `PASS`, `0` findings).
- **3-Architecture External Verification (`12/12` runs `rc=0`, `0` Claude per `H4`, `0` Gemini, `$0` flat-rate CLI routing via `ext_worker_run.py --read-only`):**

| Track | External CLI / Model (`0` Claude) | Flags / Sandbox (`ext_worker_run.py --read-only`) | Prompt SHA-256 (`BLIND_CLEAN=1`) | Status / Elapsed / Homing | Log SHA-256 (Archived in `BLIND_AUDIT_WAVE_A_R2_CRITIQUES.md`) | Auditor Verdict (`P0\|P1\|P2`) |
|---|---|---|---|---|---|---|
| `T1` | `vibe` / `mistral-large-4-0` | `--thinking low --enabled-tools read_file --timeout 480` | `34b12e16fd34156f...` | `rc=0`, `461.6s`, `CONVERGING (0.11)` | `df315392de972596...` (`550,006 B`) | `PASS` (`0\|0\|1`) |
| `T1` | `hermes` / `tencent/hy4` | `HERMES_IGNORE_RULES=1 --timeout 900` | `34b12e16fd34156f...` | `rc=0`, `650.8s`, `CONVERGING (0.14)` | `6a8c18fa4dd630b3...` (`15,223 B`) | **`NEEDS-FIX`** (`0\|1\|2`) |
| `T1` | `qwen` / `qwen4-max` | `--approval-mode plan --safe-mode --timeout 1200` | `34b12e16fd34156f...` | `rc=0`, `805.9s`, `ORBITING (0.19)` | `0a0046a9f5a719dc...` (`340,347 B`) | **`NEEDS-FIX`** (`0\|1\|1`) |
| `T2` | `vibe` / `mistral-large-4-0` | `--thinking low --enabled-tools read_file --timeout 480` | `a9a640f261601709...` | `rc=0`, `276.2s`, `ORBITING (0.20)` | `0db906886d51f6ac...` (`589,032 B`) | `PASS` (`0\|0\|2`) |
| `T2` | `hermes` / `tencent/hy4` | `HERMES_IGNORE_RULES=1 --timeout 900` | `a9a640f261601709...` | `rc=0`, `731.0s`, `ORBITING (0.28)` | `a8f2e5de8968c2b2...` (`18,701 B`) | `PASS` (`0\|0\|5`) |
| `T2` | `qwen` / `qwen4-max` | `--approval-mode plan --safe-mode --timeout 1200` | `a9a640f261601709...` | `rc=0`, `960.8s`, `ORBITING (0.29)` | `3f31f7253fa36da2...` (`430,395 B`) | **`NEEDS-FIX`** (`0\|1\|7`) |
| `T3` | `vibe` / `mistral-large-4-0` | `--thinking low --enabled-tools read_file --timeout 480` | `1838a38a7a429065...` | `rc=0`, `222.0s`, `ORBITING (0.18)` | `5ab6b674975faf80...` (`647,492 B`) | `PASS` (`0\|0\|2`) |
| `T3` | `hermes` / `tencent/hy4` | `HERMES_IGNORE_RULES=1 --timeout 900` | `1838a38a7a429065...` | `rc=0`, `805.0s`, `ORBITING (0.19)` | `664a8244e23e7d9b...` (`20,129 B`) | **`NEEDS-FIX`** (`0\|1\|5`) |
| `T3` | `qwen` / `qwen4-max` | `--approval-mode plan --safe-mode --timeout 1200` | `1838a38a7a429065...` | `rc=0`, `672.6s`, `ORBITING (0.28)` | `b9e41d2eb7a89fe9...` (`332,230 B`) | **`NEEDS-FIX`** (`0\|5\|9`) |
| `T4` | `vibe` / `mistral-large-4-0` | `--thinking low --enabled-tools read_file --timeout 480` | `83edbfcb37f4b8e4...` | `rc=0`, `198.6s`, `ORBITING (0.16)` | `612f64377f3339cf...` (`482,422 B`) | `PASS` (`0\|0\|0`) |
| `T4` | `hermes` / `tencent/hy4` | `HERMES_IGNORE_RULES=1 --timeout 900` | `83edbfcb37f4b8e4...` | `rc=0`, `663.3s`, `CONVERGING (0.15)` | `a298ae2075bc30a5...` (`19,712 B`) | `PASS` (`0\|0\|6`) |
| `T4` | `qwen` / `qwen4-max` | `--approval-mode plan --safe-mode --timeout 1200` | `83edbfcb37f4b8e4...` | `rc=0`, `1028.7s`, `ORBITING (0.29)` | `3fc016d2ac0d884d...` (`391,073 B`) | **`NEEDS-FIX`** (`0\|3\|7`) |

Full raw extracted outputs are archived in `$HOME/Projects/expedition/scratch/BLIND_AUDIT_WAVE_A_R2_CRITIQUES.md` (`sha256: 26104c059095ed6a3215de32b5a605e7948a063d90a092fa9bbc1f0c5f0af0af`, `audit-check` clean).

---

## 2. Independent Deterministic Verification Receipts (CPU-Only)

### 2.1 Live Lean `4.36.0` Compilation, `#print axioms`, & `leanchecker --fresh` (Isolated Temp Copy, Cleaned Post-Run)

| Package / Script | Live `lake build` | `leanchecker --fresh` | Live `#print axioms` Profile (`0` `Classical.choice`, `0` `sorryAx`) | R5 Controls & Mode Gate |
|---|---|---|---|---|
| `wc-spec/.../sop12_zero_drop/verify_sop12_formal.py --live-lean --self-test` | **PASS (`rc=0`)** | `Sop12ZeroDrop` **`RC=0`** | **`11/11` literal `[]`** (`all_axioms_literal_empty=true`) | `16/16` R5 PASS; `--self-test-only --live-lean` fails closed (`rc=1`, `CONFLICTING_FLAGS`) |
| `wc-spec/.../law2b_transform_rescue/verify_law2b_formal.py --live-lean --self-test` | **PASS (`rc=0`)** | `Law2bTransformRescue` **`RC=0`** | **`11/11` literal `[]`** (`all_axioms_literal_empty=true`) | `17/17` R5 PASS; `--self-test-only --live-lean` fails closed (`rc=1`, `CONFLICTING_FLAGS`) |
| `wc-spec/.../dec04_inverse_psychophysics/verify_inverse_psychophysics.py --live-lean --self-test` | **PASS (`rc=0`)** | `QuasimetricHolonomy` **`RC=0`** | `25/25`: `1 []` + `1 [propext]` + `23 [propext, Quot.sound]` (`zero_classical_choice=true`) | `24/24` R5 PASS; `--self-test-only --live-lean` fails closed (`rc=1`, `CONFLICTING_FLAGS`); `6/6` empirical modules + Snitz buckets `(1,1)/(1,20)/(30,30)` verified |
| `wc-opti/lean` (`OptiEquiv` + `UniversalJerkConservation` + `VerifyUniversalJerkAxioms`) | **PASS (`rc=0`)** | `OptiEquiv` `RC=0`, `UniversalJerkConservation` `RC=0`, `VerifyUniversalJerkAxioms` `RC=0` | `8/8`: `1 []` (`c1Kink_jerk_pos`) + `7 [propext, Quot.sound]` | Isolated temp copy (`0` `.lake` in repo) |
| `wc-spec/.../universal_jerk_conservation` | **PASS (`rc=0`)** | `UniversalJerkConservation` `RC=0`, `VerifyAxioms` `RC=0` | `8/8`: `1 []` + `7 [propext, Quot.sound]` | Byte-identical to `wc-opti/lean/UniversalJerkConservation.lean` (`1eb06403...`) |

### 2.2 `3x -I` Parity (`-I -B`, `-I -O -B`, `-I -B -W error`), `audit-check`, `SHA256SUMS`, & Readiness

- **`3x -I` Execution (`CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1`, single-thread BLAS, `$HOME/.venvs/aletheia-gpu/bin/python3`):**
  - `wc-opti/experiments/dec04_detreduce_gate0/test_dec04_detreduce_gate0.py`: **PASS (`3/3` BIT-IDENTICAL)** (`1,028 B`, `sha256[:16] = 3e7dfa3852366e14`)
  - `wc-opti/experiments/dec04_grand_convergence_s5/verify_grand_convergence_s5.py --self-test`: **PASS (`3/3` BIT-IDENTICAL)** (`3,230 B`, `sha256[:16] = e48b0c25075ea409`, `9/9` JSONs, `4/4` `det_sha256`, `6/6` R5)
  - `wc-opti/experiments/dec04_harmonic_gauge_e8/verify_harmonic_gauge_e8.py` (without `--self-test` on RO snap): **PASS (`3/3` BIT-IDENTICAL)** (`1,601 B`, `sha256[:16] = cf959e20a5a27df4`); **`--self-test` on RO snap FAILS `RC=1` (`PermissionError`)** [`P1-2`]; **`--self-test` on writable repo: PASS (`3/3` BIT-IDENTICAL)** (`2,005 B`, `sha256[:16] = 0cbe9d9f2ab7895a`, `0` repo writes)
  - `wc-opti/experiments/dec04_halo_rlvr_apollo_tsd/verify_apollo_rl_dynamics.py`: **PASS (`3/3` BIT-IDENTICAL)** (`9,453 B`, `sha256[:16] = e403963046d278ac`)
  - `wc-spec/experiments/dec04_halo_rlvr_cure/verify_apollo_rl_dynamics.py`: **PASS (`3/3` BIT-IDENTICAL)** (`9,453 B`, `sha256[:16] = e403963046d278ac`)
  - `wc-spec/experiments/dec04_formal_governance_lean/sop12_zero_drop/verify_sop12_formal.py --self-test`: **PASS (`3/3` BIT-IDENTICAL)** (`1,975 B`, `sha256[:16] = 39d2695898982053`)
  - `wc-spec/experiments/dec04_formal_governance_lean/law2b_transform_rescue/verify_law2b_formal.py --self-test`: **PASS (`3/3` BIT-IDENTICAL)** (`2,161 B`, `sha256[:16] = b44b83d833e13566`)
  - `wc-spec/experiments/dec04_inverse_psychophysics/verify_inverse_psychophysics.py --self-test`: **PASS (`3/3` BIT-IDENTICAL)** (`2,184 B`, `sha256[:16] = 4b86b217779c7f8b`)
- **Additional Direct Runtime Checks (Isolated Temp / In-Memory):**
  - `probe_bio_locomotion_opt.py --ablations-only`: `rc=0`, `det_sha256 = 5555f50bd43b018be8764aa417734671d7285153f5d058015294c3e0544d9154`, **exact JSON match** (`gen == shipped`).
  - `probe_wild_evo_tournament.py --verify-bio-parity`: `rc=0`, `{"max_diffs": {"L1_Nesterov": 0.0, "L2_AdamW_wd0": 0.0, "L2_Nesterov": 0.0}, "parity_passed": true}`.
  - `probe_detreduce_gate0.py` & `probe_fp4_cayley_bent4.py` guards: `ceil_pow2`/`safe_radix_shift` reject `nan`/`inf`/`-inf` (`ValueError`), `safe_radix_shift(2**119, 1024)` raises `OverflowError` (`Q=-68 < -60`), `int64_tree_sum_checked` rejects `N=0` (`ValueError`), `int64_tree_sum_exact` rejects `2^63` overflow (`OverflowError`), `fp32_ulp_diff(-0.0, +0.0) == 0` / `(-1.0, -1.0) == 0` / `(-1.0, 1.0) == 2130706432`.
  - `probe_l20_wm_dnu.py` default missing input: fails closed (`rc=1`, `FileNotFoundError`).
  - **Live Exploit Reproductions:** (a) `probe_fp4_cayley_bent4.py:forward_backward_sample` `max|grad W_K| = 2.926e-14` vs `max|grad W_Q| = 21.75`, `analytic W_K[0][0] = -1.759e-15` vs central-FD `0.3959` (`P1-1`); (b) Lean `4.36.0` accepts `s!\n"ok {let x : Nat := sorry; x}"` (`rc=0`) and `s! /- c -/ "ok {sorry}"`, bypassing `audit_lean_source` in static mode across all `3` Lean verifiers (`P2-1`).
- **`aletheia audit-check --safety-scan --include-host-hygiene` (`+ --lean-audit` + `--allow-project-import`):** **`13/13` snapshot targets `PASS`** (`rc=0`, `0` safety/leak/bare-assert/path/lean findings).
- **Manifest, Strict JSON, & Repo Hygiene:** `7/7` `SHA256SUMS` **`100% OK`** (`9/9`, `26/26`, `4/4`, `10/10`, `16/16`, `10/10`, `10/10`); `18/18` JSON files strict RFC-8259 clean (`parse_constant` + `object_pairs_hook` + `-0.0` scan: `0` defects); `check_submission_readiness.py` **`PASS`** (`wc-opti`: `331` files, `12,457,819 B`, `errors=0`; `wc-spec`: `334` files, `52,971,284 B`, `weights_in_git=0`, `errors=0`); `0` `__pycache__` / `0` `.lake/` / `0` symlinks in both repos.

---

## 3. R1 Finding-by-Finding Closure Matrix (`2/2` P0 + `11/11` P1)

| R1 ID | Repo | R2 Status | Verified Evidence & Residual Gap (if any) |
|---|---|---|---|
| `P0-1` | `wc-spec` | **CLOSED** | `--live-lean --self-test` executes BOTH self-test and isolated live `verify_study(..., live_lean=True)` across all 3 Lean verifiers (`leanchecker --fresh RC=0`). |
| `P0-2` | `wc-opti` | **CLOSED** *(algorithmic/holdout)* | `select_primary_winner_zero_peek(primary_0_4)` locks `3_InitPrePTQ_KN_lr008` (`0.5844x`), evaluates once on fresh blind `20..24` (`0.4917x`, `2.03x` vs `S0`), honestly attributes `SharedMoE` vs `PostTrain-KN`. *(Doc/receipt residuals logged separately as `P1-4..P1-6`, `P2-9`.)* |
| `P1-1` | Both | **PARTIAL** | `verify_grand_convergence_s5.py`, `verify_sop12_formal.py`, `verify_law2b_formal.py`, `verify_inverse_psychophysics.py` closed; `verify_harmonic_gauge_e8.py:565` crashes on `0444` snapshots (`P1-2`). |
| `P1-2` | `wc-opti` | **CLOSED** | `test_dec04_detreduce_gate0.py` calls live `gate0.run_test1_batch_amax_leak([0])`, tests `B in {1,2,8}` batch Fix A + Split-K/20-perm/`MUFU.EX2` `0`-ULP + R5 negative controls. |
| `P1-3` | `wc-opti` | **CLOSED** | `probe_detreduce_gate0.py` (`math.isfinite`, `N>0`, `q_safe < -60` `OverflowError`) + `probe_fp4_cayley_bent4.py` (`int64` overflow + `fp32_ulp_diff` sign fix) verified live. |
| `P1-4` | `wc-opti` | **CLOSED** | `probe_l20_wm_dnu.py` uses `--input-dir` / `L20_INPUT_DIR` / script dir (`FileNotFoundError`), `test_dec04_detreduce_gate0.py` scans `.py/.md/.json` needles. |
| `P1-5` | `wc-spec` | **PARTIAL** | Executable code, JSON, and reports decoupled (`log1p`+`tanh`+damped rank-4 curl, `beta=0.55`, all baselines), **but** `probe_psychophysics_residual.py:1275-1276, 1286` docstring retains `^0.6` and `beta=0.60 fixed from LANL!` (`P1-10`). |
| `P1-6` | `wc-spec` | **CLOSED** | Snitz `(1,1)=38.44/(1,20)=24.88/(30,30)=54.74` buckets computed from raw data; Wilson-Hilferty `z_chi2` + `chi2.logsf`; portable `--data-dir`/`PSYCHOPHYSICS_DATA_DIR`/`./data` + SHA-256 + `O_NOFOLLOW`; `N=150/100` & `D_wish[T][V]=0.03` documented. |
| `P1-7` | Both | **CLOSED** *(except `COMPENDIUM`)* | `INVERSE_PSYCHOPHYSICS_EXPEDITION.md`, both `README.md`s, and `wc-spec/experiments/INDEX.md` synced to `18+7=25` / `48+7=55` / `373` LOC / `888410dc`; `COMPENDIUM:34,127,133` still stale (`P1-3`). |
| `P1-8` | `wc-opti` | **PARTIAL** | All 6 experiment reports + `7/7` `SHA256SUMS` match; `COMPENDIUM` (`9` SHA prefixes) & `FLORA_MYCO_CAVE` param count / `WILD` parity schema desynced (`P1-3`, `P1-7`, `P1-9`). |
| `P1-9` | `wc-opti` | **PARTIAL** | `--ablations-only` reproduces `bio_locomotion_ablations_results.json` (`det_sha256` `5555f50b...`), `--verify-bio-parity` passes `0.00e+00`, **but** `WILD_EVO_TOURNAMENT.md:110` (`OpB`) falsely claims `"Exact parity"` (`P1-8`) and `wild_evo_tournament_results.json` lacks `bio_baseline_parity_max_diff` (`P1-9`). |
| `P1-10` | `wc-opti` | **CLOSED** | `JERK_ANISO_PROBE.md` reclassifies `0..4` as `EXPLORATORY / DEV` and restricts confirmatory `PASS` to `10..14`. |
| `P1-11` | Both | **PARTIAL** | `M4-Lite` spec-only & Gate-0 `CPU-ORACLE PASS` qualified; `file://$HOME` links removed from reports, **but** `COMPENDIUM:28-43,173` retains `scratch/` paths (`P1-3`) and `PORTALS_DEC04_SYNTHESIS.md` omits spec-only mention (`P2-3`). |

---

## 4. Verified R2 Audit Findings (`P0: 0 | P1: 10 | P2: 10`)

### `[P0]` Critical Blockers (`0`)
None (`0`). Both R1 `P0` defects are closed.

### `[P1]` Blocking Defects (`10`)

1. **`P1-1` (`wc-opti`, New Code Bug) — Attention Key Gradient `W_K` Identically Zero in `probe_fp4_cayley_bent4.py`:**
   - **Location:** `wc-opti/experiments/dec04_detreduce_gate0/probe_fp4_cayley_bent4.py:555`; `HUNT_LIVE_PROBES.md` §2.1 (`Tables 2A/2B`).
   - **Verified Evidence:** Inside `forward_backward_sample` (`:551-555`), `dk[t][c0 + j] += dl * q_all[t][c0 + j]` writes to query index `t` instead of key index `s`. Because softmax Jacobian weights sum to zero (`∑_s p[s] * (dp[s] - p_dot_dp) == 0`), `dk` cancels to FP roundoff. Host-reproduced live: `max|grad W_K| = 2.926e-14` vs `max|grad W_Q| = 21.75`, `analytic W_K[0][0] = -1.759e-15` vs central-FD `0.3959` (`W_K` never trains in any Probe-2 arm). *(Caught by `qwen` T2.)*
   - **Remediation:** Fix `:555` to `dk[s][c0 + j] += dl * q_all[t][c0 + j]`, add central-FD gradient check (`rel_err < 1e-6`) for all 6 matrices, regenerate Probe-2 results and `HUNT_LIVE_PROBES.md` §2.1, re-pin `SHA256SUMS`.

2. **`P1-2` (`wc-opti`, R1 `P1-1` Residual) — `verify_harmonic_gauge_e8.py --self-test` Crashes on Read-Only Snapshots:**
   - **Location:** `wc-opti/experiments/dec04_harmonic_gauge_e8/verify_harmonic_gauge_e8.py:565, 571-610`.
   - **Verified Evidence:** `shutil.copytree(source_root, tmp_root, ...)` preserves `0444` file modes on read-only snapshots, causing all `7` R5 tamper `.write_text(...)` calls to crash with `PermissionError` (`RC=1` reproduced directly on snapshot). *(Caught by `hermes` T3, `qwen` T3, `vibe` T3, and host run.)*
   - **Remediation:** Pass `copy_function=shutil.copy` or `os.chmod` temp copies writable after `copytree`.

3. **`P1-3` (`wc-opti`, R1 `P1-8`/`P1-11`/`P1-7`/`P1-5` Residual) — `GRAND_CONVERGENCE_DEC04_COMPENDIUM.md` Carries 9 Stale SHA-256s, Unresolvable `scratch/` Paths, & Pre-R2 Metrics:**
   - **Location:** `wc-opti/experiments/dec04_grand_convergence_s5/GRAND_CONVERGENCE_DEC04_COMPENDIUM.md:28-44, 117-142, 173` (plus `:34, 127, 133`).
   - **Verified Evidence:** Retains `9` stale pre-R2 SHA-256 prefixes vs `SHA256SUMS` (`BEAUTY_MOL_NET_PROBE.md` `7983dd51` vs `d5374538`, `HARMONIC_GAUGE_PROBE.md` `51ce0978` vs `11b4d52d`, `WILD_EVO_TOURNAMENT.md` `26f68695` vs `7ba52a6c`, `BIO_LOCOMOTION_CAVE.md` `83e8783d` vs `c5c0a401`, `DAD_CIVIL_EVO_TOURNAMENT.md` `72be4f15` vs `d2b17454`, `JERK_ANISO_PROBE.md` `410de16c` vs `6557b509`, `UNIVERSAL_JERK_PROBE.md` `4513d232` vs `40eed98a`, `FLORA_MYCO_CAVE.md` `29121d1f` vs `a9c3b20a`, `GRAND_CONVERGENCE_FUSION.md` `43a6232d` vs `fbd695e5`) and unresolvable `scratch/...` paths; `:34, 127, 133` also cite stale `19` Lean theorems / `sha256: 7615a810` / `20.6x`. *(Caught by `qwen` T3 + host inspection.)*
   - **Remediation:** Sync all digests, paths, and §3.1 psychophysics numbers to shipped R2 artifacts, and assert compendium digest parity in `verify_grand_convergence_s5.py`.

4. **`P1-4` (`wc-opti`) — `"4/4 PROVEN"` `2×2` Synergies with `M-+ = N/A` & Unmatched `4.3e-13`/`4.28e-13`:**
   - **Location:** `wc-opti/experiments/dec04_grand_convergence_s5/GRAND_CONVERGENCE_FUSION.md:23, 121`; `GRAND_CONVERGENCE_DEC04_COMPENDIUM.md:171, 176, 178`; `grand_convergence_fusion_results.json:7137-7180`.
   - **Verified Evidence:** `synergy_2x2` contains `6` entries covering only Pairs `1, 3, 4` (no Pair 2); Pair 2 (`bent_4 Gauge × Coupled_BioEnsemble`) has `M-+ = N/A` (making `Δ_syn` undefined) and cites `"4.3e-13"` / `"4.28e-13"` absent from any S5 JSON (`Arm5` primary = `5.6237e-13`, `Arm5` `10..14` = `2.9432e-13`, `Arm4` primary = `2.2997e-13`). *(Caught by `qwen` T3.)*
   - **Remediation:** Relabel as `3/3 proven 2×2 + 1 two-arm gauge comparison`, report `M++ - M+-` explicitly, and cite exact `5.62e-13`.

5. **`P1-5` (`wc-opti`) — False Bound `kn_df0 <= 5.1e-7` for `PostTrain-KN` (`Arm5`):**
   - **Location:** `wc-opti/experiments/dec04_grand_convergence_s5/GRAND_CONVERGENCE_FUSION.md:24, 152` vs `grand_fusion_law2b_rescue_results.json:292, 650, 1670`.
   - **Verified Evidence:** Both lines assert `kn_df0 <= 5.1e-7`, whereas `5_PostTrainPrePTQ_KN_lr008.kn_df0` is `5.543e-07` (`0..4`), `6.288e-07` (`10..14`), and `5.960e-07` (`20..24`) — all exceeding `5.1e-7` while unchecked by `verify_grand_convergence_s5.py`. *(Caught by `qwen` T3.)*
   - **Remediation:** Update to `<= 6.3e-7` (or `< 1e-6`) and enforce `kn_df0 < 1e-6` in the verifier.

6. **`P1-6` (`wc-opti`) — `"5/5 on bent_4 O(d) drift"` (`20..24`) Has No Per-Seed Receipt Support:**
   - **Location:** `wc-opti/experiments/INDEX.md:15`; `dec04_grand_convergence_s5/README.md:9`; `GRAND_CONVERGENCE_FUSION.md:22, 151`; `COMPENDIUM:19` vs `probe_grand_convergence_fusion.py:2455-2467` & `grand_fusion_law2b_rescue_results.json:503-572`.
   - **Verified Evidence:** `_aggregate_law2b_split` collects `vals_*` and `vs_s0_*_wins` only for `macro`, `rare`, `t400`, `cat5`, `ptq4`, `spk` — omitting `rot`; `3_InitPrePTQ_KN_lr008` in `fresh_blind_20_24` stores only the mean `rot = 7.682e-13`. *(Caught by `qwen` T3.)*
   - **Remediation:** Add `rot` to `_aggregate_law2b_split`, regenerate `grand_fusion_law2b_rescue_results.json`, and assert `vs_s0_rot_wins == 5` (or cite mean `7.68e-13` vs `0.6426` only).

7. **`P1-7` (`wc-opti`) — `FLORA_MYCO_CAVE.md` Quotes `4,296` Params (`3×`) vs Shipped `4,488`:**
   - **Location:** `wc-opti/experiments/dec04_grand_convergence_s5/FLORA_MYCO_CAVE.md:17, 97, 99` vs `flora_myco_results.json:232` & `probe_flora_myco.py:651-652`.
   - **Verified Evidence:** Report states `"4,296 params"` 3 times, whereas `flora_myco_results.json:232` logs `"matched_params": 4488` (`200 + 8 * 536 = 4,488`) and `verify_grand_convergence_s5.py` never checks `matched_params`. *(Caught by `qwen` T4.)*
   - **Remediation:** Correct `FLORA_MYCO_CAVE.md:17,97,99` to `4,488` and assert `matched_params == 4488` in `verify_grand_convergence_s5.py`.

8. **`P1-8` (`wc-opti`, R1 `P1-9` Residual) — `WILD_EVO_TOURNAMENT.md:110` Falsely Claims `"Exact parity"` for Arena 1B `OpB`:**
   - **Location:** `wc-opti/experiments/dec04_grand_convergence_s5/WILD_EVO_TOURNAMENT.md:110` vs `bio_locomotion_opt_results.json:385-387`.
   - **Verified Evidence:** Row `PI OpB_Purcell_Gauge` (`lr=0.300`, `0.147572`) states `"Exact parity (0.147572)"`, whereas shipped `bio_locomotion_opt_results.json` L2 `OpB_Purcell_Gauge` is `0.016040` (`lr=0.01`) — missing the `"Pre-steelman snapshot"` scoping applied to `:93, 94, 99, 108`. *(Caught by `qwen` T4.)*
   - **Remediation:** Relabel `:110` to `"Pre-steelman snapshot (post-steelman bio_locomotion: 0.016040, lr=0.01)"`.

9. **`P1-9` (`wc-opti`, R1 `P1-9` Residual) — `wild_evo_tournament_results.json` Schema Desync vs Pinned `probe_wild_evo_tournament.py`:**
   - **Location:** `wc-opti/experiments/dec04_grand_convergence_s5/probe_wild_evo_tournament.py:1935` vs `wild_evo_tournament_results.json:2092-2102`.
   - **Verified Evidence:** Pinned `probe_wild_evo_tournament.py` (`627594fe...`) unconditionally writes `"bio_baseline_parity_max_diff": baseline_parity` in `main()`, absent from shipped `wild_evo_tournament_results.json` (`23d5ae56...`) because the JSON was not regenerated after adding the parity field. *(Caught by `hermes` T4 & `qwen` T4.)*
   - **Remediation:** Regenerate `wild_evo_tournament_results.json` (and update report/SHA256SUMS) or move parity emission strictly to `--verify-bio-parity`; assert field presence in verifier.

10. **`P1-10` (`wc-spec`, R1 `P1-5` Residual) — Stale `beta=0.60` & Coupled-Generator Docstring in `probe_psychophysics_residual.py`:**
    - **Location:** `wc-spec/experiments/dec04_inverse_psychophysics/probe_psychophysics_residual.py:1275-1276, 1286`.
    - **Verified Evidence:** Function docstring of `run_module_5_nn_transfer_pilot` still reads `y_ij = -||x_i - x_j||^0.6 + ...` and `beta=0.60 fixed from LANL!`, directly contradicting executable code (`:1313-1316, 1406`: `log1p/tanh/rank4`, `beta = 0.55`) and JSON/reports. *(Caught by `hermes` T1, `qwen` T1, and `vibe` T1.)*
    - **Remediation:** Update `:1275-1286` docstring to decoupled `log1p`/`tanh`/`rank4` and `beta=0.55`, and re-pin `SHA256SUMS`.

---

### `[P2]` Minor / Non-Blocking Hardening (`10`)

1. **`P2-1` (`wc-spec` — Live-Reproduced Static Lexer Edge):** `verify_sop12_formal.py:359`, `verify_law2b_formal.py:366`, `verify_inverse_psychophysics.py:341` only skip `" \t"` between `ident!` and `"`, whereas Lean `4.36.0` accepts `s!\n"ok {sorry}"` (`rc=0`) and `s! /- c -/ "ok {sorry}"`, bypassing static `audit_lean_source` (live `--live-lean` `#print axioms` catches `sorryAx`). *(Caught by `qwen` T1; host-reproduced.)*
2. **`P2-2` (`wc-spec`):** Lean R5 self-tests (`16/17/24`) omit explicit controls for several banned tokens (`admit`, `native_decide`, `Grind.BVDecide`, `@[...]`, `;`, `«»`, `(True : Prop)`); `verify_inverse_psychophysics.py:1069,1085` retains unused `skip_sha256sums: bool = False`, and `--self-test-only` omits `verification_scope`. *(Caught by `hermes` T1.)*
3. **`P2-3` (`wc-spec`):** `HALO_DEC13_RLVR_CURE_SPEC.md:14` still prints `Q_safe = clamp(..., -60, 52)` instead of fail-closed `OverflowError` for `q_safe < -60` (`probe_detreduce_gate0.py:255-259`); `PORTALS_DEC04_SYNTHESIS.md` omits any `M4-Lite` mention. *(Caught by `hermes` T2 & `qwen` T2.)*
4. **`P2-4` (`wc-opti` & `wc-spec`):** `PORTAL_APOLLO_RL_DYNAMICS_EXCAVATION.md:26` in both repos pairs `0.1651->0.0032` with `-99.3% vs Raw GARL` instead of `-98.06%` (`A3->A4`, vs `-99.33%` hack+bloat `0.7786->0.0052`); `verify_apollo_rl_dynamics.py:10,13` docstring cites `"all 4"` Appendix B models (`6` blocks) and unimplemented `k_3` reverse-KL derivative + stale `:906-910` (`d_hid=4` vs `8`), unused `:867` `vals`, and `wc-spec:632` dead `sigma_tok = 0.015`. *(Caught by `vibe` T2, `hermes` T2, `qwen` T2.)*
5. **`P2-5` (`wc-opti`):** `probe_detreduce_gate0.py:272,295-299` `int64_tree_sum_checked` uses float64 `np.sum(np.abs(scaled)) >= float(_INT64_MAX)` (safe on `safe_radix_shift`'s `2^62` path, inexact near `2^63`) + `:389-398` dead first `logits_ref` block + `:112` `-0.0 -> +0.0` in E2M1; `test_dec04_detreduce_gate0.py` tests `Q=-60/-63` but not exact `Q=-61`, `-0.0`, or denormal inputs; `probe_l20_wm_dnu.py:868 vs 884` prints `<= 1e-12` while enforcing `<= 1e-11` (`results_raw` only). *(Caught by `hermes` T2 & `qwen` T2.)*
6. **`P2-6` (`wc-opti` & `wc-spec`):** `PORTAL_SELENITE_QWEN4_EXCAVATION.md:245-246` (both copies), `dec04_detreduce_gate0/README.md:10`, and `COMPENDIUM:43,67,188,219` mislabel decimal GB / mixed units as GiB (`19.70 GB = 18.34 GiB`, `31.96 GB = 29.77 GiB`, not `19.71 GiB` / `31.72 GiB`). *(Caught by `qwen` T2.)*
7. **`P2-7` (`wc-opti`):** JSON serialization hardening gaps: `probe_universal_jerk.py:1477` lacks `allow_nan=False` and `-0.0 -> 0.0`; `probe_harmonic_gauge_fix.py:1709-1713` converts non-finite to `None` instead of raising (verifier skips `None` without validating `diverged == 1.0`); `probe_jerk_aniso_opt.py:1441-1448`, `probe_dad_civil_evo.py:1768`, `probe_flora_myco.py:2029`, and `probe_wild_evo_tournament.py:1944` lack `-0.0 -> 0.0` normalization (all shipped JSONs verified clean). *(Caught by `vibe` T3, `hermes` T3/T4, `qwen` T3/T4.)*
8. **`P2-8` (`wc-opti`):** Verifier hardening gaps: `verify_grand_convergence_s5.py` lacks duplicate-key rejection, `is_symlink()` / full-directory coverage check in `verify_sha256sums`, full 7-needle scan on `.json` (`:131-135`), returns literal `0.0` for `wild_bio_baseline_parity_max_diff` (`:347`), and omits `flora` `matched_params` / `jerk` blind gate checks; `verify_harmonic_gauge_e8.py:22` docstring says `"6"` R5 controls vs `7` implemented (`:551-559`). *(Caught by `hermes` T3/T4, `qwen` T3/T4.)*
9. **`P2-9` (`wc-opti`):** `S5` / `E8` doc precision nits: `INDEX.md:15` omits `20..24` clean-Macro caveat (`S0 0.1482` vs `Arm3 0.1573`, `NoKN/Arm5 0.1508`) and `COMPENDIUM:19` omits `NoKN/Arm5 0.1508`; `GRAND_CONVERGENCE_FUSION.md:151` & `README.md:9` omit `Arm1 0.4856` & `Arm4 0.4904` beating `Arm3 0.4917` on `20..24` (present in Table 4A), `:70` cites nonexistent `"Table 4B"` (`Table 4A`), `:151` rounds `8.3645e11` to `8.37e11`; `dec04_grand_convergence_s5/README.md:6-7` places `0.521x` (`20..24`) under `grand_convergence_fusion_results.json` instead of `grand_fusion_law2b_rescue_results.json`; `dec04_harmonic_gauge_e8/README.md:3` still says `[PRE-AUDIT / TEAM-OPEN]`; `UNIVERSAL_JERK_PROBE.md:7` omits `p_min = 0.0625 > 0.05` disclosure; `probe_grand_convergence_fusion.py:1978,2473` `1e-4` spike-jump GMean floor undocumented in `.md`. *(Caught by `hermes` T3 & `qwen` T3.)*
10. **`P2-10` (`wc-opti`):** 4-Kingdom doc/code nits: relative off-manifest `scratch/INTERPOSE_*.json` provenance refs in `BIO_LOCOMOTION_CAVE.md:64`, `DAD_CIVIL_EVO_TOURNAMENT.md:45`, `FLORA_MYCO_CAVE.md:60`, `WILD_EVO_TOURNAMENT.md:67`; `FLORA_MYCO_CAVE.md:42,51` `+9.16%` base inversion (`+10.08%`) & `:7` `158.1 s` vs `157.923 s`; `WILD_EVO_TOURNAMENT.md:31,205` exact `sqrt(T)` claim (empirical exponent `~0.60`) & `probe_wild_evo_tournament.py:1929` fail-open if bio JSON absent; `BIO_LOCOMOTION_CAVE.md:91` & `probe_bio_locomotion_opt.py:1068` `"5-decade"` vs `3.52–4.48` decades; `jerk_aniso_opt_results.json:3646-3679` dev `kill_gates` lacks `"split": "exploratory_dev"` tag. *(Caught by `hermes` T4 & `qwen` T4.)*

---

## 5. Full Audited Target SHA-256 Manifest (`97` Files)

| File (`Foundation-0/wc-opti@b13265b3` & `Foundation-0/wc-spec@99f48450`) | Lines | Bytes | SHA-256 |
|---|---:|---:|---|
| `wc-opti/experiments/INDEX.md` | 15 | 9,700 | `7d687723c7e4557f351b57703212549671ea6ab5920a4ddd161a0709a747b174` |
| `wc-opti/experiments/dec04_detreduce_gate0/HUNT_LIVE_PROBES.md` | 179 | 25,127 | `a05ea34d87b3c2a74f8664a828f20ba6eeb3aef8747dc12b5e3cc0b52f9f8409` |
| `wc-opti/experiments/dec04_detreduce_gate0/NEO_LAB_ACQUISITION_MASTERPLAN.md` | 127 | 25,485 | `4d5c28eb51d6bf4867d5cc3097203527fc28f8a3511fa9c2076209097d7e0a54` |
| `wc-opti/experiments/dec04_detreduce_gate0/PORTAL_SELENITE_QWEN4_EXCAVATION.md` | 283 | 48,239 | `e6b98279cd55518bc15a62a3eaebc574e07ca5ceb76748a1791f5c2b83bfc5be` |
| `wc-opti/experiments/dec04_detreduce_gate0/README.md` | 20 | 3,171 | `927330783aa00116de9a13ad62f07ee1e2d8efef221e5c49ad29a16e4e566136` |
| `wc-opti/experiments/dec04_detreduce_gate0/SHA256SUMS` | 9 | 824 | `e061cfa8ff775dd261d86e80d12373e0fea3b3c66552a0024d25e67f83d583ea` |
| `wc-opti/experiments/dec04_detreduce_gate0/detreduce_gate0_results.json` | 501 | 17,099 | `62a4c7216e94b939bd9b6286d05fe0291e43b5ae357c9f38c16e17441d3c08b5` |
| `wc-opti/experiments/dec04_detreduce_gate0/probe_detreduce_gate0.py` | 1081 | 53,305 | `358cd8de0b9229fe50cd00afbf292c61ec962224375ce32702b640711ea84d29` |
| `wc-opti/experiments/dec04_detreduce_gate0/probe_fp4_cayley_bent4.py` | 1166 | 46,915 | `8900fc136887b72ffff5ee12b267036c84680d2accc4718655271e87595c2ee4` |
| `wc-opti/experiments/dec04_detreduce_gate0/probe_l20_wm_dnu.py` | 900 | 36,634 | `31a6e6792cdbaeaee2499158a3bba730c26eb14f4c7989914b4a07670cab80c5` |
| `wc-opti/experiments/dec04_detreduce_gate0/test_dec04_detreduce_gate0.py` | 561 | 29,399 | `749820ff5ddf1c0335b30f377028450849dd44a0e56ee37eed80203ca3eba759` |
| `wc-opti/experiments/dec04_grand_convergence_s5/BIO_LOCOMOTION_CAVE.md` | 238 | 45,340 | `c5c0a401befa9b4d26fd96e2b0ab95b77be0f8e2388c839a7a14c2e0aac13f00` |
| `wc-opti/experiments/dec04_grand_convergence_s5/DAD_CIVIL_EVO_TOURNAMENT.md` | 222 | 41,060 | `d2b1745438908320a18feb4acf3e4ffa85b23bd2392cfc07b1ba26cedcfb4fc7` |
| `wc-opti/experiments/dec04_grand_convergence_s5/FLORA_MYCO_CAVE.md` | 194 | 44,802 | `a9c3b20aa4e2a527dc8962a387815026a01427e71355b39084e1ae7f245783c4` |
| `wc-opti/experiments/dec04_grand_convergence_s5/GRAND_CONVERGENCE_DEC04_COMPENDIUM.md` | 242 | 68,814 | `2a26689087fd50115c998bbe1f8a9b9e31b61e3943a21979263a2f2803e9f9f9` |
| `wc-opti/experiments/dec04_grand_convergence_s5/GRAND_CONVERGENCE_FUSION.md` | 223 | 42,960 | `fbd695e56ceea091d7573fc8e5dd5487600c799b9b2a6623690379199d92a00a` |
| `wc-opti/experiments/dec04_grand_convergence_s5/JERK_ANISO_PROBE.md` | 187 | 30,664 | `6557b50949705549dd78fb5deb906493a7cb5caee388422b9569d184b2cf1679` |
| `wc-opti/experiments/dec04_grand_convergence_s5/README.md` | 25 | 4,378 | `bc63652821e55dba50771a558297e3b7f1266f216712210dad2a8804263a0236` |
| `wc-opti/experiments/dec04_grand_convergence_s5/SHA256SUMS` | 26 | 2,435 | `b787ec70512593a01a440cfa3157e33de24639a68ee336ecea49463aab23117e` |
| `wc-opti/experiments/dec04_grand_convergence_s5/UNIVERSAL_JERK_PROBE.md` | 229 | 33,907 | `40eed98abc38e49b3a340adc7b1b6b10d297d808e147aa643cc15e6b176b2b94` |
| `wc-opti/experiments/dec04_grand_convergence_s5/WILD_EVO_TOURNAMENT.md` | 254 | 36,941 | `7ba52a6ca5038138a6b5adf4a3f51c35a7c9fa367ccff56fb818e7457eae70ba` |
| `wc-opti/experiments/dec04_grand_convergence_s5/bio_locomotion_ablations_results.json` | 391 | 11,235 | `f45bcdd8b98b4675e73f1cf29b74a103db7143e719660536561ff40d6d5ed2fe` |
| `wc-opti/experiments/dec04_grand_convergence_s5/bio_locomotion_opt_results.json` | 1320 | 42,784 | `9b7d2da3acf0602e02da38b0ee5d30bb8de13d808cf5fa50746ea666712f25e3` |
| `wc-opti/experiments/dec04_grand_convergence_s5/dad_civil_evo_results.json` | 2534 | 74,634 | `e8b5a8422e0c22d25503fba1561c41e3a55a52a77039a54c4597f57f7d3aa780` |
| `wc-opti/experiments/dec04_grand_convergence_s5/flora_myco_results.json` | 2087 | 47,115 | `907bbde8255c037797aeacfbfce05d66178fe6437d2e50ccd9b62a3c1d8825f1` |
| `wc-opti/experiments/dec04_grand_convergence_s5/grand_convergence_fusion_results.json` | 7182 | 178,479 | `b1a802bd30616473507c47b678142aef276a38e20627c575298a4c51cedb92df` |
| `wc-opti/experiments/dec04_grand_convergence_s5/grand_fusion_law2b_rescue_results.json` | 1755 | 47,353 | `2d37e61ba3ba928dcaf301d71f73cb3b62c03faa25621d148950629d9c375f2b` |
| `wc-opti/experiments/dec04_grand_convergence_s5/jerk_aniso_opt_results.json` | 3684 | 121,989 | `3c16d7c45a8b7809c2a11fb35444ac07734e1ec184f506c1c504ebeb4574dc19` |
| `wc-opti/experiments/dec04_grand_convergence_s5/probe_bio_locomotion_opt.py` | 1403 | 61,406 | `57ad3b41175fab7b07ec40129e0ca8c61a1627de7ef99d315ce121350d448b42` |
| `wc-opti/experiments/dec04_grand_convergence_s5/probe_dad_civil_evo.py` | 1773 | 78,067 | `d75f659bf1e561b466cda87f9c97ab7412f811e54a424d1bbc314bac5ff9b51e` |
| `wc-opti/experiments/dec04_grand_convergence_s5/probe_flora_myco.py` | 2050 | 101,967 | `5970ebcf57fd2d0680c0aa953d907f5975a9a94a437113527fba3fc8132d7050` |
| `wc-opti/experiments/dec04_grand_convergence_s5/probe_grand_convergence_fusion.py` | 2640 | 118,036 | `b39e7d22a9185efed3ecd3d1ba51d01f1d2c3008d7eedeaebb31905ee06549d9` |
| `wc-opti/experiments/dec04_grand_convergence_s5/probe_jerk_aniso_opt.py` | 1933 | 84,137 | `dde5491dcf7e517192198318798074487f3c1e23ed8ad6fbbed49756aa2dbb96` |
| `wc-opti/experiments/dec04_grand_convergence_s5/probe_universal_jerk.py` | 1483 | 61,591 | `e0689e383c8e10cc4b8a0d563184ca3657e9e1720aafe591c4ce6d0d46e43cd3` |
| `wc-opti/experiments/dec04_grand_convergence_s5/probe_wild_evo_tournament.py` | 1952 | 84,616 | `627594fee1c1c89bd147e19262916c5d51db5243e07bcf006040e8b6bd8c178e` |
| `wc-opti/experiments/dec04_grand_convergence_s5/universal_jerk_probe_results.json` | 7858 | 249,291 | `d56153af950d62fd3d9254f0db420a3e3bee8886e9779268ede91e03f0828224` |
| `wc-opti/experiments/dec04_grand_convergence_s5/verify_grand_convergence_s5.py` | 440 | 24,238 | `432362fbd12aadc978777b4c0784fce53f27d8714efe219557544d9f1f42d9dc` |
| `wc-opti/experiments/dec04_grand_convergence_s5/wild_evo_tournament_results.json` | 2102 | 62,867 | `23d5ae560859b2e6739e35ebe4db3b2c88b625a18f05e9ea28f4aed52b8305f8` |
| `wc-opti/experiments/dec04_halo_rlvr_apollo_tsd/PORTAL_APOLLO_RL_DYNAMICS_EXCAVATION.md` | 222 | 42,740 | `5c6eab7362aba9fcc25c4007c125282d125f56683be1b6553a61665f9e3554fd` |
| `wc-opti/experiments/dec04_halo_rlvr_apollo_tsd/PORTAL_COMMIT_TINKLING_EXCAVATION.md` | 188 | 41,806 | `a57f67cc9640cff2111884b332276525129aedca6ddd8c4293790ff514869fbd` |
| `wc-opti/experiments/dec04_halo_rlvr_apollo_tsd/README.md` | 21 | 2,831 | `817860a353be871da4d473e760a54a3938ae19f3cc93a3b512f1eeea6132fbcb` |
| `wc-opti/experiments/dec04_halo_rlvr_apollo_tsd/SHA256SUMS` | 4 | 380 | `d9dbf6b8fbb1a029cb0da3365415e29373498686b4c8499e82b4306bed88da8c` |
| `wc-opti/experiments/dec04_halo_rlvr_apollo_tsd/verify_apollo_rl_dynamics.py` | 1200 | 59,956 | `cc7f73157ddf59ab3f50d071f7a2b516df89710b04ee62a12054e158f2b96569` |
| `wc-opti/experiments/dec04_harmonic_gauge_e8/BEAUTY_MOL_NET_PROBE.md` | 157 | 28,025 | `d53745381ad1d9c0af3cd2e24a17ae9b4968fb5f3118c3ddf44b12d983fc3f4d` |
| `wc-opti/experiments/dec04_harmonic_gauge_e8/HARMONIC_GAUGE_PROBE.md` | 204 | 29,714 | `11b4d52de7205c14d713ac03b5f07d69de152208a120199b9e2b2dbef40e4d57` |
| `wc-opti/experiments/dec04_harmonic_gauge_e8/README.md` | 19 | 2,184 | `1c9d1ce2f4d6a32a65760e23b19448b7c20ebb8a37a443a8c1be64f34cf993f5` |
| `wc-opti/experiments/dec04_harmonic_gauge_e8/SHA256SUMS` | 10 | 924 | `1f0b4b4aa128d45b8709ee55ad855fdb9ff58c0b006c1a9b8a5d22e40fff3686` |
| `wc-opti/experiments/dec04_harmonic_gauge_e8/aesthetic_net_shape_results.json` | 1019 | 34,718 | `594ab5831daca024723523bf22eb8c2ed1d005d23deb52fb341148783bc60136` |
| `wc-opti/experiments/dec04_harmonic_gauge_e8/harmonic_gauge_probe_results.json` | 7086 | 294,337 | `161e7cec4c5515114d137e470ba42173a3150fb23b0a910e557fbf021455993c` |
| `wc-opti/experiments/dec04_harmonic_gauge_e8/mol_geom_oracle_results.json` | 1047 | 29,177 | `746e34fdf929b24fdab54f89e95ca7acb23f6f36b51a61762f17e7eaf0a24f49` |
| `wc-opti/experiments/dec04_harmonic_gauge_e8/probe_aesthetic_net_shape.py` | 960 | 41,380 | `607bde94056c0b4db7040b04aafd5a10d083925acabb9a3b2ad12abcea8db738` |
| `wc-opti/experiments/dec04_harmonic_gauge_e8/probe_harmonic_gauge_fix.py` | 1738 | 70,209 | `85804618a13c99d2ba01a74ff621b7bf2255faf6f6142d0c72a13f4a3094f986` |
| `wc-opti/experiments/dec04_harmonic_gauge_e8/probe_mol_geom_oracle.py` | 1369 | 52,871 | `df85a9faf63ead5742c67d7cb1513ebe3fcd9ab52efd555b89c4004da618d6e7` |
| `wc-opti/experiments/dec04_harmonic_gauge_e8/verify_harmonic_gauge_e8.py` | 643 | 30,049 | `56b9cef4295e16c6ce39eecf8c12fe373da17ac99bf86f9617a1c5105cc7e284` |
| `wc-opti/lean/UniversalJerkConservation.lean` | 359 | 15,914 | `1eb0640394b4433d7b4ca91e4b8be6dc075284f8ab860e0bf4ef06cf00b41975` |
| `wc-opti/lean/VerifyUniversalJerkAxioms.lean` | 10 | 440 | `eeff599c9084df109865b721f9ccb07174b0cc64cbbbdc1de888bc3ef25003c5` |
| `wc-opti/lean/lakefile.toml` | 15 | 312 | `682866e957861f8de7367684a7c15be605ae3235649108ac255d1f9b1355e0bc` |
| `wc-spec/experiments/INDEX.md` | 16 | 10,237 | `0ff965b17c6dd9ade0eb59427d09079daa74d248eb9af52864d487bd94943272` |
| `wc-spec/experiments/dec04_formal_governance_lean/README.md` | 20 | 2,596 | `bdd8d72ced12fa8bf2b606e12e700b5466a34e4cbd9450df8903ca259dcff571` |
| `wc-spec/experiments/dec04_formal_governance_lean/SHA256SUMS` | 16 | 1,685 | `05fe6eefe54d44b4841c04c1165d9cd368049187504e800ec6b1ff3dd6ac2276` |
| `wc-spec/experiments/dec04_formal_governance_lean/law2b_transform_rescue/Law2bTransformRescue.lean` | 611 | 33,198 | `26779bbdfe282b62d9812bdd0308819614b96702016b856de2b1d01788ca868f` |
| `wc-spec/experiments/dec04_formal_governance_lean/law2b_transform_rescue/lake-manifest.json` | 6 | 152 | `19167b356f5ad0eddbbc6fe459b9b825f99e6a54ccbb204545c490a3dcdf3f6d` |
| `wc-spec/experiments/dec04_formal_governance_lean/law2b_transform_rescue/lakefile.toml` | 5 | 116 | `19b1a7d71dab3d276a656c5d011e3085fa72e29962774191cc1fe6563ba1ece2` |
| `wc-spec/experiments/dec04_formal_governance_lean/law2b_transform_rescue/lean-toolchain` | 1 | 25 | `582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a` |
| `wc-spec/experiments/dec04_formal_governance_lean/law2b_transform_rescue/verify_law2b_formal.py` | 930 | 42,978 | `15e3f36acc317264e3814d8b3da9ee94de05029c20f837d5c8cfa037938383d0` |
| `wc-spec/experiments/dec04_formal_governance_lean/sop12_zero_drop/Sop12ZeroDrop.lean` | 501 | 24,811 | `2df6caa65c13c579bfbf41592ef45791696209a6b66480c041e3c813b982b190` |
| `wc-spec/experiments/dec04_formal_governance_lean/sop12_zero_drop/lake-manifest.json` | 6 | 145 | `c8b3a2e2df00ccd207426a712bc2c095618a7f6327adf214e80091c2cde85b7a` |
| `wc-spec/experiments/dec04_formal_governance_lean/sop12_zero_drop/lakefile.toml` | 5 | 95 | `2cb23bd6d4d0ea52db16d538401ad4102d436cc6aff39a3e7732508bccf77584` |
| `wc-spec/experiments/dec04_formal_governance_lean/sop12_zero_drop/lean-toolchain` | 1 | 25 | `582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a` |
| `wc-spec/experiments/dec04_formal_governance_lean/sop12_zero_drop/verify_sop12_formal.py` | 918 | 41,412 | `cac3ea0c4348da06b796e178d2757e2e090f482210c64cd33e3cc713de5464e3` |
| `wc-spec/experiments/dec04_formal_governance_lean/universal_jerk_conservation/UniversalJerkConservation.lean` | 359 | 15,914 | `1eb0640394b4433d7b4ca91e4b8be6dc075284f8ab860e0bf4ef06cf00b41975` |
| `wc-spec/experiments/dec04_formal_governance_lean/universal_jerk_conservation/VerifyAxioms.lean` | 10 | 440 | `eeff599c9084df109865b721f9ccb07174b0cc64cbbbdc1de888bc3ef25003c5` |
| `wc-spec/experiments/dec04_formal_governance_lean/universal_jerk_conservation/lake-manifest.json` | 6 | 157 | `11f2eba8e500a0b28ad89b48d8f3003983a3c34632c3230d85ab2835f084dd96` |
| `wc-spec/experiments/dec04_formal_governance_lean/universal_jerk_conservation/lakefile.toml` | 9 | 201 | `fa30084ff35a8e77372608ee8a6a6f00e546c6519eb08af6d5879129c3ebc4ab` |
| `wc-spec/experiments/dec04_formal_governance_lean/universal_jerk_conservation/lean-toolchain` | 1 | 25 | `582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a` |
| `wc-spec/experiments/dec04_halo_rlvr_cure/HALO_DEC13_RLVR_CURE_SPEC.md` | 60 | 7,151 | `14afbc545b09401f99d13fe9a6c6da2a4568a114253208fdc99b670ac8ba26b7` |
| `wc-spec/experiments/dec04_halo_rlvr_cure/NEO_LAB_ACQUISITION_MASTERPLAN.md` | 127 | 25,495 | `b7e3c920e9c8991ddc19bf23e64bf1701aa03f50c1a59b8a74cd9d58056f1950` |
| `wc-spec/experiments/dec04_halo_rlvr_cure/PORTALS_DEC04_SYNTHESIS.md` | 116 | 29,097 | `117d41bcc9c7811ac87a26108c8e6e03d0c80d48f12f66f806826d2d1afc39f8` |
| `wc-spec/experiments/dec04_halo_rlvr_cure/PORTAL_APOLLO_RL_DYNAMICS_EXCAVATION.md` | 222 | 42,811 | `f3ad51edfc67260c194eacdf24e08d836c0b6dc2403983390642129a75070b7c` |
| `wc-spec/experiments/dec04_halo_rlvr_cure/PORTAL_COMMIT_TINKLING_EXCAVATION.md` | 188 | 41,862 | `d39c4e7aff4068f998cb916da0194eba147f928cc5c6199d6ec0b382f00ac264` |
| `wc-spec/experiments/dec04_halo_rlvr_cure/PORTAL_SELENITE_QWEN4_EXCAVATION.md` | 283 | 48,238 | `4d8489f5c9dad5973c436ea149e1447a9efe81e6dafa9079b4fc8092d10ec72b` |
| `wc-spec/experiments/dec04_halo_rlvr_cure/README.md` | 20 | 3,044 | `8b5133ba8f4209c7dfd969dacc995d18ead4e13774b414fb7c5a3b4e5dd88469` |
| `wc-spec/experiments/dec04_halo_rlvr_cure/SHA256SUMS` | 10 | 946 | `8e1c271da4f2d1b95a11f09c6b4b05422ed0ee8bc61b1ac4265138fbc066251e` |
| `wc-spec/experiments/dec04_halo_rlvr_cure/probe_flora_myco.py` | 2050 | 101,967 | `5970ebcf57fd2d0680c0aa953d907f5975a9a94a437113527fba3fc8132d7050` |
| `wc-spec/experiments/dec04_halo_rlvr_cure/probe_universal_jerk.py` | 1483 | 61,591 | `e0689e383c8e10cc4b8a0d563184ca3657e9e1720aafe591c4ce6d0d46e43cd3` |
| `wc-spec/experiments/dec04_halo_rlvr_cure/verify_apollo_rl_dynamics.py` | 1198 | 59,980 | `19d624250154902397e4eb75fee0ad20792188c13988292fbf66363add9b830c` |
| `wc-spec/experiments/dec04_inverse_psychophysics/INVERSE_PSYCHOPHYSICS_EXPEDITION.md` | 297 | 55,202 | `88161ea7c6aa78ac94b8b8dfc4fcea670c89c3cd4a3c4a7f2fc57cddbebffd80` |
| `wc-spec/experiments/dec04_inverse_psychophysics/README.md` | 23 | 3,793 | `17d1ac3010dc7f67e97834621886dff7ff413121e6d249e4910130351d856818` |
| `wc-spec/experiments/dec04_inverse_psychophysics/SHA256SUMS` | 10 | 922 | `143ff403303f2ea8d928f89b41583eaaa3eec447940222fd0a39ed49464f2acb` |
| `wc-spec/experiments/dec04_inverse_psychophysics/lean/QuasimetricHolonomy.lean` | 373 | 15,789 | `888410dcf874dbdfcc1d5902bfd179fd283616a4052542ef67a397a34c803285` |
| `wc-spec/experiments/dec04_inverse_psychophysics/lean/VerifyAxioms.lean` | 27 | 1,417 | `df31fdac708a300dfcac4147db0a3591b63520fe4364af5a4df977116eb185a0` |
| `wc-spec/experiments/dec04_inverse_psychophysics/lean/lake-manifest.json` | 6 | 151 | `fedad07520fd746547e6c7f1282760bd93718e8d3386e7731633ac9a0c559c17` |
| `wc-spec/experiments/dec04_inverse_psychophysics/lean/lakefile.toml` | 9 | 183 | `b1aaf185b0abee3d32a4128e442f0f1a2e9eaac9d4ce61a8161834865b0f9452` |
| `wc-spec/experiments/dec04_inverse_psychophysics/lean/lean-toolchain` | 1 | 25 | `582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a` |
| `wc-spec/experiments/dec04_inverse_psychophysics/probe_psychophysics_residual.py` | 1585 | 75,054 | `5dddd425f278c37ec3536ee94d7cf56c737884c474805632fb107604b26df0ce` |
| `wc-spec/experiments/dec04_inverse_psychophysics/psychophysics_residual_results.json` | 787 | 19,830 | `5b8dd11da4ea505ad2752cb87d00b26e25c189cb3237013ba3a5d44541b70cc8` |
| `wc-spec/experiments/dec04_inverse_psychophysics/verify_inverse_psychophysics.py` | 1150 | 60,229 | `c97366474e8b43a2dcc5e6c1bef011fc8dbbecf7996ccea8b11be36a58c2ed8a` |

---

## 6. Clean Snapshot Cleanup & Repository Hygiene Receipt

- **Post-Run Snapshot Integrity:** `POST_RUN_PARITY_MISMATCH=0` across all `97` read-only snapshot files prior to deletion.
- **Snapshot Cleanup Receipt (`SNAP_CLEAN=1`):** Restored user write permissions (`chmod -R u+w`) and deleted the entire `$HOME/.cache/aletheia-snaps/wave_a_r2_audit` tree; confirmed `$HOME/.cache/aletheia-snaps/wave_a_r2_audit` does not exist (`0` leftover files or empty directories).
- **Target Repos Untouched:** `wc-opti` `git status -s` clean (`HEAD = b13265b3759143f60bcbc73ab6535d618c713a4a`), `wc-spec` `git status -s` clean (`HEAD = 99f4845030afe5c004c1653b4433149040ac3c5e`), `0` `__pycache__`, `0` `.lake/`, `0` symlinks, `0` remote pushes or edits.
- **Sign-Off Decision:** **`NEEDS-FIX`** (`P0=0 | P1=10 | P2=10`) — Hold `[BLINDED PASS]` promotion until `P1-1..P1-10` are fixed and verified in R3.
