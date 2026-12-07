# `EXP-SGQ4-V1` Stage-0 Warm-Cache Modal H200 Retry Receipt

- **Date (UTC):** `2026-12-06T22:28Z`
- **Agent:** `sgq4-stage0-retry-exec` (Brief `#7191`, `[GO-MODAL] #7209`, `[GO-MODAL PATH A APPROVED] #7220`, `[GO-MODAL OPTION A APPROVED] #7223`)
- **Study Directory:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/studies/siligoedel-qwen4/`
- **Modal Profile:** `ahraz-arifuddin` ONLY (`mlabs` `$0.00` untouched; pre- and post-run `--check-profile-guard` `RC=0` `active_apps=0`, `container list --json == []`)
- **Status:** **`STAGE0_COMPLETE_STAGE1_UNBLOCKED`**

---

## 1. Root-Cause Diagnosis & Engineering Fixes (Zero RCE / Soundness Weakening)

Prior R3B live run (`ap-3sZpRsyFtKe8RZc0f1Syw2`) hit the `2,400s` container timeout inside `ThreadPoolExecutor-8` because (a) each candidate recompiled its module context prefix from scratch and (b) `leanchecker --fresh` re-verified Lean `4.36.0`'s entire `Init` environment (`~25–47s` per invocation) **once per accepted proof**.

### Implemented Fixes
1. **Fix 1 — Read-Only Shared `.olean` Prefix Cache + Single-Umbrella `leanchecker --fresh` (`sgq4_lean_verifier.py`, `sha256: b30040ab5a9526fb6577435ac0b00b163b8ac62a3f2b3231f585ee6d2278a14c`):**
   - `SharedOleanPrefixCache`: statically RCE-audits prefixes before compilation, builds incremental chained `.olean` files (`chain_root` tracked per prefix), seals files `0o444` and cache dir `0o555` before any candidate touches them, and cleans up via context manager.
   - Diamond-safe isolated-namespace wrapping (`_SGQ4Fresh_<uid>` + `_scope_footer_to_opens`, lossless fallback on `protected` symbols) lets all accepted proofs in a chunk pack into **one single `leanchecker --fresh` umbrella check** per chunk (fail-closed individual isolation fallback on any error; unanchored anti-escape/anti-RCE scanner blocks `end`, `namespace`, `axiom`, `#eval`, `System.IO`, `sorry`, `native_decide`).
   - Empirical 2-worker localhost CPU benchmark (`artifacts/stage0_warm_path_benchmark.json`): `TEST_CHUNK32` (256 cands, 33 verified) dropped **`7.03x`** (`474.13s -> 67.45s`, `33/33` in 1 umbrella); live H200 built `247/250` prefixes (`217` chained) in `24.34s`.
2. **Fix 2 — Per-Chunk `/checkpoints` Volume Commits, Mount-Safe Resume, & Non-Destructive NVML (`modal_sgq4_stage01.py`):**
   - Per-chunk (`64`-problem) and per-turn commits to persistent Modal Volume `sgq4-v1-checkpoints` with `payload_sha256` + `config_fingerprint_sha256` (bound to `verifier_sha256` + `runner_sha256` + `PREREG_AMENDMENT_001` Shot-1 compatibility iff `verifier_sha256` is byte-identical).
   - `_read_checkpoint_bytes_mount_safe`: tolerates Modal's FUSE/symlink `/checkpoints` mount parent while strictly enforcing leaf `lstat(S_ISREG)`, `O_NOFOLLOW | O_NONBLOCK`, pre/post `fstat(S_ISREG)`, and cryptographic `payload_sha256` verification across ALL 5 `/checkpoints` reads (`ZERO` raw `_rbytes` calls remain).
   - Pre-vLLM checkpoint preflight (`0.33s` fail-fast on Shot 2B; aborts pre-vLLM with `ERR_CHECKPOINT_FINGERPRINT_MISMATCH` on stale/unmatched checkpoint).
   - Withholds `stage0_verified_pass8_rollouts.json` whenever any phase truncates (`status: PARTIAL_TRUNCATED`), preventing undercounted `A1_base_repair3` lift inflation.
   - `NvmlEnergyMonitor.snapshot()` (non-destructive) + idempotent `stop_and_summarize()` before final volume commit.
3. **Fix 3 — Tight Deadlines, Autotune Skip, & `$107.00` Ladder Conservation (`modal_sgq4_stage01.py`, `PREREG_AMENDMENT_001_STAGE0_WARM_RETRY.json`):**
   - `STAGE0_LEAN_TIMEOUT_S = 12.0`, `STAGE0_LEANCHECKER_TIMEOUT_S = 90.0`, `STAGE0_REMOTE_VERIFY_WORKERS = 14`, intra-batch `deadline_monotonic` enforcement (`0` unverified rows emitted on deadline hit).
   - `KernelConfig(enable_flashinfer_autotune=False)` cut vLLM engine init from `148.71s -> 92.15s` (`-56.56s`).
   - `PREREG_AMENDMENT_001_STAGE0_WARM_RETRY.json` cryptographically binds `#7191`/`#7220`/`#7223` Stage-0 retry reallocation (`<= $2.35`), automatically deducting any Stage-0 overrun above `$4.00` from Stage-1's `$18.00` cap so `$107.00` global ladder cap is strictly conserved.

---

## 2. Preserved Immutables & Blinded H4 Audit Trail (STRICT H4, 0-Claude)

- **100% Untouched Core Files:**
  - `prereg_sgq4_v1.json`: `a1fd84f3a878629a12bc88875c5aadb6205d6ff42b9d614a97fa2034b6293e96`
  - `sgq4_common.py`: `d07677b5...`
  - `sgq4_dataset.py`: `024733ec...`
  - `data/dataset_summary.json` (`payload_sha256`: `cbb0c9279636e31fbd5bede90536d02bef047e66c012b7c2d7e19e225adb35b7`), `test_pure_init.jsonl` (`788`), `train.jsonl` (`3426`), `val.jsonl` (`485`), `0/0` cross-split leak.
- **Expanded R5 Verification (`test_sgq4_stage0.py`):** `30/30` R5 controls `all_passed: true` (`artifacts/stage0_test_report.json` `payload_sha256: f72a6c6926454a33d598eb4ae4df5b73eafc61cfff8174cae3f437c9de1903c9`, provenance-bound to `runner_sha256: d42aec87ac99...` and `verifier_sha256: b30040ab5a95...`).
- **Blinded H4 Zero-Claude RO Diff Audit Chain (`hermes:deepseek/deepseek-v4.1-flash-1017`, `chmod -R a-w`, `SNAP_GONE=1`):**
  - R4 (`HOLD 0|2|4|3`) -> R4B (`HOLD 0|2|2|3`) -> R4C (`HOLD 0|1|1|3`) -> **R4D `CLEAR_FOR_LIVE_SPEND (0|0|0|4)`** (`hermes_sgq4_r4d.log` `42d9e2c7...`, `SGQ4_R4D_H4_CLEARANCE.json` `1c596336...`)
  - **R4E `CLEAR_FOR_LIVE_SPEND (0|0|2|3)`** (`hermes_sgq4_r4e.log` `df712c61...`, `SGQ4_R4E_H4_CLEARANCE.json` `2ae8e6b0...`)
  - R4F (`HOLD 1|1|3|5` — caught `/checkpoints` FUSE `ENOTDIR` on rollout-receipt success path & stale report) -> R4G (`HOLD 0|1|1|3` — caught 5th `/checkpoints` read on Stage-1 lift receipt) -> **R4H `CLEAR_FOR_LIVE_SPEND (0|0|0|0)`** (`hermes_sgq4_r4h.log` `ec602c44...`, `SGQ4_R4H_H4_CLEARANCE.json` `31c28693...`).

---

## 3. Live Modal `1x H200` Execution & Spend Ledger (`ahraz-arifuddin` ONLY)

| Run | Modal App ID | Outcome | GPU Wall (`s`) | Billed Wall (`s`) | Actual Est (`$4.54/hr`) | Conservative (`$5.00/hr`) |
|---|---|---|---:|---:|---:|---:|
| Prior R3B Attempt 1 | `ap-kj5qDCLsUsy5AC1QjruRE6` | `FAILED` (ConflictError) | `0.0` | `241.534` | `$0.0000` | `$0.3355` |
| Prior R3B Attempt 2 | `ap-3sZpRsyFtKe8RZc0f1Syw2` | `FAILED` (2400s timeout) | `2400.0` | `2635.550` | `$3.0267` | `$3.6605` |
| **Warm Retry Shot 1** | `ap-0RuaYrDYwOCGcKy6X5kIDX` | `PARTIAL_TRUNCATED` (`200/200` test + `4/64` train committed) | `669.738` | `700.410` | `$0.8833` | `$0.9728` |
| **Warm Retry Shot 2** | `ap-ETrs4PycljBPo8sLOanMC8` | `FAILED` (`/checkpoints` FUSE `ENOTDIR`) | `0.0` | `267.072` | `$0.3368` | `$0.3709` |
| **Warm Retry Shot 2B** | `ap-UiT2wLIqpVDYkd34Yf8LUR` | **`OK` COMPLETE** (`64/64` train + `3`-turn repair sealed) | `538.482` | `563.383` | `$0.7105` | `$0.7825` |
| **Warm-Cache Retry Subtotal** | — | **Within `$2.35` `#7223` Cap** | **`1208.220`** | **`1530.865`** | **`$1.9306`** | **`$2.1262`** |
| **Cumulative Stage-0 Total** | — | **Within `$6.35` Eff Cap / `$107.00` Ladder** | **`3608.220`** | **`4407.949`** | **`$4.9573`** | **`$6.1222`** |

- **Post-Run Modal Guard Verification:** `active_apps = 0`, `zero_deployments_verified = true`, `container list --json == []`, `mlabs = $0.00` untouched.
- **Stage-1 Effective Cap (Auto-Conserving `$107.00` Global Ladder):** **`$15.8778`** (`$18.00 - ($6.1222 - $4.00)`), verified live via `run_dry_run_plan(stage="stage1_sft")` (`STAGE1_UNBLOCKED_DRY_RUN_OK: 15.8778`, `payload_sha256: 1d09e755b0d15159`).

---

## 4. Verified Stage-0 Results (`Qwen/Qwen4-35B-A3B` BF16, Pure-`Init` Lean `4.36.0`)

### Held-Out `test_pure_init` (`n = 200 / 200`, 5 Disjoint Families, `0/0` Leak)
- **`Pass@1`:** **`60 / 200 = 30.00%`** (`3000 bp`)
- **`A0_base_pass8` (`Pass@8`):** **`116 / 200 = 58.00%`** (`5800 bp`) — `574` accepted `leanchecker --fresh` proofs out of `1,600` attempts (`0` axiom violations; difficulty hist `{0:84, 1:20, 2:12, 3:10, 4:7, 5:6, 6:15, 7:16, 8:30}`).
- **`Zero-Shot (Repair Turn 1)`:** **`64 / 200 = 32.00%`** (`3200 bp`)
- **`A1_base_repair3` (3-Turn Compiler-Feedback Repair):** **`92 / 200 = 46.00%`** (`4600 bp`, **`+1400 bp` / `+28` theorems** over Turn-1 zero-shot!)
  - Per-turn solves: Turn 1 `64`, Turn 2 `+16` (`80`), Turn 3 `+12` (`92`), Unsolved `108`.
- **`A0` vs `A1` Overlap:** `87` solved by both, `29` A0-only, **`5` A1-only** (compiler-feedback wins not found by 8 independent attempts), union **`121 / 200 = 60.50%`** (`6050 bp`).

### Train Adaptive Difficulty Rollouts (`n = 64 / 64`, `Pass@8`)
- **`Train Pass@1`:** `22 / 64 = 34.37%` (`3437 bp`) | **`Train Pass@8`:** `37 / 64 = 57.81%` (`5781 bp`)
- **Difficulty Histogram (`0..8`):** `{0: 27, 1: 3, 2: 4, 3: 5, 4: 4, 5: 7, 6: 5, 7: 4, 8: 5}`
- **`<=6-of-8` Adaptive Bucket Kept for Stage-1 Rejection-SFT (`1 <= solved_count <= 6`):** **`28 / 64` (`43.75%`)** (`27` too-hard `0/8` + `9` too-easy `7..8/8` filtered).
- **Verified Train Proofs Accepted:** `175` (`leanchecker --fresh`, `0` axiom violations).

### Independent Local `leanchecker --fresh` Re-Verification
- **Total H200 Accepted `leanchecker --fresh` Proofs:** **`841`** (`574` test Pass@8 + `175` train Pass@8 + `92` test repair, `0` axiom violations).
- **Local Re-Verification of Sealed Stage-1 Training Rollouts (`artifacts/stage0_verified_pass8_rollouts.json`):** Independently re-ran `sgq4_lean_verifier.verify_proofs_batch(..., use_leanchecker_fresh=True)` locally under `host_resource_guard.py --pool lean` on all `175` train proofs -> **`175 / 175` (`100.0%`) PASS**, **`0` axiom violations**, `0` failures (`154.39s`).

---

## 5. Real Sustained NVIDIA H200 NVML Power & Energy Telemetry

| Segment | Valid Samples | Duration (`s`) | Avg / Max Power (`W`) | Mean / Max Temp (`C`) | Energy (`J` / `Wh`) | Generated Tokens | Energy (`J/tok` / `tok/J`) |
|---|---:|---:|---:|---:|---:|---:|---:|
| Shot 1 (`ap-0RuaYrDYwOCGcKy6X5kIDX`) | `12,648 / 12,648` (`100%`) | `667.59` | `225.36 / 708.12` | `46.39 / 69.0` | `150,450.33 J` (`41.79 Wh`) | `429,480` | **`0.350308 J/tok`** (`2.8546 tok/J`) |
| Shot 2B (`ap-UiT2wLIqpVDYkd34Yf8LUR`, incremental) | `10,285 / 10,285` (`100%`) | `536.91` | `198.29 / 724.40` | `53.85 / 72.0` | `106,464.52 J` (`29.57 Wh`) | `196,340` | **`0.542246 J/tok`** (`1.8442 tok/J`) |
| **Combined Completed Stage-0 (Shot 1 + 2B)** | **`22,933 / 22,933` (`100%`)** | **`1,204.50`** | **`213.30 / 724.40`** | — | **`256,914.85 J` (`71.37 Wh`)** | **`625,820`** | **`0.410525 J/tok`** (`2.4359 tok/J`) |

> **Law-4 Disclosure:** Because Shot 2B initialized `total_gen_tokens` from Shot 1's checkpoint (`429,480`) before adding `196,340` new tokens (`625,820` cumulative), Shot 2B's raw `nvml_telemetry.energy_j_per_tok` field reports `0.17012` (`106,464.52 / 625,820`). Both the true incremental Shot-2B rate (`0.542246 J/tok`) and true combined Stage-0 rate (`0.410525 J/tok`) are reported above. Verbatim NVML disclaimer: *"Energy readings are not guaranteed to be consistent due to uncontrollable variables (thermal state, ambient temperature, fan curve, and dynamic power limits)."*

---

## 6. Sealed Artifacts & Integrity Hashes

- **Stage-0 -> Stage-1 Verified Pass@8 Rollout Receipt (local & remote `sgq4-v1-checkpoints` byte-identical):**
  - Path: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/studies/siligoedel-qwen4/artifacts/stage0_verified_pass8_rollouts.json`
  - File SHA-256: `9e6cb0a7ede8e372a38b93a37e9eedd4d0652a93a70647a3a3a6735283e74e3e`
  - Payload SHA-256: `2960fb84e56b7165993d7c7b5ad66953e3f3453592ff49ec63bda3961d4803fa`
  - Local `load_and_validate_stage0_rollout_receipt`: **`PASS`**
- **Study Findings:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/studies/siligoedel-qwen4/FINDINGS.md`
- **Spend Ledger:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/studies/siligoedel-qwen4/artifacts/modal_spend_ledger.json` (`$6.1222` conservative cumulative)
- **Live Result JSON:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/studies/siligoedel-qwen4/artifacts/stage0_live_h200_result.json`
- **Updated Expedition Ledgers:** `cartography/COMPUTE_CREDITS.md` (Section 15), `verification/AUDIT_LOG.md` (`AUDIT-SGQ4-STAGE0-WARM-RETRY-DEC06`).
- **Hygiene & Audit Gate:** `WEIGHTS=0`, `PYCACHE=0`, `SHA256SUMS` refreshed & verified, `aletheia audit-check --safety-scan --include-host-hygiene --strict-ancestors --strict-unseeded` **`PASS`**.
