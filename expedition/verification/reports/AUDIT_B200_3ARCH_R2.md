# Blinded Cross-Architecture R2 Audit Report — `EXP-B200-FRONTIER-2026-3ARCH` (`$HOME/Projects/expedition/studies/nebius_b300_70b/`)

- **Study Target:** `EXP-B200-FRONTIER-2026-3ARCH` (`ALETHEION SURGE Strike 2`) — `$HOME/Projects/expedition/studies/nebius_b300_70b/` (`6` files incl. `SHA256SUMS`, `26,250` lines total) + study report `$HOME/Projects/expedition/verification/reports/NEBIUS_B300_70B_REPORT.md` (`139` lines, `sha256:99514402a8cec7f7043cf2590b61ed48199f63dde8bae1980a0634915cc68742`).
- **Canonical Verdict Audited:** `STAGE1_VERDICT.json` (`sha256:b66bb57202d1b822b9436ff5d09b3a5f659235192cd2bb08f46cba730f6e6348`, `payload_sha256:218f324801a2463882c7978dc5bf6c6f747fe8f166d1187aecbd7152933f327d`, `raw_data_sha256:6438975bae5c9f7f356a4b42fdbe61f77c73aa2d86245ad7b9907fc2591ea710`).
- **Audit Round:** `R2` (`SOP-11` Cross-Architecture Blinded External Audit vs R1 `hermes`/`tencent/hy4`; strict `H4` non-Claude ML/quantization domain; CPU-only offline replay over immutable `NVIDIA B200` capture `raw_b200_frontier_2026.json`, `0` local GPU usage, `0` Modal/Nebius launches, `$0.00` marginal cloud credits).
- **Timestamp (UTC):** `2026-12-03T23:55Z`
- **External Auditor Harness / Model Provenance & Fallback Record:**
  - **Primary Route Attempted (`rc=10`):** `commandcode` / `deepseek-v4-pro` failed prior to generation with `rc=10` (`1.6s`, `"Error: Insufficient credits for Command Code."`). Secondary off-peak route `opencode` / `opencode-go/deepseek-v4.1-flash` (`23:43 UTC`, off-peak) returned `rc=1` (`1.1s`, `HTTP 429`: `"OpenCode Go usage limit reached (monthly)"`).
  - **Executed Cross-Arch Fallback (`qwen` / `qwen4-max` — per `council-router.md` & `#6156`):** Alibaba `qwen4-max` (`$0` credits, `0` Claude per `H4`, ZDR, strictly cross-architecture vs R1 `hermes`/`tencent/hy4`) invoked via `CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1 $HOME/.venvs/aletheia-gpu/bin/python3 -I -B $HOME/.gemini/config/plugins/aletheia-research/scripts/ext_worker_run.py --cli qwen --model qwen4-max --read-only --scope systems --cwd $HOME/.cache/aletheia-snaps/b200_3arch_r2_audit/r2 --prompt $HOME/.cache/aletheia-snaps/b200_3arch_r2_audit/PROMPT_R2.md --log $HOME/.cache/aletheia-snaps/b200_3arch_r2_audit/EXT_R2.log --timeout 1200`. Enforces `--approval-mode plan --safe-mode --allowed-tools read_file grep_search glob --chat-recording=false --max-session-turns 48 --max-wall-time 1200s` + OS `chmod -R a-w` on `$HOME/.cache/aletheia-snaps/b200_3arch_r2_audit/r2/`.
  - **External Outcome:** `ext_worker_run` `rc=0`, `elapsed=545.4s` (`544,700 ms`, `15` turns, `39` RO tool calls: `30 read_file`, `9 grep_search`), `homing=ORBITING p_fail=0.22 score=+0.55 (0.2ms)`, `session_id=5861f20a-4739-4587-9e9d-b195e06bef0e`; blinded prompt (`65` lines, `8,869` B, `sha256:29674191d8b29d4b6be615f6c5d25990de74c755e64b92bfe3febe687245c343`, `0` model/vendor/tier/CLI/internal-worker names or host paths, `aletheia audit-check` `0` findings); raw critique archived verbatim at `$HOME/Projects/expedition/scratch/BLIND_AUDIT_B200_3ARCH_R2_QWEN.md` (`26` lines, `sha256:8a4332767899eafbe9a02c3b20cb5e97888d2817e8596c60c7bd896d1367695c`, `audit-check` `0` findings).
  - **Snapshot Parity & Cleanup:** `PRE_RO_SNAP_PARITY_RC=0`, `POST_RO_SNAP_PARITY_RC=0` (`SNAP_EXTRA_FILES=8`, `0` modifications/additions inside `r2/`), `PYCACHE=0`, `WEIGHTS=0`, `ACTIVE_CONTAINERS=0` (all `b200-frontier-2026-3arch` / `check-tf525-*` / `b200-72b-*` Modal apps `stopped`, `0` running tasks), snapshot + empty parent dir deleted via `rmdir` -> **`SNAP_GONE=1`**.
- **Final Audit Verdict:** **`PASS`** — **`P0: 0 | P1: 0 | P2: 6`**
  - Blinded external `qwen` / `qwen4-max` returned **`VERDICT: PASS` (`COUNTS: P0=0 | P1=0 | P2=6`)**.
  - Independent host verification confirmed **all `5/5 P1` and `9/9 P2` R1 defects (`14/14`) are CLOSED**, verified all `6` external `P2` findings against exact source/report/JSON slices and `transformers 5.24.0` modeling definitions (noting an additional `0.1%` rounding nuance on Report Table `2.3` `-44.2%` vs `-44.2535%` inside `P2-1`), and confirmed zero remaining `P0`/`P1` defects. Study verdict **`PARTIAL_ARCHITECTURE_DEPENDENT`** (`engineering_integrity_passed=true`, `overall_pass=false`, `moe_hybrid_subset_pass=true`) is sound and ready for promotion.

---

## 1. Audited File Manifest (`$HOME/Projects/expedition/studies/nebius_b300_70b/` + Report)

| File | Lines | Bytes | SHA-256 |
|---|---:|---:|---|
| `STAGE1_VERDICT.json` | 991 | 34,413 | `b66bb57202d1b822b9436ff5d09b3a5f659235192cd2bb08f46cba730f6e6348` |
| `raw_b200_frontier_2026.json` | 20,943 | 705,273 | `6438975bae5c9f7f356a4b42fdbe61f77c73aa2d86245ad7b9907fc2591ea710` |
| `modal_b200_frontier_2026.py` | 2,426 | 133,927 | `1e4703d6bac0056308799bddc4da3e09e1f71f08f2c06383dcfc927666afa382` |
| `verify_b200_frontier_2026.py` | 1,037 | 53,820 | `f542aaf732d13032ebc49149b310f2ef13125d018dd9e8df3de51b51cce55438` |
| `test_b200_frontier_2026.py` | 848 | 45,162 | `4b4dfb0f25ae6e68e7afb7a59925eb3f36ebcf4c648bd8deb3f75bb0e4e2b571` |
| `SHA256SUMS` | 5 | 462 | `70371c62d233e4b766412894f87f0d9162f8cb2af27f4c02e0671b0fdf8191ec` |
| `NEBIUS_B300_70B_REPORT.md` | 139 | 27,246 | `99514402a8cec7f7043cf2590b61ed48199f63dde8bae1980a0634915cc68742` |

---

## 2. Independent Deterministic Host Verification Receipts (`0` GPU)

All deterministic checks executed offline on CPU (`CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1`) via `$HOME/.venvs/aletheia-gpu/bin/python3`:

1. **`SHA256SUMS` & Hygiene:** `sha256sum -c SHA256SUMS` **`5/5 OK`**; `0` secrets, `0` host paths, `WEIGHTS=0`, `PYCACHE=0`, `0` bare `assert`s; `$HOME/.local/bin/modal app list` confirms **`0` running tasks** across all apps (`b200-frontier-2026-3arch` `ap-fZliEOqmybVUIarzj7ICfL`, `ap-926lQrFFGFYvy8u446acu4`, `check-tf525-*`, `b200-72b-*` all `stopped`, `ACTIVE_CONTAINERS=0`).
2. **`3x -I -B` Offline Replay (`-I -B`, `-I -O -B`, `-I -B -W error`):**
   - `verify_b200_frontier_2026.py --check`: **`3/3` BIT-IDENTICAL PASS** (`rc=0/0/0`, stdout `sha256:e7be47212e82b44e7b294e6f0754f85d9165c792d32c0554bd2c73217a236264`, `engineering_integrity_passed=true`, `overall_pass=false`, `verdict_label=PARTIAL_ARCHITECTURE_DEPENDENT`, `payload_sha256=218f324801a2463882c7978dc5bf6c6f747fe8f166d1187aecbd7152933f327d`). Also `verify_b200_frontier_2026.py --check --report .../NEBIUS_B300_70B_REPORT.md` **`PASS` (`rc=0`)**.
   - `test_b200_frontier_2026.py`: **`3/3` PASS (`9/9` tests OK, `rc=0/0/0`, `0` warnings under `-W error`)**.
   - `modal_b200_frontier_2026.py --cpu-selftest`: **`3/3` `CPU_SELFTEST_PASS`** (`0.354s–0.430s`, `dense_fp64 = 2.664535e-15` vs `0.1217824`/`1.42332`, `gpt_oss_fp64 = 3.108624e-15` vs `0.5504496`/`0.883196`, `nemotron_mamba2_relu2_fp64 = 8.881784e-16` / `5.551115e-16` vs `2.245287` / `0.6723163`, `nemotron_pure_attn_fp64 = 3.275158e-15` vs `1.180478`, `mp_median_gamma_1 = 0.652776`, `nvml_mock_complete = true`).
3. **`aletheia audit-check --safety-scan --include-host-hygiene`:**
   - Study directory (`--scripts verify_b200_frontier_2026.py test_b200_frontier_2026.py`): **`PASS` (`0` findings**, `6` files, `r4_scripts_passed=2/2`, `PYCACHE=0`, `leak_count=0`, `path_findings_count=0`).
   - `NEBIUS_B300_70B_REPORT.md`: **`PASS` (`0` findings)**.
4. **`aletheia mutate` (`PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine $HOME/.venvs/aletheia-gpu/bin/python3 -B -m aletheia mutate ...`):**
   - Default & `--guards require_ok`: **`PASS` — `122/122 (100.0%)` killed, `0` survivors** (`null_mutant="passed"`, `truncated=false`).
   - `--guards require_ok _require_close`: **`PASS` — `152/152 (100.0%)` killed, `0` survivors** (`null_mutant="passed"`, `truncated=false`).
5. **Independent Receipt & `transformers` Parity Cross-Check:**
   - Recomputed all `78` A1 projections (`35+20+23`), all A2 NLL/PPL deltas & `%` reductions, `quantized_subset_bpw` (`12.163B/13.5B = 90.1%`, `19.747B/20.9B = 94.5%`, `30.864B/31.6B = 97.7%`), `$0.9313` (`536.45/3600*6.25`), all `6` A3 NVML runs (`3/6` `0x4 SwPowerCap`), and all `116` Arm B layers (`40+12+12+6+23+23`) directly from `raw_b200_frontier_2026.json` vs `STAGE1_VERDICT.json` and `NEBIUS_B300_70B_REPORT.md`.
   - Inspected `transformers` `GptOssTopKRouter`, `NemotronHRMSNormGated`, and `NemotronHTopkRouter` (`weight` & `e_score_correction_bias` natively `torch.float32`), confirming `modal_b200_frontier_2026.py:1994-1995` preserves native router/norm dtypes on `relu2_moe`.

---

## 3. R1 Closure Matrix (`14/14` R1 Items `CLOSED`)

| R1 ID | Status | R2 Verification Evidence |
|---|---|---|
| **P1-1** (Fail-open gates & `23.68%` mutate) | **CLOSED** | `verify_b200_frontier_2026.py:748-928` dynamically computes `G1..G6`, `engineering_integrity_passed`, `overall_pass`, and `verdict_label`; `G2/G3/G4` fail closed (`STAGE1_VERDICT.json:24-77`); `mutate` **`122/122 (100%)`** (`152/152` w/ `_require_close`). |
| **P1-2** (A0 toy scope vs `+0.02823` BF16 drift) | **CLOSED** | `A0_VERIFICATION_SCOPE` (`verify:39-46`) & `NEBIUS_B300_70B_REPORT.md:40-53` separate FP64 sliced algebra from full-model BF16 fold drift; `G2` fails closed (`+0.02823 > 0.005`, `bf16_full_model_fold_parity_5e3_pass=false`); `modal:1995` fixes `relu2_moe` FP32 router cast (`P2-5` notes minor remaining `.to(bfloat16)` casts on other paths). |
| **P1-3** (A1 `U_64` vs A2 fake-quant & `quantized_subset_bpw`) | **CLOSED** | `G3.operator_scope`, `arm_a2_e2e_rederived.scope`, & Report §2.2–§2.3 (`:57,74-78`) isolate A1 `U_64` vs A2 `0`-op diagonal+`V->O` (`u64_f32=None`, `a2_uses_u64_rotation=false`), `simulated_bf16_fake_quant_storage`, and re-derived `quantized_subset_bpw` (`4.50/4.25` vs est. full `5.64/5.41`, `5.13/4.90`, `4.77/4.52`). |
| **P1-4** (`r5_shuffled_d_star` confound & `+0.0071`) | **CLOSED** | Raw capture confound (`r5_shuffled_d_star_omitted_u_dh_in_raw_capture=true`) & `+0.0071 < +0.0320` failure disclosed; `G4` fails closed (`r5_shuffled_degrades_fg_all3=false`); `modal:1727` adds `"r5_shuffled_d_star"` to `use_r2` for future runs. |
| **P1-5** (Report A3 `Ministral`, `0x4`, `Nemotron L12/L13`) | **CLOSED** | `NEBIUS_B300_70B_REPORT.md:94-100` matches `33.523 GiB`, `46.0/45.0 C`, `0x4 SwPowerCap` (`3/6` runs, `G5`); `:106,113,115,121` distinguishes `Full Attn` (`1.376@L12`, `1,648@L12`) from `ReLU^2 MoE` (`1.359@L13`, `1,820@L13`); `verify_report_parity` checks these. |
| **P2-1..9** (All `9` minor R1 items) | **ALL `9/9` CLOSED** | `provider_accounting_scope` declared; dual `74.683`/`104.471 GiB` VRAM; `<= 10%` monotonic in-frame vs `0.0 MiB` exit teardown + ref clearing; real `F.conv1d+SSM` & RoPE-free `verify_fp64_nemotron_attention_block` (`3.28e-15`); `r5_wrong_inv_max_raw_sqnr_db` (`15.12`) & `6/52` margin (`+0.0194`); `35/20/23`, `16/8` disjoint prompts, ratios, `_compute_subset_bpw_from_shapes`; unrounded Table `2.2` deltas (`+2.87`, `+2.93`, `+0.28`, `+0.24`, `+1.72`); `9/9` tests (`0` bare asserts). |

---

## 4. R2 Findings (`0` P0, `0` P1, `6` P2 Non-Blocking)

### `[P0]` Critical — None (`0`)
### `[P1]` Significant / Blocking — None (`0`)

### `[P2]` Minor / Non-Blocking Hardening Items (`6`)

1. **`P2-1` — Report prose rounding discrepancies (`8.55%` vs `8.56%`, `-44.2%` vs `-44.3%`) — `NEBIUS_B300_70B_REPORT.md:32,85` vs `STAGE1_VERDICT.json:361` & `raw:9156,9221,9230`:**
   Line `32` reports `gpt-oss-20b` in-frame teardown as `3,412.808 MiB [8.55%]` (against rounded `38.96 GiB`), whereas `STAGE1_VERDICT.json:361` (`3412.808 / (38.957 * 1024) = 8.5551%`) records `8.56%`. Similarly, line `85` states `QuaRot R_2` NVFP4 ΔNLL reduction `-44.2%`, whereas raw deltas `(0.011908 - 0.021361) / 0.021361 = -44.2535%` round to `-44.3%` at 1 decimal (`-44.25%` at 2 decimals).
2. **`P2-2` — Prose conflation of `L1` and `L2` `κ_σ` on `Ministral-3-14B` — `NEBIUS_B300_70B_REPORT.md:90` vs `raw_b200_frontier_2026.json:9418,9530-9549`:**
   Line `90` writes `L1/L2 κ_σ = 6.34e14`, whereas `raw:9418` proves `6.3352e14` (`6.34e14`) is strictly `L1` (`in_attn`), while `L2` has max `κ_σ = 2.1888e8` (`in_down`, `raw:9536`, plus `PR_min = 1.001@L2`, `κ_64_max = 575,222@L2`). Table `3` (`:110`) already attributes `6.34e+14@L1` accurately.
3. **`P2-3` — Partial coverage of `verify_report_parity` — `verify_b200_frontier_2026.py:931-984`:**
   `verify_report_parity` checks `18` literal token strings, `2` Nemotron Table `3` rows, and `"38.1 GiB" not in report_text`, while leaving §1 spend/teardown percentages, Tables `2.1`–`2.4` non-token cells, and non-Nemotron Table `3` rows / prose unchecked — allowing `P2-1` and `P2-2` to pass `--check --report`.
4. **`P2-4` — Nemotron A0 attention slice GQA ratio (`8:1` vs labeled `16:1`) — `modal_b200_frontier_2026.py:1545` vs `NEBIUS_B300_70B_REPORT.md:48`:**
   Report line `48` labels Nemotron's A0 attention proof `16:1 GQA GL(128)` (matching full model `32Q/2KV`), whereas `modal_b200_frontier_2026.py:1545` constructs an `nq_sl=16, nkv_sl=2` (`8:1`) slice (`2,048` of `4,096` Q rows). `GL(128)` invariance holds algebraically for arbitrary `n_q // n_kv`, and A2 uses full `32Q/2KV`, so only the slice label is narrower than full `16:1`.
5. **`P2-5` — Residual `.to(torch.bfloat16)` norm/router casts outside `relu2_moe` — `modal_b200_frontier_2026.py:1806,1831,1855,1876-1877,1904,1931,1933` vs `NEBIUS_B300_70B_REPORT.md:53`:**
   Lines `1994-1995` (`relu2_moe`) correctly preserve `ly.norm.weight.dtype` and `ly.mixer.gate.weight.dtype` (matching `transformers.models.nemotron_h.NemotronHTopkRouter.weight` native `float32`), whereas lines `1806/1831` (`ministral3`), `1855/1876/1877` (`gpt_oss` `router`), `1904` (`nemotron` attn norm), and `1931/1933` (`nemotron` Mamba-2 `norm`/`mixer.norm`) still cast `.to(torch.bfloat16)`. No BF16 drift occurred on `ministral3` or `gpt_oss` (`<= 0.00128`), and `GptOssTopKRouter`/`NemotronHRMSNormGated` default to `bfloat16` under `torch_dtype=bfloat16`, so this is purely defensive parity vs Report `:53` wording.
6. **`P2-6` — On-disk `STAGE1_VERDICT.json` parity & real report parity not tested inside `unittest` — `test_b200_frontier_2026.py:349-375,780-833`:**
   `test_real_b200_receipts_honest_partial_verdict` verifies `verify_and_derive(real_raw)` on `~15` selected fields without asserting full equality against on-disk `STAGE1_VERDICT.json` or running `verify_report_parity` on `NEBIUS_B300_70B_REPORT.md`, while `--check` CLI byte parity is tested only on `_make_synthetic_raw()`. Mitigated externally by `verify_b200_frontier_2026.py --check --report` (`PASS`) and `SHA256SUMS` (`5/5 OK`).
