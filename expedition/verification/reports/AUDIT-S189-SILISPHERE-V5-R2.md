# SOP-11 R2 Adversarial Re-Audit Report — `SiliSphere` (`HoloSphere-V5` 15M / `Track S189` / `EXP-Q89`)

- **Audit Targets:**
  - `$HOME/Projects/expedition/track-s189-silisphere-v5/` (`12` source/spec/verdict files; `PREREG_W22_SILISPHERE_V5.json` `d599b86505bad38ffb8c3306f7da41f7c5627b6091f893996e74ef5c0d52091b`, `STAGE2_VERDICT.json` `b319d23a302370c99238824b5e0e5a1af41ea48735ebd0615d44fa0d8852846e`, `STAGE2_REPORT.md` `d66954a47d58b8166687746f5789bdd98bd225e5c8aa052b82eb89566c72573c`, `ARCHITECTURE_SILISPHERE_V5.md` `890104ad7aff88994680290dcbce1432d1ea1f429825763d465c8511e31c069a`)
  - `$HOME/Projects/holosphere/` (`Moissanite-Labs/holosphere#21`, branch `silisphere-v5-flagship @ 021a2a645ac58ecbb8e5b1dce80a2f65fb78bd45`: `19` V5 workflow/source/test/receipt files; `12/12` CI + CodeQL + Lean-51 checks `SUCCESS`, `MERGEABLE`)
  - `$HOME/hf-releases/staging-silisphere-1.0/` & `ahrazzle/SiliSphere @ 0d7e9e86a0d5f0ffc0906c161d7eca9aedb2bb37` (`10/10` `SHA256SUMS` `OK`; `silisphere_v5_15m.slhs` `5e59786b...`, `model.safetensors` `a951e07b...`; binary weights excluded from external CLI snapshot)
- **Prior R1 Baseline:** `AUDIT-S189-SILISPHERE-V5.md` (`1a7cd866c179d2ccd3725e5c8aa052b82eb89566c72573c1787ea1ffaf3352d2` — `FAIL | HIGH=5, MED=8, LOW=4`)
- **Date:** `2026-11-28` (`16:48:47Z`–`16:55:00Z`)
- **Execution Constraint:** Strictly CPU-only (`CUDA_VISIBLE_DEVICES=""`, `< 500 MiB` RAM, zero PyTorch, zero target source edits; `track-s190-cellular-es-actquant/` untouched), zero Claude models or CLIs (`NO-CLAUDE-ON-RL-OR-INFERENCE` / `SOP-11` anti-monoculture)
- **Live RTX 3080 Gate Status (`STAGE2_VERDICT.json` / `silisphere_v5_verdict.json`):** Honest Law-4 falsification (`KG_HS5_1=true`, `KG_HS5_2=true`, `KG_HS5_3=false` on `woodbury_overhead_pct=3.245016 > 3.0`, `KG_HS5_4=false` on `b16_speedup_vs_b1=3.919488 < 4.0`, `overall_pass=false`, `status=KILL_FALSIFIED` / `FAIL_GATE_WOODBURY_AND_B16_SPEEDUP`, `provenance_tag=UNCONTROLLED_LAPTOP_NOT_CLAIMED`).
- **Joint Adjudicated R2 Disposition:** **`NEEDS-FIX` (`HIGH=1, MED=3, LOW=4`)**
  - **Muse (`muse 1.4.25` / `muse-wonder-full-1.0`):** `NEEDS-FIX | HIGH=1, MED=4, LOW=2`
  - **Vibe (`vibe 3.1.4` / `mistral-large-4-0`):** `PASS | HIGH=0, MED=0, LOW=2`

---

## 1. CLI Provenance & Snapshot Isolation Log (`SOP-11` / `SOP-17` / `SOP-20` Zero-Claude Anti-Monoculture)

All delegated prompts passed strict blind validation (`BLIND_PROMPT_OK=1`: `0` hits across model, vendor, tier, and CLI harness names via case-insensitive regex) and ran concurrently against a single read-only (`chmod -R a-w`, `PYTHONDONTWRITEBYTECODE=1`) snapshot at `$HOME/.cache/aletheia-snaps/silisphere_v5_r2_audit/snap/` containing `38` files (`12` `track/` + `19` `holosphere/` + `7` non-binary `staging/` metadata/receipt/SHA256SUMS files; binary `.slhs`/`.safetensors` excluded from CLI workspace). The entire `$HOME/.cache/aletheia-snaps/silisphere_v5_r2_audit/` directory was permanently deleted (`SNAP_DELETED=1`) immediately post-verdict.

| CLI & Version | Model ID | Exact Invocation Flags | Snapshot Manifest SHA-256 (`38` files) | Usage / Exit | External Verdict |
| :--- | :--- | :--- | :--- | :--- | :--- |
| **`muse` (`1.4.25-R9361.1`)** (`muse exec`) | `muse-wonder-full-1.0` | `CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 muse exec --model muse-wonder-full-1.0 --prompt-file <BASE>/prompt_muse.txt --workspace <BASE>/snap --reasoning-effort low --max-model-steps 24 --parallel-tool-calls --disable-write --disable-shell --disable-web-tools --disable-reminders --disable-request-user-input --no-foreign-personal-context --no-session-log --approval-mode never --disable-approval --json` | `dcc3d78f17dbd71b92a84bde6bd9718a3ab8caf50be6f92285995df2c0fb26f6` | `RC=0` (`16` calls, `0` cancelled/failed, `0` delegation calls; `1,466,781` in / `1,333,568` cached / `9,037` out / `1,834` reasoning tok) | **`NEEDS-FIX \| HIGH=1, MED=4, LOW=2`** |
| **`vibe` (`3.1.4`)** (`$HOME/.local/bin/vibe`) | `mistral-large-4-0` | `CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 $HOME/.local/bin/vibe --model mistral-large-4-0 --workdir <BASE>/snap --prompt-file <BASE>/prompt_vibe.txt --thinking low --enabled-tools read_file --auto-approve --trust --max-turns 35 --time-limit 360 --output text` | `dcc3d78f17dbd71b92a84bde6bd9718a3ab8caf50be6f92285995df2c0fb26f6` | `RC=0` (`6,578 B` stdout, `180 B` stderr; parallel `read_file`-only across 4 batches) | **`PASS \| HIGH=0, MED=0, LOW=2`** |

---

## 2. R1 Findings Closure Verification (`H1..H5`, `M1..M8`, `L1..L4`)

Every R1 defect from `AUDIT-S189-SILISPHERE-V5.md` (`1a7cd866...`) was independently cross-verified line-by-line across `$HOME/Projects/expedition/track-s189-silisphere-v5/`, `$HOME/Projects/holosphere/`, and `$HOME/hf-releases/staging-silisphere-1.0/`:

| R1 ID | R2 Status | Verified Evidence |
| :--- | :---: | :--- |
| **`H1`** | **PARTIAL (`R2-L1`)** | `track/train_and_verify_s189_silisphere.py:375-405` (`_fmt_le`, dynamic comparators) and `STAGE2_REPORT.md:29` now emit `3.245% > 3.000% (FAIL)`; `holosphere/.../train_and_verify_silisphere_v5.py:386-440` and `silisphere_v5_report.md:3, 29, 36` render both `3.245% > 3.000% (FAIL)` and `3.92x < 4.00x (FAIL)`. Track `STAGE2_REPORT.md:35` still prints `3.92x B=1` without `< 4.00x (FAIL)` (`R2-L1`). |
| **`H2`** | **CLOSED *(with `R2-H1` spec follow-on)*** | Host-echo vulnerability is closed: `inject_byteconv4_sm86` (`kernels_sm86.cu:322-397`) hashes `c_iris_meta[0..24]`, `conv_w`, `b1_u32..bias_u32`, and (when `full_iris_mode != 0`) `c_wb_inv_6l` + `IrisSegDesc` buffers directly on GPU, writing `can->iris_runtime_crc_u32`, `can->iris_state`, and incrementing `iris_mismatch_count_u32` + `poisoned`. `bench_sm86.cu:1054-1101` Traps A/B/C (`1/1`) verify non-echo (`hcan1.iris_runtime_crc_u32 == expected_step_iris_crc`) and live device corruption traps in `d_conv_w` and `layers[4].a16[6].d_u4`. However, the on-device digest is a Murmur3-`fmix32` `(sum, xor)` hash rather than IEEE CRC-32 (`R2-H1`). |
| **`H3`** | **CLOSED** | `monarch3_fwht_head_sm86` (`kernels_sm86.cu:1291-1292`) zeroes `logits_out` on-device when `can->ded_cnt > 0u \|\| can->poisoned != 0u \|\| can->iris_mismatch_count_u32 > 0u`; `--dump-logits` (`bench_sm86.cu:715-752`) snapshots per step, zeroes logits, calls `rollback_state(st)`, and deletes temp/output files before returning `3`; `--bench-all` `4d` (`bench_sm86.cu:962-1051`) passes `3/3` mid-sequence DED traps with `max_ded_lg == 0.0`, 6-buffer `memcmp == 0` rollback, and bit-exact continuation (`cont_diff == 0.0`). |
| **`H4`** | **CLOSED** | `a16_gemv_batch_secded72_sm86` (`kernels_sm86.cu:690`) executes `record_u4_secded72(wv, sce >> 16, can, (bt == 0 && b0 == 0));` across all `(bt, b0)` tiles (in-register heal on every tile; `sec_cnt` deduplicated via `count_sec`, `ded_cnt`/`poisoned` always active). `bench_sm86.cu:889-942` verifies `4/4` non-`(0,0)` `B=16` SEC (`max_diff = 0.0`). |
| **`H5`** | **CLOSED** | `train_and_verify_s189_silisphere.py:1600-1624` verifies equal-length SHA-256 disjointness across all 3 pairs (`train`, `cal`, `ev_used`) at `512 B`, `2048 B`, and `8192 B`. Quantization (`Block-H4` vs `Sloane Had.16.3`), ES polish (`cal_chunks_512`), and `LoopCD-Hidden` (incl. `omega=0.0` `K=1`) run strictly on `cal`, followed by a single untouched `ev_8192` pass (`V5 2.7350 BPB < V4 2.7412`). |
| **`M1`** | **CLOSED *(with `R2-M1` schema harmonization)*** | `train_and_verify_s189_silisphere.py:1525-1575` evaluates `prelim_gates` before writing `staging/verification_receipt.json`, `staging/README.md`, and `SHA256SUMS`; both `staging/` and `holosphere/receipts/v5_silisphere/` record `overall_pass=false` and the failed gates. |
| **`M2`** | **CLOSED** *(track; see `R2-M2` for `holosphere` harness)* | `inject_byteconv4_sm86` (`kernels_sm86.cu:313-319`) enforces `0 <= tok < 260` and `t_pos == 0 => tok == 256` across all `0 <= b < B`; `--dump-logits` (`bench_sm86.cu:674-692`) checks all rows; `bos_oob_batch_trap_pass = 1` (`bench_sm86.cu:1104-1127`); Python `forward()` (`:812`), `forward_step()` (`:861-862`), and `h2_h256_bent4_inject_zero_vram` (`:308-311`) enforce batch-wide `BOS=256` and `[0, 260)`. |
| **`M3`** | **CLOSED** *(track; see `R2-M1`/`R2-M2` for `holosphere`)* | `evaluate_gates_from_raw` (`train...py:258-358`) gates kernel counts (`14`), `secded72_sec_max_diff`, `b16_sec`, `train_steps/tokens`, `selected_had_mode`; `run_check()` (`:1741-1792`) verifies `STAGE2_REPORT.md` exact match, rejects unlisted staging files (`STAGING_UNLISTED_FILES`), validates receipt status/gates, and separates `--require-pass` from integrity exit code (`3x -I` `rc=0`). |
| **`M4`** | **CLOSED** | `modeling_silisphere_v5.py:647-664` sets `t0=0, t1=0` for `k_idx=0` and `causal_ok = slot_end <= t_pos` with zero future-lookahead override, matching `forward_step` (`:888-895`) and CUDA `vring_step_sm86`. |
| **`M5`** | **CLOSED** | `silisphere_v5_bench_sm86.cu:1164-1397` implements 12-block `A/B/B/A` interleaved Woodbury latency (`3.238% +/- 0.033%` paired) and `A/B/B/A` interleaved `100 Hz` NVML power/energy measurement (`nvml_hz ~ 100.0 Hz`). |
| **`M6`** | **PARTIAL (`R2-M3`)** | `_read_regular_bytes_safe` (`modeling_silisphere_v5.py:109-152`) enforces `O_NOFOLLOW`, `fstat(fd)`, `st_dev`/`st_ino` match, and size caps, used by `HoloSphereV5Config.from_json` (`:718`). `run_e2e_inference.py:64-66` fails closed when `verification_receipt.json` is missing, but still skips `.slhs` verification when `.slhs` or `slhs_sha256` is absent (`R2-M3`). |
| **`M7`** | **PARTIAL (`R2-M2`)** | `track/train_and_verify_s189_silisphere.py:565-590` verifies all `PREREG` `immutable_anchors` (incl. `architecture_doc_sha256`, corpus pin, all 5 V4 anchors, and 6 external dependencies) and removes dead `v4_ckpt`. `holosphere` (`verify_silisphere_v5.py` & `train_and_verify_silisphere_v5.py`) has conditional/narrower anchor checks (`R2-M2`). |
| **`M8`** | **CLOSED** | `es_polish` records `before_cal_nll=1.51102` -> `after_cal_nll=1.51097` (`es_kept=true`) on `cal_chunks_512`; `LoopCD-Hidden` calibration (`train...py:1258-1272`) starts at `omega=0.0, K=1` and retains `best_omega=0.0, loopcd_k_selected=1`. |
| **`L1`** | **CLOSED** | Guarded `${BUILD_DIR:?}` `clean` in both `Makefile`s (`track/Makefile:56-59`, `holosphere/cuda/v5_silisphere/Makefile:64-67`); `run_sass_audit()` (`train...py:544`) checks `bool(regs)` non-empty. |
| **`L2`** | **CLOSED** | `atomicExch(&can->last_syndrome_u32, (syn1 << 8) | syn0)` in `silisphere_v5_kernels_sm86.cu:168`. |
| **`L3`** | **PARTIAL (`R2-L2`, `R2-L4`)** | Qualified in `track/STAGE2_REPORT.md:7`, `track/ARCHITECTURE_SILISPHERE_V5.md:11, 17`, and `staging/README.md:35`. Residual `holosphere` wording (`silisphere_v5_report.md:8`, `README.md:19`) and track SMEM mismatch (`21,504 B` vs `22,528 B`) remain (`R2-L2`, `R2-L4`). |
| **`L4`** | **PARTIAL (`R2-L4`)** | `bench_sm86.cu:760-791` tests 4 multi-scale vectors x 4 repeats (`tree_reduce_max_diff=0.0`); `track/STAGE2_REPORT.md:10` qualifies `coarse_cudaMemGetInfo_delta_1k_steps=0 B`; `holosphere/.../silisphere_v5_report.md:11` retains `dynamic_alloc_1k_steps=0 B` (`R2-L4`). |

---

## 3. Adjudicated New & Residual R2 Findings (`HIGH=1, MED=3, LOW=4`)

### HIGH Findings (`1`)

1. **`R2-H1` (`Muse F-01`) — On-Device IRIS Digest Uses Murmur3-`fmix32` `(sum, xor)`, Not IEEE CRC-32**
   - **Location:** `silisphere_v5_arena.hpp:49-65` (contrast `:148-159`), `modeling_silisphere_v5.py:163-196` (contrast `:155-157`), `staging/README.md:33, 36, 48`, `staging/config.json:25`, `staging/silisphere_verification_receipt.json:26-27`, `holosphere/README.md:23`, `holosphere/receipts/v5_silisphere/silisphere_v5_report.md:23`
   - **Evidence:** `iris_golden_crc32` (`0x9c1b7a3f`) and `total_payload_crc32` (`0x7c9575a9`, verified against `.slhs` payload) use true `0xEDB88320` IEEE CRC-32 (`crc32_ieee` / `crc32_ieee_py`). However, the on-device runtime digest (`iris_accum_word` + `iris_finalize_crc32` in `silisphere_v5_arena.hpp:58-65` and `compute_slhs_step_device_iris_crc32` in `modeling_silisphere_v5.py:178-196`) computes an indexed Murmur3 `fmix32` `(acc_sum, acc_xor)` reduction (`0x85ebca6bu`, `0xc2b2ae35u`, `0x9E3779B9u`), not IEEE CRC-32. Every card, receipt, and architecture doc labels this value (`0xdfaf7365`) as `"on-device IEEE CRC-32 IRIS"` / `iris_step_device_crc32`.
   - **Impact:** Functional GPU corruption detection works (`1/1` Traps A/B/C), but public HF cards, receipts, and function/schema names make a false cryptographic/checksum specification claim (`IEEE CRC-32`).
   - **Fix:** Either compute true IEEE CRC-32 over the device spans (or combine per-warp CRC-32 polynomials cleanly), or rename the fields/functions/docs across `track/`, `holosphere/`, and `staging/` to `iris_step_device_fmix32` / `"indexed 64-bit fmix32 digest"`.

### MEDIUM Findings (`3`)

2. **`R2-M1` (`Muse F-03` + `Vibe F-01`) — `hf_release_receipt.v1` Schema/Status Drift Across Trees & Fail-Open HF Gate Check in `holosphere`**
   - **Location:** `staging/verification_receipt.json:2-12`, `holosphere/receipts/v5_silisphere/silisphere_verification_receipt.json:2-12, 24-25`, `holosphere/cuda/v5_silisphere/verify_silisphere_v5.py:377-435`
   - **Evidence:** Both receipts claim `"schema": "silisphere.v5.hf_release_receipt.v1"`, yet `staging/verification_receipt.json` uses `status="KILL_FALSIFIED"` + `KG_HS5_*` gate keys, while `holosphere/.../silisphere_verification_receipt.json` uses `status="FAIL_GATE_WOODBURY_AND_B16_SPEEDUP"` + `g1_*..g4_*` gate keys + `b16_speedup_*`. Furthermore, `verify_silisphere_v5.py:411-420` checks `model_safetensors_sha256`, `slhs_sha256`, `arms`, and `held_out_t8192_bpb`, **but never verifies `hf_rcpt["status"]`, `hf_rcpt["overall_pass"]`, or `hf_rcpt["gates"]`** against `verdict["gates"]`.
   - **Impact:** Tampering `silisphere_verification_receipt.json`'s `status` to `"PASS"` and `overall_pass` to `true` passes `verify_silisphere_v5.py --check` and `test_silisphere_v5_cpu.py`, and cross-repo consumers of `hf_release_receipt.v1` see incompatible schemas.
   - **Fix:** Standardize or version the two receipt schemas distinctly (or add an explicit canonical mapping), and enforce `hf_rcpt["status"]`, `hf_rcpt["overall_pass"]`, `hf_rcpt["gates"]`, and `woodbury_overhead_pct` / `b16_speedup_vs_b1` equality inside `verify_verdict_and_hf_receipt()`.

3. **`R2-M2` (`Muse F-04` + Coordinator Cross-Check) — `holosphere` Anchor Checks Fail Open on Missing Pin Keys & Training Harness Skips `OOB` Batch Control**
   - **Location:** `holosphere/cuda/v5_silisphere/verify_silisphere_v5.py:390-396`, `holosphere/cuda/v5_silisphere/train_and_verify_silisphere_v5.py:582-592, 1182-1186`
   - **Evidence:** `verify_silisphere_v5.py:391, 394` guards `architecture_doc_sha256` and `v5_modeling_sha256` with `if "..." in anc:`, allowing silent bypass if those keys are removed from `silisphere_v5_spec.json`. In `holosphere/.../train_and_verify_silisphere_v5.py:582-592`, `load_corpus_verified` skips `architecture_doc_sha256`, `v5_modeling_sha256`, `corpus_manifest_pin_sha256`, `train_bytes`, and `eval_bytes`; and lines `:1182-1186` populate `bos_oob_batch_rejected` from non-BOS (`42`) alone without testing an out-of-range (`>= 260`) token or Python `inf_best` batch rejection.
   - **Impact:** Deleting pin keys in `silisphere_v5_spec.json` silently disables repo-file pinning in `verify_silisphere_v5.py`, and `holosphere`'s training harness verifies less than `track/`'s `run_live_gpu`.
   - **Fix:** Require `"architecture_doc_sha256"` and `"v5_modeling_sha256"` unconditionally in `verify_verdict_and_hf_receipt()`, pin both + corpus byte sizes in `train_and_verify_silisphere_v5.py`, and include the `tok >= 260` + Python batch negative controls.

4. **`R2-M3` (`Muse F-05`) — `run_e2e_inference.py --verify` Loads Weights Before Receipt Verification & Skips Missing `.slhs`**
   - **Location:** `track/run_e2e_inference.py:54-76` (identical in `holosphere/` and `staging/`), contrast `staging/README.md:117`
   - **Evidence:** `main()` loads `model = HoloSphereV5ForCausalLM.from_pretrained(release_dir, ...)` (`:54`) before validating `verification_receipt.json` (`:64-71`), and line `:73` checks `if slhs_path.is_file() and "slhs_sha256" in rcpt:`, so `--verify` exits `0` (`passed: True`) even if `silisphere_v5_15m.slhs` is deleted or `slhs_sha256` is omitted from the receipt.
   - **Impact:** Contradicts the staging README's fail-closed `--verify` contract on `silisphere_v5_15m.slhs`.
   - **Fix:** Verify `verification_receipt.json`, `model.safetensors`, and `silisphere_v5_15m.slhs` (when `--verify` is requested, failing closed if `.slhs` or `slhs_sha256` is missing) prior to calling `from_pretrained()`.

### LOW Findings (`4`)

5. **`R2-L1` (`Muse F-02` + `Vibe F-02`) — Track `STAGE2_REPORT.md` §4 Omits `< 4.00x (FAIL)` Tag on `B=16` Speedup**
   - **Location:** `track/train_and_verify_s189_silisphere.py:375, 447`, `track/STAGE2_REPORT.md:35`
   - **Evidence:** Unlike `holosphere`'s `_fmt_ge` (`3.92x < 4.00x (FAIL)`), `track/train_and_verify_s189_silisphere.py` only defines `_fmt_le` (`:375`), so §4 prints `3.92x B=1` without the inline failure tag (`KG-HS5-4=False` is shown in header line 3).
   - **Fix:** Add `_fmt_ge` to `build_stage2_report` and assert the rendered tag in `test_s189_cpu.py`.

6. **`R2-L2` (`Muse F-06`) — Monarch-3 SMEM Size Conflict (`21,504 B` vs `22,528 B`)**
   - **Location:** `track/ARCHITECTURE_SILISPHERE_V5.md:22` vs `holosphere/cuda/v5_silisphere/ARCHITECTURE_SILISPHERE_V5.md:22`, `holosphere/receipts/v5_silisphere/ptxas_zero_spill_receipt.json:30`
   - **Evidence:** Track doc states `reusing 21,504 B CTA SMEM`, while `holosphere` doc and `ptxas` report `22,528 B` (`16384+2048+1024+1024+2048`).
   - **Fix:** Update `track/ARCHITECTURE_SILISPHERE_V5.md:22` to `22,528 B` (and update `architecture_doc_sha256` in `PREREG` if re-sealed).

7. **`R2-L3` (`Muse F-07`) — Unbound `staging/ptxas_zero_spill_receipt.json` Under Shared Schema**
   - **Location:** `staging/ptxas_zero_spill_receipt.json:1-15` vs `holosphere/receipts/v5_silisphere/ptxas_zero_spill_receipt.json:1-129`
   - **Evidence:** Both share `"schema": "silisphere.v5.ptxas_zero_spill.v1"`, but `staging/` omits `source_sha256`, `obj_*`, and the `14`-kernel `regs`/`smem_bytes` map.
   - **Fix:** Sync the source-pinned `holosphere` `ptxas_zero_spill_receipt.json` into `staging/` (or distinguish schemas).

8. **`R2-L4` (`L3`/`L4` Sync) — `holosphere` Report & README Retain R1 `0 B HBM` / `dynamic_alloc` Phrasing**
   - **Location:** `holosphere/receipts/v5_silisphere/silisphere_v5_report.md:8, 11`, `holosphere/cuda/v5_silisphere/train_and_verify_silisphere_v5.py:445, 448`, `holosphere/README.md:19`
   - **Evidence:** Unlike `track/STAGE2_REPORT.md:7, 10`, `holosphere` still prints `"zero HBM input/output vocab tables"` / `"0 B HBM vocab table"` (without explicitly noting `33,280 B` Monarch-3 FP16 factors streamed from HBM to SMEM) and `"dynamic_alloc_1k_steps=0 B"` (without `coarse_cudaMemGetInfo_delta_1k_steps`).
   - **Fix:** Port `track/STAGE2_REPORT.md:7, 10` phrasing into `holosphere/.../train_and_verify_silisphere_v5.py`, regenerate `silisphere_v5_report.md`, and qualify `holosphere/README.md:19`.

---

## 4. Deterministic CPU Verification Observed Results (`CUDA_VISIBLE_DEVICES=""`, `0` PyTorch)

1. **Track `3x -I` Isolated Parity (`-I -B`, `-I -O -B`, `-I -B -W error`):**
   - `test_s189_cpu.py`: **`3/3` bit-identical `PASS`** (`rc=0`, stdout SHA-256 `500995998c7a4f6df6d439bf67ec167a6cf637d4fb6cd2f038e26739ecd67ecc`, `617 B`).
   - `train_and_verify_s189_silisphere.py --ast-mock-dryrun`: **`3/3` bit-identical `PASS`** (`rc=0`, stdout SHA-256 `3a6736af4890b464aac040fab3e1cc5d1e2707656180dc3122998449babd3d7b`, `180 B`).
   - `train_and_verify_s189_silisphere.py --check`: **`3/3` bit-identical `PASS`** (`rc=0`, stdout SHA-256 `e34f514f000c878813b374ab7bff25e273e6c0e24c1eba2e1f2788f1f59ad256`, `483 B`).
2. **Holosphere V5 `3x -I` Isolated Parity (`-I -B`, `-I -O -B`, `-I -B -W error`):**
   - `verify_silisphere_v5.py --check --json`: **`3/3` bit-identical `PASS`** (`rc=0`, stdout SHA-256 `a5c3d610412b44274ab00a753539b22e24f332de424b7d9aab9bbe533ed35de8`, `713 B`).
   - `train_and_verify_silisphere_v5.py --ast-mock-dryrun`: **`3/3` bit-identical `PASS`** (`rc=0`, stdout SHA-256 `752037acb65ea3835dea2f703243f062962a446ceab0cb59630fa3c76e592d1b`, `180 B`).
   - `train_and_verify_silisphere_v5.py --check --allow-fail-gate`: **`3/3` bit-identical `PASS`** (`rc=0`, stdout SHA-256 `9184fe2dd153d5f86acd29b0c40ab3d005ae762fc956530b8daf6d248d4f3acc`, `467 B`).
   - `tests/test_silisphere_v5_cpu.py -v`: **`3/3` `PASS`** (`Ran 6 tests`, `OK`).
3. **`make -B test-cpu audit-sass` + `make clean` (`CUDA_VISIBLE_DEVICES=""`):**
   - Track (`track-s189-silisphere-v5/`): `CPU_SELFTEST_PASS` (`secded72_bits=64+8 sloane_had16=OK loopcd_guard=1 wb_norm_drift=7.39e-08`), `bench: kernels=14 max_reg=40 max_stack=0 max_local=0 ldl_stl=0`, `so: kernels=14 max_reg=40 max_stack=0 max_local=0 ldl_stl=0`, `/tmp/s189_build` cleaned (`TRACK_BUILD_CLEANED=1`).
   - Holosphere (`cuda/v5_silisphere/`): `CPU_SELFTEST_PASS` (`secded72_bits=64+8 sloane_had16=OK iris_watchdog=OK loopcd_guard=1 wb_norm_drift=7.39e-08`), `bench/obj/so: 14/14 kernels, max_reg=40, max_stack=0, max_local=0, ldl_stl=0`, `/tmp/holosphere_v5_build` cleaned (`HOLO_BUILD_CLEANED=1`).
4. **Staging Checksums & `.slhs` Pure-Stdlib Header Check (`$HOME/hf-releases/staging-silisphere-1.0/`):**
   - `sha256sum -c SHA256SUMS`: **`10/10 OK`**; pure-stdlib header check confirms `SLHS magic=0x534c4853 ver=1 flags=0x3`, `payload_bytes=9942528` exact, `total_payload_crc32=0x7c9575a9` exact, `iris_golden_crc32=0x9c1b7a3f`.
5. **Aletheia `2.1.0` Safety & Host-Hygiene Scan (`--safety-scan --include-host-hygiene --strict-ancestors --safety-max-file-bytes 33554432`):**
   - `track-s189-silisphere-v5/` (`12/12`) + `staging-silisphere-1.0/` (`9/9` non-binary): **`21/21 PASS`** (`0` leaks).
   - `holosphere/` V5 (`19/19`): **`19/19 PASS`** (`0` leaks).
   - This report (`AUDIT-S189-SILISPHERE-V5-R2.md`): verified **`PASS`** post-write (`0` leaks), and `$HOME/.cache/aletheia-snaps/silisphere_v5_r2_audit/` permanently deleted (`SNAP_DELETED=1`).
