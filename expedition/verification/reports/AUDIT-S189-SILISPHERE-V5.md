# SOP-11 R5 Adversarial Audit Report — `SiliSphere` (`HoloSphere-V5` 15M / `Track S189` / `EXP-Q89`)

- **Audit Target:**
  - `$HOME/Projects/expedition/track-s189-silisphere-v5/` (`12` source/spec/verdict files; `ARCHITECTURE_SILISPHERE_V5.md` `5d09540bd1187d1a25688d23ac54c1d175497425b55a9e663058c32a4256e1c4`, `PREREG_W22_SILISPHERE_V5.json` `15cfe72472c3e699a0c22d21b120844f99b0c41fec99fe027262169284b8b0be`, `STAGE2_VERDICT.json` `05769510ee7622a96e701785c104ce59096346bb4746e0808f453b34a938384f`, `STAGE2_REPORT.md` `50a165b2d8800e1e171a30dc4684b74c05e65742662ee27bfd9183d338c9f9d3`)
  - `$HOME/hf-releases/staging-silisphere-1.0/` pre-publish staging metadata & `SHA256SUMS` snapshot (`5` metadata files captured at `2026-11-28T15:20:06Z`; `.slhs`/`.safetensors` excluded from CLI snapshot and verified via `sha256sum -c SHA256SUMS` on disk)
- **Date:** `2026-11-28` (`15:19:28Z`–`15:30:00Z`)
- **Execution Constraint:** Strictly CPU-only (`CUDA_VISIBLE_DEVICES=""`, `< 500 MiB` RAM, zero PyTorch weight loads, zero source edits; `track-s187-siligemma-v2/` untouched), zero Claude models or CLIs (`NO-CLAUDE-ON-RL-OR-INFERENCE` / `SOP-11` anti-monoculture)
- **Law-4 Machine-Readable Gate Status (`STAGE2_VERDICT.json`):** `KILL_FALSIFIED` (`KG_HS5_1=true`, `KG_HS5_2=true`, `KG_HS5_3=false` on `woodbury_overhead_pct=3.133446 > 3.0`, `KG_HS5_4=true`, `overall_pass=false`, `provenance_tag=UNCONTROLLED_LAPTOP_NOT_CLAIMED`).
- **Joint Adjudicated R5 Audit Disposition:** **`FAIL` (`HIGH=5, MED=8, LOW=4` in target Track S189 codebase, plus `1` snapshot-scope `LOW` metadata-only note)**
  - **Muse (`muse 1.4.25` / `muse-wonder-full-1.0`):** `FAIL | HIGH=5, MED=8, LOW=5`
  - **Vibe (`vibe 3.1.4` / `mistral-large-4-0`):** `NEEDS-FIX | HIGH=1, MED=1, LOW=2`

---

## 1. CLI Provenance & Snapshot Isolation Log (`SOP-11` / `SOP-17` / `SOP-20` Zero-Claude Anti-Monoculture)

All delegated prompts were verified strictly blind prior to launch (`BLIND_PROMPT_OK=1`: `0` hits across model, vendor, tier, and CLI harness names via case-insensitive regex) and ran in parallel against a single read-only (`chmod -R a-w`, `PYTHONDONTWRITEBYTECODE=1`) snapshot at `$HOME/.cache/aletheia-snaps/silisphere_v5_audit/snap/` containing the `12` source/spec/verdict files under `track/` and the `5` metadata/checksum files (`README.md`, `config.json`, `ptxas_zero_spill_receipt.json`, `verification_receipt.json`, `SHA256SUMS`) under `staging/` (`17` files total; binary `.slhs`/`.safetensors` excluded from CLI workspace). The entire `$HOME/.cache/aletheia-snaps/silisphere_v5_audit/` tree was permanently deleted (`SNAP_DELETED=1`) immediately after extracting verdicts and completing verification.

| CLI & Version | Model ID | Exact Invocation Flags | Snapshot Manifest SHA-256 (`17` files) | Usage / Exit | External Verdict |
| :--- | :--- | :--- | :--- | :--- | :--- |
| **`muse` (`1.4.25-R9361.1`)** (`muse exec`) | `muse-wonder-full-1.0` | `CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 muse exec --model muse-wonder-full-1.0 --prompt-file <BASE>/prompt_muse.txt --workspace <BASE>/snap --reasoning-effort low --max-model-steps 24 --parallel-tool-calls --disable-write --disable-shell --disable-web-tools --disable-reminders --disable-request-user-input --no-foreign-personal-context --no-session-log --approval-mode never --disable-approval --json` | `d3832ec24485bb792bfeceec418f5397a6eb6d65ed0de21d4557abeba3b21c94` | `RC=0` (`11` calls, `0` cancelled/failed, `0` delegation calls; `1,053,914` in / `915,964` cached / `18,004` out / `7,791` reasoning tok) | **`FAIL \| HIGH=5, MED=8, LOW=5`** |
| **`vibe` (`3.1.4`)** (`$HOME/.local/bin/vibe`) | `mistral-large-4-0` | `CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 $HOME/.local/bin/vibe --model mistral-large-4-0 --workdir <BASE>/snap --prompt-file <BASE>/prompt_vibe.txt --thinking low --enabled-tools read_file --auto-approve --trust --max-turns 35 --time-limit 360 --output text` | `d3832ec24485bb792bfeceec418f5397a6eb6d65ed0de21d4557abeba3b21c94` | `RC=0` (`6,836 B` stdout, `180 B` stderr; parallel `read_file`-only across batches) | **`NEEDS-FIX \| HIGH=1, MED=1, LOW=2`** |

---

## 2. Adjudicated Findings (`HIGH=5, MED=8, LOW=4` + `1` Snapshot-Scope Note)

Every finding surfaced by either external CLI was independently cross-verified line-by-line against `$HOME/Projects/expedition/track-s189-silisphere-v5/` and `$HOME/hf-releases/staging-silisphere-1.0/`.

### HIGH Findings (`5`)

1. **`H1` (`Muse F-01` + `Vibe F1`) — `STAGE2_REPORT.md` Prose Contradicts Failed `KG-HS5-3` Gate (`3.133% <= 3.0%`)**
   - **Location:** `train_and_verify_s189_silisphere.py:390`, `STAGE2_REPORT.md:29`, `PREREG_W22_SILISPHERE_V5.json:80`, `STAGE2_VERDICT.json:11, 98`
   - **Evidence:** `build_stage2_report()` hardcodes the literal suffix `"% <= 3.0%**"`, causing `STAGE2_REPORT.md:29` to emit ``**`woodbury_overhead=3.133% <= 3.0%`**`` even though `3.133446 > 3.0` (`KG_HS5_3=false`, `overall_pass=false`, `status=KILL_FALSIFIED`).
   - **Impact:** Human-readable Stage-2 report asserts the failed `KG-HS5-3` latency-overhead gate passed, directly contradicting `KILL_FALSIFIED` at line 3.
   - **Fix:** Format the inequality conditionally (`<= 3.0%` vs `> 3.0% (FAIL)`) from `woodbury_overhead_pct <= float(prereg["gates"]["woodbury_overhead_pct_max"])` and verify rendered report consistency in `run_check()`.

2. **`H2` (`Muse F-02`) — "Golden IRIS" Runtime Integrity Check Is Host-Echoed Circular Plumbing**
   - **Location:** `silisphere_v5_kernels_sm86.cu:302-307`, `silisphere_v5_bench_sm86.cu:106, 754-766`, `silisphere_v5_arena.hpp:130-155`
   - **Evidence:** `inject_byteconv4_sm86` (`:303`) only copies the caller's parameter `can->iris_runtime_crc_u32 = iris_runtime_crc32;` with no on-device hashing of header, weights, or payload (and never populates `iris_mismatch_count_u32` or `iris_state`). On the host, `DeviceModel::upload()` (`:106`) recomputes `expected_iris_crc` from the loaded `.slhs` header (covering only 16 `uint32_t` dimension/config words in `compute_slhs_iris_crc32`, omitting `wb_alpha`, `loopcd_w`, and `total_payload_crc32`). The `1/1` IRIS trap test (`:759`) passes `expected_iris_crc ^ 0xA5A55A5Au` and verifies the echoed argument mismatches `expected_iris_crc`.
   - **Impact:** Demonstrates host-argument echo rather than tamper-resistant golden-reference weight/config hashing on GPU; a modified `.slhs` with a recomputed header CRC passes silently.
   - **Fix:** Pin the golden CRC independently of the untrusted header and compute the runtime digest on-device over actual loaded device buffers/metadata.

3. **`H3` (`Muse F-03`) — `DED` Watchdog Does Not Halt Execution Before Output or Roll Back State**
   - **Location:** `silisphere_v5_bench_sm86.cu:553-582, 730-752`, `silisphere_v5_arena.hpp:140-155`
   - **Evidence:** In `--dump-logits` (`:554-582`), all `n_steps` run to completion, advance recurrent state (`d_s_fast`, `d_u_state`, `d_k_ring`, `d_v_ring`, `d_conv_ring`), and write all logits to disk (`lf.write(...)` at `:570`) before `evaluate_canary_watchdog` is called at `:577`. Inside `silisphere_v5_arena.hpp:145-155`, `evaluate_canary_watchdog` is purely a host post-hoc classifier returning `WatchdogAction::SAFE_HALT_DED_ROLLBACK`. In `--bench-all` (`:744-750`), the `3/3 DED` check runs 8 steps and inspects `hcan` afterwards without halting mid-sequence or rolling back state.
   - **Impact:** `SAFE_HALT_DED_ROLLBACK` is post-hoc detection only; corrupted-weight logits are still computed, serialized, and left in recurrent state during multi-step runs.
   - **Fix:** Check canary status per step before committing logits/state, suppress output on DED, and snapshot/restore recurrent state for genuine rollback.

4. **`H4` (`Muse F-04`) — Batched `A_16` GEMV (`B=16`) Skips SECDED Check & In-Register Heal on Tiles `(bt, b0) != (0, 0)`**
   - **Location:** `silisphere_v5_kernels_sm86.cu:591-612` (specifically `:600`), contrast `silisphere_v5_kernels_sm86.cu:415, 472, 524-525`
   - **Evidence:** Inside `a16_gemv_batch_secded72_sm86`, `wv` is loaded fresh from `__ldg(&w_u4[...])` on every `(bt, b0)` iteration (`:598`), while `record_u4_secded72(wv, sce >> 16, can);` (which both checks ECC and heals `wv` in-register) executes ONLY `if (bt == 0 && b0 == 0)` (`:600`). For all subsequent batch rows (`bt=0, b0>=2` and `bt=8, b0>=0`), `dot16_u32pair_dp4a_r14` (`:604-610`) computes with the unhealed global-memory `wv`.
   - **Impact:** In `B=16` inference, rows `2..15` compute with unhealed corrupted weights even when `sec_cnt` logs a repair on row-pair `0`; the `3/3 SEC 0.0 diff` guarantee (measured only at `B=1`) does not hold for batched execution.
   - **Fix:** Call `secded72_check32_heal_dev` unconditionally whenever `wv` is loaded (deduplicating only telemetry counter increments on `bt == 0 && b0 == 0` if desired), or heal weights once per tile in shared memory.

5. **`H5` (`Muse F-05`) — Vacuous Train/Eval Hash Intersection & Multiple-Comparison Test-Set Selection on `T8192`**
   - **Location:** `train_and_verify_s189_silisphere.py:891-895, 963-976, 1035-1046, 1087-1098`
   - **Evidence:**
     - Line `892` hashes **8192-byte** `tr_train_bytes` chunks into `tr_hashes`, while lines `893-894` hash **512-byte** `tr_cal_bytes` and `ev_raw` chunks into `cal_hashes` and `ev_hashes`. Intersecting `tr_hashes & ev_hashes` (`:895`) compares SHA-256 digests of mismatched input lengths (`8192 B` vs `512 B`), which is mathematically vacuous; train/eval disjointness therefore rests solely on the trusted corpus manifest field `strict_sha256_doc_overlap_count == 0` (`:491`).
     - The same `ev_8192` split (`T8192_tail1024`) is reused for best-checkpoint selection during training (`:963-976` at steps `300, 500, 600`), `Block-H4` vs `Sloane Had.16.3` quantizer selection (`:1035-1046`), and the `silitrain` ES keep/reject decision (`:1087-1098`).
   - **Impact:** Split isolation between `train.bin` and `eval.bin` is not independently verified by the runner's byte-hash check, and `2.7349 BPB` reflects test-set model/checkpoint/quantizer selection rather than a single blind held-out evaluation.
   - **Fix:** Compare equal-length chunk hashes (or recompute document-level overlap directly) and perform checkpoint, rotation, and ES selection exclusively on `cal_chunks_512` before a single final `ev_8192` evaluation.

---

### MEDIUM Findings (`8`)

6. **`M1` (`Muse F-08` + `Vibe F2`) — Staging Artifacts Omit `KILL_FALSIFIED` / `KG-HS5-3=False`**
   - **Location:** `train_and_verify_s189_silisphere.py:1229-1259, 1305`, `staging/README.md`, `staging/config.json`, `staging/verification_receipt.json`
   - **Evidence:** Staging files (`verification_receipt.json`, `README.md`, `config.json`) are generated at `:1146-1266` BEFORE `build_stage2_verdict()` at `:1305`. None of the pre-publish staging artifacts record `KILL_FALSIFIED`, `KG_HS5_3=false`, or `overall_pass=false`; `README.md` presents `overhead=3.133%` without noting the failed gate.
   - **Impact:** Consumers inspecting the staged release metadata alone do not see the preregistered gate failure.
   - **Fix:** Generate staging metadata after `build_stage2_verdict()` and include explicit gate/status fields in `verification_receipt.json` and `README.md`.

7. **`M2` (`Muse F-06`, cf. `Vibe F4`) — `BOS=256` & Token Bounds Enforced Only in `--dump-logits` / `b == 0`**
   - **Location:** `silisphere_v5_bench_sm86.cu:536-545`, `silisphere_v5_kernels_sm86.cu:301-307`, `modeling_silisphere_v5.py:255-270, 750-802`
   - **Evidence:** `BOS_TOKEN_ID` validation exists only in `--dump-logits` (`bench_sm86.cu:536-545`); `inject_byteconv4_sm86` (`kernels_sm86.cu:302-307`) checks `0 <= tok < 260` ONLY when `b == 0` (leaving `b = 1..B-1` unchecked for out-of-range IDs!) and never enforces `t_pos == 0 => tok == 256`; Python `HoloSphereV5ForCausalLM.forward()` and `forward_step()` never enforce first-token `BOS=256`.
   - **Impact:** "Strict BOS=256 rejection" holds only for the `--dump-logits` CLI wrapper; the kernel and Python API accept arbitrary initial tokens and batched OOB tokens on `b > 0`.
   - **Fix:** Enforce `t_pos == 0 => tok == BOS_TOKEN_ID` and `0 <= tok < INPUT_VOCAB` across all batch rows `b` in CUDA and in Python `forward` / `forward_step`.

8. **`M3` (`Muse F-07`) — Incomplete PREREG Gate Coverage & `--check` Integrity Gaps**
   - **Location:** `train_and_verify_s189_silisphere.py:258-331, 1327-1348`
   - **Evidence:** `evaluate_gates_from_raw()` evaluates all required keys directly without optional-key skips, but omits checks on kernel count (`bench_kernels == 14`, `so_kernels == 14`), `secded72_sec_max_diff == 0.0`, training budget (`train_steps == 600`, `train_tokens == 19660800`), and `selected_had_mode` vs `nll`. Additionally, `run_check()` (`:1327-1348`) does not re-render/diff `STAGE2_REPORT.md` (missing `H1`), only checks files listed in `SHA256SUMS` (ignoring extra files), and combines integrity checks with `require_ok(re_gates["overall_pass"] is True)` (`:1335`), causing `--check` to exit `1` (`CHECK_FAILED`) even on an authentic `KILL_FALSIFIED` verdict.
   - **Impact:** Several preregistered/reported quantities are stored without gating, report drift passes `--check`, and `--check` cannot return `0` for valid negative verdicts.
   - **Fix:** Gate all preregistered invariants, verify `STAGE2_REPORT.md` matches `build_stage2_report(verdict)` and staging has zero unlisted files, and separate integrity validation from pass/fail exit policy.

9. **`M4` (`Muse F-09`) — Sequence-Mode `V_ring` Slot-0 Future Lookahead Leak**
   - **Location:** `modeling_silisphere_v5.py:601-617` (specifically `:602-608, 613`), contrast `modeling_silisphere_v5.py:825-833` and `silisphere_v5_kernels_sm86.cu:683-698`
   - **Evidence:** In `HoloSphereV5Block._feature_space_v_ring`, slot `0` (`k_idx=0`) uses `t0=0` and `t1=seg_len - 1` (`:603-608`), mixing future token `t1` (`63` for `T=512`, `1023` for `T=8192`) into `k_ring[:, 0]` and `v_ring[:, 0]`. Line `:613` sets `causal_ok = (slot_end <= t_pos) | (torch.arange(m, device=x.device).unsqueeze(0) == 0)`, allowing all positions `t_pos < seg_len - 1` to attend to future-derived slot `0`. While `T8192_tail1024` (`t_pos >= 7168 > 1023`) is unaffected, full-sequence `T512` calibration/eval runs (`cal_chunks_512` and `ev_512[:16]`) have future lookahead on positions `0..62`.
   - **Impact:** Sequence-mode `T512` ES/LoopCD calibration and `eval_k*_t512_bpb` metrics leak future slot-0 representations and diverge from causal `forward_step` / CUDA `vring_step_sm86` (`t_pos == 0` uses only `x_0`).
   - **Fix:** Remove the `| (arange == 0)` exception or populate slot `0` strictly from `t_pos == 0` so sequence mode and step mode match causally.

10. **`M5` (`Muse F-10`) — Non-Interleaved Latency & Two-Pass Latency/NVML Pairing Near `3.0%` Gate**
    - **Location:** `silisphere_v5_bench_sm86.cu:825-886` (specifically `:851-854, 872-886`)
    - **Evidence:** `measure_lat` measures `b1_k1_wb0` (`0.260416 ms`) and `b1_k1_wb1` (`0.268576 ms`) sequentially once each without A/B/B/A interleaving or variance reporting, and `measure_nvml` runs in a separate later pass (`:879-882`). *(Verification correction: `energy_tok_per_j` at `:854` IS computed from `tot_toks / nw.energy_j` within the same NVML pass, not from `measure_lat`'s `p.toks`; however `p.toks` and `p.avg_power_w`/`p.energy_tok_per_j` come from separate windows.)*
    - **Impact:** Because `woodbury_overhead_pct = 3.133%` sits `0.133 pp` above the `3.0%` kill gate, sequential single-order latency measurement is sensitive to thermal/boost drift across arms.
    - **Fix:** Interleave `wb=0` / `wb=1` replicates, report dispersion/CI, and record throughput/energy from matched thermal conditions.

11. **`M6` (`Muse F-11`) — Loader `config.json` Bypass, TOCTOU Window, and Fail-Open Receipt Check**
    - **Location:** `modeling_silisphere_v5.py:116-129, 667, 726`, `run_e2e_inference.py:60-64`
    - **Evidence:** `HoloSphereV5Config.from_json(root / "config.json")` (`modeling_silisphere_v5.py:667, 726`) uses `path.read_text()`, bypassing `_read_regular_bytes_safe`; `_read_regular_bytes_safe` (`:117-129`) uses `os.lstat` followed by `os.open(open_path, os.O_RDONLY)` without `os.O_NOFOLLOW` or `os.fstat(fd)`; and `run_e2e_inference.py:60-64` skips the `verification_receipt.json` SHA-256 check whenever the file is absent (`receipt_sha256_match = None`, `passed = True`).
    - **Impact:** Hardened loading and `--verify` fail-closed guarantees have bypasses on `config.json`, symlink swaps, and missing receipts.
    - **Fix:** Read `config.json` via `_read_regular_bytes_safe`, enforce `O_NOFOLLOW` + `fstat(fd)`, and fail `--verify` when `verification_receipt.json` is missing.

12. **`M7` (`Muse F-12`) — Unchecked Preregistered Anchors & External Unpinned Dependencies**
    - **Location:** `PREREG_W22_SILISPHERE_V5.json:6-18`, `train_and_verify_s189_silisphere.py:482-492, 517-546, 1000-1008, 1055-1056`
    - **Evidence:** `load_corpus_verified` verifies `manifest_sha256`, `train_bin_sha256`, and `eval_bin_sha256`, but the harness never checks `architecture_doc_sha256`, `corpus_manifest_pin_sha256`, or any of the four V4 anchors (`v4_ckpt_sha256`, `v4_config_sha256`, `v4_safetensors_sha256`, `v4_receipt_sha256`). Line `1000` loads `V4_CKPT_PATH` into `v4_ckpt` / `v4_sd` without verifying its SHA-256 and never uses it (`HoloSphereV4ForCausalLM.from_pretrained(V4_RELEASE_DIR)` loads `V4_RELEASE_DIR` directly). Training also imports code dynamically from `track-s116`, `track-s117`, `track-s114`, and `silitrain` without hash pinning.
    - **Impact:** V4 baseline identity and preregistered architecture/corpus pin hashes are unverified at runtime, and training is not self-contained within `track-s189-silisphere-v5/`.
    - **Fix:** Verify all `PREREG` `immutable_anchors` SHA-256 digests before evaluation, remove dead `v4_ckpt` load, and hash-pin or vendor required training helpers.

13. **`M8` (`Muse F-13`) — Mislabeled ES Polish `cal` vs `val` NLL & `LoopCD` Calibration Lacks `omega=0.0` Fallback**
    - **Location:** `train_and_verify_s189_silisphere.py:1053, 1080-1089, 1101-1111, 1284`, `STAGE2_REPORT.md:20-21`, `STAGE2_VERDICT.json:62-74`
    - **Evidence:** `raw_metrics["quality_and_quant"]["es_polish"]` (`:1284`) stores `before_val_nll = quant_arms[best_hm]["nll"]` (`1.89566`) and `after_val_nll = es_after_eval_nll` (`1.89568`), both measured on `ev_8192`, while `STAGE2_REPORT.md:20` labels them under `disjoint cal slice n=8` (the actual `es_before_cal_nll` is overwritten and discarded). Meanwhile, `LoopCD` calibration (`:1104`) searches `(-0.20, -0.10, 0.05, 0.10, 0.20, 0.30)` without `0.0` (`K=1`), selecting `best_omega = -0.20` and exporting `loopcd_w=-0.2` even though `cal_k2_nll = 1.5696 > cal_k1_nll = 1.5100` (and held-out `eval_k2_t512_bpb = 3.0021 > 2.9341`).
    - **Impact:** ES calibration provenance is mislabeled in the report, and a degrading `loopcd_w=-0.2` is exported as calibrated.
    - **Fix:** Store calibration and held-out eval NLLs separately, and include `K=1` (`omega=0.0`) as the winning baseline when `K=2` worsens calibration NLL.

---

### LOW Findings (`4` Target Defects + `1` Snapshot-Scope Note)

14. **`L1` (`Muse F-14` + `Vibe F3`) — `Makefile` `clean` Ignores `BUILD_DIR` Override & `run_sass_audit` Unguarded `max()`**
    - **Location:** `Makefile:55-57`, `train_and_verify_s189_silisphere.py:474-478`
    - **Evidence:** `clean:` uses literal `/tmp/s189_build/...` (safe against `CYA-GAP-03` unguarded variable deletes, but misses custom `BUILD_DIR`), and `run_sass_audit()` calls `max(stacks)`/`max(locs)` without guarding non-empty regex matches (raising `ValueError` instead of `S189Error` if `cuobjdump` format changes).
    - **Fix:** Use `${BUILD_DIR:?}` or keep consistent fixed path across targets, and guard `stacks`/`locs` non-empty in `run_sass_audit()`.

15. **`L2` (`Muse F-15`) — Non-Atomic Data Race on `can->last_syndrome_u32`**
    - **Location:** `silisphere_v5_kernels_sm86.cu:165`
    - **Evidence:** `can->last_syndrome_u32 = (syn1 << 8) | syn0;` writes unatomically across multiple threads inside the ballot guard while `sec_cnt`, `ded_cnt`, and `poisoned` use `atomicAdd`/`atomicOr`.
    - **Fix:** Replace with `atomicExch(&can->last_syndrome_u32, ...)`.

16. **`L3` (`Muse F-16`) — Overstated `"0 B HBM Vocab Tables"` Phrasing**
    - **Location:** `ARCHITECTURE_SILISPHERE_V5.md:9, 17`, `STAGE2_REPORT.md:7`, `silisphere_v5_bench_sm86.cu:111-118`, `modeling_silisphere_v5.py:709`
    - **Evidence:** CUDA `Monarch-3` factors (`B1, B2, B3, byte_bias`: `33,280 B` total) reside in device HBM (`d_b1_u4..d_bias_f16`) and stream into CTA SMEM each step; Python `HoloSphereV5ForCausalLM` materializes a `v5_basis` `[260, 512]` FP32 buffer (`532,480 B`). Only CUDA input injection (`inject_byteconv4_sm86`) is completely table-free.
    - **Fix:** State accurately: `"zero learned embedding table and zero dense 512x256 output projection in HBM (table-free CUDA byte inject; 33,280 B Monarch-3 FP16 head factors streamed to SMEM)"`.

17. **`L4` (`Muse F-17`) — Single-Vector `tree_reduce` & Coarse `cudaMemGetInfo` Allocation Checks**
    - **Location:** `silisphere_v5_bench_sm86.cu:589-636`
    - **Evidence:** `"0-ULP tree_reduce"` tests one 128-element sine vector, and `"0 B dynamic alloc / 1k steps"` uses coarse `cudaMemGetInfo` deltas outside graph instantiate/destroy (unable to detect sub-page driver-cached allocations).
    - **Fix:** Qualify claims as by-construction + spot-check, or add multi-scale adversarial vectors and allocation hooks.

- **Snapshot-Scope Note (`Muse F-18`, NOT a target repo defect):** Snapshot `staging/` intentionally omitted `.slhs`, `.safetensors`, and duplicate `.py` files per clean-snapshot rules; `sha256sum -c SHA256SUMS` on `$HOME/hf-releases/staging-silisphere-1.0/` passed `8/8` (`OK`).

---

## 3. R5 Checklist Summary (`1..8`)

| # | Audit Area | Adjudicated Status | Verified Source & Deterministic Evidence |
| :--- | :--- | :---: | :--- |
| 1 | Split isolation & token-weighted denominators | **FAIL (`H5`, `M4`)** | `_eval_token_weighted_nll` (`train...py:624-646`) uses uniform `tot_nll / tot_tok` across V4/V5/quant on `ev_8192` (`:1009-1039`) and `cal_tail_bytes` comes from `train.bin[-64KiB:]` (`:883-886`); **blocked by `H5`** (`8192 B` vs `512 B` SHA-256 comparison vacuous, `ev_8192` reused for checkpoint/had/ES selection) and `M4` (slot-0 lookahead on `T512`). |
| 2 | Input ortho, `Monarch-3` head & `A_16` ablation | **PASS (`L3` prose)** | `260/260` unique, `0` aliases, `0` off-diag dot proved identically in `test_s189_cpu.py:64-89`, `modeling_silisphere_v5.py:227-269`, `silisphere_v5_kernels_sm86.cu:310-320`; `Monarch-3` `16..16` paths verified in `test_s189_cpu.py:92-108` and `kernels_sm86.cu:1089-1202`; `Block-H4` (`17.78 dB`) vs `Sloane` (`17.61 dB`), `54` layers / `936,960` blocks / `0` syndromes checked at `train...py:684-685`. Minor phrasing overstatement `L3`. |
| 3 | SASS & build hygiene | **PASS (`L1`, `L4`)** | `make -B test-cpu audit-sass` (`CUDA_VISIBLE_DEVICES=""`) verified **`14/14` `bench` (`max_reg=40<=48, stack=0, local=0, ldl_stl=0`) + `14/14` `.so` (`max_reg=40<=48, stack=0, local=0, ldl_stl=0`)**, `-Wall -Wextra -Werror`, `make clean` clean (`/tmp/s189_build` absent). Kernel count gating in `M3`, `Makefile` `clean` nit in `L1`. |
| 4 | Non-vacuous parity & `BOS=256` contract | **PARTIAL (`M2`)** | Pairwise CUDA/PyTorch comparisons (`train...py:1170-1208`) and explicit `reset_state` before every arm (`bench_sm86.cu:546, 617, 642, 669, 788, 827`) confirm non-vacuous parity design (`1.669e-4 32/32`, `1.665e-4 delta=1.456`, `wb delta=0.375`, `2.518e-4 256/256` stored in `STAGE2_VERDICT.json:76-91`); **gapped by `M2`** (`BOS=256` rejected only in `--dump-logits`, `b > 0` OOB token check skipped in CUDA). |
| 5 | `Cayley-SU(2)`, `Woodbury r=4`, `64-bit` SECDED, IRIS | **FAIL (`H2`, `H3`, `H4`, `L2`)** | SECDED72 codec math (`modeling:165-179`, `arena.hpp:190-233`, `kernels:130-152`) and `bench --cpu-selftest` (`64+8` SEC + DED + Woodbury `7.39e-8` drift) pass; **blocked by `H4`** (`B=16` skips heal on `(bt,b0)!=(0,0)`), **`H3`** (DED never halts before output or rolls back), and **`H2`** (IRIS only echoes host argument). |
| 6 | Live `100 Hz` NVML telemetry & disclaimers | **PARTIAL (`M5`)** | `NvmlSampler100Hz` (`arena.hpp:370-459`) implements 10 ms thread-safe sampling + trapezoidal integration, gated `>=95 Hz` / `>=10` samples (`bench_sm86.cu:846`), and `UNCONTROLLED_LAPTOP_NOT_CLAIMED` + disclaimer appear consistently across `STAGE2_VERDICT.json`, `STAGE2_REPORT.md`, `staging/config.json`, `staging/verification_receipt.json`, `staging/README.md`; **gapped by `M5`** (non-interleaved `wb=0`/`wb=1` latency & separate NVML pass). |
| 7 | Honest failure (`KG-HS5-3`) & `--check` | **FAIL (`H1`, `M1`, `M3`, `M8`)** | Machine-readable `STAGE2_VERDICT.json` honestly records `KG_HS5_3=false`, `overall_pass=false`, `KILL_FALSIFIED` from `3.133446 > 3.0`, and `evaluate_gates_from_raw` has zero optional-key skips; **blocked by `H1`** (`STAGE2_REPORT.md:29` prints `3.133% <= 3.0%`), **`M1`** (pre-publish staging omits `KILL_FALSIFIED`), and **`M3`** (`--check` misses report text/extra files and exits `1` on valid `KILL_FALSIFIED`). |
| 8 | Static safety, hygiene & Py↔CUDA equivalence | **PARTIAL (`M6`, `M7`)** | `test_s189_cpu.py` (`3/3 -I` `58b8cad4...`) + `aletheia 2.1.0 audit-check` (`12/12` track + `7/7` staging, `0` leaks/safety/bare asserts), `torch.load(weights_only=True)`, seeded RNGs, and rotation/`dp4a`/radix-128 equivalence pass; **gapped by `M6`** (`config.json` bypass/TOCTOU/fail-open `--verify`) and **`M7`** (unchecked `PREREG` V4/arch/pin SHAs & external module dependencies). |

---

## 4. Deterministic CPU Verification Commands & Observed Results (`CUDA_VISIBLE_DEVICES=""`, `0` PyTorch)

1. **`test_s189_cpu.py` (`3x -I`: `-I -B`, `-I -O -B`, `-I -B -W error`):** **`3/3` bit-identical `PASS`** (`rc=0`, stdout SHA-256 `58b8cad4ef2d6b3d8fec42451b89070c864f046a400e5b7261a4b264e78af844`; `ortho`: `260` unique vectors / `max_offdiag_dot=0` / `hadamard_orth_exact_q=true`; `monarch3`: `16..16` paths; `hygiene`: `11` files; `ast`: `4` files / `162` scopes; `mock_dryrun`: `mock_overall=true`, `4013 B`; `neg_reg49_rejected=true`).
2. **`train_and_verify_s189_silisphere.py --ast-mock-dryrun` (`3x -I`):** **`3/3` bit-identical `PASS`** (`rc=0`, stdout SHA-256 `264c8e4d42828f5c702a74dc55522abd818d2a91595f174bf3a4cdf99b9d244e`).
3. **`train_and_verify_s189_silisphere.py --check` (`3x -I`):** **`3/3` bit-identical** (`rc=1`, combined output SHA-256 `d741b2a3b42e6e408e510679fc926f1736fbaa9c7eaf64f89f2f79ea84fa284d`; `S189Error: [CHECK_FAILED]`: `re_gates == verdict["gates"]` re-derived `KG_HS5_3=False`, `overall_pass=False`, `status=KILL_FALSIFIED`, triggering fail-closed `overall_pass is True` check at line `1335`).
4. **`make -B test-cpu audit-sass` + `make clean` (`CUDA_VISIBLE_DEVICES=""`):**
   - `g++ -O3 -std=c++20 -Wall -Wextra -Werror` (`silisphere_v5_cpu_test`, `rc=0`) + `silisphere_v5_bench --cpu-selftest` **`PASS`** (`CPU_SELFTEST_PASS secded72_bits=64+8 sloane_had16=OK loopcd_guard=1 wb_norm_drift=7.39e-08`).
   - `nvcc -O3 -std=c++20 -arch=sm_86 --Werror all-warnings`: `bench: kernels=14 max_reg=40 max_stack=0 max_local=0 ldl_stl=0`, `so: kernels=14 max_reg=40 max_stack=0 max_local=0 ldl_stl=0`.
   - `make clean`: `/tmp/s189_build` absent (`BUILD_DIR_CLEANED=1`).
5. **Staging Checksums (`$HOME/hf-releases/staging-silisphere-1.0/`):** `sha256sum -c SHA256SUMS` **`8/8 OK`** at snapshot creation.
6. **Aletheia `2.1.0` Safety & Host-Hygiene Scan (`--safety-scan --include-host-hygiene --strict-ancestors --safety-max-file-bytes 33554432 --json`):**
   - `track-s189-silisphere-v5/` (`12/12` files per-file): **`PASS`** (`passed=True`, `ancestor_permissions.passed=True`, `0` leaks/safety findings).
   - `staging-silisphere-1.0/` (`7/7` non-weight files per-file): **`PASS`** (`passed=True`, `ancestor_permissions.passed=True`, `0` leaks/safety findings).
   - This report (`AUDIT-S189-SILISPHERE-V5.md`): verified **`PASS`** post-write (`0` leaks/safety findings), and `$HOME/.cache/aletheia-snaps/silisphere_v5_audit/` permanently deleted (`SNAP_DELETED=1`).
