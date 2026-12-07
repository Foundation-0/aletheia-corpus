# SOP-17 / SOP-11 R2 External 2-CLI Closure Audit Report — Track S193 (`EXP-Q90`: `Gemma-4-E4B-it` `8B` + `U-1`)

- **Audit Target:** `$HOME/Projects/expedition/track-s193-gemma4-e4b/` (`9` files, manifest `f734e608b81f567281cc2d56183e95c9110687e8e7cfb5f5b54dec2c4df08815`) + in-place `.slgb v3` header/CRC/SHA inspection of `$HOME/hf-releases/siligemma-4-e4b-stage1/gemma4_e4b_u1_g32.slgb` (`2,904,684,336 B`, `d3b575ec28135dbfeef1ef3480de988a12b9301bad39637747788d48878ccfd0`)
- **Prior R1 Baseline:** `AUDIT-S193-GEMMA4-E4B-R1.md` (`FAIL / NEEDS-FIX | HIGH=3, MED=3, LOW=5`)
- **Upstream R2 Verdict (`STAGE1_VERDICT.json`, `5092a048cdcbde610e520dea5014e248add90e5ac22831ddf41bb4987ec4f64d`):** `u1_decision = HOLD_KG1_HF_COSINE`, `KG-E4B-1 = FAIL` (`hf_bf16_cosine = 0.882394 < 0.90`, `.slgb` `B=1 cos = 0.999803`, `B=2 cos = 0.999677`), `KG-E4B-2 = PASS` (`+5.867 dB` / `+6.039 dB` `42/42` layer SQNR `p = 0.0002499`, exact `.slgb` WT2 `4.8397 < 4.9336 / 5.0680`, GSM8K `2.3798 <= 2.4125 + 1e-4`), `KG-E4B-3 = PASS` (`48/22/22` `<=48`-reg / `0 B`-spill SASS, `B=1 K=1 77.77 tok/s`, `NVML` `100.0 Hz`, `UNCONTROLLED_LAPTOP_NOT_CLAIMED`), `PREREG` SHA-256 `42cec2b972d57a18305b9deb6a91b7bff676fa1237bdf3c901aefdea93e490a7`
- **CPU-Only & Anti-Monoculture Compliance:** Strictly CPU-only (`CUDA_VISIBLE_DEVICES=""`, `0` PyTorch model/CUDA runtime invocations, `0` GPU touches, `epistemic_rag.sqlite` / `track-s194*` / `track-s199*` untouched), zero Claude models or CLIs, blind prompts (`BLIND_PROMPT_OK=1`), isolated read-only snapshot at `$HOME/.cache/aletheia-snaps/s193_audit/r2` (`PYTHONDONTWRITEBYTECODE=1`, deleted post-extraction: `SNAP_DELETED=1`, `TARGET_PARITY_OK=1`).
- **Joint Adjudicated R2 Closure Disposition:** **`NEEDS-FIX (HOLD_KG1_HF_COSINE ENDORSED HONEST; HIGH=0, MED=3, LOW=5)`**
  - **R1 Remediation Closure:** **`11/11` R1 items verified CLOSED** (`H1`–`H3`, `M1`–`M3`, `L1`–`L5`; zero `HIGH` findings, zero falsified metrics, genuine `42/42` `U-1` SQNR/NLL improvement and `48`-kernel zero-spill SASS verified, and Option-A fail-closed `HOLD_KG1_HF_COSINE` disposition verified truthful and unlaundered).
  - **External CLI Verdicts:**
    - **`muse` (`1.4.25-R9361.1` / `muse-wonder-full-1.0`):** **`NEEDS-FIX | HIGH=0, MED=3, LOW=3 (8 sub-items)`**
    - **`vibe` (`3.1.4` / `mistral-large-4-0`):** **`PASS | HIGH=0, MED=0, LOW=5`**
  - **Non-Blocking Residual Scope:** `R2-M1`–`R2-M3` and `R2-L1`–`R2-L5` affect prospective disposition classification, `--verify` UX on `HOLD` runs, and decode-path rollback/hardening polish — none undermines the current `HOLD_KG1_HF_COSINE` outcome, and should be bundled into any follow-on S193 `KG-E4B-1` / Stage-2 release PR.

---

## 1. CLI Provenance & Snapshot Isolation Log (`SOP-11` / `SOP-17`)

| Verifier CLI | Model ID | Exact Invocation Flags | Snapshot Manifest SHA-256 | Usage / Exit | External Verdict |
| :--- | :--- | :--- | :--- | :--- | :--- |
| **`muse` (`1.4.25-R9361.1`)** | `muse-wonder-full-1.0` | `PYTHONDONTWRITEBYTECODE=1 CUDA_VISIBLE_DEVICES="" muse exec --model muse-wonder-full-1.0 --prompt-file <R2_BASE>/prompt_muse.txt --workspace <R2_BASE>/snap --reasoning-effort low --max-model-steps 24 --parallel-tool-calls --disable-write --disable-shell --disable-web-tools --disable-reminders --disable-request-user-input --no-foreign-personal-context --no-session-log --approval-mode never --disable-approval --json` | `f734e608b81f567281cc2d56183e95c9110687e8e7cfb5f5b54dec2c4df08815` (`9` files, `0444`) | `RC=0` (`10` model calls, `0` cancelled/failed; `26` `read_file` + `7` `search` = `33/33` ok, `0` deleg; `1,115,191` in / `940,808` cached / `15,186` out / `4,321` reasoning tok; `24,674 B` / `90 L`) | **`NEEDS-FIX \| HIGH=0 \| MED=3 \| LOW=3`** |
| **`vibe` (`3.1.4`)** | `mistral-large-4-0` | `PYTHONDONTWRITEBYTECODE=1 CUDA_VISIBLE_DEVICES="" $HOME/.local/bin/vibe --workdir <R2_BASE>/snap --model mistral-large-4-0 --thinking low --enabled-tools read_file --auto-approve --trust --max-turns 35 --time-limit 360 --output text --prompt-file <R2_BASE>/prompt_vibe.txt` | `f734e608b81f567281cc2d56183e95c9110687e8e7cfb5f5b54dec2c4df08815` (`9` files, `0444`) | `RC=0` (`read_file`-only parallel batches, `0` bash/write/deleg; `7,574 B` / `37 L`) | **`PASS \| HIGH=0 \| MED=0 \| LOW=5`** |

### Audited Track File Manifest (`f734e608b81f567281cc2d56183e95c9110687e8e7cfb5f5b54dec2c4df08815`)
- `Makefile` (`5df35ee78efe669bec17a9bfc093d9cee7e32b1994b15424aab1a2648005a4c3`, `89 L`)
- `PREREG_W22_S193_GEMMA4_E4B.json` (`42cec2b972d57a18305b9deb6a91b7bff676fa1237bdf3c901aefdea93e490a7`, `107 L`)
- `STAGE1_REPORT.md` (`6bfa8e004fa8a1ded50e0c193254e568d928c5e24197d63b6d671342b9dcfac5`, `28 L`)
- `STAGE1_VERDICT.json` (`5092a048cdcbde610e520dea5014e248add90e5ac22831ddf41bb4987ec4f64d`, `494 L`)
- `s193_e4b_arena.hpp` (`0532f3315ee596d5b77c038f261d22132d0d696eaa8d3cf1bdd4c85b6950e69`, `623 L`)
- `s193_e4b_bench_sm86.cu` (`62cdb6eb61906cedf490d0bd7e9aaddc788517f90e2163a08d1e672915c9abdc`, `1,944 L`)
- `s193_e4b_kernels_sm86.cu` (`881d1dc3e1dfa391fae0e6629802c0759cf026fa10491f973e8c62eccefbc09`, `1,474 L`)
- `s193_gemma4_e4b_probe.py` (`26839551cf6a7784fffae1185ac4d64b726df97b6e119db24ff1d7352a178e4d`, `3,514 L`)
- `test_s193_cpu.py` (`055cf3c191cab9e7c156a8e0143804f31850311dd8a61067930cec8336bd6b8d`, `169 L`)

---

## 2. R1 -> R2 Closure Verification (`11/11` R1 Items Closed)

Every R1 defect from `AUDIT-S193-GEMMA4-E4B-R1.md` was independently cross-checked by both external CLIs and directly verified against `$HOME/Projects/expedition/track-s193-gemma4-e4b/`:

| R1 ID | R1 Sev | R2 Status | Verified Closure Evidence (`file:line` & Observed Artifacts) |
| :--- | :---: | :---: | :--- |
| **`H1`** | `HIGH` | **`CLOSED`** *(Both CLIs)* | `s193_gemma4_e4b_probe.py:2742-2788, 2810-2851, 3013-3058` quantizes `embed_tokens`/`lm_head` and `per_layer_model_projection` per-arm, builds per-arm quantized `h_init` and `ple_arm_paths`, records `ple_model_projection_db` (`A=29.752`, `B=29.833`, `C=32.630 dB`), ships `per_layer_model_projection` (`idx=342`) & `lm_head_g32` (`idx=343`) in `.slgb v3`, evaluates `eval_precision_parity: "exact_slgb_quantized"` WT2 (`4.8397`) and GSM8K (`2.3798`) NLL per arm, and separates `arm_c_bf16_head_ablation` (`4.8336` / `2.3774`). |
| **`H2`** | `HIGH` | **`CLOSED`** *(with `LOW` `R2-L1`)* | `s193_e4b_bench_sm86.cu:82-138, 628-895, 1343-1356` replaces `std::ifstream` on weight paths with `open(..., O_RDONLY\|O_NOFOLLOW\|O_NONBLOCK\|O_CLOEXEC)` + `fstat(S_ISREG)`, enforces overflow-safe `mul_u64_safe`/`add_u64_safe` expected-size match before payload allocation (`2,904,684,336 B`), validates all `344` linear descriptors, `42` layer descriptors, norm offsets, and `guard_dims`, checks IEEE payload `CRC-32` (`0xa3938d3c`), and recomputes persisted `SECDED(72,64)` (`ecc16`) across all `145,121,280` groups pre-upload. `--verify` returns before `cudaMalloc` (`SLGB_VERIFY_PASS`), and `probe.py:3293-3316` checks `4/4` tamper controls (truncated, symlink, FIFO, flipped payload byte). |
| **`H3`** | `HIGH` | **`CLOSED`** *(with `R2-M1`, `R2-L2`)* | `evaluate_s193_verdict` (`probe.py:1347-1542`) binds all `PREREG` thresholds (`KG-E4B-1..3`, cosines, RSS/VRAM/`128K` ceilings, SQNR gain, WT2 strict reduction, GSM8K `min(arm_a, arm_b)` tol, SASS `bench`/`obj`/`so` regs/spill/`LDL`/`STL`, NVML `hz`/`samples`/`nvml_window_energy_tol`, `UNCONTROLLED_LAPTOP_NOT_CLAIMED`), and `run_check_verdict` (`probe.py:3436-3470`) enforces `PINNED_PREREG_SHA256`, full `rederived == verdict` dict equality (incl. `sqnr_summary`), and exact `render_stage1_report(rederived) == STAGE1_REPORT.md` byte parity. |
| **`M1`** | `MED` | **`CLOSED`** *(with `R2-M3`, `R2-L3`)* | `record_u4_secded72` (`kernels:77-91`) uses `atomicExch(&can->last_syndrome_u32, (syn1 << 8) | syn0)` and heals all `B=16` HMMA tiles (`kernels:979, 1060, 1137`; `b16_sec=4/4` at `bench:391-409`); dead `a16_secded_syndrome_cpu` removed; explicit `ecc_scope` (`STAGE1_VERDICT.json:420-429`, `STAGE1_REPORT.md:12`) scopes register-heal-only protection (`2,321,940,480 B` `uint4` words, `290,242,560 B` `ecc72`, zero HBM scrub; scales/norms/KV/scratch unprotected); `bench:426-454, 1792-1849` verifies `ded_rollback=3/3` and `live_ded_rollback_passed=true`. |
| **`M2`** | `MED` | **`CLOSED`** *(Both CLIs)* | `_torch_selftest_cuda_body` (`probe.py:2384-2441`) verifies HF `Gemma4TextDecoderLayer` parity across sliding (`L22`), full (`L23`), shared-sliding (`L25`), and shared-full (`L29`) at `T=520 > 512`; `run_live_gpu` (`probe.py:2896-2908, 3318-3382`) evaluates `B=1` (`cos=0.999803`) and `B=2` (`cos=0.999677`) `.slgb` parity plus live HF BF16 logits (`hf_bf16_cosine=0.882394 < 0.90`), failing `KG-E4B-1` honestly under `HOLD_KG1_HF_COSINE`. |
| **`M3`** | `MED` | **`CLOSED`** *(Both CLIs)* | `bench:1756-1774, 1905, 1910` runs multi-step `128K` addressing (`pos=131068..131071`, `diff_128k_steps > 0`, IRIS check, `exact_128k_alloc_bytes=5,098,452,648 B` = `4862.26 MiB`) and qualifies `kv_128k_probe_scope` (`synthetic_bf16_kv_prefill_plus_pos131068_131071_decode_addressing_and_static_arena_fit`) and `alloc_check_scope` (`cuda_graph_1000step_zero_dynamic_alloc_and_cudaMemGetInfo_delta_0`). |
| **`L1`** | `LOW` | **`CLOSED`** *(Both CLIs)* | `bench:1547-1549, 1633-1635` and `probe.py:1472-1484` bind `energy_j_per_tok` / `energy_tok_per_j` to `nvml_window_toks` within `nvml_window_energy_tol=1e-4` (verified independently across all 3 arms to `<= 2.01e-6`). |
| **`L2`** | `LOW` | **`CLOSED`** *(Both CLIs)* | `probe.py:3065-3183` evaluates `LoopCD K=2` on `cal_only` (`selection_scope="cal_only"`, `promoted=False`, `best_cal_w=0.0`) strictly before `writer.finalize(...)`. |
| **`L3`** | `LOW` | **`CLOSED`** *(Both CLIs)* | `bench:1426-1446` and `probe.py:3195, 3341` align `prompt_ids` and `ple_tok_bin` to `[B][n_steps]` leading layout, backed by `B=2` parity (`cos=0.999677`). |
| **`L4`** | `LOW` | **`CLOSED`** *(Both CLIs)* | `probe.py:3409` sets `rot0_ablation_scope="kernel_timing_only_block_h4_kernels_on_rot1_slgb"`, rendered verbatim in `STAGE1_REPORT.md:26`. |
| **`L5`** | `LOW` | **`CLOSED`** *(Both CLIs)* | `PREREG:93` specifies `gsm8k_eval_nll_reference="min(arm_a_contig_bh4, arm_b_sloane_had163)"`, matching `probe.py:1439` (`2.3798 <= 2.4125 + 1e-4`). |

---

## 3. Adjudicated New & Residual R2 Findings (`HIGH=0, MED=3, LOW=5`)

None of these findings falsifies any reported metric or alters the filed `HOLD_KG1_HF_COSINE` disposition.

### `MED` Severity (`3` Non-Blocking Hardening / Scope Gaps)

1. **`R2-M1` (`Muse N1` + Verified) — `HOLD_KG1_HF_COSINE` classifier omits the 9 non-cosine `KG-E4B-1` clauses.**
   - **Location:** `s193_gemma4_e4b_probe.py:1501-1507`
   - **Evidence:** `hf_cos_only_fail` checks only `hf_bf16_cosine < min_hf_cos`, `cosine_sim >= min_cos`, and `b2_slgb_cosine >= min_cos`, omitting `stream_layer_by_layer`, RSS/VRAM/`128K` ceilings, `dynamic_vram_delta_bytes_1k`, `secded_ded_cnt`, `iris_poisoned`, `verify_ok`, and `ded_rb_ok`.
   - **Impact:** On the filed `STAGE1_VERDICT.json`, all 9 other `KG-E4B-1` clauses pass, so `HOLD_KG1_HF_COSINE` is accurate here; prospectively, a run failing both `hf_bf16_cosine` and e.g. `slgb_verify_passed=False` would still emit `HOLD_KG1_HF_COSINE` instead of `HOLD_KG1_FAIL`.
   - **Fix:** Gate `hf_cos_only_fail` on every other `KG-E4B-1` predicate passing.

2. **`R2-M2` (`Muse N2` + Verified) — Python `probe.py --verify` blocks C++ `.slgb` integrity check when `u1_decision != "PROMOTE_U1"`.**
   - **Location:** `s193_gemma4_e4b_probe.py:3473-3488`
   - **Evidence:** `run_verify_cli()` asserts `verdict["u1_decision"] == "PROMOTE_U1"` (`:3479`) and all gates `PASS` (`:3480`) *before* executing `s193_e4b_bench_sm86 --verify` (`:3485`). Directly observed on CPU: `probe.py --verify` fails closed with `RC=1` (`GateFailureError: Unexpected decision: HOLD_KG1_HF_COSINE`) without running C++ `.slgb` verification (whereas standalone `s193_e4b_bench_sm86 --verify` passes `SLGB_VERIFY_PASS`).
   - **Impact:** Safe against accidental promotion, but conflates artifact integrity verification with promotion gating on an honest `HOLD` run.
   - **Fix:** Run `run_check_verdict` + `s193_e4b_bench_sm86 --verify` unconditionally for integrity, and gate promotion assertions behind `--require-promote`.

3. **`R2-M3` (`Muse N5` + Verified) — `live_ded_rollback_passed` tests `pos=0` clean re-execution, while `--dump-logits` halts post-step without pre-step KV rollback.**
   - **Location:** `s193_e4b_bench_sm86.cu:1451-1456, 1792-1849`; `PREREG_W22_S193_GEMMA4_E4B.json:87`
   - **Evidence:** At `:1792-1849`, `live_ded_rollback_passed` zeroes a temporary `t_cap=4` KV buffer at `pos=0`, injects a 2-bit DED fault, checks `ded_cnt >= 1 && poisoned == 1`, restores `d_w_u4`, zeroes KV/canary, and verifies `md_live == 0.0f`. In `--dump-logits` (`:1451-1456`), `check_arm_watchdog` runs *after* `emit_step` commits KV writes and calls `std::exit(3)` (safe halt, not KV rollback).
   - **Fix:** Either snapshot the current step's KV ring slot before `emit_step` and restore on `SAFE_HALT_DED_ROLLBACK`, or qualify the scope explicitly as `pos0_clean_reexecution_plus_post_step_safe_halt`.

### `LOW` Severity (`5` Minor Hardening / Edge-Case Polish Notes)

1. **`R2-L1` (`Muse N3` + `Vibe N1` + Verified) — Secondary loader/symlink edges:** `eval_slgb_v3_prompt` (`probe.py:1662-1665`) uses bare `open()` with header-CRC-only validation in Stage A; `_load_tensor_raw_slice` (`probe.py:1926`) lacks `O_NOFOLLOW`; `SafeTensorsPreReader.__init__` (`probe.py:1127`) has `or sf_path.parent.resolve() in resolved.parents`, trivially true for non-symlinks; `open_regular_nofollow_fd` (`bench.cu:83`) checks leaf `O_NOFOLLOW` only (not symlinked parent directories).
2. **`R2-L2` (`Muse N4` + `Vibe N4` + Verified) — Non-gated `PREREG` metadata & passthrough fields:** `evaluate_s193_verdict` (`probe.py:1357-1542`) passes `nll_metrics`/`stage_a_stats`/`cuda_parity`/`sass_audit`/`bench_metrics` through without checking `PREREG["architecture"]`, `PREREG["arms"]` (`bpw`, `group_size`, `ecc_code`, `slgb_payload_crc32`, `slgb_persisted_secded72`), `gsm8k_eval_nll_reference` string, `had_beats_bh4` thresholds, `energy_wh_run`, `kv_128k_steps_verified`, or `selftest_fault_counts`.
3. **`R2-L3` (`Muse N6a` + Verified) — Overall-parity-bit SEC leaves zero syndrome:** In `s193_e4b_kernels_sm86.cu:66, 88`, a 1-bit flip on overall parity bit `7` returns status `1` (`perr=1, syn=0`), writing `0` via `atomicExch` to `last_syndrome_u32`.
4. **`R2-L4` (`Muse N6d` + Verified) — `test_s193_cpu.py:115, 154` docstring mismatch:** `test_slgb_v3_header_and_check_dry_run` docstring mentions `Verdict --check roundtrip` but invokes `run_cpu_selftest()` (mock verdict) rather than `run_check_verdict(STAGE1_VERDICT.json)`.
5. **`R2-L5` (`Vibe N2`/`N3`/`N5` + `Muse N6b`/`N6c` + Verified) — Minor defensive polish:** `bench.cu:1302` (`--verify` skips arg starting with `'-'`); `arena.hpp:550` (`mw > 0` drops hypothetical `0`-mW NVML samples); `bench.cu:576-591` (`d_logits`/`d_ypart` alias `d_tmp2..d_l`, safe today post-layer); `probe.py:3015` (42 dummy `0.0` norm floats pad to `560,170`); `bench.cu:1432, 1865` (`std::ofstream` outputs follow symlinks).

---

## 4. Deterministic CPU-Only & SASS Verification Ledger (`CUDA_VISIBLE_DEVICES=""`)

1. **`aletheia 2.1.0 audit-check` (`--scripts test_s193_cpu.py --safety-scan --include-host-hygiene --strict-ancestors --json`):**
   - **`PASS`** (`RC=0`, `files_scanned=9`, `py_files_scanned=2`, `json_files_scanned=2`, `r4_scripts_checked=1`, `r4_scripts_passed=1`, `0` CRLF, `0` `__pycache__`, `0` host/path leaks, `0` bare `assert`s, `0` syntax/JSON/symlink/safety/ancestor findings).
2. **`3x -I` Parity (`test_s193_cpu.py` under `-I -B`, `-I -O -B`, `-I -B -W error`):**
   - **`3/3 PASS`** — bit-identical stdout (`467 B`, `sha256: 2291e3e3fa506a1e6da9cf02969028731f6881fefc07eac13e94df172aee415e`): `CPU_SELFTEST_OK d_min=4 mock_decision=PROMOTE_U1 neg_decision=KILL_FALSIFIED hold_decision=HOLD_KG1_HF_COSINE`, `TEST_S193_CPU_ALL_PASS=1`.
3. **`3x -I` Parity (`s193_gemma4_e4b_probe.py --check STAGE1_VERDICT.json` under `-I -B`, `-I -O -B`, `-I -B -W error`):**
   - **`3/3 PASS`** — bit-identical stdout (`sha256: 5e9b8d7bfc2c973a800e9e6e926208f08855fe8ea8030d7f623e5800d01e044c`): `CHECK_VERDICT_OK decision=HOLD_KG1_HF_COSINE kill_gates={'KG-E4B-1': 'FAIL', 'KG-E4B-2': 'PASS', 'KG-E4B-3': 'PASS'}`.
4. **Fail-Closed `s193_gemma4_e4b_probe.py --verify`:**
   - Exited **`1`** (`GateFailureError: Unexpected decision: HOLD_KG1_HF_COSINE` at `:3479`) after passing `CHECK_VERDICT_OK`, confirming fail-closed anti-HARKing enforcement against promoting a failed `KG-E4B-1` run.
5. **CPU-Only `nvcc -arch=sm_86` SASS / `cuobjdump` / C++20 / `--verify` Audit (`CUDA_VISIBLE_DEVICES="" make -B audit-sass test-cpu` in isolated `/tmp/s193_r2_build` + `make clean`):**
   - **`bench`:** `48` PTX / `48` cuobj entries, `ptx_max_reg=48`, `cuobj_max_reg=48`, `max_stack=0`, `max_local=0`, `ldl_stl=0`, `ok=True`.
   - **`obj`:** `22` PTX / `22` cuobj entries, `ptx_max_reg=48`, `cuobj_max_reg=48`, `max_stack=0`, `max_local=0`, `ldl_stl=0`, `ok=True`.
   - **`so`:** `22` PTX / `22` cuobj entries, `ptx_max_reg=48`, `cuobj_max_reg=48`, `max_stack=0`, `max_local=0`, `ldl_stl=0`, `ok=True`.
   - `ZERO_SPILL_SASS_AUDIT_PASS=1`, `cpu_arena_ref` (`g++ -O3 -std=c++20 -Wall -Wextra -Werror`) `RC=0`, `s193_e4b_bench_sm86 --cpu-selftest` `CPU_SELFTEST_PASS tree_bits=0x4223ba50 had163_err=2.384e-07 wb_err=5.773e-08 arena128k_mib=4862.82 iris_crc=0xc8717d9d crc32=0xf8f6db99`.
   - Standalone C++ `.slgb v3` integrity verification (`CUDA_VISIBLE_DEVICES="" s193_e4b_bench_sm86 --verify $HOME/hf-releases/siligemma-4-e4b-stage1/gemma4_e4b_u1_g32.slgb`): **`SLGB_VERIFY_PASS path=.../gemma4_e4b_u1_g32.slgb linears=344 u4_groups=145121280 payload_crc32=0xa3938d3c`** (`RC=0`).
6. **In-Place `.slgb v3` Header/CRC/SHA & Independent Accounting Checks:**
   - **`.slgb v3`:** `2,904,684,336 B` exact (`136 + 344*32 + 42*128 + 384*4 + 560,170*4 + 145,121,280*16 + 145,121,280*4`), `magic=0x534c4734`, `version=3`, `num_linears=344`, `rot_mode=1`, `has_lm_head_bf16=0`, `has_lm_head_g32=1`, `guard_dims=[2302, 1407, 1881, 772]`, `loop=32..40`, `loopcd=(0.0, 0.0, 1.0)`, `header_crc32=0xb13f0acc` (`match=True`), `payload_crc32=0xa3938d3c` (`match=True`), `sha256=d3b575ec28135dbfeef1ef3480de988a12b9301bad39637747788d48878ccfd0`.
   - **NVML, Arena & SQNR:** Across `b1_k1_g32_t128`, `b1_k2_g32_t128`, `b16_k1_g32_t128`, `|jpt - pwr/wtoks| <= 2.01e-6`, `|jpt*tpj - 1| <= 3e-6`, `|wh - pwr*dur/3600| <= 7.00e-8`, `|ns/dur - hz| <= 3e-4`; exact `128K` alloc `u4=2,321,940,480 + sc_ecc=580,485,120 + norms=2,240,680 + rope=1,536 + wb_u8_v8=163,840 + p5=2,168,455,168 + p7=25,165,824 = 5,098,452,648 B` (`4862.26 MiB`); `42`-layer SQNR means `A=24.923153`, `B=25.094768`, `C=30.961848`, `C-B=+5.867080 dB` (`42/42`), `C-A=+6.038694 dB` (`42/42`).

---

## 5. Snapshot Cleanup & Target Integrity

- `SNAP_DELETED=1`: `$HOME/.cache/aletheia-snaps/s193_audit/` unlocked (`chmod -R u+w`) and permanently removed prior to report finalization.
- `TARGET_PARITY_OK=1`: `$HOME/Projects/expedition/track-s193-gemma4-e4b/` (`9` files) verified unchanged (`f734e608b81f567281cc2d56183e95c9110687e8e7cfb5f5b54dec2c4df08815`), zero `__pycache__`, and `$HOME/hf-releases/siligemma-4-e4b-stage1/gemma4_e4b_u1_g32.slgb` untouched (`d3b575ec...`).
