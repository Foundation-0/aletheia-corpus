# SOP-17 R1 External 2-CLI Adversarial Audit Report — Track S193 (`EXP-Q90`: `Gemma-4-E4B-it` `8B` + `U-1`)

- **Audit Target:** `$HOME/Projects/expedition/track-s193-gemma4-e4b/` (`9` files, manifest `031e52b84f20612cf4c009c7dd338d8ad9d8a95cd1739f668c0b2f2d4eb79717`) + external `.slgb v3` header/CRC/SHA inspection of `$HOME/hf-releases/siligemma-4-e4b-stage1/gemma4_e4b_u1_g32.slgb` (`2,614,441,776 B`, `b19c1735c33974d0a6267e981a7925ea54f641fc34cc659c3a7193d15df35cc0`)
- **Claimed Upstream Verdict:** `STAGE1_VERDICT.json` (`ad33224a59de52775913049cc277fee6684b11541e49592fe91b39fe3a9eef0d`): `u1_decision = PROMOTE_U1`, `KG-E4B-1 = PASS`, `KG-E4B-2 = PASS`, `KG-E4B-3 = PASS`, `provenance_tag = UNCONTROLLED_LAPTOP_NOT_CLAIMED`
- **CPU-Only & Anti-Monoculture Compliance:** Strictly CPU-only (`CUDA_VISIBLE_DEVICES=""`, `0` PyTorch model/CUDA runtime invocations, `0` GPU touches, `track-s191*`/`track-s192*`/`track-s194*`/`epistemic_rag.sqlite` untouched), zero Claude models or CLIs, blind prompts (zero verifier model, vendor, tier, or CLI names inside prompts; `BLIND_PROMPT_OK=1`), isolated read-only snapshot at `$HOME/.cache/aletheia-snaps/s193_audit/r1` (`PYTHONDONTWRITEBYTECODE=1`, deleted post-verdict: `SNAP_DELETED=1`, `TARGET_PARITY_OK=1`).
- **Combined External Audit Disposition:** **`FAIL / NEEDS-FIX`** (`HIGH=3, MED=3, LOW=5`; `muse`: **`FAIL | HIGH=3 | MED=3 | LOW=4`**, `vibe`: **`NEEDS-FIX | HIGH=0 | MED=1 | LOW=4`**). While the `342` per-layer decoder linear weights show a genuine, leakage-free `U-1` (`Sloane Had.16.3 + Zero-Perm ActGram-EF`) `+5.867 dB` / `+6.039 dB` (`42/42` layers, `p=0.0002499`) SQNR gain and `48`-kernel `<=48`-reg / `0 B`-spill `sm_86` execution, three blocking `HIGH` defects prevent promoting `STAGE1_VERDICT.json` / `gemma4_e4b_u1_g32.slgb` without a patch.

---

## 1. CLI Provenance & Snapshot Isolation Log

| Verifier CLI | Model ID | Exact Invocation Flags | Snapshot Manifest SHA-256 | Usage / Exit | External Verdict |
| :--- | :--- | :--- | :--- | :--- | :--- |
| **`muse` (`1.4.25-R9361.1`)** | `muse-wonder-full-1.0` | `PYTHONDONTWRITEBYTECODE=1 CUDA_VISIBLE_DEVICES="" muse exec --model muse-wonder-full-1.0 --prompt-file <BLIND_MUSE_PROMPT> --workspace <RO_SNAP_DIR> --reasoning-effort low --max-model-steps 24 --parallel-tool-calls --disable-write --disable-shell --disable-web-tools --disable-reminders --disable-request-user-input --no-foreign-personal-context --no-session-log --approval-mode never --disable-approval --json` | `031e52b84f20612cf4c009c7dd338d8ad9d8a95cd1739f668c0b2f2d4eb79717` (`9` files, `0444`) | `RC=0` (`11` model calls, `17` `read_file` + `9` `search`, `26/26` ok, `0` deleg; `1,157,817` in / `1,000,188` cached / `16,712` out / `11,404` reasoning tok; `10,641 B`) | **`FAIL \| HIGH=3 \| MED=3 \| LOW=4`** |
| **`vibe` (`3.1.4`)** | `mistral-large-4-0` | `PYTHONDONTWRITEBYTECODE=1 CUDA_VISIBLE_DEVICES="" $HOME/.local/bin/vibe --workdir <RO_SNAP_DIR> --model mistral-large-4-0 --thinking low --enabled-tools read_file --auto-approve --trust --max-turns 35 --time-limit 360 --output text --prompt-file <BLIND_VIBE_PROMPT>` | `031e52b84f20612cf4c009c7dd338d8ad9d8a95cd1739f668c0b2f2d4eb79717` (`9` files, `0444`) | `RC=0` (`read_file`-only, `0` shell/write/deleg; `25` lines / `5,434 B`) | **`NEEDS-FIX \| HIGH=0 \| MED=1 \| LOW=4`** |

### Audited Snapshot File Manifest (`031e52b84f20612cf4c009c7dd338d8ad9d8a95cd1739f668c0b2f2d4eb79717`)
- `Makefile` (`af56505ca46273da83cdc9562b44f775f28f95494583c149b6c5509c1ab3bded`)
- `PREREG_W22_S193_GEMMA4_E4B.json` (`c5bf8013eb7bd7d64112aa8395c557c6f82cd46277cb8ae716b1a93506413d52`)
- `STAGE1_REPORT.md` (`1a180686c911dfbb26d611f2e9146f7ca3cbc8efd47e3c581f4ebc8b433dced9`)
- `STAGE1_VERDICT.json` (`ad33224a59de52775913049cc277fee6684b11541e49592fe91b39fe3a9eef0d`)
- `s193_e4b_arena.hpp` (`d5ad59dd34b21b07909614782106c30dd4f5aba406c9214585ba9f3bc7eabf85`)
- `s193_e4b_bench_sm86.cu` (`80eebafb4714ee624db82632091f533a5df09189da8896ded44f14d81f0569de`)
- `s193_e4b_kernels_sm86.cu` (`a7f4ddd5fa32f6cc3ae47be8fd6a618a968160b05ce8a3670e13ad023ecf69e4`)
- `s193_gemma4_e4b_probe.py` (`fed1e01930d75831694bc26d2f6056ed59d9bc6b5ed4705ed6d22d6de8348123`)
- `test_s193_cpu.py` (`4ae519a4f47e09bdc3de0897f1f373fc0903d1dc0a04c815c68f737c63bf1727`)

---

## 2. Reconciled Findings & Defect Registry

Every finding below was identified by one or both external non-Claude CLIs and directly verified against the frozen source lines in `$HOME/Projects/expedition/track-s193-gemma4-e4b/`.

### `HIGH` Severity Findings (Blocking)

1. **`H1` [Both (`Muse H1` / `Vibe L2`) + Verified] Reported WT2/GSM8K NLL excludes `4.500 bpw` quantization of `embed_tokens` / `lm_head` (`671.1M` params) and `per_layer_model_projection` (`27.5M` params) that ship quantized in `.slgb v3`.**
   - **Evidence:**
     - `s193_gemma4_e4b_probe.py:2134-2137` builds `h_init` for all 4 arms from unquantized BF16 `embed_tokens.weight` (`emb_map`).
     - `s193_gemma4_e4b_probe.py:2161-2166` generates and spills all 42 `ple_00..41.bin` tensors using BF16 `per_layer_model_projection.weight` (`ple_proj_w`), and only *afterward* quantizes `ple_proj_w` at `:2181-2186` for packing into `.slgb v3` (`:2326`) — never feeding `ple_mod_w_hat` into Stage-A NLL evaluation.
     - `s193_gemma4_e4b_probe.py:1775-1812` (`_eval_lm_head_splits_streaming_multi`) computes logits for `ref_bf16`, `Arm A`, `Arm B`, and `Arm C` using raw BF16 `w_blk_gpu` (`:1798`), while lines `:1776-1787` pack `Arm C`'s `lm_head_g32` (`:2362`) without using quantized `lm_head` weights in any NLL calculation.
     - Conversely, the deployed `.slgb v3` artifact (`gemma4_e4b_u1_g32.slgb`: `has_lm_head_bf16=0`, `has_lm_head_g32=1`) and Stage-B CUDA execution (`--load-lm-bf16 0`, `s193_e4b_bench_sm86.cu:612-628, 796-799`) run `embed_tokens`, `per_layer_model_projection`, and `lm_head` in `4.500 bpw g=32` quantized form (`698,613,760` params omitted from reported NLL; only a single 5-token `cuda_parity` check exercises quantized `embed`/`ple_proj`/`lm_head`, and only against Python's own `.slgb` interpreter).
   - **Fix:** Evaluate end-to-end WT2 and GSM8K NLL (and SQNR for `per_layer_model_projection`) using each arm's quantized `embed_tokens`, `per_layer_model_projection`, and `lm_head` weights (matching `.slgb v3` `load_lm_bf16=0`), or explicitly scope Stage-1 NLL in `PREREG` to the `342` decoder-layer linears and separately measure full-`.slgb` NLL.

2. **`H2` [Both (`Muse H2` / `Vibe M1`) + Verified] `.slgb v3` pre-load & `--verify` integrity missing: unsafe `std::ifstream`, no `O_RDONLY|O_NOFOLLOW|O_NONBLOCK` + `fstat`, missing bounds checks, and zero payload CRC/persisted ECC.**
   - **Evidence:**
     - `s193_e4b_bench_sm86.cu:479-524` (`E4BSlgbModel::load`) opens `path` via `std::ifstream f(path, std::ios::binary | std::ios::ate);` and seeks immediately to `0` (`:482`) without checking `O_RDONLY | O_NOFOLLOW | O_NONBLOCK`, `fstat` / `S_ISREG`, or expected total byte size before calling `linears.resize(hdr.num_linears)` (`:498`), `norms_f32.resize(...)` (`:506`), and `h_u4.resize(hdr.total_u4_count)` (`:512`). There is no `--verify` CLI flag in `parse_args` (`:927-953`).
     - Geometry validation (`:492-496`) checks only `hdr.num_linears < LIVE_LINEAR_COUNT` (`343`), allowing `num_linears == 343` even though `emit_embed_and_ple` (`:612`) unconditionally reads `linears[LIVE_LINEAR_COUNT]` (`linears[343]`) whenever `d_lm_bf16 == nullptr`, and `load()` omits bounds checks on `hdr.num_kv_layers`, `hdr.total_u4_count == hdr.total_sc_count`, `linears[i]` offsets, `layers[l]` linear/norm/KV-slot indices, `hdr.loop_start <= hdr.loop_end < hdr.num_layers`, and `guard_dims`.
     - `.slgb v3` has CRC32 only over the 136-byte header (`s193_gemma4_e4b_probe.py:847`): `pack_q_nibble_uint4` returns `(words_np, None)` (`:577`), and `E4BSlgbModel::load` (`s193_e4b_bench_sm86.cu:525-532`) computes `secded72_encode_cpu` *after* reading untrusted payload bytes from disk.
   - **Fix:** Add `--verify` mode and refactor `E4BSlgbModel::load` to open with `open(..., O_RDONLY | O_NOFOLLOW | O_NONBLOCK | O_CLOEXEC)`, `fstat` + `S_ISREG` + exact expected-byte-size verification (with overflow-safe arithmetic), full descriptor/offset/index validation (`num_linears == 344` when `has_lm_head_g32 != 0`), and a payload CRC32/SHA-256 or persisted ECC block verified before GPU upload.

3. **`H3` [Muse `H3` + Verified] `--check` and `evaluate_s193_verdict` omit PREREG threshold binding, SASS register/spill evidence, and `STAGE1_REPORT.md` / `sqnr_summary` numeric parity.**
   - **Evidence:**
     - `s193_gemma4_e4b_probe.py:1158-1243` (`evaluate_s193_verdict`) ignores every numeric threshold in `prereg` (using `prereg` only at `:1223` for `prereg.get("title", "")`), trusts `bool(cuda_parity["passed"])` (`:1193`) without re-checking `cosine_sim >= 0.999`, and `KG-E4B-3` (`:1211-1215`) checks only `b1_k1_g32_t128_toks >= 75.0`, `dynamic_vram_delta_bytes_1k == 0`, and `nvml_samples > 0` (omitting `nvml_hz >= 95.0`, `b16`/`k2` NVML arms, `UNCONTROLLED_LAPTOP_NOT_CLAIMED`, and all `ptxas`/`cuobjdump` register/spill/`LDL`/`STL` fields, which are neither emitted into `STAGE1_VERDICT.json` nor run by `run_live_gpu`).
     - `s193_gemma4_e4b_probe.py:2672-2704` (`run_check_verdict`) checks only `rederived["u1_decision"] == verdict["u1_decision"]` and `rederived["kill_gates"] == verdict["kill_gates"]` (`:2692-2693`), never comparing `rederived["sqnr_summary"]` against `verdict["sqnr_summary"]` and checking `STAGE1_REPORT.md` only for two substrings (`u1_decision` and `UNCONTROLLED_LAPTOP_NOT_CLAIMED` at `:2700-2701`) rather than rendered report parity. *(Note: independent CPU checks below confirmed `rederived == STAGE1_VERDICT.json`, `render_stage1_report(verdict) == STAGE1_REPORT.md`, `cos=0.999851 >= 0.999`, and `ptxas` `48` entries `max_regs=48 / 0 B spill / 0 LDL+STL` for the current frozen artifacts.)*
   - **Fix:** Bind all gate checks in `evaluate_s193_verdict` directly to `prereg["kill_gates"]` fields, emit and gate SASS/ptxas telemetry into `STAGE1_VERDICT.json` inside `run_live_gpu`, and verify full `rederived` dict equality plus `render_stage1_report(rederived) == STAGE1_REPORT.md` inside `--check`.

---

### `MED` Severity Findings

1. **`M1` [Both (`Muse M1` / `Vibe L3`) + Verified] Fault-tolerance scope narrower than ECC claim; dead `a16_secded_syndrome_cpu`; non-atomic `last_syndrome_u32` race.**
   - `record_u4_secded72` (`s193_e4b_kernels_sm86.cu:77-91`) heals the register copy `w128` prior to DP4A/HMMA/embed arithmetic, but never scrubs global `d_w_u4` (repeated reads of a single flipped bit keep incrementing `sec_cnt`) and covers only `uint4` nibbles (excluding 16-bit `fp16` scales `sce & 0xFFFF`, `norms`, KV cache, `d_lm_bf16`, descriptors, and activations). `can->last_syndrome_u32` (`:88`) is written non-atomically by concurrent threads. In `s193_e4b_arena.hpp:341-353`, `a16_secded_syndrome_cpu` is unused dead code, and `PREREG` `[16, 11, 4]` (`PREREG:67`, `probe.py:400-418`) is checked combinatorially only, not deployed in the `.slgb` datapath.
   - **Fix:** Document exact ECC protection scope (or persist/scrub ECC), drop dead `a16_secded_syndrome_cpu`, and replace line `:88` with `atomicExch`.

2. **`M2` [Muse `M2` + Verified] Semantic parity skips sliding-attention layers and HF BF16 ground-truth logits.**
   - `_torch_selftest_cuda_body` (`s193_gemma4_e4b_probe.py:1931`) checks `Gemma4TextDecoderLayer` parity only on layers `23` and `29` — both full-attention layers (`l % 6 == 5`) — leaving sliding RoPE (`inv_slide`), `head_dim=256`, and `sliding_window=512` masking untested against `transformers`. Additionally, `cuda_parity` (`:2489-2491, 2589-2601`) compares CUDA `.slgb` logits only against Python `eval_slgb_v3_prompt`, not against HF `Gemma4ForCausalLM` BF16 logits.
   - **Fix:** Add sliding (`L22`) and shared-sliding (`L25`) HF layer parity checks and log a short-prompt CUDA-vs-HF BF16 logit cosine/top-k comparison.

3. **`M3` [Muse `M3` + Verified] `128K` and `1,000`-step `0 B` allocation checks are boundary/coarse smoke tests.**
   - `s193_e4b_bench_sm86.cu:1332-1364` fills `d_p5_128k` with a synthetic repeating `0x3A80`/`0xBA00` pattern (`fill_kv_pattern_bf16_sm86`) and runs one decode step at `pos=131071`, verifying memory fit (`4,862.26 MiB` alloc / `5,266.06 MiB` `cudaMemGetInfo`) and finite logits rather than long-context retrieval or multi-step perplexity. The `1,000`-step `0 B` alloc check (`:1303-1330`) cycles `adv_pos = step % 128` using coarse `cudaMemGetInfo` (~2 MiB driver page granularity).
   - **Fix:** Label these explicitly as static-allocation and addressing smoke tests, or add a multi-step long-context parity probe and CUDA allocation hook verification.

---

### `LOW` Severity Observations

1. **`L1` [`Both` (`Muse L1` / `Vibe L1`) + Verified] NVML `energy_j_per_tok` uses NVML window wall time rather than median graph `tok/s`.**
   - `b1_k1_g32_t128`: `80.1064 / 77.7502 = 1.0303 J/tok` vs reported `1.0408` (`+1.02%`); `b16_k1_g32_t128`: `79.7731 / 486.162 = 0.1641 J/tok` vs `0.164767` (`+0.41%`). Cause: `s193_e4b_bench_sm86.cu:1124-1159` derives `toks` from `15` median CUDA-event reps and `energy_j_per_tok` from the separate ~`1.52 s` NVML replay loop (`152` samples @ `100.0 Hz`, `energy_wh_run = 0.0338261` and `energy_j_per_tok * energy_tok_per_j = 1.00000` match internally to 6 digits). Document the two clocks or record `toks` over the NVML window.
2. **`L2` [`Muse L2` + Verified] `LoopCD` header metadata is finalized before selection and promotion peeks at eval NLL.**
   - `s193_gemma4_e4b_probe.py:2371-2379` writes `loopcd_w=0.0, tau_sr=0.0, tau_cos=1.0` before running `LoopCD K=2` (`:2385-2485`), and `:2473` gates `loopcd_promoted` on `eval` NLL (`k2_gsm < k1_gsm and k2_wt2 <= k1_wt2`) after picking `best_w` on `cal`. Because `LoopCD` failed both cal and eval (`dWT2=+2.1359`, `dGSM8K=+0.9962`, `promoted=False`), the Stage-1 verdict/header is unaffected, though future promoted runs would require post-selection header rewrite and cal-only gating.
3. **`L3` [`Muse L3` + Verified] Multi-row `--dump-logits` `prompt_ids` vs `ple_tok_bin` layouts differ for `B > 1`.**
   - `s193_e4b_bench_sm86.cu:1036, 1053` index `prompt_ids` as `[B][steps]`, whereas `:1057` reads `ple_all` as `[steps][B]`. Stage-1 uses only `B=1` where both layouts coincide.
4. **`L4` [`Muse L4` + Verified] `rot=0` throughput baseline runs `Block-H4` kernels over `Had.16.3` `.slgb` weights.**
   - `s193_gemma4_e4b_probe.py:2627-2648` passes `--rot-mode 0` on the `rot_mode=1` `.slgb`; kernel timing comparison (`78.03` vs `77.75 tok/s`) is valid across identical shapes, but should be labeled kernel-timing-only in `STAGE1_REPORT.md:24`.
5. **`L5` [`Vibe L4` + Verified] `PREREG` `gsm8k_eval_nll_non_degradation_tol: 0.0001` comparator ambiguity.**
   - `PREREG_W22_S193_GEMMA4_E4B.json:86` omits the reference arm; `s193_gemma4_e4b_probe.py:1198` checks `gsm_c <= min(gsm_a, gsm_b) + 1e-4` (`2.3729 <= 2.4129 + 1e-4`), whereas `Arm C` is `+0.0088` vs `ref_bf16` (`2.3640`). Clarify `vs min(Arm A, Arm B)` in `PREREG`.

---

## 3. Deterministic CPU-Only Verification Ledger

1. **`aletheia 2.1.0 audit-check` (`--scripts test_s193_cpu.py --safety-scan --include-host-hygiene --strict-ancestors --json`):**
   - **`PASS`** (`RC=0`, `9/9` files, `0` CRLF, `0` `__pycache__`, `0` path/host leaks, `0` bare `assert`, `0` syntax/JSON errors, `0` symlinks, `0` safety findings, `0` ancestor permission findings, `r4_scripts_passed=1`).
2. **`3x -I` Parity (`test_s193_cpu.py` under `python3 -I -B`, `-I -O -B`, `-I -B -W error`):**
   - **`PASS`** — bit-identical stdout (`406 B`, `sha256: e4547107b69bf64cfa81f56ef256599e4f6b748b3bbdf7bcc9aa206d1d0c7bd3`): `CPU_SELFTEST_OK d_min=4 mock_decision=PROMOTE_U1`, `TEST_S193_CPU_ALL_PASS=1`.
3. **`3x -I` Parity (`s193_gemma4_e4b_probe.py --check STAGE1_VERDICT.json` under `-I -B`, `-I -O -B`, `-I -B -W error`):**
   - **`PASS`** — `CHECK_VERDICT_OK decision=PROMOTE_U1 kill_gates={'KG-E4B-1': 'PASS', 'KG-E4B-2': 'PASS', 'KG-E4B-3': 'PASS'}` across all 3 modes.
4. **CPU-Only `nvcc -arch=sm_86` SASS / PTX & C++20 Audit (`CUDA_VISIBLE_DEVICES="" make audit-sass test-cpu`):**
   - **`48` PTX entry functions** compiled covering all **`33`** `__global__` kernels in `s193_e4b_kernels_sm86.cu`: `min=10`, **`max=48` registers** (`<= 48`), **`0 B` stack frame**, **`0 B` spill stores**, **`0 B` spill loads**, **`0` `LDL`/`STL`** across **`7,978,103 B`** SASS (`PTXAS_REGS_CHECK_PASS count=48 max=48`, `ZERO_SPILL_SASS_AUDIT_PASS=1`), and `g++ -O3 -std=c++20 -Wall -Wextra -Werror` `cpu_arena_ref` exited `0`.
5. **Independent Pure-CPU Mathematical, `.slgb v3`, SECDED(72,64), Arena, & Parity Checks:**
   - **Splits, Leakage & `U-1` Math:** `WT2` (`validation` vs `test`, `48` seqs x `256` tok, `12,240` target tok) and `GSM8K` (`train` vs `test`, `64` seqs x `<=256` tok, `12,137` cal / `11,701` eval target tok) are strictly disjoint with pinned SHA-256s; `BOS=2` enforced (`verify_bos_sequences`, `BOS_GATE_FAIL`); uniform token-weighted NLL verified; zero eval leakage into `H_act` (`b0 < n_cal`), `h_ple_cal`, `h_lm_cal`, or `guard_dims`; zero permutation metadata; `ActGram-EF` Cholesky/Schur signs and `1/N` normalization verified (`+5.867 dB` C-B `[+5.161, +6.590]`, `+6.039 dB` C-A `[+5.363, +6.794]`, `42/42` layers, `perm p=0.0002499`).
   - **`.slgb v3` Header/CRC/SHA (`$HOME/hf-releases/siligemma-4-e4b-stage1/gemma4_e4b_u1_g32.slgb`):** `2,614,441,776 B` exact match (`136 + 344*32 + 42*128 + 384*4 + 560,170*4 + 145,121,280*16 + 145,121,280*2`), `magic=0x534c4734`, `version=3`, `header_crc32=0xea062c27` (`match=True`), `sha256=b19c1735c33974d0a6267e981a7925ea54f641fc34cc659c3a7193d15df35cc0`, `guard_dims=[2302, 1407, 1881, 772]`.
   - **Exact Counts, Masks & Parity:** `lin_params=3,972,792,320`, `norm_params=560,170`, `u4_tot=145,121,280`, `kHad163RowNegMask`/`kHad163ColNegMask` match `HAD_16_3_STR`; `render_stage1_report(verdict) == STAGE1_REPORT.md` (`True`); `evaluate_s193_verdict(...) == STAGE1_VERDICT.json` (`True`).
   - **Exhaustive `SECDED(72,64)` Check:** `0` SEC failures across all `64` data + `8` ECC single-bit flips and `0` DED failures across all `2,556` two-bit pairs on 4 test patterns (`sec_fail=0, ded_fail=0`); CPU/GPU parity masks identical.
   - **Arena & NVML Accounting:** `p5_128k=2,168,455,168 B` (`2068.00 MiB`), `exact_128k_alloc_bytes=5,098,452,648 B` (`4862.26 MiB`) vs `kArena128K_WithEcc72_Bytes` (`4862.82 MiB`), `P7` tail `19,992,320 B <= 25,165,824 B`; `NVML` `1/(J/tok * tok/J) = 1.00000` and `Wh` matches `W * (samples / Hz) / 3600` to 6 decimals across all 3 sampled arms with `UNCONTROLLED_LAPTOP_NOT_CLAIMED` present in PREREG/VERDICT/REPORT.
