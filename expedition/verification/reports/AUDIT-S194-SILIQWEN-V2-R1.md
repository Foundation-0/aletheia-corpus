# SOP-17 R1 External 2-CLI Adversarial Audit Report — Track S194 (`EXP-Q90b`: `SiliQwen 2.0`)

- **Audit Target:** `$HOME/Projects/expedition/track-s194-siliqwen-v2/` (`10` files, `6,819` lines, manifest `19fe368c01eb1457a605c520b7b01841170c5b246e488675195e98e34db9552c`) + external `.slqw v2` metadata/header/CRC/SHA inspection of `$HOME/hf-releases/siliqwen-2.0-stage1/siliqwen_2.0_u1_mxfp8.slqw` (`912,714,688 B`, `bece345440b0b4fdd7bcaf501c88f2542b0917ec1ebcf27b28a6a569ba52f13b`), `verification_receipt.json` (`d717e788d82481b95546069a586ec8aa686e9f8955253e4a94be1095eb421d2d`), and `config.json` (`cecb17c3d1745ba4aa8f9c76bfc05d9a3ac9d0103365faae57b9697d191f5adb`).
- **Claimed Upstream Verdict:** `STAGE1_VERDICT.json` (`db64dd044e8a078f8e6f3c3a56a7fbd4f99bce5d3ea27396ec3656246969b6d3`): `decision = PROMOTE_U1`, `KG-SQ2-1 = true`, `KG-SQ2-2 = true`, `overall_pass = true`, `energy_power_status = UNCONTROLLED_LAPTOP_NOT_CLAIMED`.
- **CPU-Only & Anti-Monoculture Compliance:** Strictly CPU-only (`CUDA_VISIBLE_DEVICES=""`, `0` PyTorch model/CUDA runtime invocations, `0` GPU touches, `epistemic_rag.sqlite`/`track-s193*`/`track-s196*`/`track-s197*`/`track-s198*` untouched), zero Claude models or CLIs, blind prompts (zero verifier model, vendor, tier, or CLI names inside prompts; `BLIND_PROMPT_OK=1`), isolated read-only snapshot at `$HOME/.cache/aletheia-snaps/s194_audit/r1` (`PYTHONDONTWRITEBYTECODE=1`, deleted post-verification: `SNAP_DELETED=1`, `TARGET_PARITY_OK=1`).
- **Combined External Audit Disposition:** **`FAIL / NEEDS-FIX`** (`HIGH=4, MED=6, LOW=6`; `muse`: **`FAIL | HIGH=6 | MED=8 | LOW=5`**, `vibe`: **`NEEDS-FIX | HIGH=1 | MED=3 | LOW=4`**). While `KG-SQ2-1` quantization math (`Sloane Had.16.3 + Zero-Perm ActGram-EF` `+4.890 dB` vs A / `+4.776 dB` vs B across `28/28` layers, `perm_p=0.00025`, zero eval leakage, bit-exact `.slqw` weight parity including quantized `W_emb`/`lm_head` + `L0/L27` MXFP8) and `45/45` `<=48`-reg / `0 B`-spill / `0 LDL/STL` `sm_86` SASS compilation are verified sound, **four blocking `HIGH` defects** in the C++ `.slqw` loader, Python `--verify` gate enforcement, IRIS digest coverage/anchoring, and `128K` `batch_cap=16` arena layout prevent promoting `STAGE1_VERDICT.json` / `siliqwen_2.0_u1_mxfp8.slqw` without remediation.

---

## 1. CLI Provenance & Snapshot Isolation Log

| Verifier CLI | Model ID | Exact Invocation Flags | Snapshot Manifest SHA-256 | Usage / Exit | External Verdict |
| :--- | :--- | :--- | :--- | :--- | :--- |
| **`muse` (`1.4.25-R9361.1`)** | `muse-wonder-full-1.0` | `PYTHONDONTWRITEBYTECODE=1 CUDA_VISIBLE_DEVICES="" OPENBLAS_NUM_THREADS=1 timeout 420 muse exec --model muse-wonder-full-1.0 --prompt-file <BLIND_PROMPT_A> --workspace <RO_SNAP_DIR> --reasoning-effort low --max-model-steps 24 --parallel-tool-calls --disable-write --disable-shell --disable-web-tools --disable-reminders --disable-request-user-input --no-foreign-personal-context --no-session-log --approval-mode never --disable-approval --json` | `19fe368c01eb1457a605c520b7b01841170c5b246e488675195e98e34db9552c` (`10` files, `0444`) | `RC=0` (`10` model calls, `18` `read_file` + `2` `search` + `1` `read_skill`, `0` deleg; `1,092,858` in / `933,896` cached / `15,508` out / `9,205` reasoning tok; `1,472,140 B` JSONL / `14,178 B` text) | **`FAIL \| HIGH=6 \| MED=8 \| LOW=5`** |
| **`vibe` (`3.1.4`)** | `mistral-large-4-0` | `PYTHONDONTWRITEBYTECODE=1 CUDA_VISIBLE_DEVICES="" OPENBLAS_NUM_THREADS=1 timeout 380 $HOME/.local/bin/vibe --workdir <RO_SNAP_DIR> --model mistral-large-4-0 --thinking low --enabled-tools read_file --auto-approve --trust --max-turns 35 --time-limit 360 --output text --prompt-file <BLIND_PROMPT_B>` | `19fe368c01eb1457a605c520b7b01841170c5b246e488675195e98e34db9552c` (`10` files, `0444`) | `RC=0` (`read_file`-only, `0` shell/write/deleg; `34` lines / `5,054 B`, `0e5755d6...`) | **`NEEDS-FIX \| HIGH=1 \| MED=3 \| LOW=4`** |

### Audited Snapshot File Manifest (`19fe368c01eb1457a605c520b7b01841170c5b246e488675195e98e34db9552c`)
- `Makefile` (`1e666f79275bf161dc1b2e17d7731acbbe6fbc1cf624e98ec3e950bafc0ad64d`)
- `PREREG_W22_S194_SILIQWEN_V2.json` (`2bf7a3c38864de80997960e383fd72c65f2fa2ad479da315997e46bc057ff99d`)
- `STAGE1_REPORT.md` (`6c503b9000f800ec177c42d757453a583ecd469ab523382105789cab4011b5cf`)
- `STAGE1_VERDICT.json` (`db64dd044e8a078f8e6f3c3a56a7fbd4f99bce5d3ea27396ec3656246969b6d3`)
- `run_siliqwen2_inference.py` (`8f98f873099d3582f63e9806dd0f9013d6cf58cb20843fca7002f0d2265ba8b6`)
- `s194_qwen2_arena.hpp` (`c8a428a5156564b6bce2d2149a598bf9a4750ca9a281844944e1ff4a403880d6`)
- `s194_qwen2_bench_sm86.cu` (`d2aed0efe10dea73be5524c024c4f361da44611dd5de2c6c07c48ecce1aefba9`)
- `s194_qwen2_kernels_sm86.cu` (`4fa2a1798bea85e3815160a352a87da04736c4ea5eda73a8864e24926b2c94c5`)
- `s194_siliqwen_v2_probe.py` (`5b97081769e50b63c7a2cd297102780c6b8c9ff271b4292ee17208163dc574e1`)
- `test_s194_cpu.py` (`703b282aafab4107c25f7cb2effc825f78daeb654be72d3472b29b3e313cf72b`)

---

## 2. Reconciled Findings & Defect Registry

Every finding below was identified by one or both external non-Claude CLIs and directly verified against the frozen source lines in `$HOME/Projects/expedition/track-s194-siliqwen-v2/`.

### `HIGH` Severity Findings (Blocking)

1. **`H1` [Both (`Muse H1` / `Vibe H1`) + Verified] C++ `.slqw v2` loader trusts unbounded, `uint64_t`-overflowable header counts/offsets and skips per-linear format/shape binding.**
   - **Evidence:**
     - `s194_qwen2_bench_sm86.cu:489` checks `static_cast<uint64_t>(st.st_size) != 128ULL + hdr.total_payload_bytes` (itself wrapable in `uint64_t`) without verifying `hdr.total_payload_bytes` equals `197*32 + 28*88 + 64*4 + 144896*4 + total_u4_groups*18 + total_mxfp8_groups*33` (checked with overflow-safe `__uint128_t` / pre-addition bounds).
     - `s194_qwen2_bench_sm86.cu:553-556` allocates `std::vector<uint4> h_u1_u4(hdr.total_u4_groups)` and `std::vector<uint8_t> h_mx_e4m3(hdr.total_mxfp8_groups * 32ULL)` (where `* 32ULL` can overflow) directly from untrusted header counts *before* reading payload bytes or checking `total_payload_crc32` (`:567-584`).
     - `s194_qwen2_bench_sm86.cu:515-527` (`ld.group_offset + n_grp > hdr.total_u4_groups` / `total_mxfp8_groups`) and `:542-546` (`ly.off_in_nw + QWEN2_HIDDEN_SIZE > hdr.total_norm_bias_f32`, etc.) perform raw `uint64_t` additions that wrap mod `2^64` (e.g., `group_offset = UINT64_MAX`, `n_grp = 10` wraps to `9`), passing validation before `emit_step` performs unchecked pointer arithmetic (`d_u1_u4 + lm.group_offset` at `:771`).
     - `s194_qwen2_bench_sm86.cu:507-551` never binds `linears[196]` (`lm_head_g32`) to `quant_fmt == SLQW_FMT_U1_G32` and `(151936, 1536)`, never checks each layer's `lin_q..lin_down` `quant_fmt` matches `L.is_mxfp8` (allowing a `U-1` `group_offset` up to `45.3M` to index past `d_mx_u4` `2.92M` groups), and never checks `out_features`/`in_features` against `Qwen2.5-1.5B` shapes.
   - **Fix:** Enforce overflow-safe exact `total_payload_bytes` accounting against `st.st_size` and reasonable size caps prior to host allocation, rewrite every `a + b > limit` check as `b > limit || a > limit - b`, and validate all 197 linear formats/shapes plus layer `is_mxfp8` parity in `load()`.

2. **`H2` [Muse `H2` / Vibe `L1` + Verified] Python `run_siliqwen2_inference.py --verify` fails to enforce `KG-SQ2-1` / `KG-SQ2-2` `True` values and leaves `.slqw` header architecture/descriptors unchecked.**
   - **Evidence:**
     - `run_siliqwen2_inference.py:138-140` checks `isinstance(gates.get(gk), bool)` for `("KG-SQ2-1", "KG-SQ2-2", "overall_pass")`, then checks ONLY `gates.get("overall_pass") is True` — never enforcing `gates.get("KG-SQ2-1") is True` or `gates.get("KG-SQ2-2") is True`. A tampered receipt with `{"KG-SQ2-1": false, "KG-SQ2-2": false, "overall_pass": true}` passes `--verify`.
     - `run_siliqwen2_inference.py:158-167` reads only header fields `[0]` (`magic`), `[1]` (`version`), `[15]` (`total_payload_bytes`), `[18]` (`iris_base_fmix32`), `[20]` (`total_payload_crc32`), and `[21]` (`iris_golden_crc32`), leaving `num_layers`, `hidden_size`, `interm_size`, `vocab_size`, `num_attn_heads`, `num_kv_heads`, `head_dim`, `num_linears`, `rot_mode`, `total_u4_groups`, `total_mxfp8_groups`, `total_norm_bias_f32`, `rms_norm_eps`, `rope_theta`, and section-size consistency unchecked (`test_s194_cpu.py:117` passes a 64-byte all-zero payload).
   - **Fix:** Require `gates.get(gk) is True` for both `KG-SQ2-1` and `KG-SQ2-2`, pin all 128-byte architectural/numeric header fields and exact payload-section byte accounting in `verify_release_bundle_pre_load`, and update `test_s194_cpu.py` with a valid minimal/negative-control fixture.

3. **`H3` [Both (`Muse H3` / `Vibe M2`) + Verified] On-device `Murmur3-fmix32` IRIS hashes only `0.145%` of U-1 (`1.120%` of MXFP8) weights, omits scale+ECC tables, is never verified against header `iris_step_device_fmix32`, and uses self-referential `d_hid` expectation.**
   - **Evidence:**
     - Both `SlqwV2StreamWriter::finalize` (`s194_siliqwen_v2_probe.py:895`) and `Qwen2SlqwModel::load` (`s194_qwen2_bench_sm86.cu:648-653`) cap the hashed weight slices at `262,144` `uint32` words (`1,048,576 B` = `1.0 MiB` prefix): **`0.145%`** (`1,048,576 / 724,992,000 B`) of `U-1` (`< 1` matrix, since `L1.q_proj` alone is `1.125 MiB`) and **`1.120%`** (`1,048,576 / 93,585,408 B`) of `MXFP8`, with `0%` of `d_u1_sc_ecc` (`181.2 MB`) or `d_mx_sc_ecc` (`23.4 MB`).
     - `s194_siliqwen_v2_probe.py:940-941` sets `iris_full_device_fmix32 = base_fmix32` equal to `iris_step_device_fmix32` (no full-device digest exists).
     - `s194_qwen2_bench_sm86.cu:666` computes `expected_base_iris_fmix32`, which is **never compared** against `hdr.iris_step_device_fmix32` or `hdr.iris_full_device_fmix32`.
     - `s194_qwen2_bench_sm86.cu:1101-1113, 1141-1145, 1246-1250, 1365-1372` runs an unchecked `emit_step(..., check_iris=0)` pass and sets `exp_iris` from that pass's post-step `d_hid`; `dump_logits` and `128K` runs never invoke on-device `check_iris=1` comparison (`sec_cnt` exclusion at `kernels_sm86.cu:1603-1605` itself is genuine).
   - **Fix:** Assert `expected_base_iris_fmix32 == hdr.iris_step_device_fmix32` in `load()`, either compute a true full-weight `iris_full_device_fmix32` (covering all weights, scales, and ECC tables on load/periodically) or rename/scope `iris_step_device_fmix32` strictly as a `1 MiB` prefix + norms + hidden state runtime digest, and document its exact coverage.

4. **`H4` [Muse `H5` + Verified] `128K` static arena calculator silently drops `batch_cap=16`, while live `128K` measurement proves `B=1` only (`4,988.06 MiB`).**
   - **Evidence:**
     - `s194_qwen2_arena.hpp:312-328` defines `compute_qwen2_arena_layout(t_max, batch_cap, u4_groups, mxfp8_groups)` and stores `lay.batch_cap = batch_cap`, yet computes `one_layer_kv = align_up_n(uint64_t(t_max) * 2 * 128 * 2, 256)` (`:322`) **without multiplying by `batch_cap`**.
     - `s194_qwen2_bench_sm86.cu:95, 1378-1380` passes `batch_cap=16u` (`BATCH_ENVELOPE_MAX=16`), emitting `arena_128k_layout_mib = 4584.435791 MiB` (`exact = 4,807,129,344 B`). At `B=16, 128K`, BF16 KV cache alone requires `28 * 2 * 16 * 131072 * 256 * 2 B = 57,344.00 MiB`. Live `128K` allocation (`:1346-1358`) likewise allocates and tests `B=1` only (`4988.06 MiB <= 5939.20 MiB`).
   - **Fix:** Multiply `one_layer_kv` by `batch_cap` inside `compute_qwen2_arena_layout`, pass `1u` for the `B=1` `128K` layout check, and explicitly state `B=1` scope for `128K` VRAM (`4,988.06 MiB`) vs `B=16` (`t=128`) decode.

---

### `MED` Severity Findings

1. **`M1` [Muse `H4` + Verified] Loaded-model DED rollback is post-KV/residual-write, `B=1`-only, capped at `t < 64`, and decoupled from `secded_ded=3` JSON output.**
   - `emit_step` writes KV cache (`s194_qwen2_kernels_sm86.cu:808`) and residual `d_hid` (`:947`) before `iris_canary_finalize_fmix32_sm86` (`:970`) and `zero_logits_on_poison_sm86` (`:973`); only logits are zeroed on-device. `snapshot_state_b1`/`rollback_state_b1` (`s194_qwen2_bench_sm86.cu:719-750`) cover only row `0` (`B=1`) and `t_snap_cap = min(kv_t_cap, 64)` positions, omit `d_can`/weight reset, and are called only once in the `--dump-logits` B=1 probe (`:1151-1222`, which does verify exact continuation on 1 `L1.q_proj` fault), never in `run_graph_bench` or the `1K` loop; `STAGE1_VERDICT.json`'s `secded_ded: 3` (`:1415`) reports the synthetic `run_gpu_selftest` toy test (`:285-301`).
   - **Fix:** Document `B=1`, `t < 64` rollback scope (or extend `t_snap_cap`/`B`), and emit separate counters for `selftest` vs loaded-model DED rollback.

2. **`M2` [Muse `H6` + Verified] Held-out `WT2`/`GSM8K`/`Countdown` NLLs (`25,608` eval tok) score PyTorch float/BF16 attention over dequantized `.slqw` weights rather than shipped CUDA `dp4a22`/`HMMA` numerics.**
   - Weight parity is exact (`q_i8`/`sc_u16`/`e4m3`/`ue8m0` packed into `.slqw` match `w_hat_bf16` fed to `_run_stage_a_streaming` at `s194_siliqwen_v2_probe.py:1647-1812`), fixing S193's BF16 `embed`/`lm_head` bug. However, Stage-A NLL evaluation (`:1003-1064, 1446-1470`) runs PyTorch unquantized activations/float attention, whereas the shipped CUDA engine uses 22-bit split `dp4a`, FP16-split `HMMA`, BF16 KV writes, and `__sincosf` RoPE (`s194_qwen2_kernels_sm86.cu:214, 854, 873, 1031`), linked to CUDA only via one `21`-token prompt (`cos=0.999959` B=1 / `0.999953` B=16, `max_abs=0.1191`).
   - **Fix:** Add a multi-prompt or held-out subset NLL parity check directly on the compiled CUDA binary (`s194_qwen2_bench_sm86`), or scope `KG-SQ2-1` NLL explicitly to dequantized `.slqw` weights + prompt CUDA parity.

3. **`M3` [Both (`Muse M1`) + Verified] `Hamming(72,64)` SECDED excludes all `U-1` `fp16` scales (`90.6 MB`), norms/biases, and KV cache; healing never scrubs DRAM.**
   - `s194_qwen2_bench_sm86.cu:588-594` leaves `h_u1_sc16[i]` (`sce & 0xFFFF`) uncovered by SECDED; `record_u4_secded72` / `record_mxfp8_secded72` (`s194_qwen2_kernels_sm86.cu:124-166`) heal only register copies (repeated reads keep incrementing `sec_cnt`, and a second bit flip escalates to DED), and `record_mxfp8_secded72` (`:154-163`) drops `u_sc`'s syndrome from `last_syndrome_u32`.
   - **Fix:** State exact SECDED scope (U-1 nibble words + MXFP8 data/scales), add scale ECC or DRAM scrubbing if full protection is claimed, and preserve `u_sc` syndrome visibility.

4. **`M4` [Both (`Muse M6` / `Vibe M1`) + Verified] `bench_sm86` JSON hardcodes fault/32K/128K telemetry literals and omits live `sec_cnt` readback.**
   - `s194_qwen2_bench_sm86.cu:1410-1421` outputs literal constants (`"pos32767_verified": true`, `"secded_b1_sec": 3`, ..., `"secded_sec_cnt": 0`, `"secded_ded_cnt": 0`), and `verify_canary` (`:1115-1125`) never checks `hcan.sec_cnt == 0`. `run_gpu_selftest` (`:1091`) enforces selftest pass via early exit, but emitted `bench_metrics` fields are literals rather than measured variables (`secded_sec_cnt` could mask silent single-bit errors during benchmark/128K steps).
   - **Fix:** Capture actual counters from `run_gpu_selftest` and final `d_can` (`hcan.sec_cnt`, `hcan.ded_cnt`, `hcan.poisoned`) into `js`.

5. **`M5` [Muse `M4` + Verified] `validate_tokens_bos_sm86` omits `pos` bounds; `ts = pos % T_cap` aliases KV cache for `pos < 0` or `pos >= T_cap`.**
   - `s194_qwen2_kernels_sm86.cu:256-270` validates `tok` and `pos == 0 && tok != expected_bos` only; `qkv_bias_rope_kv_write_sm86` (`:844`) and `attention_kv_split_qwen2_sm86` (`:896-909`) compute signed `ts = pos % T_cap` while iterating `t = 0 .. pos`, causing negative OOB indexing if `pos < 0` or circular slot overwriting/multi-read aliasing if `pos >= T_cap`.
   - **Fix:** Pass `T_cap` into `validate_tokens_bos_sm86` and fault-poison on `pos < 0 || pos >= T_cap`.

6. **`M6` [Muse `M5, M8` / Vibe `L3` + Verified] `--check` self-consistency, missing `PREREG` bindings in `evaluate_s194_verdict`, and C++ `--verify`/numeric header gaps.**
   - `run_check_verdict` (`s194_siliqwen_v2_probe.py:2168-2197`) validates `STAGE1_VERDICT.json` and full `STAGE1_REPORT.md` parity from `verdict`'s own fields without running CPU-only `make audit-sass` or checking `$HOME/hf-releases/.../siliqwen_2.0_u1_mxfp8.slqw` / `verification_receipt.json` SHA-256s.
   - `evaluate_s194_verdict` (`:1340-1372`) omits `nv16["nvml_hz"] >= 95.0` and `nv16["nvml_samples"] >= 10` (enforced in `bench_sm86.cu:1286` only), ignores `bench_metrics["rot_mode"] == 1`, `stage_a_stats["matched_arms_bpw"] == prereg["arms"]["bpw"]`, and `PREREG` split/safetensors/bpw anchors.
   - C++ `--verify` (`s194_qwen2_bench_sm86.cu:1068-1088`) checks fewer fields than `load()`, and `load()` never validates `hdr.rms_norm_eps`, `hdr.rope_theta`, `hdr.flags == 1u`, or `inv_freq` values.
   - **Fix:** Check `nv16` NVML telemetry + `rot_mode` + `PREREG` anchors in `evaluate_s194_verdict`, optionally validate `.slqw`/SASS artifacts in `--check`, and enforce numeric header/parameter checks in both C++ `--verify` and `load()`.

---

### `LOW` Severity Observations

1. **`L1` [`Both` (`Muse M3` / `Vibe M3`) + Verified] C++ loader lacks ancestor-symlink and post-read `fstat` size-stability checks.** `s194_qwen2_bench_sm86.cu:461, 1062` uses `O_NOFOLLOW` (final component only) without walking parent directories or re-verifying file size after read (unlike `run_siliqwen2_inference.py:45-48, 82, 112`).
2. **`L2` [`Both` (`Muse M7` / `Vibe L2`) + Verified] Report pairs median-graph `198.98 tok/s` with single-window `0.3520 J/tok`.** Within `nvml_b1_t128`, `68.78015 W / 195.389053 window_toks = 0.352016 J/tok` is exact (`b16`: `79.841877 / 1419.539456 = 0.056245`), whereas `STAGE1_REPORT.md:19` prints `198.98 tok/s` alongside `0.3520 J/tok` without noting `nvml_window_toks = 195.39` (`68.78 / 198.98 = 0.3457`).
3. **`L3` [`Both` (`Muse M2` / `Vibe L4`) + Verified] Fixed `0.7/0.3` ActGram mixing and pre-diffusion group `amax` scale.** `s194_siliqwen_v2_probe.py:1707` mixes normalized `hb256` (`24,239` cal tok) and `hb128` (`1,778` cal tok) at `0.7/0.3` (~`4.4x` Countdown over-weight vs token count), and `:680-694` fixes `sc_f16` prior to in-block error diffusion so diffused columns can saturate on `clamp(-8, 7)` (`:689`; bit-exactness with `.slqw` is unaffected).
4. **`L4` [`Muse M3` + Verified] `WT2`/`GSM8K` disjointness relies on split SHA-256 without explicit sequence overlap assertion.** `s194_siliqwen_v2_probe.py:484-540` pins HF `validation`/`test` (`WT2`) and `train`/`test` (`GSM8K`) parquet SHA-256s; unlike `Countdown` (`:549`), no explicit `set(cal) & set(eval)` check runs.
5. **`L5` [`Muse L1, L2, L3` + Verified] Unweighted `effective_linear_bpw`, E4M3FN `0x7F` NaN decode, and dead canary fields.** `effective_linear_bpw = (26*4.5+2*8.25)/28 = 4.7679` (`probe.py:1819`) omits tied `W_emb`/`lm_head` (`4.7273` param-weighted across `197` linears / `4.7304` incl. `.slqw` overhead); `e4m3fn_u8_to_f32` (`kernels_sm86.cu:63-73`) decodes `0x7F`/`0xFF` as `±480.0` (unreachable from `[-448, 448]` packer); `step_ctr` and `HoloSphereRazorCanary64::checksum` (`arena.hpp:173, 193`, `kernels_sm86.cu:1605`) are never incremented or checked.
6. **`L6` [`Muse L4, L5` / `Vibe L1` + Verified] Hygiene scanner & Python/C++ CLI hardening details.** `scan_python_ast_and_hygiene` (`probe.py:292`) inspects top-level `tree.body` and `*.py` only (and `leak_needle` literal `unix_home_path` prefix only); `render_stage1_report` (`:1437-1440`) hardcodes baseline `79.84`, `0.978`, `5939.20`, `rot=1`; `read_exact_fd` (`bench_sm86.cu:35`) treats `EINTR` as fatal; `run_siliqwen2_inference.py` treats `--verify` as a no-op, omits `object_pairs_hook`, accesses `rcpt["slqw_bytes"]` unguarded (`:155`), and calls `.resolve()` at `:203` before `not release_dir.is_symlink()` at `:127`.

---

## 3. Deterministic CPU-Only Verification Ledger

1. **`aletheia 2.1.0 audit-check` (`--scripts test_s194_cpu.py --safety-scan --include-host-hygiene --strict-ancestors --json`):**
   - **`PASS`** (`RC=0`, `10/10` files, `0` CRLF, `0` `__pycache__`, `0` path/host leaks, `0` bare `assert`, `0` syntax/JSON errors, `0` symlinks, `0` safety findings, `0` ancestor permission findings, `r4_scripts_passed=1`, `stdout_bit_identical=True`).
2. **`3x -I` Parity (`test_s194_cpu.py` under `-I -B`, `-I -O -B`, `-I -B -W error`):**
   - **`PASS`** — bit-identical stdout (`46 B`, `sha256: 73dbd8fb451fdfceb6e0fe92ec6beef844f542f455f88cc494eec55e326cb35c`): `{"status": "S194_CPU_TESTS_PASS", "tests": 4}`.
3. **`3x -I` Parity (`s194_siliqwen_v2_probe.py --check STAGE1_VERDICT.json` under `-I -B`, `-I -O -B`, `-I -B -W error`):**
   - **`PASS`** — bit-identical JSON output across all 3 modes (`decision="PROMOTE_U1"`, `KG-SQ2-1=true`, `KG-SQ2-2=true`, `prereg_sha256=2bf7a3c3...`, `report_sha256=6c503b90...`, `verdict_sha256=db64dd04...`).
4. **`3x -I` Pre-Load CLI (`run_siliqwen2_inference.py --model-dir $HOME/hf-releases/siliqwen-2.0-stage1 --verify` under `-I -B`, `-I -O -B`, `-I -B -W error`):**
   - **`PASS`** — bit-identical JSON output across all 3 modes (`slqw_bytes=912714688`, `slqw_sha256=bece3454...`, `slqw_header_crc32_ok=true`, `slqw_payload_crc32_ok=true`, `iris_golden_crc32=0x97d73839`, `iris_base_device_fmix32=0xed00ab9d`).
5. **CPU-Only `nvcc -arch=sm_86` SASS / PTX & C++20 Audit (`CUDA_VISIBLE_DEVICES="" make CACHE_ROOT=/tmp/s194_audit_r1_build audit-sass test-cpu`, cleaned post-run):**
   - **`45/45` kernels** verified across all three targets (`bench`, `.o`, `.so`): `ptx_max_reg=48`, `cuobj_max_reg=48` (`<= 48`), **`0 B` stack frame**, **`0 B` local**, **`0 B` spill stores/loads**, **`0` `LDL`/`STL`** across `7,407,228 B` (`bench`/`so`) and `7,407,092 B` (`obj`) SASS (`ZERO_SPILL_SASS_AUDIT_PASS=1`), and `g++ -O3 -std=c++20 -Wall -Wextra -Werror` + `--cpu-selftest` passed (`CPU_SELFTEST_PASS crc32=0xcbf43926 secded72=64+8_OK had163_ortho=0.00e+00 iris_fmix32=0xba36b39d lay128_mib=4584.44`).
6. **Independent Pure-CPU Mathematical, `.slqw v2`, SECDED(72,64), IRIS, SQNR, & Dataset Checks:**
   - **`Had.16.3` & `SECDED(72,64)`:** Exact pure-$\mathbb{Q}$ `HAD163_TRANSPOSE=True`, `HAD163_ORTHO=True`; exhaustive `72`-bit single-error (`64` data + `8` ECC) and `2,556`-pair double-error checks across 4 test words returned `sec_fail=0, ded_fail=0`.
   - **`.slqw v2` Binary & Disk Anchors:** `912,714,688 B` exact (`128 + 197*32 + 28*88 + 64*4 + 144,896*4 + 45,312,000*18 + 2,924,544*33`), `header_crc32=0x97d73839` exact, `total_payload_crc32=0x6189cbf1` exact, `sha256=bece345440b0b4fdd7bcaf501c88f2542b0917ec1ebcf27b28a6a569ba52f13b` exact, `iris_base_device_fmix32=0xed00ab9d` matches `262,144`-word U-1 (`0.145%`) & MXFP8 (`1.120%`) prefix + norms/inv_freq; `MXFP8` layers `[0, 27]` and `lm_head` `(0, 7, 1, 151936, 1536, 0, 38019072)` verified; `model.safetensors` (`3,087,467,144 B`, `header_sha256=eac4d016...`), `WT2` (`val`/`test`), and `GSM8K` (`train`/`test`) parquet SHA-256s match `PREREG`; `Countdown` (`seed=194001` vs `194002`, `64`/`64`) overlap=`0`.
   - **SQNR, CIs, Arena, & NVML Accounting:** `mean_A=39.162736`, `mean_B=39.277018`, `mean_C=44.053020` (`C-A=+4.890284`, `C-B=+4.776002`, `28/28` positive), `paired_bootstrap_ci` (`seed=194012`/`194011`) bit-identical to `STAGE1_VERDICT.json`, `exp(nll) == ppl` verified across all splits, `arena_128k_layout_mib=4584.435791` (`B=1` KV formula), and `NVML` `nvml_avg_power_w / nvml_window_toks == energy_j_per_tok` matches to 6 decimals (`0.352016` and `0.056245`) with `UNCONTROLLED_LAPTOP_NOT_CLAIMED` disclaimer intact.
