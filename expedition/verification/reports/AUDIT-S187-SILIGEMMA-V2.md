# SOP-11 R5 Adversarial Audit Report — `SiliGemma V2` (`Track S187` / `EXP-Q87`)

- **Audit Target:** `$HOME/Projects/expedition/track-s187-siligemma-v2/` (read-only snapshot)
- **Claimed Upstream Verdict:** `V2_VERDICT.json` (`VERDICT: PASS`, `18/18` kill gates `true`, `upload_authorized: false`, `provenance_tag: UNCONTROLLED_LAPTOP_NOT_CLAIMED`)
- **SOP-11 / Anti-Monoculture Compliance:** Strictly CPU-only (`CUDA_VISIBLE_DEVICES=""`, `< 500 MiB` RAM, `0` PyTorch), zero Claude models or CLIs, zero edits to `track-s187-siligemma-v2/` or `track-s186b-silqing-v2-1/`, strictly blind prompts (zero model, vendor, tier, or CLI names inside prompts), isolated read-only (`chmod -R a-w`) snapshot in `$HOME/.cache/aletheia-snaps/siligemma_v2_audit/snap` (`PYTHONDONTWRITEBYTECODE=1`, deleted post-verdict).
- **Combined External Audit Disposition:** **`FAIL / NEEDS-FIX`** (`muse`: **`FAIL | HIGH=7 | MED=9 | LOW=5`**; `vibe`: **`NEEDS-FIX | HIGH=1 | MED=3 | LOW=6`**; `0` clean-pass blockers cleared — blocking `HIGH`/`MED` defects confirmed directly against source).

---

## 1. CLI Provenance & Snapshot Isolation Log (Header Only)

| Verifier CLI | Model ID | Exact Invocation Flags | Snapshot Manifest SHA-256 | Usage / Exit | External Verdict |
| :--- | :--- | :--- | :--- | :--- | :--- |
| **`muse` (`1.4.25`)** | `muse-wonder-full-1.0` | `PYTHONDONTWRITEBYTECODE=1 CUDA_VISIBLE_DEVICES="" muse exec --model muse-wonder-full-1.0 --prompt-file <BLIND_MUSE_PROMPT> --workspace <RO_SNAP_DIR> --reasoning-effort low --max-model-steps 24 --parallel-tool-calls --disable-write --disable-shell --disable-web-tools --disable-reminders --disable-request-user-input --no-foreign-personal-context --no-session-log --approval-mode never --disable-approval --json` | `446a32077185ae874294cb1c6420abf9c5437cfc2232e7d47023dd7faa655aef` (`10` files, `0444`) | `RC=0` (`10` calls; `1,137,724` in / `961,684` cached / `18,794` out / `7,030` reasoning tok) | **`FAIL \| HIGH=7 \| MED=9 \| LOW=5`** |
| **`vibe` (`3.1.4`)** | `mistral-large-4-0` | `PYTHONDONTWRITEBYTECODE=1 CUDA_VISIBLE_DEVICES="" vibe --workdir <RO_SNAP_DIR> --model mistral-large-4-0 --thinking low --enabled-tools read_file --auto-approve --trust --max-turns 35 --time-limit 360 --output text --prompt-file <BLIND_VIBE_PROMPT>` | `446a32077185ae874294cb1c6420abf9c5437cfc2232e7d47023dd7faa655aef` (`10` files, `0444`) | `RC=0` (`37` lines / `5,910 B` output) | **`NEEDS-FIX \| HIGH=1 \| MED=3 \| LOW=6`** |

### Audited Snapshot File Manifest (`446a32077185ae874294cb1c6420abf9c5437cfc2232e7d47023dd7faa655aef`)
- `ARCHITECTURE_SILIGEMMA_V2.md` (`b047f14809cdadd4e909a363caca9a2306a975f9876cbf109bed1c990e959d68`)
- `Makefile` (`c2a0310ee8f1e26e6482501aa27d73069dd90f43960cc6eddfe533065498d286`)
- `PREREG_W22_SILIGEMMA_V2.json` (`9d94fee5e38fb2ceadb2584e2ad434665f1d0e1f80c502c0f7698c585cb55b5c`)
- `V2_REPORT.md` (`fb79ccb2c289bc95488cf6c2298f81b5a7af5d34ae336b48b9c525b1b43c7653`)
- `V2_VERDICT.json` (`dbb5dd8d83aa712442bb012b4824253e4232851636c426ea1c2209df5fdbfed8`)
- `siligemma_v2_arena.hpp` (`84782a3951bd862852b1c555ab1b65714b844009a6bd0a6eba16363c73ae470a`)
- `siligemma_v2_bench_sm86.cu` (`1d73f8d958c69d18e0aa0897582b75658fbf3244caa921b23fe4036cc6bc6e73`)
- `siligemma_v2_kernels_sm86.cu` (`dca7fdc7fe6b7f31b5fea822cead1d44923426bdec87b84b062fb2d77216e8c5`)
- `test_s187_cpu.py` (`7ec5f50c79bb759d5afc352e93d0b3c62341f4076609fe611abb8551fd05f99e`)
- `verify_s187_siligemma_v2.py` (`d29efdfddbcb177442347c5e6ea179584b5bda95b750fdb57c3c773975201010`)

---

## 2. Reconciled Findings & Defect Registry

Every finding below was reported by one or both independent non-Claude CLIs and directly verified against the frozen source files in `track-s187-siligemma-v2/`.

### `HIGH` Severity Findings (Blocking)

1. **`H1` [Both CLIs + Verified] `B=1 K=2 LoopCD-Hidden` collapses identically to `K=1` (`h_R - h_b33 == 0`); parity & `k2_raw` gates are vacuous.**
   - **Evidence:** `siligemma_v2_bench_sm86.cu:623` hardcodes `hdr.has_u4_loop = 0u;` in `load_v1_slgb()`, so `d_u4_U16[]` remain null and the U-4 pass-2 steering branch (`siligemma_v2_bench_sm86.cu:1058`) never fires. At `L33` exit, `siligemma_v2_bench_sm86.cu:1087-1092` resets `d_hid` to `d_h_pre24` (`L24` output saved at `:1071`) and replays `L25..L33` with `kv_ro=1` (unchanged because `L15..L34` are KV-shared), deterministically yielding `h_R == h_b33`; `v2::loopcd_hidden_extrap_f32_sm86` (`:1101`, `siligemma_v2_kernels_sm86.cu:2002`) then adds `w * 0 = 0`. Both the FP32 reference (`verify_s187_siligemma_v2.py:826`) and Pillar-2 replay (`verify_s187_siligemma_v2.py:1178`) commit the same `h_pre24` restart. Consequently, `V2_VERDICT.json:51-64` reports bit-identical parity errors for `b1_k1` and `b1_k2_loopcd` (`max_abs_err = 0.00083160400390625`, `mean_abs_err = 0.00010544532415224239`), `heldout_metrics.k1` (`:226-230`) == `k2_raw` (`:231-235`) to 16 digits across WT2/CD/GSM, and `paired_stats.wt2_test_k1_vs_k2_loopcd` == `wt2_test_k2raw_vs_k2loopcd` (`:295-318`).
   - **Fix:** Chain `h_b33` (not `h_pre24`) into pass 2 for true `L25..L33` recurrence (or inject/load non-zero U-4 weights prior to parity), and add a fail-closed gate verifying `max|h_R - h_b33| > 0` and non-identical `K=2` vs `K=1` logits.

2. **`H2` [Muse + Verified] Pillar-2 `(U-4, w*, tau_sr, tau_cos)` calibration runs after CUDA bench/parity and is never serialized to `.slgb` (`rho_cuda = 0`).**
   - **Evidence:** `verify_s187_siligemma_v2.py:1642-1678` runs CUDA `--bench-all`, `--dump-logits`, and `_verify_slgb_fp32_parity` using hardcoded `loopcd_w_default = -0.50` *before* `_run_pillar2_gpu` (`:1681`). The ES-calibrated `u4_V`/`u4_U`/`best_alpha` (`:1471-1494`) remain GPU-resident ephemera never written to `.slgb`, and `siligemma_v2_bench_sm86.cu:1563` skips the CUDA U-4 contraction probe because `model.hdr.has_u4_loop == 0`, yielding `V2_VERDICT.json:169` (`"rho_cuda": 0`).
   - **Fix:** Run Pillar-2 calibration first, persist `(U, V, alpha, w*)` into a `.slgb` v2/extension or bench sidecar, and verify live `rho_cuda > 0` and parity with the calibrated parameters.

3. **`H3` [Muse + Verified] SECDED covers only the nibble-LSB plane (`16/64` bits), poisons without correcting SEC, and IRIS has no golden-state comparison.**
   - **Evidence:** `secded_syn_dev` (`siligemma_v2_kernels_sm86.cu:34-40`) and `secded_syn_cpu` (`siligemma_v2_arena.hpp:1171-1177`) apply `& 0x11111111u`, checking only bit `0` of each 4-bit nibble (`16` of `64` bits); flips in bits `1..3` are invisible, and all `3/3` SEC and `3/3` DED selftest faults (`siligemma_v2_bench_sm86.cu:91,98,323,333`) flip LSB bits (`4*k`). `record_u4_secded` (`kernels:59`) and `iris_canary_finalize_sm86` (`kernels:1421`) set `poisoned = 1u` on 1-bit `sec_cnt > 0` without correcting weights. `run_gpu_selftest` (`bench:343-349`) tests IRIS `1/1` by manually setting `trojan.poisoned = 1u` and checking `checksum == (iris_state ^ 1ULL)` rather than detecting state corruption against an independent reference trace. Furthermore, `siligemma::HoloSphereRazorCanary64` (`arena.hpp:111-125`) and `siligemma::evaluate_canary_watchdog` (`:991-1002`) have an incompatible ABI from `s184b::HoloSphereRazorCanary64` (`:1058-1068`) and zero call sites in `siligemma_v2_bench_sm86.cu`, while Mode B checks `d_can` only once after the final 1,000-step loop (`bench:1518,1665`), never after preceding timed arms.
   - **Fix:** Scope documentation explicitly to nibble-LSB parity (or protect all 64 bits), separate non-fatal SEC correction from fatal DED rollback, validate `d_can` after every benchmark arm, unify the canary struct, and add a real golden-state IRIS corruption test.

4. **`H4` [Both (`Muse H4` / `Vibe M1`) + Verified] `128K` VRAM arena check never runs `128K` context (`pos=127` only) and contradicts `kArena128K = 2,574.93 MiB`.**
   - **Evidence:** `siligemma_v2_arena.hpp:394,402` statically asserts `kArena128K.total_arena_bytes == 2,700,007,680 B` (`2,574.93 MiB` — directly printed by `CPU_SELFTEST_PASS`: `arena128k_mib=2574.93`), exceeding `PREREG_W22_SILIGEMMA_V2.json:52` (`max_128k_vram_mib: 2457.6`), while `siligemma_v2_arena.hpp:1043,1047` quotes `2744.94 MiB <= 3072 MiB`. In `siligemma_v2_bench_sm86.cu:1521-1544`, the runtime bench frees `d_lm_bf16` (`805.3 MB`) and old `d_p5`, allocates `d_p5_128k` (`811,597,824 B`), memsets only `1 MiB` (`:1526`), runs a single step at **`pos_128k = 127`** (`:1537`, attending 128 KV tokens, not `131,071`), and reports whole-device `cudaMemGetInfo` (`total_mem - free_128k = 2194.94 MiB`, identical to `v1_baseline.arena_128k_vram_mib`) as `arena_128k_vram_mib`.
   - **Fix:** Populate full context and execute decode at `pos = 131071`, separate exact `cudaMalloc` footprint (`2022.93 MiB` without BF16 embed) from whole-device `cudaMemGetInfo`, and reconcile `kArena128K` (`arena.hpp:394,1043,1047`) with the `2457.6 MiB` gate.

5. **`H5` [Muse + Verified] `#15550` Pareto `-4.8811%` MSE uses hardcoded empirical multipliers (`2.8, 1.55, 1.0, 0.62`), not measured quantization MSE or `{3.125, 4.125, 4.500, 16.000}` bpw.**
   - **Evidence:** `verify_s187_siligemma_v2.py:241-246` hardcodes `("3.5bpw_g128", 7/2, 28/10)`, `("4.0bpw_g64", 4, 155/100)`, `("4.5bpw_g32", 9/2, 1)`, `("5.0bpw_g32", 5, 62/100)` over `cap_bytes = 1,055,711,232 B` (`:1328`), mismatching `ARCHITECTURE_SILIGEMMA_V2.md:25` (`{3.125, 4.125, 4.500, 16.000}` bpw at `1,282,203,648 B`). Only `block_h4` MSE at `4.5 bpw g=32` is measured; the `-4.8811%` gain (`V2_VERDICT.json:363`) is determined purely by the hardcoded multipliers. (The `277` evaluated vs `276` budgeted linear split excluding tied `embed_tokens` at `:1316-1322` is mathematically consistent.)
   - **Fix:** Measure true per-tensor quantization MSE at each supported `(bpw, group_size)` scheme before solving, and align the candidate set and byte cap with `ARCHITECTURE_SILIGEMMA_V2.md:25`.

6. **`H6` [Both (`Muse H6` / `Vibe M2`) + Verified] `adaptive_k12` NLL mixes unweighted per-example means with token-weighted NLL.**
   - **Evidence:** All fixed-K arms (`verify_s187_siligemma_v2.py:1098,1247`) report token-weighted `tot_loss / tot_tok`, whereas `adaptive_k12` (`:1556`) computes `float(np.mean(adp_ex))` (unweighted per-example mean). In `V2_VERDICT.json`, `k1.gsm_test_nll = 2.1174` (`:228`) and `adaptive_k12.gsm_test_nll = 2.2830` (`:222`), while the unweighted paired-stats baseline for `k1` on GSM8K is `2.2831` (`:277`). `V2_REPORT.md:26-27` presents these mixed estimators as one comparable series.
   - **Fix:** Compute `adaptive_k12` NLL using token weights `msk[bi, 1:].sum()`, or report both unweighted and token-weighted estimates consistently.

7. **`H7` [Both (`Muse H7` / `Vibe M3`) + Verified] `riccati_rho_damped_lt_0618` gate is tautological by hard clamping, and `K=3` Double-GS QR measures/projects only row `0`.**
   - **Evidence:** `verify_s187_siligemma_v2.py:1215-1219` clamps `d2_orth` to `<= gamma_k3 * n1` (`gamma_k3 = 0.45`), guaranteeing `rho_damped_max <= 0.4500001 < 0.618` (`V2_VERDICT.json:254`) while unclamped `rho_raw_max = 92.6389` (`:255`, itself a max of batch medians at `:1191`) — driven partly by `d1` being a tiny U-4 perturbation while `d2_raw` actually feeds `h_33_p2` through `L25..L33`. Moreover, `:1194-1213` builds `q0, q1` and measures `sgs_leak_max` / `dgs_leak_max` (`1.583e-8`) **only on row `0`** (`d0[0], d1[0], d2_raw[0]`), yet projects all flattened `[B*S, D]` rows onto `q_basis[0]`. In CUDA, `v2::riccati_cayley_extrap_f32_sm86` (`siligemma_v2_kernels_sm86.cu:2042-2066`) only implements 2-pass GS and is never wired into `emit_step`.
   - **Fix:** Project and measure orthogonality leak independently per token vector across the entire batch, gate contractive dynamics on unclamped `rho` (labeling step clamping separately), and wire `K=3` into CUDA `emit_step` if claimed as an execution mode.

---

### `MED` Severity Findings

1. **`M1` [Muse `M1` + Vibe `L4` + Verified] SASS audit covers only binary-instantiated kernels; no `.so` target; `max(stacks)` fails ungracefully on empty parse.**
   - `Makefile:29-31` & `verify_s187_siligemma_v2.py:457-464` run `cuobjdump` only on `siligemma_v2_bench` (`48` functions compiled; no `.so` target exists). Two template kernels (`gemv_b1_dp4a22_2row_sk_sm86`, `gemm_b16_mma_fast_sm86`) have `0` instantiations and escape SASS audit, while two unlaunched non-template kernels (`fused_norm_1024_smem_h4_q22_sm86`, `gemm_b16_mma_64x16_sm86`) are counted toward the `48` reported kernels.
2. **`M2` [Muse `M2` + Verified] Divergent early-return before `__syncthreads()` in `v2::gemv_b1_geglu_h4_q22_smem_sm86` (`siligemma_v2_kernels_sm86.cu:1526,1571`).**
   - `if (row >= M) return;` precedes `__syncthreads()` (`:1571`). Safe for `M in {6144, 12288}` (`% 32 == 0`), latent deadlock/UB for non-multiple `M`. (Also note `v2::stageA_norm_res_v2_sm86` `D != 1536` branch at `:1491` misorders `nw_pre` before `res_in`, though `D == 1536` at all call sites.)
3. **`M3` [Muse `M3` + Verified] Caller-convention SMEM limits lack `static_assert`/runtime bounds (`siligemma_v2_kernels_sm86.cu:1589-1592,2046,2056`).**
   - `gemv_b1_dp4a22_2row_smem_sk_sm86` assumes `g_cnt <= 48` (`sm_hm[192]`, `sm_xsc[48]`, exact fit for `<8,8>` at `K=12288` and `<8,1>` at `K=1536`); `riccati_cayley_extrap_f32_sm86` indexes `sm_c[64]` without checking `r_keep <= 64`.
4. **`M4` [Muse `M4` + Verified] `BOS=2` check in CUDA Mode A inspects only `prompt_ids[0]` (`B=16` sequences `1..15` unchecked); CPU test checks local stub.**
   - `siligemma_v2_bench_sm86.cu:1221,1285` validates `prompt_ids[0] == 2` only, missing `prompt_ids[b * n_steps]` for `b >= 1`; `test_s187_cpu.py:84-104` tests a local `encode_strict` helper rather than `verify_s187_siligemma_v2.py:416` (`_check_gemma4_tokenizer_bos_guard`, tested in `--torch-selftest`).
5. **`M5` [Muse `M5` + Verified] Graph timing & `0 B` alloc methodology overstates coverage.**
   - `siligemma_v2_bench_sm86.cu:1370` benchmarks fixed `tok=2, pos=T_ctx-1` (`t=128`; at `t=1024`, `B=1 K=1` drops to `133.29 tok/s`, `V2_VERDICT.json:155`). The 1,000-step `0 B` dynamic alloc check (`:1502-1514`) brackets `cudaGraphInstantiate`/`cudaGraphExecDestroy` inside `cudaMemGetInfo`, detecting net post-destroy leaks rather than intra-graph allocations.
6. **`M6` [Muse `M6` + Verified] Synthetic `b1_adaptive_weighted` included in NVML gate; sampler period `< 100 Hz` without timestamps.**
   - `verify_s187_siligemma_v2.py:1717-1729,1742` interpolates `K=1`/`K=2` NVML arms linearly into `b1_adaptive_weighted` (`V2_REPORT.md:13`) and includes it in `nvml_100hz_all_arms_present`. `NvmlSampler100Hz` (`arena.hpp:1395-1422`) sleeps `10 ms` *after* NVML calls (`< 100 Hz`), lacks sample timestamps, and assigns `worker_` without checking `joinable()` on repeated `start()` (thread-safe today because `stop()` joins first).
7. **`M7` [Muse `M7` + Verified] Goodfire guard dims `{438,1295,221,850}` never asserted against `top8_list[:4]`; calibration uses 32 of 64 preregistered examples.**
   - `verify_s187_siligemma_v2.py:1457-1461` slices `cd_train[:32]` and `gsm_train[:32]` despite `PREREG_W22_SILIGEMMA_V2.json:25,29` specifying `64`, and does not `_require(top4 == GOODFIRE_GUARD_DIMS)` (manual check confirms `V2_VERDICT.json:185-200` top-4 matches `[438, 1295, 221, 850]`). Dataset splits (`wt2_val`/`wt2_test`, `gsm8k_train`/`gsm8k_test`, `cd_train`/`cd_test`) are cleanly disjoint.
8. **`M8` [Muse `M8` + Verified] Offline `--check` never re-derives kill gates from raw numbers; artifacts flush before final VRAM leak assert.**
   - `verify_s187_siligemma_v2.py:1851` checks only `verdict == PASS iff all(kill_gates)` without verifying thresholds against `PREREG_W22_SILIGEMMA_V2.json`; `:1824-1826` flushes `V2_VERDICT.json` and `V2_REPORT.md` before `torch.cuda.memory_allocated() == 0` (leaving `PASS` artifacts if the post-flush check raises).
9. **`M9` [Muse `M9` + Verified] `repack_triggered` gate omits GSM8K/Sylvester and has no backing packer.**
   - `verify_s187_siligemma_v2.py:1734-1738,1816` tests only `sloane_had16_3` vs `block_h4` on `wt2_test_ppl` and `cd_test_nll` (ignoring `gsm_test_nll` and `sylvester_h16` vs `ARCHITECTURE_SILIGEMMA_V2.md:26`), and hardcodes `pack_time_s = 0.0` with no `.slgb` packer code if triggered.

---

### `LOW` Severity Observations

- **`L1` [`Vibe L1` + `Muse H3`]:** Duplicate `HoloSphereRazorCanary64`, `SlgbHeader`, and `SiliGemmaLinearDesc` definitions with distinct layouts in `siligemma::` (`arena.hpp:111-230`) vs `s184b::` (`arena.hpp:1058-1146`).
- **`L2` [`Vibe L2` + `Muse L5`]:** `siligemma::tree_reduce_128_cpu` (`arena.hpp:762-769`) uses top-down strided `half = 64..1` halving rather than the bottom-up warp-XOR butterfly in `tree_reduce_128_sm86` (`kernels:64-85`) / `s184b::canonical_tree_reduce_128_cpu` (`arena.hpp:1149-1165`); `run_cpu_selftest` (`bench:75-77`) checks self-equality only rather than a golden constant.
- **`L3` [`Both` (`Muse L2` / `Vibe L3`)]:** `Makefile:20-21` `cpu` target compiles `< /dev/null || true`; `Makefile:34` hardcodes `/tmp/s187_build` instead of `$(BUILD_DIR)`; `Makefile:8` omits `-Werror` and enables `--use_fast_math`; `test_s187_cpu.py:128` checks only `clean:` header lines for `*` globs and `:132` loads spec without executing module.
- **`L4` [`Muse L1`]:** `bh4` (`test_s187_cpu.py:46`, `verify_s187_siligemma_v2.py:211`) uses `0/+-2` scaled block-diagonal H4 (`H @ H^T = 16I`) rather than a `+-1` Hadamard matrix; Torch operators (`verify_s187_siligemma_v2.py:954-966`) are properly normalized (`0.5 * H_4`, `0.25 * H_16`), and `rot.t()`/`rot` change of basis (`:1303-1306`) is orthonormal.
- **`L5` [`Muse L3`]:** `--loopcd-w` (`siligemma_v2_bench_sm86.cu:1200`) uses unchecked `std::strtof`; `--ple-tok-bin` (`:1289-1291`) silently skips DMA copy if truncated; `D2D` bandwidth (`bench:373`) uses `2x` bidirectional byte convention (`Vibe L5`).
- **`L6` [`Vibe L6` + Verified]:** `NvmlSampler100Hz::start()` (`arena.hpp:1388-1407`) does not reject re-entry on a joinable `worker_`. (`UNCONTROLLED_LAPTOP_NOT_CLAIMED` tags and disclosures are consistently present across `PREREG`, `V2_VERDICT.json`, and `V2_REPORT.md`.)

---

## 3. Deterministic CPU-Only Verification Ledger

1. **`aletheia 2.1.0 audit-check` (`PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check <FILE> --safety-scan --include-host-hygiene --strict-ancestors --json`):**
   - **`10/10` files `PASS`** (`RC=0`, `errors=None`, `warnings=0`, `0` CRLF, `0` symlinks, `0` hardcoded user paths, `0` secrets, `0` `CYA-GAP-01..06` leaks).
2. **`3x -I` Parity (`test_s187_cpu.py` under `python3 -I -B`, `-I -O -B`, `-I -B -W error`):**
   - **`PASS`** — bit-identical JSON across all 3 modes (`status="S187_CPU_TESTS_PASS"`, `had_checks=3`, `pure_q_alloc_bytes=1152`, `bos_guard="PASS"`, `bare_asserts=0`, `home_leaks=0`, `CPU_SELFTEST_PASS tree_bits=0x4223ba50 wb_err=5.773e-08 arena128k_mib=2574.93 v1_slgb_bytes=2094062080 dgs_leak=0.000e+00`).
3. **`3x -I` Parity (`verify_s187_siligemma_v2.py --check` under `python3 -I -B`, `-I -O -B`, `-I -B -W error`):**
   - **`PASS`** — bit-identical JSON (`status="PASS"`, `verdict="PASS"`, `18/18` kill gates `true`, `hygiene_scanned_count=10`, `elf_count=0`, `weights_count=0`, `pycache_count=0`).
4. **CPU `nvcc -arch=sm_86` SASS / PTX Audit (`CUDA_VISIBLE_DEVICES="" make test-cpu && make audit-sass`):**
   - **`48` compiled kernels** in `/tmp/s187_build/siligemma_v2_bench`: `max_regs=48` (`<= 48`), `max_stack=0`, `max_local=0`, `sass_ldl_stl=0` across `7,193,753 B` SASS (`118` `LDSM`), subject to `M1` coverage caveat (`2` uninstantiated templates, `2` unlaunched kernels, no `.so`).
5. **Independent Pure-`Q` & Arithmetic Checks:**
   - Verified `Sloane Had.16.3` (`test_s187_cpu.py:15-32`) is asymmetric (`sym=False`) with exact 4-row product profile `[(0, 1344), (8, 448), (16, 28)]`.
   - Verified `V2_VERDICT.json` arithmetic: `1000 / 6.10401 = 163.827`, `16000 / 15.4455 = 1035.9`, `adp_ms = 6.873885`, `kArena128K = 2574.93 MiB` vs deployed `2022.93 MiB` (`- 805.3 MB` BF16 embed `+ 226.5 MB` g=32 `lm_head`).
