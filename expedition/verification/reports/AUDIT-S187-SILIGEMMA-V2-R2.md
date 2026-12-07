# SOP-11 R2 Adversarial Re-Audit Report — `SiliGemma V2` (`Track S187` / `EXP-Q87`)

- **Audit Target:** Closure verification of ALL `22` Round-1 findings (`7 HIGH`, `9 MED`, `6 LOW`) from `AUDIT-S187-SILIGEMMA-V2.md` (`4b8a03d7ee08db12992f589458a5ce671655fdfd060535d498de228b9b946c19`) against post-R2 remediated artifacts and live RTX 3080 receipts:
  - `$HOME/Projects/expedition/track-s187-siligemma-v2/` (`V2_VERDICT.json` SHA-256 `211f4cebbed453da8cf991a71c0d54f5836b765d583911391fd00223619e98c9`, `V2_REPORT.md` SHA-256 `da88d0c21980e585656115651781bc9b7acc4e708174fee95e3388d7c5c9ad42`, `PREREG` `9d94fee5e38fb2ceadb2584e2ad434665f1d0e1f80c502c0f7698c585cb55b5c`, `ARCH` `b047f14809cdadd4e909a363caca9a2306a975f9876cbf109bed1c990e959d68`)
  - `$HOME/Projects/siligemma/` (`Moissanite-Labs/siligemma#4` branch `siligemma-v2 @ b89810291c73558bbb9cc9c00e8251fe264d9cbc`, `README.md` SHA-256 `95b8795462998598ba779c387ab18807e11c3699767bd3ed33950c1a3ad91bdb`)
  - `$HOME/hf-releases/staging-siligemma-2.0/` (`ahrazzle/SiliGemma-2.0 @ f8d80cb5c6`, `siligemma_v2_verification_receipt.json` SHA-256 `043215490b26c857620180a046062f6d5b8c8fa37e021cc03ec9ab1d1f88ec2b`, `README.md` SHA-256 `0e9bf885f6c9e69b0333ce739f90da008f0c85398da8eb49952f9f8c0c50c00d`, `gemma4_formb_g32.slgb` `111a672f1d52ba835b67e08daf1ab12de950ee3f909d6c7906c7292d22e48929` untouched)
- **Date:** `2026-11-28`
- **Execution Constraint:** Strictly CPU-only (`CUDA_VISIBLE_DEVICES=""`, `< 500 MiB` RAM, zero PyTorch weight loads, zero edits to `track-s187-siligemma-v2/`, `siligemma/`, `staging-siligemma-2.0/`, or `track-s186b-silqing-v2-1/`), zero Claude models or CLIs (`NO-CLAUDE-ON-RL-OR-INFERENCE` / `SOP-11` anti-monoculture).
- **Upstream Self-Reported Verdict (`V2_VERDICT.json` / `V2_REPORT.md`):** `PASS` (`20/20` `kill_gates=true`, `upload_authorized=false`, `UNCONTROLLED_LAPTOP_NOT_CLAIMED`).
- **Final R2 Joint Audit Disposition:** **`NEEDS-FIX`** — **Consolidated Adjudicated Remaining/New Severities: `HIGH=2, MED=4, LOW=5`** (`14/22` R1 items **`CLOSED`**, `6/22` **`PARTIAL`** [`H3`, `H4`, `H7`, `M8`, `M9`, `L3`], `2/22` **`OPEN`** [`H6`, `M7`], plus `3` new `LOW` defects [`R9`..`R11`]). `V2_VERDICT.json` `PASS` cannot be endorsed as clean while `H6` (mixed unweighted/token-weighted `adaptive_k12` NLL) and `H7` (`riccati_rho_damped_lt_0618` gating a mislabeled batch-median max `0.3249` while `rho_damped_token_max = 0.7374 > 0.618`) remain open.
  - **Muse R2 (`muse 1.4.25` / `muse-wonder-full-1.0`):** `NEEDS-FIX | HIGH=2 | MED=4 | LOW=3`
  - **Vibe R2 (`vibe 3.1.4` / `mistral-large-4-0`):** `NEEDS-FIX | HIGH=0 | MED=2 | LOW=1`

---

## 1. CLI Provenance & Snapshot Isolation Log (Header Only — Blind Prompts)

Both external prompts passed a pre-launch case-insensitive leak check confirming zero model, vendor, tier, or CLI harness names inside prompt files. Both ran against a single isolated read-only (`chmod -R a-w`, `PYTHONDONTWRITEBYTECODE=1`) snapshot at `$HOME/.cache/aletheia-snaps/siligemma_v2_r2_audit/snap/` (`40` files: `10` from `track-s187-siligemma-v2/`, `21` tracked non-`.git` files from `Projects/siligemma/`, and `9` metadata/card/receipt files from `staging-siligemma-2.0/`, excluding `.slgb` and `tokenizer.json`). The entire `$HOME/.cache/aletheia-snaps/siligemma_v2_r2_audit/` directory was permanently deleted (`chmod -R u+w` + `rm`) immediately after verdict extraction.

| Verifier CLI & Version | Model ID | Exact Invocation Flags | Snapshot Manifest SHA-256 (`40` files) | Usage / Exit | External Verdict |
| :--- | :--- | :--- | :--- | :--- | :--- |
| **`muse` (`1.4.25-R9361.1`)** (`muse exec`) | `muse-wonder-full-1.0` | `PYTHONDONTWRITEBYTECODE=1 CUDA_VISIBLE_DEVICES="" muse exec --model muse-wonder-full-1.0 --prompt-file <BASE>/prompt_muse.txt --workspace <BASE>/snap --reasoning-effort low --max-model-steps 24 --parallel-tool-calls --disable-write --disable-shell --disable-web-tools --disable-reminders --disable-request-user-input --no-foreign-personal-context --no-session-log --approval-mode never --disable-approval --json` | `70a34aa3183f55667a2cf3397e78f7403957171754e2002f19ac35dda1e0bcf2` | `RC=0` (`16` calls, `63` tool calls; `1,432,241` in / `1,272,140` cached / `15,309` out / `5,014` reasoning tok; `17,365 B` text) | **`NEEDS-FIX \| HIGH=2 \| MED=4 \| LOW=3`** |
| **`vibe` (`3.1.4`)** (`$HOME/.local/bin/vibe`) | `mistral-large-4-0` | `PYTHONDONTWRITEBYTECODE=1 CUDA_VISIBLE_DEVICES="" $HOME/.local/bin/vibe --workdir <BASE>/snap --model mistral-large-4-0 --thinking low --enabled-tools read_file --auto-approve --trust --max-turns 35 --time-limit 360 --output text --prompt-file <BASE>/prompt_vibe.txt` | `70a34aa3183f55667a2cf3397e78f7403957171754e2002f19ac35dda1e0bcf2` | `RC=0` (`6.9K` / `44` lines output; `read_file`-only parallel batches) | **`NEEDS-FIX \| HIGH=0 \| MED=2 \| LOW=1`** |

---

## 2. Round-1 Findings Closure Verification (`H1..H7`, `M1..M9`, `L1..L6`)

Every R1 finding was audited independently by both non-Claude CLIs and directly verified against current source lines and receipts.

| R1 ID | R1 Sev | R2 Status | Verified Closure Evidence (`file:line` & Live Receipts) |
| :--- | :---: | :---: | :--- |
| **`H1`** | `HIGH` | **`CLOSED`** *(Both CLIs)* | `siligemma_v2_bench_sm86.cu:1389-1409` hoists `d_h_pre24` at `L25` entry, finalizes `d_h_b33` at `L33` exit, copies `d_h_b33` into `d_hid` (`:1395`), replays `L25..L33` with `loop_pass=1` (U-4 gates active), and applies `v2::loopcd_hidden_extrap_f32_sm86` (`:1406`). `verify_s187_siligemma_v2.py:1248-1251,1606-1608` matches `run_l25_33(h_b33.clone(), ..., steer=True)`. `V2_VERDICT.json:60-67` reports non-vacuous `b1_k2_loopcd` `max_abs_delta_vs_k1=9.7592`, `max_abs_err=3.295e-4` (`6/6`), and distinct held-out metrics (`k1` `5.8654/1.0764/2.1174` vs `k2_u4_loopcd` `5.9246/1.0982/2.0391`). |
| **`H2`** | `HIGH` | **`CLOSED`** *(Both CLIs)* | `verify_s187_siligemma_v2.py:2075-2086` runs `_internal_p2_gpu_flow` subprocess BEFORE `--bench-all` (`:2107`) and `--dump-logits` (`:2128`), writing CRC32-verified `u4_sidecar.bin` (`_write_u4_sidecar` at `:1931-1932`). `siligemma_v2_bench_sm86.cu:929-986,1042-1043` loads `--u4-sidecar` (`hdr.has_u4_loop=1u`); `V2_VERDICT.json:208-212` confirms `u4_loaded=true`, `rho_cuda=0.00206877 > 0`, `rho_cuda_layer_chain=0.55015`. |
| **`H3`** | `HIGH` | **`PARTIAL`** *(Muse `PARTIAL`, Vibe `CLOSED`)* | Full 64-bit `Hamming(72,64)` `secded72_check32_heal_dev`/`record_u4_secded72` (`kernels:33-73`; CPU twin `arena:1013-1057`) heals 1-bit `SEC` in-register without poisoning and poisons strictly on 2-bit `DED` (`kernels:66-69,1035`); `run_gpu_selftest` (`bench:366-450`) passes `3/3` non-LSB SEC + `1/1` ECC-bit SEC (`trial_diff==0.0f`), `3/3` DED traps, and `1/1` activation-tamper CRC mismatch; unified `HoloSphereRazorCanary64` (`arena:112-132,1077`); per-arm `check_arm_watchdog` (`bench:1730-1739,1804,1898,2012,2053`). **Remaining `MED` gap (`R5`):** live inference/bench paths always pass `check_iris=false` (`bench:1676,1734,2053,2291`) and never populate `iris_mismatch_count_u32` against a golden CRC. |
| **`H4`** | `HIGH` | **`PARTIAL`** *(Muse `PARTIAL`, Vibe `CLOSED`)* | `siligemma_v2_bench_sm86.cu:2016-2070` frees `d_lm_bf16` and `T=1024` `d_p5`, allocates full `811,597,824 B` `d_p5_128k`, fills all `811,597,824 B` via `v2::fill_kv_pattern_bf16_sm86` (`:2021-2022`), decodes at **`pos_128k=131071`** (`:2035-2040`), checks logits finite + watchdog clean, and reports both `exact_128k_alloc_bytes=2,259,499,660 B` (`2154.83 MiB`) and `device_mem_info_128k_mib=2334.94 MiB` (`<= 2457.6 MiB`). `arena.hpp:406,416-417,1116` establishes `kArena128K_FormB_G32 + WEIGHT_ECC72_BYTES = 2,263,660,800 B` (`2158.80 MiB <= 2457.6 MiB`). **Remaining `MED` gap (`R6`):** `3.97 MiB` difference vs `kArena128K_FormB_G32 + ECC72` and missing `p5_off == ARENA_P5_128K_BF16_BYTES` runtime check. |
| **`H5`** | `HIGH` | **`CLOSED`** *(Both CLIs)* | `verify_s187_siligemma_v2.py:1658-1750` measures per-tensor quantization SSE across all `277` tensors for `{3.125bpw_g128, 4.125bpw_g128, 4.500bpw_g32, 16.000bpw_bf16}`; `_solve_pure_q_pareto_15550` (`:381-469`) solves via exact `Fraction` Lagrangian + MCKP residual fill at `WIRE_PLUS_LM_CAP_BYTES = 1,282,203,648 B`. `V2_VERDICT.json:403-426` honestly logs `277/277` @ `4.500bpw_g32` (`mse_delta_pct = 0.0`). |
| **`H6`** | `HIGH` | **`OPEN`** *(Muse `OPEN`, Vibe `PARTIAL`)* | **Verbatim unfixed (`R1` `HIGH`):** `verify_s187_siligemma_v2.py:1987` still computes `"adaptive_k12": {"nll": float(np.mean(adp_ex))}` (unweighted per-example mean) while `k1..k3_dgs_qr` compute token-weighted `tot_loss / tot_tok` (`:1525,1644`). Consequently `V2_VERDICT.json:263,270,284` reports `adaptive_k12.gsm_test_nll = 2.2224 > max(k1=2.1174, k2_u4_loopcd=2.0391)` inside tables labeled `"Consistent token-weighted NLL"`. |
| **`H7`** | `HIGH` | **`PARTIAL`** *(Muse `HIGH` gate, Vibe `CLOSED`)* | Norm clamp removed (`d2_damped = gamma_k3 * v_dgs`, `gamma_k3=0.45`), per-token DGS vectorized over all valid tokens (`verify:979-1036`), and `K=3` wired into CUDA `emit_step` (`bench:1417-1424`, `4.902e-4` parity `6/6`). **Remaining `HIGH` gap (`R2`):** `_replay_l25_34_hoisted:1653` assigns `"rho_damped_max": max(rho_damped_vals)` from per-batch medians (`:1617`), so gate `riccati_rho_damped_lt_0618` (`:2239`) passes on `0.3249 < 0.618` while `V2_VERDICT.json:296` records `rho_damped_token_max = 0.7374 > 0.618` (`rho_raw_token_max = 1.6437`). |
| **`M1`** | `MED` | **`CLOSED`** *(Both CLIs; `LOW` `R10`)* | `_parse_audit_sass_and_build` (`verify:613-648`) and `Makefile` (`track:34-53`, `repo:30-43`) audit BOTH bench binary and `.so` (`SILIGEMMA_BUILD_SHARED_SO` explicit instantiations at `kernels:1788-1809`), verifying `47/47` (`127/127` in `repo`) `<= 48` regs, `0` stack/local, `0` `LDL`/`STL`. Minor unguarded `max(stacks)` edge fragility noted in `R10`. |
| **`M2`** | `MED` | **`CLOSED`** *(Both CLIs)* | `gemv_b1_geglu_h4_q22_smem_sm86` (`kernels:1140-1153`) uses block-uniform `n_grp > 48` exit and predicated `act_row = (row < M)` (no divergent pre-barrier return); `stageA_norm_res_v2_sm86` (`kernels:1095-1119`) `D != 1536` branch uses two-pass `nw_post`-then-`nw_pre` ordering matching `D == 1536`. |
| **`M3`** | `MED` | **`CLOSED`** *(Both CLIs)* | Bounds checks added: `n_grp > 48` (`kernels:1140`), `g_cnt > 48` (`kernels:1232`), `r_keep <= 0 \|\| r_keep > 64` (`kernels:1742`). |
| **`M4`** | `MED` | **`CLOSED`** *(Both CLIs)* | Mode A (`bench:1617-1623`) validates `prompt_ids[b * n_steps] == 2` across all `b in 0..B-1`; `_torch_selftest_flow` (`verify:827-832`) verifies live binary `--allow-no-bos-test` and negative `BOS_GATE_FAIL` exit. |
| **`M5`** | `MED` | **`CLOSED`** *(Both CLIs)* | `run_graph_bench` (`bench:1760-1772`) brackets steady-state `cudaGraphLaunch` calls post-warmup; adds advancing-pos `b1_k1_g32_adv` (`:1763-1766,1929`); 1,000-step `0 B` alloc (`:2001-2009`) brackets steady launches inside instantiated graph. |
| **`M6`** | `MED` | **`CLOSED`** *(Both CLIs)* | Synthetic `b1_adaptive_weighted` removed and forbidden by `--check` (`verify:2331`); live `b1_adaptive_live` measured (`bench:1810-1906`, `mean_k=1.642`, `99.98 Hz`); `NvmlSampler100Hz` (`arena:1442-1500`) records steady-clock timestamps before NVML calls, uses `sleep_until`, and integrates trapezoidally. |
| **`M7`** | `MED` | **`OPEN`** *(Both CLIs)* | **Unfixed (`R3` `MED`):** `verify_s187_siligemma_v2.py:1876-1877` still slices `cd_train[:32]` / `gsm_train[:32]` despite `PREREG:25,29` (`64` items) and `hf/README.md:90` (`64` items); `[d["dim"] for d in top8_list[:4]] == list(GOODFIRE_GUARD_DIMS)` is never asserted in code (verified true by inspection in `V2_VERDICT.json:226-259`). |
| **`M8`** | `MED` | **`PARTIAL`** *(Muse `PARTIAL`, Vibe `CLOSED`)* | VRAM leak assert now runs BEFORE flushing `V2_VERDICT.json` and `V2_REPORT.md` (`verify:2300-2302`). **Remaining `MED` gap (`R4`):** `--check` (`:2306-2352`) still does not re-derive all 20 kill gates from raw numbers against `PREREG["gates"]`. |
| **`M9`** | `MED` | **`PARTIAL`** *(Muse `PARTIAL`, Vibe `CLOSED`)* | `sylvester_beats_all3` and `gsm_test_nll` now evaluated (`verify:2187-2196`), and `repo/tools/pack_siligemma_formb.py` + `slgb_cpu_worker.cpp` exist. **Remaining `LOW` gap (`R7`):** `repack_triggered = False` (`:2198`) and `pack_time_s = 0.0` (`:2290`) remain hardcoded without a `16x16` packer. |
| **`L1`** | `LOW` | **`CLOSED`** *(Both CLIs)* | Single `HoloSphereRazorCanary64` definition (`arena:112-132`), imported via `using` in `s184b::` (`:1077-1079`). |
| **`L2`** | `LOW` | **`CLOSED`** *(Both CLIs)* | `siligemma::tree_reduce_128_cpu` (`arena:777-791`) uses the 4-warp XOR butterfly matching `tree_reduce_128_sm86`; `run_gpu_selftest` (`bench:226-248`) checks `max_ulp == 0` vs CPU across 16 patterns. |
| **`L3`** | `LOW` | **`PARTIAL`** *(Both CLIs)* | `-Werror` added, `--use_fast_math` and `< /dev/null \|\| true` removed, `clean:` hardened (`Makefile:7-12,55-57`); **Remaining `LOW` gap (`R8`):** `BUILD_DIR` still defaults to `/tmp/...` (`track/Makefile:3`, `repo/Makefile:6`), `track/Makefile:57` keeps `\|\| true`, and `test_s187_cpu.py:119-140` exercises a local BOS helper. |
| **`L4`** | `LOW` | **`CLOSED`** *(Both CLIs)* | Pure-Q `bh4 = 2 * H4` (`H @ H^T = 16I`, `verify:351-377`) and orthonormal Torch `0.5*H4` / `0.25*H16` (`:1376-1394`) are consistent. |
| **`L5`** | `LOW` | **`CLOSED`** *(Both CLIs)* | Strict float parser (`bench:48-58,1527-1538`), fail-closed `PLE_BIN_SIZE_MISMATCH` (`:1624-1629`), and both `d2d_stream_bidir_gbps` (`357.632`) and `d2d_stream_copy_gbps` (`178.816`) explicitly emitted (`:1700-1701,2160-2162`). |
| **`L6`** | `LOW` | **`CLOSED`** *(Both CLIs)* | `NvmlSampler100Hz::start()` rejects re-entry when `worker_.joinable()` (`arena:1437`), and `shutdown()` joins (`:1504-1507`). |

---

## 3. Remaining, Partial, & Newly Discovered Defects (`HIGH=2, MED=4, LOW=5`)

All `11` items below were directly cross-verified against source files and live receipts.

### `HIGH` Findings (`HIGH=2`)

1. **`R1` [`HIGH` — `H6` Unfixed] `adaptive_k12` NLL Still Uses Unweighted Per-Example Mean Alongside Token-Weighted Fixed-K NLLs** *(Muse `OPEN HIGH` + Vibe `PARTIAL MED` + Verified)*
   - **Evidence:** `verify_s187_siligemma_v2.py:1987` computes `"adaptive_k12": {"nll": float(np.mean(adp_ex)), "ppl": math.exp(min(float(np.mean(adp_ex)), 20.0))}`, whereas `k1`, `k2_raw`, `k2_u4`, `k2_u4_loopcd`, and `k3_dgs_qr` compute token-weighted `tot_loss / tot_tok` (`:1525, 1644`). On variable-length `gsm_test`, `V2_VERDICT.json:263,270,284` reports `adaptive_k12.gsm_test_nll = 2.2224` (`> max(k1=2.1174, k2_u4_loopcd=2.0391)`), solely because `2.2224` averages unweighted per-example means lying between `paired_stats` unweighted `mean_baseline=2.2831` (`:320`) and `mean_candidate=2.1969` (`:321`). Both `V2_REPORT.md:27` and `hf/README.md:90,98` present `2.2224` as `"Consistent token-weighted NLL"`.
   - **Fix:** Accumulate `nt = float(msk[bi, 1:].sum().item())` per example for `adaptive_k12` (`sum(ex_nll * nt) / sum(nt)`), and re-run Pillar 2 evaluation to regenerate `V2_VERDICT.json`, `V2_REPORT.md`, and HF receipt/card.

2. **`R2` [`HIGH` — `H7` Residual Gate Defect] `riccati_rho_damped_lt_0618` Gates Mislabeled Batch-Median Max (`0.3249`) While `rho_damped_token_max = 0.7374 > 0.618`** *(Muse `N1 HIGH` + Verified)*
   - **Evidence:** `_apply_dgs_k3_torch` (`verify_s187_siligemma_v2.py:1032-1035`) computes per-batch medians (`rho_raw_med`, `rho_damped_med`) and per-batch maxima (`rho_raw_max`, `rho_damped_max`). `_replay_l25_34_hoisted` (`:1615-1618, 1651-1654`) then appends `dgs["rho_damped_med"]` to `rho_damped_vals` and exports `"rho_damped_max": max(rho_damped_vals)` (`0.3249`), feeding `riccati_rho_damped_lt_0618` (`:2239`) and `_torch_selftest_flow` (`:874`). Meanwhile, `V2_VERDICT.json:296,298` logs `rho_damped_token_max = 0.73736572265625` (`> 0.618`) and `rho_raw_token_max = 1.643727421760559`. `V2_REPORT.md:28` (`verify:1848`) omits `rho_damped_token_max` entirely, reporting only `rho_damped=0.3249 (< 0.618)`.
   - **Fix:** Either rename the gated metric explicitly to `rho_damped_batch_median_max` in `V2_VERDICT.json`, `V2_REPORT.md`, and `ARCHITECTURE_SILIGEMMA_V2.md:22` while gating/disclosing `rho_damped_token_max`, or adjust `gamma_k3` / contraction criterion so token-wise `rho_damped_token_max < 0.618` holds genuinely.

### `MED` Findings (`MED=4`)

1. **`R3` [`MED` — `M7` Unfixed] Calibration Slices `32/64` Examples and Never Asserts `top8[:4] == GOODFIRE_GUARD_DIMS`** *(Muse `N3 MED` + Vibe `M7 OPEN MED` + Verified)*
   - **Evidence:** `verify_s187_siligemma_v2.py:1876-1877` slices `tok_splits["cd_train"][:32]` and `tok_splits["gsm_train"][:32]` instead of preregistered `cd_train_n=64`, `gsm_train_n=64` (`PREREG_W22_SILIGEMMA_V2.json:25,29`) claimed at `hf/README.md:90`. `:1880-1885` computes `top8_list` without `_require([x["dim"] for x in top8_list[:4]] == list(GOODFIRE_GUARD_DIMS), ...)`. *(Manual check confirms `V2_VERDICT.json:226-259` top-4 matches `[438, 1295, 221, 850]`.)*
   - **Fix:** Calibrate over all `64` items (or update `PREREG`/`hf/README.md` if `32` is intentional) and add an explicit top-4 guard-dimension assertion.

2. **`R4` [`MED` — `M8` Residual] `--check` Does Not Re-Derive All 20 Kill Gates Against `PREREG` Thresholds** *(Muse `N4 MED` + Verified)*
   - **Evidence:** `_check_artifacts_flow` (`verify_s187_siligemma_v2.py:2306-2352`) checks `verdict == ("PASS" if all(kg.values()) else "FAIL")` (`:2340-2341`) and a subset of scalar fields (`kernels >= 30`, `rho_cuda > 0`, `exact_128k_alloc_mib`, `b1_k2_loopcd.max_abs_delta_vs_k1`, `nvml`), omitting raw threshold recomputation for `max_regs <= 48`, `stack/local == 0`, throughput gates (`150` / `920`), `b1_k1` / `b16_k1` / `b1_k3` parity, `dgs_leak_max`, `rho_damped_max`, and `pareto_15550`. *(Independent CPU re-derivation in Section 4 verified all 20 raw numbers match `V2_VERDICT.json` booleans.)*
   - **Fix:** Recompute all 20 `kill_gates` booleans from raw measurements vs `prereg["gates"]` inside `_check_artifacts_flow` and assert exact equality with `v["kill_gates"]`.

3. **`R5` [`MED` — `H3` Residual] Live Runtime Watchdogs Pass `check_iris=false`; Golden IRIS CRC Never Compared in Production** *(Muse `N2 MED` + Verified)*
   - **Evidence:** `siligemma_v2_bench_sm86.cu:1676, 1734, 2053, 2291` call `evaluate_canary_watchdog(hcan, 0u, false)`. No kernel or host path updates `iris_mismatch_count_u32` (`kernels:1035` only reads it); `run_gpu_selftest` (`bench:439-448`) checks `iris_runtime_crc_u32` via host `check_iris=true` and injects `iris_mismatch_count_u32 = 1u`.
   - **Fix:** Record/compare golden per-arm IRIS CRC (`check_iris=true`) on deterministic parity/bench runs, or scope IRIS claims on `V2_REPORT.md` / `README.md` to rolling hash telemetry + selftest trap.

4. **`R6` [`MED` — `H4` Residual] `exact_128k_alloc_bytes` Differs From `kArena128K_FormB_G32 + ECC72` and Omits `p5_off` Check** *(Muse `N5 MED` + Verified)*
   - **Evidence:** `siligemma_v2_bench_sm86.cu:2063-2070` sums `2,259,499,660 B` (`2154.83 MiB`) vs `kArena128K_FormB_G32 + WEIGHT_ECC72_BYTES = 2,263,660,800 B` (`2158.80 MiB` at `arena.hpp:417`, `3.97 MiB` difference because `bench` omits P4/P6/P8 padding while adding FP32 U-4/Woodbury) and vs whole-device `cudaMemGetInfo = 2334.94 MiB` (`V2_VERDICT.json:201`, both `<= 2457.6 MiB`). `:2026-2033` does not assert `p5_off == ARENA_P5_128K_BF16_BYTES`.
   - **Fix:** Assert `p5_off == ARENA_P5_128K_BF16_BYTES` at `:2033` and document the exact `3.97 MiB` arena-vs-live-malloc delta.

### `LOW` Findings (`LOW=5`)

1. **`R7` [`LOW` — `M9` Residual] `repack_triggered` / `pack_time_s` Hardcoded With No `16x16` Packer (`sylvester_beats_block_h4_all3 = True`)** *(Muse `M9 PARTIAL` + Verified)*
   - `verify_s187_siligemma_v2.py:2198,2290` hardcodes `repack_triggered = False` and `pack_time_s = 0.0` rather than computing `sloane_beats_all3 or (pareto_delta < 0)` (`ARCHITECTURE_SILIGEMMA_V2.md:26`), while `pack_siligemma_formb.py` supports `Block-H4` only (`sylvester_beats_block_h4_all3 = True` honestly deferred).
2. **`R8` [`LOW` — `L3` Residual] Hardcoded `/tmp` `BUILD_DIR`, `\|\| true` in `track/Makefile`, & Local BOS Test Helper** *(Vibe `L3` + Verified)*
   - `track/Makefile:3` (`BUILD_DIR ?= /tmp/s187_build`), `repo/Makefile:6` (`BUILD_DIR := /tmp/siligemma_build`), and `track/Makefile:57` (`rmdir ... || true`) persist; `test_s187_cpu.py:119-140` tests a local `encode_strict` helper (shipped tokenizer guard tested in `verify:583-610`).
3. **`R9` [`LOW` — New] `run_adaptive_b1_bench` Reports `mean_k` From NVML Window While Latency Uses Earlier Timing Window** *(Muse `N6` + Verified)*
   - `siligemma_v2_bench_sm86.cu:1859-1896` discards `k_sum_t` (`(void)k_sum_t;`) from the timing window (`med_ms`, `toks = 128.653`) and emits `p.mean_k = 1.64249` from the subsequent 1.5 s NVML window.
4. **`R10` [`LOW` — New] Unguarded `max(stacks)` / `max(locs)` in Track SASS Parser** *(Muse `N7` + Verified)*
   - `verify_s187_siligemma_v2.py:632` and `track/Makefile:52` call `max(stacks)` / `max(locs)` without guarding empty lists (`repo/Makefile:42` avoids this via `grep` + guarded `regs`).
5. **`R11` [`LOW` — New] Stale `Hamming(16,11) SECDED` Header Comments** *(Muse `N8` + Verified)*
   - `ARCHITECTURE_SILIGEMMA_V2.md:7` (locked SHA) and `siligemma_v2_kernels_sm86.cu:7` comment still reference `Hamming(16,11) SECDED` instead of runtime `Hamming(72,64)` (accurately described in `repo/README.md:53,108` and `hf/README.md:53,198`).

---

## 4. Cross-Receipt & Deterministic CPU-Only Verification Ledger (`PASS` on Infrastructure & Arithmetic)

All deterministic checks ran post-R2 under `CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1` with zero source edits and zero leftover artifacts (`make clean`):

1. **Cross-Receipt & Arithmetic Consistency (`PASS` on numeric transcription; `R1`/`R2`/`R3` semantic flags propagated identically):**
   - Exact dictionary equality verified across `track/V2_VERDICT.json`, `track/docs/V2_VERDICT.json`, and `hf/siligemma_v2_verification_receipt.json` for `pillar1_runtime`/`engine_spec`, all `7` `nvml_energy` arms (`99.974`–`99.987 Hz`, `toks == 1000*B/ms`, `J/tok * tok/J == 1.0000`), `logit_parity`, `pillar2_recurrent`, `pillar3_hadamard_ablation`, and `dataset_anchors`.
   - Exact `128K` allocation sum recomputed: `938,409,984 + 201,326,592 + 284,934,144 + 1,143,948 + 1,536 + 1,769,472 + 98,304 + 811,597,824 + 20,217,856 = 2,259,499,660 B` (`2154.8268 MiB`).
   - All `20/20` `kill_gates` booleans independently recomputed from raw `V2_VERDICT.json` scalars against `PREREG_W22_SILIGEMMA_V2.json` (`PASS`, subject to `R2` gate definition flaw on `riccati_rho_damped_lt_0618`).
   - `hf/SHA256SUMS` (`10/10 OK`, including `gemma4_formb_g32.slgb` `111a672f1d52ba835b67e08daf1ab12de950ee3f909d6c7906c7292d22e48929` and `tokenizer.json` `ab26b2add729e6f645bd869f228f14190a06615538f3be6f7786f33d13d78ad2`).
   - Note: `repo/kernels/siligemma_arena.hpp` is byte-identical to `track/siligemma_v2_arena.hpp`; `repo/kernels/*.cu` differ from `track/siligemma_v2_*.cu` solely in `#include` filenames; `repo/docs/V2_*` are byte-identical to `track/V2_*`.
2. **`3x -I` Isolation Parity (`-I -B`, `-I -O -B`, `-I -B -W error`):**
   - `track-s187-siligemma-v2/test_s187_cpu.py`: **`3/3` bit-identical `PASS`** (`CPU_SELFTEST_PASS tree_bits=0x4223ba50 wb_err=5.773e-08 arena128k_mib=2022.93 v1_slgb_bytes=2094062080 dgs_leak=0.000e+00`, `ast_scopes_checked=140`, `dry_run_report_bytes=3654`, `pareto_mse_delta_pct=-15.595%`).
   - `track-s187-siligemma-v2/verify_s187_siligemma_v2.py --check`: **`3/3` bit-identical `PASS`** (`verdict="PASS"`, `20/20` gates, `hygiene_scanned_count=10`, `elf_count=0`, `weights_count=0`, `pycache_count=0`).
   - `Projects/siligemma/tests/test_siligemma_cpu.py`: **`3/3` bit-identical `PASS`** (`SILIGEMMA_CPU_SUITE_PASS tests_ran=5 skipped=0`).
3. **CPU `nvcc -arch=sm_86` SASS / PTX Audit (`CUDA_VISIBLE_DEVICES=""`):**
   - `track-s187-siligemma-v2` (`make -B test-cpu kernel-so audit-sass && make clean`): **`bench: kernels=47 max_reg=48 max_stack=0 max_local=0 ldl_stl=0`**, **`so: kernels=47 max_reg=48 max_stack=0 max_local=0 ldl_stl=0`**.
   - `Projects/siligemma` (`make -B test-cpu audit-sass && make clean`): **`PTXAS_REGS_CHECK_PASS count=127 max=48`**, **`ZERO_SPILL_SASS_AUDIT_PASS=1`** (`kernels.o` + `bench` + `libsiligemma_kernels.so`).
   - Post-clean artifact check: `0` `.o`/`.so`/`__pycache__`/`.pyc`/`.slgb` files left in either workspace; `git status --short` clean.
4. **`aletheia 2.1.0 audit-check --safety-scan --include-host-hygiene --strict-ancestors --json`:**
   - `track-s187-siligemma-v2/` (`10/10` files): **`PASS`** (`0` leaks).
   - `Projects/siligemma/` (`22/22` git-tracked files): **`PASS`** (`0` leaks).
   - `staging-siligemma-2.0/` (`9/9` non-`.slgb`/non-`tokenizer.json` files): **`PASS`** (`0` leaks; `tokenizer.json` + `.slgb` verified via `10/10 SHA256SUMS`).
   - This report (`$HOME/Projects/expedition/verification/reports/AUDIT-S187-SILIGEMMA-V2-R2.md`): verified **`PASS`** post-write (`0` leaks).
