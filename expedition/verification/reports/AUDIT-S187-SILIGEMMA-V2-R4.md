# SOP-11 R4 Final Closure Audit Report — `SiliGemma V2` (`Track S187` / `EXP-Q87`)

- **Audit Target:** Final closure verification of ALL `5` Round-3 findings (`MED=2, LOW=3`: `R3-F1..R3-F5`; `HIGH=0` already closed) from `AUDIT-S187-SILIGEMMA-V2-R3.md` (`c219d9af59c95f3bcb8ab72b32eb603b2228113303425a1b62ffaf9cacc2025a`) and full CPU/SASS/parity regression check across post-R4 remediated artifacts:
  - `$HOME/Projects/expedition/track-s187-siligemma-v2/` (`V2_VERDICT.json` `6e7d5f0b20887e6bda1425c2666f58b572dcc30b23851eb9fa04488517799e7e`, `V2_REPORT.md` `274d78fd31bc189805db63ad0a15d21df036a86a7ed3daa9b8ea78bcd303e407`, `PREREG_W22_SILIGEMMA_V2.json` `1cd8478db530ca8a00c6d207df396d8197f030634e053ba5ed3c3a2a4bb04a73` untouched, `ARCHITECTURE_SILIGEMMA_V2.md` `5daedd406633715278f6ea47bd30c0979331f26c65b489588bae3aa0763450bd` untouched, `siligemma_v2_arena.hpp` `82fd33a52172c2ba5af5c82fe5f98823f9a13b61c54ee82235244beda72e1223`, `siligemma_v2_kernels_sm86.cu` `159fb0aa779e02409cb96bef408567ea393b7c7a7f3af03243d243b287c009ab`, `siligemma_v2_bench_sm86.cu` `d2e3c9973825a2a8264b053f97206cb8bd87378eb341c1fcb7ce94fee7cbbdd6`, `verify_s187_siligemma_v2.py` `b3a9b02b9f64b8f6a089aa8fae4839f620af27c3f0f3118f488b788e3fe29c5f`, `test_s187_cpu.py` `b52e70faa4954e863dcb5ac9438f46e1d446008bdbe205dd8323077d53c1277b`, `Makefile` `b10941d976d026372988ae79f9df73e195572015fa4b039d6259657ab830b020`)
  - `$HOME/Projects/siligemma/` (branch `siligemma-v2-r3 @ 25312e952912ab506482f52745c2d22fd52f7883`, `README.md` `36a5035437110b80d1d35d8dbb339f34ade7dd75ab7e66444d0a5b58d6201126`, `tests/test_siligemma_cpu.py` `81dcdd18d4f2346cb9ac372b271830f9c882303097ac822f595af6f5b2ddc969`, `docs/V2_VERDICT.json` `6e7d5f0b...`, `docs/V2_REPORT.md` `274d78fd...`, `kernels/siligemma_arena.hpp` `82fd33a5...`, `kernels/siligemma_kernels_sm86.cu` `ece55b16126b6084f3a14925bdf85b66b737b19150cfc08897773f1430aade08`, `kernels/siligemma_bench_sm86.cu` `8f23353d760ec67f3012c7c795fb92cd2a62cee2338510eb5536ab5055711956`)
  - `$HOME/hf-releases/staging-siligemma-2.0/` (untouched R3 staging snapshot: `10/10 SHA256SUMS OK`, `gemma4_formb_g32.slgb` `111a672f1d52ba835b67e08daf1ab12de950ee3f909d6c7906c7292d22e48929` untouched)
- **Date:** `2026-11-28`
- **Execution Constraint:** Strictly CPU-only (`CUDA_VISIBLE_DEVICES=""`, `< 500 MiB` RAM, zero PyTorch weight loads, zero edits to `track-s187-siligemma-v2/`, `Projects/siligemma/`, `staging-siligemma-2.0/`, or `track-s189-silisphere-v5/`), zero Claude models or CLIs (`NO-CLAUDE-ON-RL-OR-INFERENCE` / `SOP-11` anti-monoculture).
- **Upstream Self-Reported Verdict (`V2_VERDICT.json` / `V2_REPORT.md`):** `PASS` (`20/20` `kill_gates=true`, `upload_authorized=false`, `UNCONTROLLED_LAPTOP_NOT_CLAIMED`, `r4_harness_hardening.live_gpu_rerun_pending=true` preserving R3 live RTX 3080 metrics unmodified pending an idle GPU slot).
- **Final R4 Joint Audit Disposition:** **`PASS`** — **Consolidated Adjudicated Remaining/New Severities: `HIGH=0, MED=0, LOW=4`** (**`5/5` R3 `MED=2, LOW=3` findings [`R3-F1..R3-F5`] `CLOSED`**, **`0` `HIGH` / `0` `MED` defects remaining**, `4` non-blocking `LOW` hardening notes cross-verified). All SASS/PTX checks (`47/47` track `max_reg=48`, `127/127` repo `max=48`, `0` stack/spill/`LDL`/`STL`), `3x -I` isolation parity, C++20/Python negative controls, cross-artifact parity, and Aletheia safety scans (`0` leaks) passed cleanly.
  - **Muse R4 (`muse 1.4.25` / `muse-wonder-full-1.0`):** `PASS | HIGH=0 | MED=0 | LOW=4`
  - **Vibe R4 (`vibe 3.1.4` / `mistral-large-4-0`):** `PASS | HIGH=0 | MED=0 | LOW=0`

---

## 1. CLI Provenance & Snapshot Isolation Log (Header Only — Blind Prompts)

Both external prompts passed a pre-launch case-insensitive regex leak check (`PROMPT_BLINDNESS_PASS (0 leaks)`) confirming zero model, vendor, tier, or CLI harness names inside prompt files. Both ran in parallel against one isolated read-only (`chmod -R a-w`, `PYTHONDONTWRITEBYTECODE=1`) snapshot at `$HOME/.cache/aletheia-snaps/siligemma_v2_r4_audit/snap/` (`34` files: `10` from `track-s187-siligemma-v2/`, `22` git-tracked files from `Projects/siligemma/`, `AUDIT-S187-SILIGEMMA-V2-R3.md`, and `MANIFEST.md`). The entire `$HOME/.cache/aletheia-snaps/siligemma_v2_r4_audit/` directory was permanently deleted (`chmod -R u+w` + `rm -rf`) immediately after verdict extraction and report verification.

| Verifier CLI & Version | Model ID | Exact Invocation Flags | Snapshot Manifest SHA-256 (`34` files) | Usage / Exit | External Verdict |
| :--- | :--- | :--- | :--- | :--- | :--- |
| **`muse` (`1.4.25-R9361.1`)** (`muse exec`) | `muse-wonder-full-1.0` | `PYTHONDONTWRITEBYTECODE=1 CUDA_VISIBLE_DEVICES="" muse exec --model muse-wonder-full-1.0 --prompt-file <BASE>/prompt_muse.txt --workspace <BASE>/snap --reasoning-effort low --max-model-steps 24 --parallel-tool-calls --disable-write --disable-shell --disable-web-tools --disable-reminders --disable-request-user-input --no-foreign-personal-context --no-session-log --approval-mode never --disable-approval --json` | `f64c4d0de816866ba9a8e8ed4eaf5a19af4fd0c42526f4749d193f4cc7fdc7b8` | `RC=0` (`12` calls, `38` tool results; `939,190` in / `844,912` cached / `16,551` out / `8,864` reasoning tok; `12,712 B` / `40` lines text) | **`PASS \| HIGH=0 \| MED=0 \| LOW=4`** |
| **`vibe` (`3.1.4`)** (`$HOME/.local/bin/vibe`) | `mistral-large-4-0` | `PYTHONDONTWRITEBYTECODE=1 CUDA_VISIBLE_DEVICES="" $HOME/.local/bin/vibe --workdir <BASE>/snap --model mistral-large-4-0 --thinking low --enabled-tools read_file --auto-approve --trust --max-turns 35 --time-limit 360 --output text --prompt-file <BASE>/prompt_vibe.txt` | `f64c4d0de816866ba9a8e8ed4eaf5a19af4fd0c42526f4749d193f4cc7fdc7b8` | `RC=0` (`16` lines output; `read_file`-only parallel batches) | **`PASS \| HIGH=0 \| MED=0 \| LOW=0`** |

*(Cross-check note: Vibe `R4` cited legacy R3 line numbers on `R3-F1`/`R3-F5`; every line reference below was directly cross-verified against current R4 sources and Muse's line citations.)*

---

## 2. Round-3 Findings Closure Verification (`R3-F1..R3-F5`)

All `5` open findings from `AUDIT-S187-SILIGEMMA-V2-R3.md` (`MED=2, LOW=3`; `HIGH=0` already closed) are **`CLOSED`** at the code, test, and schema levels, with Law-4 transparency preserved for the pending live GPU re-execution of the newly wired multi-step IRIS loop counter.

| R3 ID | R3 Sev | R4 Status | CLI Votes (`Muse` / `Vibe`) | Verified R4 Closure Evidence (`file:line`) |
| :--- | :---: | :---: | :---: | :--- |
| **`R3-F1`** (`MED-1`) | `MED` | **`CLOSED`** | `CLOSED` / `CLOSED` | `siligemma_v2_bench_sm86.cu:1795-1830` implements `verify_multistep_loop_iris` and wires it at all `3` varying-step loops: `b1_k1_g32_adv` (`:1920-1938`, `reps*iters + steps_nvml_ran`), `b1_adaptive_live` (`:2047-2061`, `total_adp_steps` offset by `step_start=8` aligned with `tok_cycle` mod `8` and `128`), and `1k_zero_alloc` (`:2187-2202`, `1000` steps mod `128`). Causal attention (`kernels:495`, KV written before read at `:436, 461`) makes each `128`-step cycle deterministic per position; replay resets `d_can`, verifies its own 128-step chain (`bench:1819`), folds `step_hashes` across the full timed step count, restores `hcan_loop`, and gates via `check_arm_watchdog` (`:1828`) -> `siligemma::record_iris_watchdog_result` (`arena:1109-1116`), which increments `iris_mismatch_count_u32`, sets `poisoned=1u`, syncs `model.d_can`, and `exit(3)`s on mismatch (`bench:1787-1792`, also wired in `--dump-logits:1689` and `128k:2455`). Tested on CPU (`bench:233-239`, `repo/tests/test_siligemma_cpu.py:435-437`). |
| **`R3-F2`** (`MED-2`) | `MED` | **`CLOSED`** | `CLOSED` / `CLOSED` | Dead shadowed `_run_live_gpu_flow` stub (`2204-2352` in R3) deleted; `verify_s187_siligemma_v2.py` now has a single `_run_live_gpu_flow` (`:2316-2575`). `_audit_python_ast_scopes` (`:361-372`) enforces top-level `AST_DUP_DEF` across `verify_s187_siligemma_v2.py` and `test_s187_cpu.py`, verified non-vacuously by `ast_dup_def_ctrl` (`test_s187_cpu.py:310-321`) feeding a real duplicate `def foo` file. |
| **`R3-F3`** (`LOW-1`) | `LOW` | **`CLOSED`** | `CLOSED` / `CLOSED` | Non-fatal `sec_cnt` excluded from IRIS CRC on both GPU (`siligemma_v2_kernels_sm86.cu:1032`, mixing `uint64_t(can->ded_cnt)` only) and CPU (`siligemma_v2_arena.hpp:1085-1086`, `(void)sec_cnt`). `--selftest-gpu` SEC and ECC-SEC trials (`bench:411, 431`) enforce `evaluate_canary_watchdog(..., true) == WatchdogAction::CONTINUE` (leaving only the intentional DED corruption trial at `:456` with `check_iris=false`). Verified by `sec_cnt=3u` C++20 twin tests (`bench:220-232`, `repo/tests/test_siligemma_cpu.py:431-443`). |
| **`R3-F4`** (`LOW-2`) | `LOW` | **`CLOSED`** | `CLOSED` / `CLOSED` | Exact `iris_check_arms_total == 27` enforced across `siligemma_v2_bench_sm86.cu:2409`, `_compute_kill_gates` (`verify:2278-2279`), and `_check_artifacts_flow` (`verify:2624-2628`). Reconciles identically across `27` `check_arm_watchdog` calls (`10` fixed-pos arms x `2` [`bench:1859, 1918`] + `b1_k1_g32_adv` [`bench:1859, 1828`] + `b1_adaptive_live` [`bench:2003, 1828`] + `1k_zero_alloc` [`bench:2168, 1828`] + `128k_pos131071` [`bench:2253`] = `20 + 2 + 2 + 2 + 1 = 27`). Covered by `iris_27_ctrl` (`test_s187_cpu.py:289-308`) rejecting `13 != 27` via both `secded_iris_zero_poison` and `V_IRIS_LIVE`. |
| **`R3-F5`** (`LOW-3`) | `LOW` | **`CLOSED`** | `CLOSED` / `CLOSED` | Fail-closed `REPACK_16X16_DEFERRED` guard enforced (`verify_s187_siligemma_v2.py:2476-2486`) and documented consistently across `V2_VERDICT.json:474-475` (`r4_harness_hardening.repack_fail_closed_code` / `repack_fail_closed_note`), `V2_REPORT.md:36`, `repo/README.md:110`, and `_check_artifacts_flow` (`verify:2653-2654`). |

---

## 3. Law-4 Honesty, Cross-Artifact Parity, & Remaining `LOW` Hardening Notes (`HIGH=0, MED=0, LOW=4`)

### Law-4 Preservation & Cross-Artifact Parity (`PASS`)
- **`V2_VERDICT.json` (`6e7d5f0b...`) & `V2_REPORT.md` (`274d78fd...`):** All R3 live RTX 3080 metrics (`b1_k1_g32_t128_toks=151.387`, `b16_k1_g32_t128_toks=941.605`, `WT2=5.8571`, `GSM8K=2.0688`, `rho_damped_token_max=0.4844 < 0.618`, `exact_128k_alloc_mib=2154.83`, `iris_check_arms_passed=27/27`, `nvml_energy` `7/7` arms, `20/20` `kill_gates`) are preserved unmodified alongside `r4_harness_hardening` (`V2_VERDICT.json:466-478`, `live_gpu_rerun_pending: true`, `r3_baseline_metrics_preserved: true`) explicitly noting live GPU re-execution of the newly wired multi-step IRIS counter awaits an idle GPU slot.
- **Pending vs Live Schema Gate (`verify:2655-2663`):** `_check_artifacts_flow` validates `r3_baseline_metrics_preserved is True` + `pending_reason` when `live_gpu_rerun_pending=True`, and enforces `iris_multistep_loop_steps_verified >= 1200` + `iris_mismatch_count == 0` once a live GPU run sets `live_gpu_rerun_pending=False` (`verify:2541-2547`).
- **Track vs Repo Parity:** `repo/docs/V2_VERDICT.json`, `repo/docs/V2_REPORT.md`, and `repo/kernels/siligemma_arena.hpp` are byte-identical to `track-s187-siligemma-v2/`; `repo/kernels/siligemma_kernels_sm86.cu` and `repo/kernels/siligemma_bench_sm86.cu` differ from `track/` strictly in their `#include` filenames; `repo/README.md` (`110` lines) accurately documents R4 hardening with `INTERNAL_ID_HITS=0`.

### `HIGH` / `MED` Findings (`HIGH=0, MED=0`)
- None.

### Non-Blocking `LOW` Hardening Notes (`LOW=4`)
1. **`R4-N1` [`LOW`] Host-Side `iris_mismatch_count_u32` Writer & Exit-Before-JSON Telemetry** *(Muse `R4-N1` + Verified)*
   - `record_iris_watchdog_result` (`siligemma_v2_arena.hpp:1109-1116`) updates `iris_mismatch_count_u32` and `poisoned` on the host struct and `bench` syncs it to `model.d_can` (`bench:1689, 1787, 1821, 2456`) because the expected IRIS CRC is computed host-side (`iris_canary_finalize_sm86` at `kernels:1035` reads `can->iris_mismatch_count_u32 != 0u`). Because any mismatch executes `std::exit(3)` / `return 3` before `--out-json` (`bench:2365`), `iris_mismatch_count` in any emitted passing JSON is structurally `0`. Watchdog detection and fail-closed halt are intact; optionally emit a failure JSON/stderr counter record before exiting or note host-side writer origin explicitly.
2. **`R4-N2` [`LOW`] Self-Attested `*_wired` Flags in `r4_harness_hardening` Not Source-Derived by `--check`** *(Muse `R4-N2` + Verified)*
   - `_check_artifacts_flow` (`verify:2649-2652`) checks `multistep_iris_loop_wired`, `iris_mismatch_writer_wired`, `sec_cnt_excluded_from_iris_crc`, and `shadowed_stub_removed` as booleans (`is True`). `AST_DUP_DEF` independently proves stub removal and `test_s187_cpu.py` / `--cpu-selftest` prove `sec_cnt` exclusion + `record_iris_watchdog_result`, while `--check` could additionally verify `verify_multistep_loop_iris` calls in `siligemma_v2_bench_sm86.cu`.
3. **`R4-N3` [`LOW`] `--bench-b1-fast` Retains Single-Step Watchdog Check** *(Muse `R4-N3` + Verified)*
   - `siligemma_v2_bench_sm86.cu:2498-2512` runs `run_fast_graph("b1_k1_g32_adv", 8, true)` and verifies a single post-loop step with `evaluate_canary_watchdog`. This CLI profiling flag is never called by `verify_s187_siligemma_v2.py` and writes no JSON; optionally route it through `verify_multistep_loop_iris` / `record_iris_watchdog_result`.
4. **`R4-N4` [`LOW`] Warmup & PLE-DMA Stall Launches Precede Canary Zeroing Without Intermediate Readback** *(Muse `R4-N4` + Verified)*
   - Warmup (`bench:1844, 1990`) and the 60 PLE-DMA stall launches (`bench:2133-2151`) advance `d_can` before zeroing at `bench:1851, 1996, 2161` without reading `ded_cnt`/`poisoned` first (predates R4; `27/27` covers the 27 measured/checked arms). Read back and assert `ded_cnt == 0 && poisoned == 0` prior to zeroing.

---

## 4. Deterministic CPU-Only Verification Ledger (`PASS`)

All deterministic checks executed cleanly post-R4 under `CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1` with zero source modifications and clean `make clean` teardown:

1. **CPU `nvcc -arch=sm_86` SASS / PTX & C++20 Build (`PASS`):**
   - `track-s187-siligemma-v2` (`make -B test-cpu kernel-so audit-sass && make clean`):
     - `bench: kernels=47 max_reg=48 max_stack=0 max_local=0 ldl_stl=0`
     - `so: kernels=47 max_reg=48 max_stack=0 max_local=0 ldl_stl=0`
   - `Projects/siligemma` (`make -B test-cpu audit-sass && make clean`):
     - `PTXAS_REGS_CHECK_PASS count=127 max=48`
     - `ZERO_SPILL_SASS_AUDIT_PASS=1` (`kernels.o` + `libsiligemma_kernels.so` + `siligemma_bench_sm86`)
   - Post-clean workspace check: `0` `.o`/`.so`/`.pyc`/`__pycache__`/`.slgb` files remaining; `git -C $HOME/Projects/siligemma status --short` clean.
2. **`3x -I` Isolation Parity (`-I -B`, `-I -O -B`, `-I -B -W error`) (`PASS`):**
   - `track-s187-siligemma-v2/verify_s187_siligemma_v2.py --check`: **`3/3` bit-identical `PASS`** (`139395637dce402e063ab30b94cf54f34366009d0cd466371662672f9f1ae314`, `verdict="PASS"`, `20/20` gates, `ast_scopes_checked=174`, `hygiene_scanned_count=10`, `elf_count=0`, `weights_count=0`, `pycache_count=0`).
   - `track-s187-siligemma-v2/test_s187_cpu.py`: **`3/3` bit-identical `PASS`** (`41689fb092aad4b57d00804aa445f8650e00ca3973f5ebb49649d1e6fc6cddb3`, `S187_CPU_TESTS_PASS`, `CPU_SELFTEST_PASS tree_bits=0x4223ba50 wb_err=5.773e-08 arena128k_mib=2022.93 v1_slgb_bytes=2094062080 dgs_leak=0.000e+00 iris_crc=0x6a513d98`, `ast_dup_def_ctrl=PASS`, `iris_27_ctrl=PASS`, `prereg_uncond_ctrl=PASS`, `rho_token_gate_ctrl=PASS`, `sass_empty_ctrl=PASS`, `bos_guard=PASS`, `split_disjoint_neg=PASS`).
   - `Projects/siligemma/tests/test_siligemma_cpu.py`: **`3/3` bit-identical stdout `PASS`** (`24c78d121199e7083a7547b9bb90f985e35c16ecd9766916bdf3aa9b5f40e69f`, `SILIGEMMA_CPU_SUITE_PASS tests_ran=5 skipped=0`, `5/5 OK` across all 3 runs).
3. **`aletheia 2.1.0 audit-check --safety-scan --include-host-hygiene --strict-ancestors --json` & Public Hygiene (`PASS`):**
   - `track-s187-siligemma-v2/`: `AUDIT_CHECK_TRACK_PASS count=10` (`0` leaks, `0` safety/ancestor findings).
   - `Projects/siligemma/` (`git ls-files`): `AUDIT_CHECK_REPO_PASS count=22` (`0` leaks, `0` safety/ancestor findings).
   - `Projects/siligemma/README.md`, `staging-siligemma-2.0/README.md`, `staging-siligemma-2.0/siligemma_v2_verification_receipt.json`: `INTERNAL_ID_HITS=0`.
   - `staging-siligemma-2.0/` `SHA256SUMS`: `10/10 OK`.
   - This report (`$HOME/Projects/expedition/verification/reports/AUDIT-S187-SILIGEMMA-V2-R4.md`): verified **`PASS`** post-write (`0` leaks).
