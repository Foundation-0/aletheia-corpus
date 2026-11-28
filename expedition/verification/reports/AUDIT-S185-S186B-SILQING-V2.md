# SOP-11 R5 Adversarial External Audit Report — `Silqing V2` (`Track S185b` / `Track S186` / `Track S186b`)

- **Audit Scope:** `$HOME/Projects/expedition/track-s186b-silqing-v2-1/` (primary `Silqing V2.1` implementation, `sm_86` kernels, AVX-512 C11 cold engine, verification harness, preregistration, and verdict/report artifacts), cross-checked against baseline verdicts `$HOME/Projects/expedition/track-s185b-silqing-formb-s2/STAGE2_VERDICT.json` and `$HOME/Projects/expedition/track-s186-silqing-v2/V2_VERDICT.json`
- **Track Target Under Review:** `Track S186b` (`EXP-Q86b Silqing V2.1` / `PREREG_W22_SILQING_V2_1.json`)
- **Date:** 2026-11-28
- **Execution Constraint:** Strictly CPU-only (`CUDA_VISIBLE_DEVICES=""`, `< 500 MiB` RAM, zero PyTorch weight loads, zero source modifications, `track-s187-siligemma-v2/` untouched), zero Claude models or CLIs (`NO-CLAUDE-ON-RL-OR-INFERENCE` / `SOP-11` anti-monoculture)
- **Self-Reported Track Verdict (`V2_1_VERDICT.json` / `V2_1_REPORT.md`):** `FAIL` (`KG-SQB1=True`, `KG-SQB2=True`, `KG-SQB3=False`, `KG-SQB4=False`, `ALL_PASS=false`, `upload_authorized=false`)
- **Final R5 Joint Audit Disposition:** **`NEEDS-FIX`** — **Consolidated Adjudicated Severities: `HIGH=4, MED=7, LOW=4`** (`muse` R5: `HIGH=4, MED=7, LOW=4`; `vibe` R5 run-2: `HIGH=2, MED=1, LOW=4`)

---

## 1. CLI Provenance Log (`SOP-11` / `SOP-17` / `SOP-20` Zero-Claude Anti-Monoculture)

All external prompts strictly omitted model, vendor, tier, and CLI harness names (verified zero hits via case-insensitive regex scan prior to launch) and ran against a single read-only (`chmod -R a-w`, `PYTHONDONTWRITEBYTECODE=1`) snapshot at `$HOME/.cache/aletheia-snaps/silqing_v2_audit/snap/` containing all 15 files from `track-s186b-silqing-v2-1/` plus `baselines/V1_STAGE2_VERDICT.json` and `baselines/V2_VERDICT.json`. The snapshot tree was permanently deleted immediately after extracting both CLI verdicts and writing this report.

| Round / Run | Verifier CLI & Version | Model ID | Exact Invocation Flags | Snapshot Manifest SHA-256 | Outcome & Raw Verdict |
| :--- | :--- | :--- | :--- | :--- | :--- |
| **R5 (Primary)** | `muse 1.4.25 (1.4.25-R9361.1)` (`muse exec`) | `muse-wonder-full-1.0` | `muse exec --model muse-wonder-full-1.0 --prompt-file <SNAP>/prompt.txt --workspace <SNAP>/snap --reasoning-effort low --max-model-steps 24 --parallel-tool-calls --disable-write --disable-shell --disable-web-tools --disable-reminders --disable-request-user-input --no-foreign-personal-context --no-session-log --approval-mode never --disable-approval --json` | `1c6d201de3757eca24e91fe5be943c2aa97272b442a4d50fee1b1564cb01deb1` | `RC=0`, `NEEDS-FIX \| HIGH=4, MED=7, LOW=4` (`45` tool calls) |
| **R5 (Run 1 — Interrupted)** | `vibe 3.1.4` | `mistral-large-4-0` | `$HOME/.local/bin/vibe --model mistral-large-4-0 --workdir <SNAP>/snap --prompt-file <SNAP>/prompt.txt --thinking low --enabled-tools read_file --auto-approve --trust --max-turns 35 --time-limit 360 --output text` | `1c6d201de3757eca24e91fe5be943c2aa97272b442a4d50fee1b1564cb01deb1` | `RC=3` (`Stopped: turn_limit`; `59` sequential `read_file` calls + `3` denied `file_system.bash` calls; aborted after emitting engine prelude) |
| **R5 (Run 2 — Complete)** | `vibe 3.1.4` | `mistral-large-4-0` | Same `vibe` flags with consolidated parallel `read_file` prompt `<SNAP>/prompt_vibe.txt` (`read_file`-only batching instructions) | `1c6d201de3757eca24e91fe5be943c2aa97272b442a4d50fee1b1564cb01deb1` | `RC=0`, `NEEDS-FIX \| HIGH=2, MED=1, LOW=4` |

---

## 2. Consolidated R5 Findings & Source Adjudication

Every CLI finding below was independently cross-verified by `@council-silqing-v2` directly against the target source files before acceptance.

### HIGH Findings (`HIGH=4`)

1. **`H1` — Runtime DED / IRIS / AVX-512 Cold-Batch Errors Fail-Open During Inference** *(Muse H1 + Vibe H2, Convergent)*
   - **Evidence:** `silqing_engine.hpp:2187` (`B=1` dispatch) and `silqing_engine.hpp:2536` (`B=16` dispatch) invoke `silqing_avx512_run_cold_batch(..., &st)` while ignoring both its `int` return code and `SilqingSecdedStats st` (`sec_repaired`, `ded_trapped`, `safe_halt`). In `silqing_avx512.c:1689-1693`, a `safe_halt != 0` event zeroes `y_accum_batch` and returns `-1`, yet the caller unconditionally copies `h_cold_out_pin` to `d_cold_y` and adds it into `d_mlp_out` (`silqing_engine.hpp:2204-2206`, `2554-2556`). Furthermore, `SilqingEngine::step()` never reads GPU `d_canary_` (`ded_count_u32` / `poisoned_u32` / `iris_mismatch_count_u32`), never calls `evaluate_canary_watchdog` (`silqing_arena.hpp:1008-1020`, zero live callers), never launches `iris_canary_finalize_sm86` outside `run_selftest_gpu_full` (`silqing_engine.hpp:258, 266`), and unconditionally returns `true` (`silqing_engine.hpp:1667`). Consequently `silqing_engine_forward_tokens_b1` (`silqing_engine.hpp:3016`), `silqing_engine_forward_step_batch` (`silqing_engine.hpp:3046`), and `silqing_engine_bench_nvml` (`silqing_engine.hpp:3096, 3143-3145`) silently emit corrupted/zeroed expert outputs rather than halting fail-closed on a live DED fault.
   - **Fix:** Check `rc != 0 || st.safe_halt != 0` at both AVX-512 cold-batch call sites and propagate failure (`return false`) out of `step()`; copy/check `d_canary_` via `evaluate_canary_watchdog` at end of `step()` (including `ded_count_u32 > 0 || poisoned_u32 > 0 || iris_mismatch_count_u32 > 0`); invoke `iris_canary_finalize_sm86` per step or drop runtime IRIS enforcement claims; add an engine-level live DED injection negative test alongside the existing FFI negative control (`test_s186b_cpu.py:198-215`).

2. **`H2` — `p223c_collapse_parity_err=0.0` Is Vacuous (Finite Check Only; `KG-SQB1` Passes on Untested Property)** *(Muse H2 + Vibe H1, Convergent)*
   - **Evidence:** Inside `SilqingEngine::step()`, the `measure_p223c` branch at `silqing_engine.hpp:1562-1570` copies both `d_h_cur` and `d_pre_h` to host (`h_end`, `h_pre`), leaves `h_pre` completely unused, scans only `if (!std::isfinite(h_end[i])) mx = 1.0;` (`silqing_engine.hpp:1568`), and writes `*out_p223c_diff = mx`. Meanwhile `verify_s186b_silqing.py:1108` performs a single `B=16` call, stores `p223c_collapse_parity_err=0.0` (`verify_s186b_silqing.py:1117`, `V2_1_VERDICT.json:263`), and marks `KG-SQB1_details.p223c_diff_le_1e5=true` (`verify_s186b_silqing.py:1369`, `V2_1_VERDICT.json:200`, `V2_1_REPORT.md:6`). Any finite but numerically divergent KV collapse passes identically with `0.0`.
   - **Fix:** Execute the same batch with P223c KV collapse enabled vs disabled (resetting KV between runs), measure max `|Δlogit|` (and/or max `|Δhidden|`), or reclassify `p223c_diff_le_1e5` as `UNVERIFIED` / `FAIL`. *(Citation note: Vibe's text cited `:1600-1610` / JSON `:281`; verified exact source lines are `silqing_engine.hpp:1562-1570` and `V2_1_VERDICT.json:263`.)*

3. **`H3` — `V2_1_REPORT.md:8` Falsely Prints Failing `K=4 GSM=1.3874` as `(<1.2832)`** *(Muse H3 + Vibe M1, Convergent)*
   - **Evidence:** `verify_s186b_silqing.py:1595` hardcodes `(<2.8860)`, `(<1.4903)`, and `(<1.2832, ...)` regardless of gate outcome, producing `` `GSM=1.3874` (<1.2832, `-0.0029` vs V1) `` at `V2_1_REPORT.md:8`. In fact `1.387394 > 1.283221` (`V2_1_VERDICT.json:447`, `PREREG_W22_SILQING_V2_1.json:115`), and `k4_gsm_beats_s183c` is correctly `false` in `V2_1_VERDICT.json:229` (`KG-SQB3=False` in headline `V2_1_REPORT.md:3`).
   - **Fix:** Format comparator strings dynamically from the evaluated boolean (e.g., `>1.2832 FAIL`) at `verify_s186b_silqing.py:1595` and regenerate `V2_1_REPORT.md`.

4. **`H4` — `kirchhoff_imbalance=0` (`KG-SQB2`) Cannot Detect Imbalance** *(Muse H4 + Vibe L1, Convergent)*
   - **Evidence:** `update_hyst2_slot` checks `if (hot_cap_[l] != before_cnt) ++kirchhoff_;` (`silqing_engine.hpp:1780-1790`), yet nothing in `update_hyst2_slot` modifies `hot_cap_[l]` (`1776-1790` replaces `hot_slot_eid_[l][s]` in-place). Consequently `kirchhoff_` is `0` by tautology, so `kirchhoff_imbalance_0` (`verify_s186b_silqing.py:1391`, `V2_1_VERDICT.json:215`, `V2_1_REPORT.md:7`) does not independently audit `is_hot_`, `eid_to_slot_`, `hot_slot_eid_`, or slot VRAM bijection invariants.
   - **Fix:** Independently verify `sum(is_hot_[l]) == hot_cap_[l]`, `eid_to_slot_[l][hot_slot_eid_[l][s]] == s`, and non-overlapping `hot_slot_vram_off_` invariants inside `get_stats()` (`silqing_engine.hpp:1673`).

---

### MED Findings (`MED=7`)

1. **`M1` — `SWAR127` Is Self-Test-Only and Carry-Unsafe on `0x00` / `0x80`, Contradicting Runtime Architecture Claims** *(Muse M1 + Vibe L4, Convergent)*
   - **Evidence:** `swar_negate_u64_127` / `silqing_swar127_negate_u64` (`silqing_arena.hpp:1337-1339`, `silqing_avx512.c:341-343`) is called solely by `silqing_avx512_run_selftest` (`silqing_avx512.c:1978`), `silqing_bench_sm86.cu:279`, and `test_s186b_cpu.py:151`; runtime AVX-512 GEMVs (`silqing_avx512.c:433+`) use unsigned-plus-XOR-bias `_mm512_dpbusd_epi32` paths, contradicting the runtime integration claim in `V2_1_REPORT.md:32` (`verify_s186b_silqing.py:1485`) and `ARCHITECTURE_SILQING_V2_1.md:15`. Additionally `(~x) + 0x0101010101010101ULL` borrows into the adjacent byte whenever a lane equals `0x00` and maps `0x80` to `0x80`, while tests only sample `[1..127]`.
   - **Fix:** Either wire `SWAR127` into a production kernel with an enforced non-zero `[1..127]` invariant or clearly mark it `selftest-contract-only` in architecture/report prose and add negative tests for `0x00`/`0x80`.

2. **`M2` — `crf_8tier_mult` Uses Half-Life `32` (`age >> 4`) Instead of `128`, Stacked With Exponential Decay** *(Muse M2)*
   - **Evidence:** `crf_8tier_mult` (`silqing_arena.hpp:1346-1353`) indexes `kTiers[age_steps >> 4]` with per-tier ratio `sqrt(0.5) = 0.70710678...`, so `age=32` already yields `0.5` (`tier=2`) and `age=128` saturates at `0.08838835` (`tier=7`) rather than `0.5` — and `silqing_bench_sm86.cu:287` encodes `crf_8tier_mult(128u) < 0.09` as expected, while `test_s186b_cpu.py:253-255` checks only `crf_decay_rate(128u)` (`silqing_arena.hpp:1342-1344`). At runtime, `begin_hyst2_layer` decays `crf_scores_` by `crf_decay_rate(128)` (`silqing_engine.hpp:1702`) *and* `update_hyst2_slot` multiplies new updates by `crf_8tier_mult(age)` (`silqing_engine.hpp:1717`), double-attenuating long-recency scores.
   - **Fix:** Align `crf_8tier_mult` step binning (`age >> 6` if preserving the `sqrt(0.5)` table for half-life 128, or match exact spec), decide single vs combined decay intentionally, and assert `crf_8tier_mult(128u) == 0.5`.

3. **`M3` — Register / SASS Audit Checks Separate `.o` Targets Rather Than Executed `libsilqing_v2_1.so`** *(Muse M3)*
   - **Evidence:** `Makefile:28-29, 36-45` compiles `silqing_kernels_sm86.o` and `silqing_bench_sm86.o` with `--ptxas-options=-v` and dumps their SASS for `LDL`/`STL` checks, whereas `compile-shared` (`Makefile:33`) compiles `libsilqing_v2_1.so` directly from `silqing_bench_sm86.cu` *without* `--ptxas-options=-v` and *with* `-fPIC -shared -DSILQING_SHARED_LIB`, and `_run_live_gpu_flow` loads `libsilqing_v2_1.so`. Moreover `_parse_ptxas_log` (`verify_s186b_silqing.py:359-380`) regex-drops unparsed `Function properties` blocks and requires only `len(k_entries) >= 36` rather than verifying exact expected kernel counts (`39` / `135`).
   - **Fix:** Capture `--ptxas-options=-v` during `compile-shared`, run `cuobjdump --dump-sass` on `libsilqing_v2_1.so`, assert `len(parsed) == count("Function properties for")`, and pin exact expected symbol counts.

4. **`M4` — Thin Parity Coverage (`B=1` Single 4-Token Prefix; `B=16` `seq_pos=0` Only)** *(Muse M4)*
   - **Evidence:** `verify_s186b_silqing.py:852-853, 1100-1112` evaluates `B=1` parity on one 4-token `wt2_test` sequence (`nll` excluded from multi-sequence check; single final logit check) and `B=16` parity on 16 independent single tokens all at `seq_pos=0`. Multi-step `B=16` sequences and the `seq_pos >= 256` split-attention path (`b_split_cnt = 4`, `silqing_engine.hpp:1183`) are unverified against the FP32 reference.
   - **Fix:** Add multi-step `B=16` parity checks spanning `seq_pos in {0, 63, 255, 256}` and multi-chunk `B=1` parity checks against the FP32 reference.

5. **`M5` — ClassLRU / HYST-2 Warm State Persists Across Calibration, Held-Out, and NVML Benchmarks** *(Muse M5)*
   - **Evidence:** `forward_tokens_b1` resets only KV/conv state via `reset_kv_cache()` (`silqing_engine.hpp:3008`, `860-872`), and `bench_nvml` resets only KV/conv plus stat counters via `reset_kv_cache()` + `reset_stats()` (`silqing_engine.hpp:3065-3066, 852-858`). Neither resets `crf_scores_`, `hyst_scores_`, `hyst_hits_exp_`, `cpu_share_ghost_`, `hot_slot_eid_`, or `ball_mass_` (which are only reset in `init_hyst2_tables` at `silqing_engine.hpp:785-850`). Calibration sweeps, held-out runs, `KG-SQB2` hit/chatter metrics, and `KG-SQB4` throughput runs therefore inherit cache state warmed by preceding splits.
   - **Fix:** Expose and invoke `init_hyst2_tables()` (or deterministic snapshot/restore) between calibration/held-out/NVML phases, or explicitly report warm-state vs cold-start cache protocols.

6. **`M6` — `chatter_cut_frac` Baseline (`lru_swaps_`) Counts Suppressed Single-Hit / Burst Events** *(Muse M6)*
   - **Evidence:** `chatter_cut_frac = 1.0 - hyst_swaps / lru_swaps` (`silqing_engine.hpp:3117`), while `update_hyst2_slot` invokes `lru_o1_touch` at `silqing_engine.hpp:1724` *before* early-returning for `cpu_share_ghost_` single hits (`silqing_engine.hpp:1732-1735`), `hyst_hits_exp_ < 2` (`1737`), and `max_batch_bypass_` burst suppression (`1739`). Thus `lru_swaps_` includes unthinned chatter by construction, overstating `chatter_cut_frac=0.9740` (`V2_1_REPORT.md:7`).
   - **Fix:** Document the exact definition (`Shadow 1-hit LRU swaps vs HYST-2 swaps`) or evaluate an external trace baseline in the harness alongside admission-filtered `lru_swaps`.

7. **`M7` — `_check_repo_hygiene` Content Checks Skip Subdirectories and Non-Local Home Prefixes** *(Muse M7 + Vibe L2, Convergent)*
   - **Evidence:** `verify_s186b_silqing.py:175` gates CRLF, UTF-8 decode, home-path literal scan, bare `assert`, and outer `torch` AST checks behind `if p.parent == TRACK_DIR`, skipping `baselines/*.json` and any nested files (only ELF/weight/pycache counters at `166-174` run recursively). Moreover `banned_user_prefix` (`verify_s186b_silqing.py:158`) matches only `/home/<current_user>` rather than arbitrary `/home/<other>/` literals.
   - **Fix:** Remove the `p.parent == TRACK_DIR` filter for all text/AST scans and detect generic `/home/[A-Za-z0-9_.-]+` literals (allowing `$HOME`).

---

### LOW Findings (`LOW=4`)

1. **`L1` — Two `KG-SQB3` Sub-Checks Hardcoded `True`:** `bulk_experts_modified_0` and `backprop_bytes_0` are hardcoded literals at `verify_s186b_silqing.py:1404-1405` (and echoed as `0` at `1521-1522`). **Fix:** Verify `.slqi` SHA-256 post-run equality (`slqi_sha_after == slqi_sha_before`) dynamically and mark `backprop_bytes_0` as a structural invariant. *(Muse L1)*
2. **`L2` — `evaluate_canary_watchdog` Omits `poisoned_u32` Check:** `silqing_arena.hpp:1008-1020` checks `ded_count_u32`, `iris_runtime_crc_u32`, `iris_mismatch_count_u32`, and `refusal_work_count_u32`, but omits `canary.poisoned_u32 > 0u`. **Fix:** Add `if (canary.poisoned_u32 > 0u) return WatchdogAction::SAFE_HALT_DED_ROLLBACK;` when wiring `H1`. *(Muse L2)*
3. **`L3` — Soft `nvml.init()` Handling Allows Vacuous `0.0 J/tok`:** `silqing_engine_bench_nvml` ignores `nvml.init(0u)` failure (`silqing_engine.hpp:3086`), emitting `energy_j=0.0 -> j_per_tok=0.0` (`3114`) which would satisfy `<= 2.5`; the harness only asserts `nvml_available` on `b1_k3` (`verify_s186b_silqing.py:1429`) rather than all four NVML runs (`nv_b1_ad`, `nv_b1_k1`, `nv_b16_k3`). **Fix:** Fail closed if `!ns.available || ns.samples == 0` in both engine and harness across all NVML runs. *(Muse L3)*
4. **`L4` — `test_s186b_cpu.py` Fallback Build Flags & Float `==`; `Makefile` `clean` Note:** When `libsilqing_avx512.so` is absent, `test_s186b_cpu.py:107-115` invokes `gcc` without `-march=native -Wall -Wextra -Werror` (unlike `Makefile:13`) and compares `tree_reduce` via float `==` on one random vector (`test_s186b_cpu.py:142`). Also `Makefile:59` runs `rm -rf __pycache__` inside the tree despite `Makefile:3` stating the tree remains 0-`__pycache__` (fixed relative path, `CYA-GAP-03` safe, no wildcard/`$HOME` deletion risk). **Fix:** Require `make` flags in fallback or fail if `.so` missing, compare `struct`/`uint32` bit patterns across subnormals/`±0`, and align `Makefile:3` comment. *(Muse L4 + Vibe L3)*

---

## 3. Verified Clean Items & Scope Notes

- **Kernel Register, Spill, & SASS Gate (`sm_86`, `.o` Targets):** Verified clean deterministic build via `CUDA_VISIBLE_DEVICES="" make -B compile-avx512 compile-cuda audit-sass test-cpu`: `ptxas_kernels.log` (`39` kernels, `max_regs=48`, `max_stk=0`, `spill=0`), `ptxas_bench.log` (`135` kernels, `max_regs=48`, `max_stk=0`, `spill=0`), `SASS_AUDIT: KERNELS(LDL=0,STL=0) BENCH(LDL=0,STL=0)`, `silqing_avx512_test --self-test` (`PASS`), `silqing_bench_sm86 --cpu-selftest` (`status=PASS`, `fails=0`). *(Subject to `M3` `.so` vs `.o` build-flag/SASS gap.)*
- **`0`-ULP `tree_reduce` & Unit Fault Injection:** Canonical pairwise reduction matches across CUDA (`tree_reduce_128_sm86` / `run_selftest_gpu_full`, `silqing_engine.hpp:105`), C11 AVX-512 (`silqing_canonical_tree_reduce_128_c` / `silq_tree_reduce_96_avx`, `silqing_avx512.c:388+`), and C++20 (`silqing_arena.hpp:852+`); SEC (`3/3`), DED (`3/3`), and IRIS (`1/1`) self-tests inject real faults and verify SafeHalt traps (`silqing_engine.hpp:220-272`, `test_s186b_cpu.py:198-215`). *(Subject to `H1` runtime enforcement gap.)*
- **`Monna 2^7` Bijection:** 7-bit reversal is an exact bijection on `[0..127]` yielding `16` dyadic balls × `8` experts (`silqing_arena.hpp:1236-1246`), exhaustively checked in `test_s186b_cpu.py:95-102`.
- **Calibration / Held-Out Split Hygiene (`Q_keep`, `LoopCD-Hidden`, `Goodfire d_2027`, `P233c`):** `Q_keep` PCA/QR uses calibration splits only (`verify_s186b_silqing.py:832-848`); Countdown `cd_cal` (seed `183091`) and `cd_hold` (seed `183092`) assert empty unordered-tuple intersection (`verify_s186b_silqing.py:355`); dataset SHA-256 digests are pinned; Riccati/LoopCD/P233c sweeps score strictly on cal chunks before held-out evaluation; KV cache resets per eval chunk (`silqing_engine.hpp:3008`); `LoopCD-Hidden` zeroes extrapolation on channels with `|h| > 8 * rms` (`silqing_arena.hpp:1371-1375`). *(Subject to `M5` warm HYST/cache persistence.)*
- **Law-4 Honest Ceiling Disclosure & Baseline Arithmetic:** Overall `verdict="FAIL"` (`KG-SQB3=false`, `KG-SQB4=false`), Pareto `0/8` `meets_both_targets=false` (`V2_1_REPORT.md:13-22`), held-out adaptive `WT2 NLL=3.2704` (`drift=+0.7237`), `KG-SQB4` throughput shortfalls (`B1_K1=91.34`, `B16_K3=151.26`, `B1_Ad=61.81` vs `100/220/65`), laptop GDDR6/DDR4/65–80W TDP bounds, `UNCONTROLLED_LAPTOP_NOT_CLAIMED` + verbatim energy disclaimer (`V2_1_REPORT.md:24-33`, enforced by `_check_artifacts_flow` at `verify_s186b_silqing.py:1648-1651`), and deltas vs `track-s185b-silqing-formb-s2/STAGE2_VERDICT.json` and `track-s186-silqing-v2/V2_VERDICT.json` are honestly and arithmetically consistently stored in `V2_1_VERDICT.json` (except `H3` report comparator formatting).
- **`3x -I` Isolation & Aletheia Safety Scan (`CYA-GAP-01..06`):**
  - `test_s186b_cpu.py` under `$HOME/.venvs/aletheia-gpu/bin/python3` (`CUDA_VISIBLE_DEVICES=""`) passed identically across `-I -B`, `-I -O -B`, and `-I -B -W error` (`status="PASS"`, `fails=0`).
  - `verify_s186b_silqing.py --check` passed identically across `3x -I` flags on both system Python and venv Python (`status="PASS"`, `v2_1_verdict="FAIL"`).
  - `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check $HOME/Projects/expedition/track-s186b-silqing-v2-1 --safety-scan --include-host-hygiene --safety-max-file-bytes 33554432 --json`: **`PASS`** (`files_scanned=15, py_files_scanned=2, json_files_scanned=3, crlf_count=0, pycache_count=0, leak_count=0, syntax_error_count=0, bare_assert_count=0, safety_findings_count=0`), plus per-file `audit-check` `PASS` (`0` errors, `0` warnings) on all 15 `track-s186b-silqing-v2-1` files, `STAGE2_VERDICT.json`, and `V2_VERDICT.json`.
  - `_require` replaces bare `assert`s; strict JSON rejects `NaN`/`Infinity` and `/home/<user>` literals; `torch` is imported strictly inside `--torch-selftest`/`--stage-ref`; `NvmlSampler100Hz` (`silqing_slqi.hpp:178-344`) safely handles `dlopen("libnvidia-ml.so.1")` failure; `Makefile` `clean` enumerates explicit `/tmp/s186b_build/` targets (`CYA-GAP-03` safe).

---

## 4. Target Source File SHA-256 Inventory (Snapshot Baseline)

Snapshot manifest SHA-256 (`manifest.sha256` across 17 files): `1c6d201de3757eca24e91fe5be943c2aa97272b442a4d50fee1b1564cb01deb1`.

| Target File | SHA-256 Digest |
| :--- | :--- |
| `track-s186b-silqing-v2-1/Makefile` | `cc075e20fe6898840d1e316b47babd8ec71cde5155d8c670a294d05b8f426e41` |
| `track-s186b-silqing-v2-1/ARCHITECTURE_SILQING_V2_1.md` | `68ac069fe99c6151b24d66cff32fe6bfa301f1adccae983862f54d07503408e5` |
| `track-s186b-silqing-v2-1/PREREG_W22_SILQING_V2_1.json` | `8c800256b1da258f46127b2a9fb4ebee4f679864c6d7b75a8a64a940a9e48936` |
| `track-s186b-silqing-v2-1/V2_1_REPORT.md` | `e062358e48bb0a157b0a1bdb9f4323625bf4cedd50214724deff05650df4bde3` |
| `track-s186b-silqing-v2-1/V2_1_VERDICT.json` | `2b1e7ad0967a55b9b7b6e7e023a1f44812645f0e039db656682510002d19ede5` |
| `track-s186b-silqing-v2-1/partial_metrics.json` | `93fa3b3b8fecada16e2cc2b1b316a6b778df46cda48f499f67714be8eaab7171` |
| `track-s186b-silqing-v2-1/silqing_arena.hpp` | `98719d3fd5b07bad6879437b63737995ca2638539e66a5cc10ad8c116e568a32` |
| `track-s186b-silqing-v2-1/silqing_avx512.c` | `bfe8d9f485d16d6e9308b3e8cef8d4607309169441b9e51baf16eaf6a1694119` |
| `track-s186b-silqing-v2-1/silqing_bench_sm86.cu` | `67b0544cf6bf6967a40a74333496fe94f18a8b7580c352537605311c191a7fb7` |
| `track-s186b-silqing-v2-1/silqing_engine.hpp` | `b82797bb0d872b623982037d6983efa4be3974465aa4422942aff965cf8a779e` |
| `track-s186b-silqing-v2-1/silqing_kernels_sm86.cu` | `3f21b608f2601332e5727772976ee5c5f6a9f0be16fd1a367b39c1cc14615e27` |
| `track-s186b-silqing-v2-1/silqing_runtime_sm86.cuh` | `4249355f4f9dff71cee861aa0fc8748c692f2027e0fd817c815494f722914d08` |
| `track-s186b-silqing-v2-1/silqing_slqi.hpp` | `aa0d23541ea97e4d5fda208ca0a31abf71aa0aacad865aeda464a102a28e957d` |
| `track-s186b-silqing-v2-1/test_s186b_cpu.py` | `d9247319e11eb25aace113191785388aed8ae5b3e27e5b050554bfacd61c98a2` |
| `track-s186b-silqing-v2-1/verify_s186b_silqing.py` | `ad76b93ba32cc66e315b14b82fa8fbc49a31b158950dcc714caa0565c80adfd9` |
| `track-s185b-silqing-formb-s2/STAGE2_VERDICT.json` | `45ddafef4a30456509350b9c53d3e53c561a0dc8a264d36dfc4bc48632c862e7` |
| `track-s186-silqing-v2/V2_VERDICT.json` | `f00841aabe99d656e1d646d5f5ba6c50003ec3e1f756fd1f1f4649696271115b` |
