# SOP-11 R3 Final Closure Audit Report — `SiliGemma V2` (`Track S187` / `EXP-Q87`)

- **Audit Target:** Closure verification of ALL `11` Round-2 findings (`R1..R11`: `2 HIGH`, `4 MED`, `5 LOW`) from `AUDIT-S187-SILIGEMMA-V2-R2.md` (`be74cbc330f9c2709ca0522099bec691bea8b69e82780594ad1c7816e80f8c0c`) and full regression check across post-R3 remediated artifacts and live RTX 3080 receipts:
  - `$HOME/Projects/expedition/track-s187-siligemma-v2/` (`V2_VERDICT.json` SHA-256 `7a03a8e90affb899541967a12bba0f2c99f9364365b918c7c727f00c90c576e3`, `V2_REPORT.md` SHA-256 `45997e7c195169097252ebe1540c6f51db667f6631269a15d0fea6dccfbc1dcd`, `PREREG_W22_SILIGEMMA_V2.json` `1cd8478db530ca8a00c6d207df396d8197f030634e053ba5ed3c3a2a4bb04a73`, `ARCHITECTURE_SILIGEMMA_V2.md` `5daedd406633715278f6ea47bd30c0979331f26c65b489588bae3aa0763450bd`, `verify_s187_siligemma_v2.py` `f644c6b16559c396ead2ce0a22a0a4d9c852e783894ebf5da01ca18156435fa3`, `test_s187_cpu.py` `a2adea4ebec336043319329ba6ae1138952a822ed9d7e7f29bcb0c13571f11b2`)
  - `$HOME/Projects/siligemma/` (`Moissanite-Labs/siligemma#5` branch `siligemma-v2-r3 @ 8a29ff381d061979a855041f8f0a4fb98d331b70`, `README.md` `ae98f409650ad67edfd48d9ca2ce5f64a3737d748948155d4bc584a15e578c8c`)
  - `$HOME/hf-releases/staging-siligemma-2.0/` (`ahrazzle/SiliGemma-2.0`, `siligemma_v2_verification_receipt.json` `ca247a0955c020936ba96fa87597847c9e59beaf2652784cfa837b75f8f0e80c`, `README.md` `0fa44f78cbb85143dc70ae18cf16cd86bd63e1697facf882027fe86fee0e5a3d`, `SHA256SUMS` `59b0ce1fedd0c4a6e0c91338e2ecca010adf76f52d7b2f50e55ca6667f9ca6dc`, `gemma4_formb_g32.slgb` `111a672f1d52ba835b67e08daf1ab12de950ee3f909d6c7906c7292d22e48929` untouched)
- **Date:** `2026-11-28`
- **Execution Constraint:** Strictly CPU-only (`CUDA_VISIBLE_DEVICES=""`, `< 500 MiB` RAM, zero PyTorch weight loads, zero edits to `track-s187-siligemma-v2/`, `siligemma/`, `staging-siligemma-2.0/`, or `track-s189-silisphere-v5/`), zero Claude models or CLIs (`NO-CLAUDE-ON-RL-OR-INFERENCE` / `SOP-11` anti-monoculture).
- **Upstream Self-Reported Verdict (`V2_VERDICT.json` / `V2_REPORT.md`):** `PASS` (`20/20` `kill_gates=true`, `upload_authorized=false`, `UNCONTROLLED_LAPTOP_NOT_CLAIMED`).
- **Final R3 Joint Audit Disposition:** **`NEEDS-FIX`** — **Consolidated Adjudicated Remaining/New Severities: `HIGH=0, MED=2, LOW=3`** (`10/11` R2 items **`CLOSED`** [`R1..R4`, `R6..R11`], **`0` `HIGH` defects remaining**, `1/11` **`PARTIAL`** [`R5` `MED` multi-step IRIS gap on `3` varying-pos/adaptive/1k loops despite `27/27` deterministic `check_iris=true`], plus `1` new `MED` dead/shadowed duplicate `_run_live_gpu_flow` stub in `verify_s187_siligemma_v2.py:2204-2352` and `3` `LOW` hardening notes). All numerical claims (`WT2=5.8571`, `GSM8K=2.0688`, `rho_damped_token_max=0.4844 < 0.618`, `47/47` `.so`+bench SASS `<=48` regs / `0` spill/`LDL`/`STL`, `128K` `2154.83 MiB` / `2158.80 MiB <= 2457.6 MiB`, `100 Hz` NVML across `7/7` arms, `B=1 151.39`, `B=16 941.61`), `3x -I` parity, and zero-leak scans verified clean.
  - **Muse R3 (`muse 1.4.25` / `muse-wonder-full-1.0`):** `NEEDS-FIX | HIGH=0 | MED=2 | LOW=3`
  - **Vibe R3 (`vibe 3.1.4` / `mistral-large-4-0`):** `PASS | HIGH=0 | MED=0 | LOW=1`

---

## 1. CLI Provenance & Snapshot Isolation Log (Header Only — Blind Prompts)

Both external prompts passed a pre-launch case-insensitive regex leak check (`PROMPT_BLINDNESS_PASS (0 leaks)`) confirming zero model, vendor, tier, or CLI harness names inside prompt files. Both ran in parallel against one isolated read-only (`chmod -R a-w`, `PYTHONDONTWRITEBYTECODE=1`) snapshot at `$HOME/.cache/aletheia-snaps/siligemma_v2_r3_audit/snap/` (`41` files: `10` from `track-s187-siligemma-v2/`, `22` git-tracked files from `Projects/siligemma/`, and `9` card/receipt/config files from `staging-siligemma-2.0/`, excluding `.slgb` and `tokenizer.json`). The entire `$HOME/.cache/aletheia-snaps/siligemma_v2_r3_audit/` directory was permanently deleted (`chmod -R u+w` + `rm -rf`) immediately after verdict extraction and report verification.

| Verifier CLI & Version | Model ID | Exact Invocation Flags | Snapshot Manifest SHA-256 (`41` files) | Usage / Exit | External Verdict |
| :--- | :--- | :--- | :--- | :--- | :--- |
| **`muse` (`1.4.25-R9361.1`)** (`muse exec`) | `muse-wonder-full-1.0` | `PYTHONDONTWRITEBYTECODE=1 CUDA_VISIBLE_DEVICES="" muse exec --model muse-wonder-full-1.0 --prompt-file <BASE>/prompt_muse.txt --workspace <BASE>/snap --reasoning-effort low --max-model-steps 24 --parallel-tool-calls --disable-write --disable-shell --disable-web-tools --disable-reminders --disable-request-user-input --no-foreign-personal-context --no-session-log --approval-mode never --disable-approval --json` | `11bb2f406bddc22bae7afbffed58c4897ce846b046ae98db023534f8ab871426` | `RC=0` (`17` calls, `50` tool results; `1,916,292` in / `1,751,604` cached / `9,934` out / `2,875` reasoning tok; `8,492 B` text) | **`NEEDS-FIX \| HIGH=0 \| MED=2 \| LOW=3`** |
| **`vibe` (`3.1.4`)** (`$HOME/.local/bin/vibe`) | `mistral-large-4-0` | `PYTHONDONTWRITEBYTECODE=1 CUDA_VISIBLE_DEVICES="" $HOME/.local/bin/vibe --workdir <BASE>/snap --model mistral-large-4-0 --thinking low --enabled-tools read_file --auto-approve --trust --max-turns 35 --time-limit 360 --output text --prompt-file <BASE>/prompt_vibe.txt` | `11bb2f406bddc22bae7afbffed58c4897ce846b046ae98db023534f8ab871426` | `RC=0` (`4,105 B` / `25` lines output; `read_file`-only parallel batches) | **`PASS \| HIGH=0 \| MED=0 \| LOW=1`** |

---

## 2. Round-2 Findings Closure Verification (`R1..R11`)

Every R2 finding (`2 HIGH / 4 MED / 5 LOW`) from `AUDIT-S187-SILIGEMMA-V2-R2.md` was independently audited by both non-Claude CLIs and directly cross-verified against current source files and live receipts.

| R2 ID | R2 Sev | R3 Status | CLI Votes (`Muse` / `Vibe`) | Verified R3 Closure Evidence (`file:line` & Live Receipts) |
| :--- | :---: | :---: | :---: | :--- |
| **`R1`** (`H6`) | `HIGH` | **`CLOSED`** | `CLOSED` / `CLOSED` | `verify_s187_siligemma_v2.py:2102-2129` accumulates `adp_tot_loss += ex_val * nt` and `adp_tot_tok += nt`, asserts `abs(adp_tot_tok - float(sp_hoist_res["tot_tok"])) < 1.0e-6` (`ADP_DENOM`), sets `"nll_weighting": "uniform_token_weighted"` (`:2564`), and enforces it in `--check` (`:2743`). `V2_VERDICT.json:271-275,302`, `V2_REPORT.md:24-27`, `hf/README.md:98`, and `hf/siligemma_v2_verification_receipt.json:320-351` consistently report `WT2=5.8571` (`5.8571265575932525` < `K=1 5.8654`), `CD=1.0822` (`1.0822254816691081`), `GSM8K=2.0688` (`2.0688392373942235` < `K=1 2.1174`). |
| **`R2`** (`H7`) | `HIGH` | **`CLOSED`** | `CLOSED` / `CLOSED` | `GAMMA_K3 = 0.30` (`verify:38`), `_apply_dgs_k3_torch` (`:1088`) sets `d2_damped = float(gamma_k3) * v_dgs` with zero norm clamp, `_replay_l25_34_hoisted` (`:1748-1749`) separates `rho_damped_batch_median_max` and `rho_damped_token_max`, and `_compute_kill_gates` (`:2422-2425`) gates BOTH `< 0.618`. `V2_VERDICT.json:304-312` records `gamma_k3=0.3`, `rho_damped_batch_median_max=0.215739`, `rho_damped_token_max=0.484429 < 0.618`, `dgs_leak_max=1.118e-7`. Negative control `0.75` trips the gate and fails tampered `--check` (`test_s187_cpu.py:236-261`). |
| **`R3`** (`M7`) | `MED` | **`CLOSED`** | `CLOSED` / `CLOSED` | `verify_s187_siligemma_v2.py:2000-2002` calibrates over full `wt2_val[8]`, `cd_train[64]`, `gsm_train[64]` (`[:32]` truncation removed); `verify_split_disjointness` (`:1848-1872`) enforces exact PREREG counts and zero pairwise/cross-split overlap (`test_s187_cpu.py:160-169` negative control); `GOODFIRE_TOP4_MISMATCH` asserts `[x["dim"] for x in top8_list[:4]] == [438, 1295, 221, 850]` (`verify:2007-2011`). |
| **`R4`** (`M8`) | `MED` | **`CLOSED`** | `CLOSED` / `CLOSED` | `_check_artifacts_flow` (`verify:2691-2771`) unconditionally validates all `10` PREREG top-level keys, scalar cross-fields, and report-number consistency, then re-derives all `20/20` `kill_gates` from raw numbers via `_compute_kill_gates` (`V_KG_MISMATCH` on tamper). `test_s187_cpu.py:173-272` covers missing `gates`, tampered `rho_damped_token_max`, and empty SASS lists across `3x -I`. |
| **`R5`** (`H3`) | `MED` | **`PARTIAL`** | `PARTIAL (MED)` / `CLOSED` | Zero `check_iris=false` callsites remain in live inference/bench paths: `--dump-logits` (`bench:1677-1686`) verifies full cumulative step-by-step CPU IRIS chains; `10` fixed-pos `run_graph_bench` arms verify cumulative `reps*iters + steps_nvml_ran` chains (`:1858-1864`); `128k_pos131071` (`:2179-2183`), `--bench-b1-fast` (`:2437-2439`), and `--selftest-gpu` (`:374-471`: `3/3` SEC, `1/1` ECC SEC, `3/3` DED, `1/1` poison) verify `check_iris=true`, yielding `27/27` live watchdog passes. **Residual `MED` (`R3-F1`):** the `3` varying-pos/token loops (`b1_k1_g32_adv`, `b1_adaptive_live`, `1k_zero_alloc`) check `check_iris=true` on deterministic single steps pre/post-loop rather than across the multi-step loop steps themselves, and `iris_mismatch_count_u32` has no device writer. |
| **`R6`** (`H4`) | `MED` | **`CLOSED`** | `CLOSED` / `CLOSED` | `siligemma_v2_bench_sm86.cu:2156-2160` fail-closes on `p5_off != ARENA_P5_128K_BF16_BYTES` (`811,597,824 B`); `:2198-2203` computes `arena_128k_layout_with_ecc72_bytes = 2,263,660,800 B` (`2158.80 MiB <= 2457.6 MiB`), `exact_128k_alloc_bytes = 2,259,499,660 B` (`2154.83 MiB`), and `arena_vs_live_malloc_delta_bytes = 4,161,140 B` (`3.96837 MiB`), cross-checked in `--check` (`verify:2715-2722`) and consistent across `V2_VERDICT.json`, `V2_REPORT.md:17`, `repo/README.md:23`, `hf/README.md:39`, and `hf` receipt `:21-40`. |
| **`R7`** (`M9`) | `LOW` | **`CLOSED`** | `CLOSED*` / `CLOSED` | Active `_run_live_gpu_flow` computes `repack_triggered = bool(sloane_beats_all3 or pareto_beats)` dynamically (`verify:2595-2596`), validated by `--check` (`:2748-2752`). *(See `R3-F2` `MED` for shadowed stale stub at `:2340` and `R3-F5` `LOW` for fail-closed `REPACK_16X16_DEFERRED` guard at `:2598-2599`.)* |
| **`R8`** (`L3`) | `LOW` | **`CLOSED`** | `CLOSED` / `CLOSED` | Hardcoded `/tmp` removed in `track/Makefile:3-4`, `repo/Makefile:6-7`, and `verify:32` (`$XDG_CACHE_HOME` / `$HOME/.cache`); `clean:` removes `\|\| true` (`track/Makefile:56-58`, `repo/Makefile:56-58`); `test_s187_cpu.py:120-169` directly tests shipped `enforce_bos_prefix`, `verify_seq_bos`, and `_tokenize_splits`. |
| **`R9`** | `LOW` | **`CLOSED`** | `CLOSED` / `CLOSED` | `run_adaptive_b1_bench` (`siligemma_v2_bench_sm86.cu:1944-1983`) brackets the single `reps * iters` loop with `nvml.start()`/`stop()` and accumulates `k_sum` inside that exact window (`mean_k = k_sum / total_toks = 1.60096`, `99.9801 Hz`). |
| **`R10`** | `LOW` | **`CLOSED`** | `CLOSED` / `CLOSED` | `_parse_sass_metrics_text` (`verify:636-656`) uses `max(..., default=...)` and requires `len(regs) >= 30 and len(stacks) == len(regs) and len(locs) == len(regs)`; `track/Makefile:47-53` and `repo/Makefile:43` guard empty lists (`test_s187_cpu.py:175-180` negative control). |
| **`R11`** | `LOW` | **`CLOSED`** | `CLOSED` / `CLOSED` | Zero `Hamming(16,11)` strings remain across `track/`, `repo/`, and `hf/`; `ARCHITECTURE_SILIGEMMA_V2.md:7`, `siligemma_v2_kernels_sm86.cu:7`, `repo/README.md:3`, and `hf/README.md:53` state `Hamming(72,64)` + `[16,11,4]`, and live `sha256sum` confirms `ARCHITECTURE_SILIGEMMA_V2.md` matches `PREREG` and `EXPECTED_ARCH_SHA256` (`5daedd40...`). |

---

## 3. Remaining & Newly Discovered Defects (`HIGH=0, MED=2, LOW=3`)

All `5` findings surfaced across the external audits were directly cross-verified against source files and receipts.

### `HIGH` Findings (`HIGH=0`)
- None. Both external CLIs returned `HIGH=0`.

### `MED` Findings (`MED=2`)

1. **`R3-F1` [`MED` — `R5` Residual] Multi-Step Advancing, Adaptive, and `1K` Loops Do Not Verify Cumulative Per-Loop IRIS CRC Chains** *(Muse `F1 MED` + Verified)*
   - **Evidence:** In `siligemma_v2_bench_sm86.cu`, the `10` static-position `run_graph_bench` arms (`:1858-1864`) and `--dump-logits` (`:1677-1686`) verify the full cumulative CPU IRIS chain across all steps with `check_iris=true`. However, for the `3` varying-pos/token loops (`b1_k1_g32_adv` at `:1865-1878`, `b1_adaptive_live` at `:1985-1995`, and `1k_zero_alloc` at `:2121-2132`), the host reads `ded_cnt`, `poisoned`, and `iris_mismatch_count_u32` after the loop, resets `d_can = 0`, runs one deterministic single step (`pos=0, tok=2`), and invokes `check_arm_watchdog(..., true)` on that single step (`6` of the `27` checks). No CUDA kernel writes `iris_mismatch_count_u32` (`kernels:1035` only reads it; only `--selftest-gpu` at `bench:463` populates it).
   - **Fix:** Either verify a deterministic multi-step CPU-vs-GPU IRIS replay pass for advancing/adaptive/1k sequences post-timing (keeping timed windows sync-free) or scope `V2_REPORT.md` / `README.md` `27/27 check_iris=true` wording to explicitly distinguish cumulative-chain arms (`10` fixed-pos + `--dump-logits`) from pre/post deterministic-step checks on the `3` varying-step loops.

2. **`R3-F2` [`MED` — New] Shadowed Incomplete Duplicate `_run_live_gpu_flow` Definition in `verify_s187_siligemma_v2.py`** *(Muse `F2 MED` + Vibe `LOW` + Verified)*
   - **Evidence:** `verify_s187_siligemma_v2.py:2204-2352` defines an incomplete `def _run_live_gpu_flow` (`149` lines ending abruptly at `nvml_all_present` with no `return`, containing pre-R3 hardcoded `repack_triggered = False` at `:2340` and omitting `--selftest-gpu` / JSON flush), immediately followed by `def _compute_kill_gates` (`:2353`) and shadowed at runtime by the complete R3 `def _run_live_gpu_flow` at `:2438-2675`. `_audit_python_ast_scopes` (`:224-364`) checks undefined loads (`187` scopes) without detecting shadowed duplicate top-level `def` symbols.
   - **Fix:** Delete lines `2204-2352` of `verify_s187_siligemma_v2.py` and add a duplicate top-level definition check inside `_audit_python_ast_scopes`.

### `LOW` Findings (`LOW=3`)

1. **`R3-F3` [`LOW` — New] Live `check_iris=true` Chains Mix `sec_cnt` on GPU While Passing `0u` on CPU** *(Muse `F3 LOW` + Verified)*
   - `iris_canary_finalize_sm86` (`siligemma_v2_kernels_sm86.cu:1032`) mixes `(sec_cnt << 32) | ded_cnt` into `iris_state`, while live host CPU chains (`bench:1678, 1804, 1862, 1941, 2101, 2180, 2438`) pass `sec_cnt = 0u`. Under a real healed 1-bit `SEC` (`sec_cnt > 0`), `evaluate_canary_watchdog(..., true)` would halt on CRC mismatch even though `SEC` is non-fatal (observed in `--selftest-gpu` `:402` passing `check_iris=false` on SEC trials).
2. **`R3-F4` [`LOW` — New] `iris_checks_total` Lower Bound Enforces `>= 13` Instead of `27`** *(Muse `F4 LOW` + Verified)*
   - `siligemma_v2_bench_sm86.cu:2339`, `verify_s187_siligemma_v2.py:2401`, and `:2726` require `iris_checks_total >= 13` rather than `== 27` (`12` arms x `2` + `1k_zero_alloc_pre/post` + `128k_pos131071`).
3. **`R3-F5` [`LOW` — `R7` Note] Dynamic `repack_triggered = True` Raises `REPACK_16X16_DEFERRED` Rather Than Invoking a `16x16` Packer** *(Muse `F5 LOW` + Verified)*
   - `verify_s187_siligemma_v2.py:2596-2599` dynamically computes `repack_triggered = bool(sloane_beats_all3 or pareto_beats)` and fails closed (`_require(False, "REPACK_16X16_DEFERRED", ...)`) if `True` (not triggered under `sloane_beats_block_h4_all3 = False`, `mse_delta_pct = 0.0`).

---

## 4. Cross-Artifact & Deterministic CPU-Only Verification Ledger (`PASS`)

All deterministic checks executed cleanly post-R3 under `CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1` with zero source edits and zero leftover build/cache artifacts (`make clean`):

1. **Cross-Artifact Parity, Digests, & Arithmetic (`PASS`):**
   - `track/V2_VERDICT.json` and `repo/docs/V2_VERDICT.json` are byte-identical (`7a03a8e9...`); `track/V2_REPORT.md` and `repo/docs/V2_REPORT.md` are byte-identical (`45997e7c...`); `repo/kernels/siligemma_arena.hpp` matches `track/siligemma_v2_arena.hpp` (`a5a76ed7...`); `repo/kernels/*.cu` differ from `track/siligemma_v2_*.cu` solely by `#include` filenames.
   - `hf/siligemma_v2_verification_receipt.json` matches `V2_VERDICT.json` across `kill_gates_summary` (`20/20 PASS`), `dataset_anchors`, `logit_parity`, `nvml_energy_thermal`, `recurrent_loop_and_outlier_guard`, `hadamard_and_pareto_ablation`, `selftest_gpu`, `engine_spec`, and `throughput_uncontrolled_laptop`.
   - `hf/SHA256SUMS` verified **`10/10 OK`** (`gemma4_formb_g32.slgb` `111a672f1d52ba835b67e08daf1ab12de950ee3f909d6c7906c7292d22e48929` untouched; `tokenizer.json` `ab26b2add729e6f645bd869f228f14190a06615538f3be6f7786f33d13d78ad2`).
   - Arithmetic independently verified: `3*131072*1*512*4 + 12*512*1*256*4 = 811,597,824 B == p5_128k_off_bytes`; `2,263,660,800 - 2,259,499,660 = 4,161,140 B` (`2158.80 - 2154.83 = 3.97 MiB <= 2457.6 MiB`); speedups `B=1 K=1 +11.14%` (`151.387` vs `136.215`), `B=16 K=1 +6.58%` (`941.605` vs `883.449`), `B=1 K=2 +10.12%`, `B=16 K=2 +4.47%`; `7/7` NVML arms satisfy `toks == 1000*B/ms`, `J/tok * tok/J == 1.0000`, `99.9757`–`99.9880 Hz`, tagged `UNCONTROLLED_LAPTOP_NOT_CLAIMED`.
   - Zero internal IDs (`Track S*`, `EXP-Q*`, `KG-*`, `SOP-*`, `CS-*`, `AUDIT-*`) in `repo/README.md`, `hf/README.md`, and `hf/siligemma_v2_verification_receipt.json` (`PUBLIC_ZERO_INTERNAL_IDS_OK`).
2. **`3x -I` Isolation Parity (`-I -B`, `-I -O -B`, `-I -B -W error`):**
   - `track-s187-siligemma-v2/verify_s187_siligemma_v2.py --check`: **`3/3` bit-identical `PASS`** (`verdict="PASS"`, `20/20` gates, `ast_scopes_checked=187`, `hygiene_scanned_count=10`, `elf_count=0`, `weights_count=0`, `pycache_count=0`).
   - `track-s187-siligemma-v2/test_s187_cpu.py`: **`3/3` bit-identical `PASS`** (`S187_CPU_TESTS_PASS`, `CPU_SELFTEST_PASS tree_bits=0x4223ba50 wb_err=5.773e-08 arena128k_mib=2022.93 v1_slgb_bytes=2094062080 dgs_leak=0.000e+00 iris_crc=0x6a513d98`, `bos_guard=PASS`, `split_disjoint_neg=PASS`, `sass_empty_ctrl=PASS`, `rho_token_gate_ctrl=PASS`, `prereg_uncond_ctrl=PASS`, `pareto_mse_delta_pct=-15.595%`).
   - `Projects/siligemma/tests/test_siligemma_cpu.py`: **`3/3` bit-identical `PASS`** (`SILIGEMMA_CPU_SUITE_PASS tests_ran=5 skipped=0`).
3. **CPU `nvcc -arch=sm_86` SASS / PTX Audit (`CUDA_VISIBLE_DEVICES=""`):**
   - `track-s187-siligemma-v2` (`make -B test-cpu kernel-so audit-sass && make clean`): **`bench: kernels=47 max_reg=48 max_stack=0 max_local=0 ldl_stl=0`**, **`so: kernels=47 max_reg=48 max_stack=0 max_local=0 ldl_stl=0`**.
   - `Projects/siligemma` (`make -B test-cpu audit-sass && make clean`): **`PTXAS_REGS_CHECK_PASS count=127 max=48`**, **`ZERO_SPILL_SASS_AUDIT_PASS=1`** (`kernels.o` + `bench` + `libsiligemma_kernels.so`).
   - Post-clean artifact check: `0` `.o`/`.so`/`.pyc`/`__pycache__`/`.slgb` files left in either workspace; `git status --short` clean.
4. **`aletheia 2.1.0 audit-check --safety-scan --include-host-hygiene --strict-ancestors --json`:**
   - `track-s187-siligemma-v2/` (`10/10` files): **`PASS`** (`0` leaks, `0` safety findings, `0` ancestor permission findings).
   - `Projects/siligemma/` (`22/22` git-tracked files): **`PASS`** (`0` leaks).
   - `staging-siligemma-2.0/` (`9/9` non-`.slgb`/non-`tokenizer.json` files): **`PASS`** (`0` leaks; `tokenizer.json` + `.slgb` verified via `10/10 SHA256SUMS OK`).
   - This report (`$HOME/Projects/expedition/verification/reports/AUDIT-S187-SILIGEMMA-V2-R3.md`): verified **`PASS`** post-write (`0` leaks).
