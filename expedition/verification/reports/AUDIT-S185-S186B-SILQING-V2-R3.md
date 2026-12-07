# SOP-11 R3 Delta Closure Audit Report — `Silqing V2` (`Track S186b` / `silqing#2` / `ahrazzle/Silqing`)

- **Audit Target:** Closure of ALL 6 remaining/new Round-2 defects (`R1..R6`: `MED=2, LOW=4`; `HIGH=0` already closed) from [`AUDIT-S185-S186B-SILQING-V2-R2.md`](file://$HOME/Projects/expedition/verification/reports/AUDIT-S185-S186B-SILQING-V2-R2.md) (SHA-256 `698016b87cb31e6ad107689be345b844ffe0f4248caa2bf8b619b1962afafdf1`) against post-R3 hardened code, documentation, and CPU/SASS verification receipts:
  - `$HOME/Projects/expedition/track-s186b-silqing-v2-1/` (`ARCHITECTURE_SILQING_V2_1.md` `a18c3fbc7562e33cd475db5e641e2bcef197020903f34fc220c1d199b8d5f73c`, `PREREG_W22_SILQING_V2_1.json` `1ec765bc1de043b36667bb0a9f082f9b9292e1366cbff9bce5ef31cbe2e7ac52`, `V2_1_VERDICT.json` `da63e12b8e4dc00232d97671c737f95071060cdc70c446b3d961fbfeb6f86939`, `V2_1_REPORT.md` `3f57d37b3d692c854b3a8e97a0338337e68e0f6c61c5b3d46bd02c02f6478340`, `verify_s186b_silqing.py` `fe7a88a5c709320ce145ffac9e8bc7a0754e286504fb1f5aea5d5230bd5e8317`)
  - `$HOME/Projects/silqing/` (`Moissanite-Labs/silqing#2` branch `silqing-v2 @ 4157ca556e3c197abdc7ab625f80f7b4846b9599`, `verify_silqing.py` `1af733aad4d75ee641f2c84bcd89f60d4a3896ebbeb4d2ed3decfdef1f2bcc2d`, `docs/V2_BENCHMARK_RECEIPT.json` `8bfd16ddb0174ae822f84ae122b83db96484c56ea933f81a7cb1b68577d8057f`, `README.md` `8246dfb5620c1dfa31fdfc357ed161d14deecd2d4db7a9ed5608d5682aabd647`)
- **Date:** 2026-11-28
- **Execution Constraint:** Strictly CPU-only (`CUDA_VISIBLE_DEVICES=""`, `< 500 MiB` RAM, zero PyTorch weight loads, zero source modifications, `track-s187-siligemma-v2/` untouched), zero Claude models or CLIs (`NO-CLAUDE-ON-RL-OR-INFERENCE` / `SOP-11` anti-monoculture)
- **Law-4 Live Silicon Status (`V2_1_VERDICT.json`):** Preserved R2 live RTX 3080 telemetry unmodified (`ALL_PASS=false`, `verdict=FAIL`, `upload_authorized=false`, `UNCONTROLLED_LAPTOP_NOT_CLAIMED`) with `r3_harness_hardening.live_gpu_metrics_preserved_unmodified=true` & `live_gpu_rerun_pending=true`.
- **Final R3 Joint Audit Disposition:** **`NEEDS-FIX`** — **Consolidated Adjudicated Remaining/Residual Severities: `HIGH=0, MED=1, LOW=3`** (`2/6` R2 items **`CLOSED`** [`R4`, `R5`], `4/6` have adjudicated residuals [`R2` `MED` intra-candidate HYST-2 bleed + `R3` `LOW` convergent stale verdict prose + `R1`/`R6` `LOW` hardening gaps]; **`muse` R3:** `NEEDS-FIX | HIGH=0, MED=1, LOW=3`; **`vibe` R3:** `NEEDS-FIX | HIGH=0, MED=0, LOW=1`)

---

## 1. CLI Provenance & Snapshot Isolation Log (`SOP-11` / `SOP-17` / `SOP-20` Zero-Claude Anti-Monoculture)

All delegated prompts were strictly blind — verified `0` hits via case-insensitive regex across model, vendor, tier, and CLI harness names prior to launch (`BLIND_PROMPT_OK=1`) — and ran against one read-only (`chmod -R a-w`, `PYTHONDONTWRITEBYTECODE=1`) snapshot at `$HOME/.cache/aletheia-snaps/silqing_v2_r3_audit/snap/` containing all `15` files from `track-s186b-silqing-v2-1/` under `track/` and all `19` git-tracked files from `$HOME/Projects/silqing/` (`4157ca556e3c197abdc7ab625f80f7b4846b9599`) under `silqing/` (`34` files total). The entire `$HOME/.cache/aletheia-snaps/silqing_v2_r3_audit/` tree was permanently deleted immediately after extracting both verdicts and completing verification.

| CLI & Version | Model ID | Exact Invocation Flags | Snapshot Manifest SHA-256 (`34` files) | Usage / Exit | External Verdict |
| :--- | :--- | :--- | :--- | :--- | :--- |
| **`muse` (`1.4.25-R9361.1`)** (`muse exec`) | `muse-wonder-full-1.0` | `CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 muse exec --model muse-wonder-full-1.0 --prompt-file <BASE>/prompt_muse.txt --workspace <BASE>/snap --reasoning-effort low --max-model-steps 24 --parallel-tool-calls --disable-write --disable-shell --disable-web-tools --disable-reminders --disable-request-user-input --no-foreign-personal-context --no-session-log --approval-mode never --disable-approval --json` | `f86e3f0eb59eb7c183d6c1a937fe8529e745a79f1d7b971d69a6eae80d02cbb9` | `RC=0` (`8` calls; `573,710` in / `490,272` cached / `8,466` out / `2,599` reasoning tok) | **`NEEDS-FIX \| HIGH=0, MED=1, LOW=3`** |
| **`vibe` (`3.1.4`)** (`$HOME/.local/bin/vibe`) | `mistral-large-4-0` | `CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 $HOME/.local/bin/vibe --model mistral-large-4-0 --workdir <BASE>/snap --prompt-file <BASE>/prompt_vibe.txt --thinking low --enabled-tools read_file --auto-approve --trust --max-turns 35 --time-limit 360 --output text` | `f86e3f0eb59eb7c183d6c1a937fe8529e745a79f1d7b971d69a6eae80d02cbb9` | `RC=0` (`3,635 B` output; parallel `read_file`-only across batches) | **`NEEDS-FIX \| HIGH=0, MED=0, LOW=1`** |

---

## 2. Round-2 Findings Closure Verification (`R1..R6`)

Every R2 item from `AUDIT-S185-S186B-SILQING-V2-R2.md` was evaluated independently by both non-Claude CLIs and directly cross-checked against post-R3 source files.

| R2 ID | R2 Sev | R3 Adjudicated Status | CLI Votes (`Muse` / `Vibe`) | Verified R3 Evidence (`file:line`) |
| :--- | :---: | :---: | :---: | :--- |
| **`R1`** | `MED` | **CORE FIXED (`LOW` residual `D1`)** | `PARTIAL (LOW)` / `CLOSED` | `_scan_backprop_calls_py` (`verify_s186b_silqing.py:158-168`) parses Python AST and matches `ast.Call` (`Attribute`/`Name`) against `"back" + "ward"` without literal self-matching; `_scan_backprop_free_sources` (`171-186`) scans `.py` + C/CUDA sources; negative & literal controls pass at `652-653`; `1559, 1562, 1684` dynamically wire `backprop_bytes_obs`; `--check` runs `_scan_backprop_free_sources` at `1830-1831`. Residual `LOW` edge cases & verdict cross-field check noted in `D1`. |
| **`R2`** | `MED` | **`PARTIAL` (`MED` residual `D2`)** | `PARTIAL (MED)` / `CLOSED` | `verify_s186b_silqing.py` now calls `lib.silqing_engine_reset_hyst2(handle)` (`silqing_engine.hpp:3218-3224`) before every baseline (`1282, 1284, 1286, 1288, 1290`), every Riccati (`1305`), LoopCD `k=4/3/2` (`1345, 1364, 1378`), and adaptive (`1445`) candidate, post-lock (`1389, 1391`), and held-out split (`1408, 1410, 1412, 1414, 1416, 1471, 1473, 1475`), closing inter-candidate bleed. However, intra-candidate sub-arms inside Riccati (`1307-1310`) and LoopCD (`1347-1349`, `1366-1367`) still share warm HYST-2 state (see `D2`). |
| **`R3`** | `LOW` | **`PARTIAL` (`LOW` residual `D3`)** | `PARTIAL (LOW)` / `PARTIAL (LOW)` *(Convergent)* | `silqing_arena.hpp:1337,1362` (both copies), `silqing_engine.hpp:1806,1829` (both copies), `silqing_bench_sm86.cu:299-302`, `silqing_cpu_selftest.cpp:255-258`, `ARCHITECTURE_SILQING_V2_1.md:15,19`, `PREREG_W22_SILQING_V2_1.json:6-7`, `verify_s186b_silqing.py:41-49,1645-1648`, `V2_1_REPORT.md:32,34`, `silqing/README.md:14,29-30`, and `V2_BENCHMARK_RECEIPT.json:5,64` align on continuous runtime `crf_decay_rate(128u)` and selftest-contract-only `crf_8tier_mult`/`SWAR127`. **Both CLIs caught stale prose at `V2_1_VERDICT.json:638`** (see `D3`). |
| **`R4`** | `LOW` | **`CLOSED`** *(Both CLIs)* | `CLOSED` / `CLOSED` | `silqing_engine_forward_step_batch` (`track/silqing_engine.hpp:3331-3342`, `silqing/silqing_engine.hpp:3331-3342`) invokes `init_hyst2_tables(); reset_kv_cache(); reset_stats();` identically before both uncollapsed (`3331-3333`) and collapsed (`3340-3342`) A/B arms; `verify_s186b_silqing.py:1220,1223` invokes `silqing_engine_reset_hyst2(handle)` before both `B=1` `4`-token `P223c` A/B arms. |
| **`R5`** | `LOW` | **`CLOSED`** *(Both CLIs)* | `CLOSED` / `CLOSED` | `_check_repo_hygiene` (`verify_s186b_silqing.py:189-251`) constructs `home_pat`, `banned_user_prefix`, and `secret_pat` via split literals (`191-208`) and scans every tracked file including `verify_s186b_silqing.py` itself (`233-235`; confirmed in `V2_1_VERDICT.json:189`). `silqing/tests/test_silqing_cpu.py:157-161` likewise enforces home/secret checks on itself (exempting only `INTERNAL_ID_RE` at `160`). |
| **`R6`** | `LOW` | **CORE FIXED (`LOW` residual `D4`)** | `PARTIAL (LOW)` / `CLOSED` | `silqing/verify_silqing.py:84-93` replaces the hardcoded `k4_gsm > base_gsm` failure requirement with finite positive anchor checks and `k4_gsm8k_beats_baseline == (k4_gsm < base_gsm)` consistency (`k4_gsm8k_beats_baseline: false` in `V2_BENCHMARK_RECEIPT.json:90`), plus conditional README check (`101-102`). Residual optional-key & hardcoded-threshold guard noted in `D4`. |

---

## 3. Remaining / Residual Defects (`HIGH=0, MED=1, LOW=3`)

All 4 items below were directly verified against exact lines in the post-R3 trees. **Zero `HIGH` defects exist.**

### `MED` Findings (`MED=1`)

1. **`D2` [`MED`] (`R2` Residual) — Intra-Candidate Calibration Sub-Arms Share Accumulated HYST-2 State** *(Muse `MED`)*
   - **Evidence:** While R3 added `lib.silqing_engine_reset_hyst2(handle)` at the top of each candidate loop (`verify_s186b_silqing.py:1305, 1345, 1364, 1378, 1445`), `_eval_chunks_nll` (`1040-1078`) never resets HYST-2 and `silqing_engine_forward_tokens_b1` (`silqing_engine.hpp:3243`) only calls `eng->reset_kv_cache()`. Consequently:
     - Inside each Riccati candidate (`1307-1310`), `c5` (`wt2_cal_c[:1]`), `c4_w` (`wt2_cal_c[:1]`), `c4_c` (`cd_cal_c[:2]`), and `c4_g` (`gsm_cal_c[:1]`) execute sequentially on warm HYST-2 tables accumulated by the preceding sub-arm (`c4_w` inherits `c5`'s candidate-dependent hot slots; `c4_c` and `c4_g` inherit prior sub-arms).
     - Inside LoopCD `K=4` (`1347-1349`: `w4 -> c4 -> g4`) and LoopCD `K=3` (`1366-1367`: `w3 -> g3`), subsequent sub-arms within the same candidate likewise share warm HYST-2 state, unlike the held-out evaluations (`1408-1417`, `1471-1476`) which reset before every split.
   - **Fix:** Call `lib.silqing_engine_reset_hyst2(handle)` immediately before every `_eval_chunks_nll(...)` invocation (or inside `_eval_chunks_nll` once per call) prior to the pending live GPU rerun so every calibration sub-split starts from identical clean HYST-2 tables.

### `LOW` Findings (`LOW=3`)

1. **`D3` [`LOW`] (`R3` Residual) — `V2_1_VERDICT.json:638` Retains Stale `ClassLRU CRF(128) (8-tier age_steps>>6)` Prose** *(Convergent across BOTH `muse` AND `vibe`)*
   - **Evidence:** `track/verify_s186b_silqing.py:1647` was updated to emit `ClassLRU CRF(128) (continuous crf_decay_rate(128u); crf_8tier_mult selftest-contract-only)`, matching `V2_1_REPORT.md:32`, `ARCHITECTURE_SILQING_V2_1.md:19`, `silqing/README.md:30`, and `V2_BENCHMARK_RECEIPT.json:64`. However, preserved `track/V2_1_VERDICT.json:638` (`rooflines_and_nvml.hardware_ceiling_notes.law4_honest_boundaries`) still reads `ClassLRU CRF(128) (8-tier age_steps>>6)`, and `r3_harness_hardening` (`283-307`) does not flag this stale prose field as superseded pending the GPU rerun. *(Informational: untouched HF staging `$HOME/hf-releases/staging-silqing-1.0/` also retains R2 `05:28` prose pending any post-GPU refresh.)*
   - **Fix:** Regenerate `V2_1_VERDICT.json` on the pending live GPU rerun (which uses updated line `1647`), or update the non-metric prose field / note its superseded status inside `r3_harness_hardening`.

2. **`D1` [`LOW`] (`R1` Residual) — Preserved Verdict `backprop_bytes_0` Cross-Check & AST/C Scanner Evasion Surface** *(Muse `LOW`)*
   - **Evidence:**
     - Preserved R2 `V2_1_VERDICT.json` retains `"backprop_bytes_0": false` (`232`) alongside `"backprop_bytes": 0` (`432`) because `live_gpu_metrics_preserved_unmodified: true`; `_check_artifacts_flow` (`verify_s186b_silqing.py:1835-1875`) does not yet assert `(backprop_bytes == 0) == backprop_bytes_0` when `live_gpu_rerun_pending` is `false`.
     - `_scan_backprop_calls_py` (`158-168`) catches direct `x.backward()` / `backward()` AST calls, but misses aliased method variables (`fn = loss.backward; fn()`), `getattr(x, "back" + "ward")()`, or `torch.autograd.grad(...)`; the C/CUDA substring scan (`173-185`) misses whitespace-separated calls (`backward (`) and counts comment/string hits.
   - **Fix:** Assert `(backprop_bytes == 0) == backprop_bytes_0` in `_check_artifacts_flow` once `live_gpu_rerun_pending` is cleared, and harden Python/C scanning (`autograd.grad`, constant-folded `getattr`, comment-stripped regex `\bbackward\s*\(`).

3. **`D4` [`LOW`] (`R6` Residual) — Optional `k4_gsm8k_beats_baseline` Key & Hardcoded `1.2832` Substring Guard** *(Muse `LOW`)*
   - **Evidence:** `silqing/verify_silqing.py:87` wraps the verdict flag check in `if "k4_gsm8k_beats_baseline" in ric:`, so omitting the key silently skips validation; line `102` (and `track/verify_s186b_silqing.py:1876`) checks `"(<1.2832" not in readme_txt`, which can be bypassed by spacing (`(< 1.2832`), missing parentheses, or a changed baseline anchor.
   - **Fix:** Require `"k4_gsm8k_beats_baseline" in ric` unconditionally and build the README contradiction check dynamically from `base_gsm` (e.g., `re.search(r"<\s*" + re.escape(f"{base_gsm:.4f}"), ...)`).

---

## 4. Law-4 Unmodified Telemetry, Deterministic CPU, SASS & Hygiene Verification (`PASS`)

All live GPU telemetry in `V2_1_VERDICT.json`, `V2_1_REPORT.md`, and `silqing/docs/V2_BENCHMARK_RECEIPT.json` was verified **100% unmodified** from R2, with `r3_harness_hardening` (`V2_1_VERDICT.json:283-307`), `R3 Harness & Prose Hardening` (`V2_1_REPORT.md:34`), `r3_harness_hardening_note` (`V2_BENCHMARK_RECEIPT.json:5`), and `_check_artifacts_flow` prior/post-R3 SHA branching (`verify_s186b_silqing.py:41-49, 1835-1846`) cleanly linking `PRIOR_R2_PREREG_SHA256` (`8c800256...`) / `PRIOR_R2_ARCH_SHA256` (`68ac069f...`) to post-R3 `PREREG` (`1ec765bc...`) / `ARCH` (`a18c3fbc...`).

All deterministic CPU checks executed post-R3 under `CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1` with zero source edits (`track-s187-siligemma-v2/` untouched):

- **Build & `309`-Entry SASS Audit (`CUDA_VISIBLE_DEVICES=""`):**
  - `track-s186b-silqing-v2-1`: `make -B compile-avx512 compile-cuda compile-shared audit-sass test-cpu` **`PASS`** (`39` kernels + `135` bench + `135` shared = **`309`** entries, `max_regs=48`, `stack=0`, `spill=0`, `SASS_AUDIT: KERNELS(LDL=0,STL=0) BENCH(LDL=0,STL=0) SHARED(LDL=0,STL=0)`), `silqing_avx512_test --self-test` **`PASS`** (`0`-ULP, `3/3` SEC, `3/3` DED, `ffn_ded_rc=-1`), `silqing_bench_sm86 --cpu-selftest` **`PASS`** (`fails=0`), `verify_s186b_silqing.py --cpu-selftest` **`PASS`** (`backprop_ast_hits=0`), `make clean` clean (`/tmp/s186b_build` absent).
  - `silqing`: `make -B compile-cpu compile-avx512 compile-cuda compile-shared audit-sass test-cpu` **`PASS`** (`PTXAS_REGS_CHECK_PASS count=309 max=48`, `ZERO_SPILL_SASS_AUDIT_PASS=1`, `silqing_cpu_selftest` `fails=0`, `test_silqing_cpu.py` `fails=0`), `verify_silqing.py --audit-cuda` **`PASS`** (`entries=309`, `max_regs=48`, `stack_bytes=0`, `spill_bytes=0`), `verify_silqing.py --cpu-selftest` **`PASS`**, `make clean` clean (`/tmp/silqing_build` absent, `git status` clean).
- **`3x -I` Isolation Parity (`-I -B`, `-I -O -B`, `-I -B -W error`):**
  - `track-s186b-silqing-v2-1/test_s186b_cpu.py` (`venv python3`): **`3/3` bit-identical `PASS`** (`3f8cca8679937ca5dc85d2f2c6fc00342d83aaaefd0ee149dcb634b69f62670e`).
  - `track-s186b-silqing-v2-1/verify_s186b_silqing.py --check` (`system python3` & `venv python3`): **`6/6` bit-identical `PASS`** (`c8c74e13bdb1fb5e13f92d4b521409c2585986385c5e06ae7751f2df26f552b3`, `v2_1_verdict="FAIL"`).
  - `silqing/tests/test_silqing_cpu.py` (`system python3`): **`3/3` bit-identical `PASS`** (`9070693af67c0ce981cad59e550ef5e0753054e9115788297d1d65e35ccd7c48`, `files_checked=17, elf=0, weights=0, pycache=0`).
  - `silqing/verify_silqing.py --check` (`system python3`): **`3/3` bit-identical `PASS`** (`25e0ca4d400278de19af4e35eb720557c71f1ce129d8d1397e51a047ebc88a74`).
- **Aletheia `2.1.0` Safety Scan (`--safety-scan --include-host-hygiene --strict-ancestors --safety-max-file-bytes 33554432`):**
  - `track-s186b-silqing-v2-1/` (directory + `15/15` files per-file): **`PASS`** (`crlf=0, pycache=0, leak=0, syntax=0, bare_assert=0, safety_findings=0, ancestor_findings=0`).
  - `silqing/` (`19/19` tracked files per-file): **`PASS`** (`0` leaks, `0` errors).
  - This report (`AUDIT-S185-S186B-SILQING-V2-R3.md`): verified **`PASS`** post-write (`0` leaks).
