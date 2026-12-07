# EXP-BREV-BLACKWELL-PTX — Blinded External R1 Technical Audit Report

- **Experiment ID:** `EXP-BREV-BLACKWELL-PTX` (`ALETHEION SURGE Strike 1` — `R1` Audit)
- **Date (UTC):** `2026-12-03`
- **Audit Verdict:** **`FAIL` (`HOLD PROMOTION — REMEDIATE R1`)**
- **Severity Summary:** **`P0: 1 | P1: 10 | P2: 14`**
- **Audited Artifacts:**
  - Study directory: `$HOME/Projects/expedition/studies/brev_blackwell_ptx/` (`62` regular files, `61/61` `SHA256SUMS OK`, `WEIGHTS=0`, `PYCACHE=0`)
  - Primary report: `$HOME/Projects/expedition/verification/reports/BREV_BLACKWELL_PTX_REPORT.md` (`227` lines, `sha256:d9c17641223ed44c72afc809565ec55fa70caf99411c3a814fc8433eda90d61f`)
  - Machine verdict: `$HOME/Projects/expedition/studies/brev_blackwell_ptx/STAGE1_VERDICT.json` (`386` lines, `sha256:37971168927377aa545c184867f792a1c2b812d1c8339c2b7430d1f32dfd67f5`)
- **External CLI Provenance (`SOP-11` / `H4` ZERO Claude, `$0` extra GPU/API credits):**
  - **CLI / Model:** `qwen` / `qwen4-max` invoked via `$HOME/.gemini/config/plugins/aletheia-research/scripts/ext_worker_run.py --cli qwen --model qwen4-max --read-only --scope systems --timeout 1000` (`--approval-mode plan --safe-mode --allowed-tools read_file grep_search glob --chat-recording=false --max-session-turns 48 --max-wall-time 1000`, `CUDA_VISIBLE_DEVICES=""`, `HF_HUB_OFFLINE=1`, `PYTHONDONTWRITEBYTECODE=1`).
  - **Execution Telemetry:** `rc=0`, `elapsed=799.2s`, `homing=ORBITING p_fail=0.24 score=+0.53 (0.3ms)`, `62` assistant turns (`qwen4-max` on `62/62` turns), `78` read-only tool calls (`54` bounded `<= 450`-line `read_file` + `22` `grep_search` + `2` `glob`, `0` tool errors).
  - **Clean Prompt & Snapshot Isolation (`K-06`):** Prompt `$HOME/.cache/aletheia-snaps/brev_blackwell_r1_audit/PROMPT_R1.md` (`80` lines, `9,708` B, `sha256:94fd6f08743616b3c2a8a72504d72fb6e4e8594027bf43ba011e7808929aa2a3`, `PROMPT_CLEAN=1` — zero model/vendor/tier/CLI/worker names or host paths). Isolated `chmod -R a-w` snapshot parity: `PRE_RO_SNAP_PARITY_RC=0`, `POST_RO_SNAP_PARITY_RC=0`, deleted + `rmdir` -> **`SNAP_GONE=1`**, **`PYCACHE=0`**.
  - **Archived Critique & Raw Log:** `$HOME/Projects/expedition/scratch/BLIND_AUDIT_BREV_BLACKWELL_R1_QWEN.md` (`140` lines, `19,563` B, `sha256:9cc79b0fd43fd5b702876862f82c40c6bb5f51bfa4cc935de3661b688b82a5da`), extracted from `EXT_R1_QWEN.log` (`143` lines, `385,382` B, `sha256:d71fe2e44ed643fa4cc49f773983de4655072ce12e3020f4ee92ca2c86f41b67`).

---

## 1. Executive Summary & Deterministic Host Parity Checks (`0` GPU)

Independent host verification (`CUDA_VISIBLE_DEVICES=""`) and blinded external review (`qwen` / `qwen4-max` -> **`FAIL`**, **`P0: 1 | P1: 10 | P2: 14`**) confirm that the underlying numerical receipts on disk largely reconcile (`$3.8911` / `$3.9102` Brev cost, `8/8` `ncu` CSV captures up to `1,463.94 GB/s` / `91.73%` DRAM, `38/38` Arm A2 + `21/21` Arm B3 NVML streams, `70/70` Arm B1 SQNR rows, `10/10` Arm B2 gauge invariance/obstruction blocks, and `-63.01%` / `-83.72%` headlined WikiText-2 NLL cuts). However, the study **cannot be promoted** in its current state due to **`1` `P0` non-receipted forensic defect** and **`10` `P1` trust-boundary, compiler-provenance, baseline-fairness, causal-attribution, and verifier-gate gaps**:

1. **`$HOME/.local/bin/brev ls` Live Teardown Check:** `No instances in org aska` (`BREV_RC=0`, **`BREV_INSTANCES=0`**).
2. **`sha256sum -c SHA256SUMS`:** **`61/61 OK`** (`SHA_CHECK_RC=0`, `SHA256SUMS` sha256 `8ef0364604e63b619955e8ba18dc3ac519be6bc1ab6b52d83bbd0573223c4dc3`), `WEIGHTS=0`, `PYCACHE=0`.
3. **`3x -I -B` Deterministic Replay:** `verify_blackwell_study.py --json` emitted identical SHA-256 `37971168927377aa545c184867f792a1c2b812d1c8339c2b7430d1f32dfd67f5` across 3 isolated `-I -B` runs (matching `STAGE1_VERDICT.json` byte-for-byte); `test_blackwell_study.py` passed **`7/7` tests `OK` (`3x -I -B`)** with `0` bare `assert`s.
4. **`aletheia mutate`:** **`32/32` (`100.0%`, `0` survived, `truncated=False`)** under both default mode and `--guards require_ok` (`verify_blackwell_study.py`). Note: mutation discovery covers `25` helper/guard lines (`54..223, 499`), while compound boolean expressions `g1_ok..g7_checks_ok` (`L233..441`) emit zero AST guard mutants (see `P2-13`).
5. **`aletheia audit-check --safety-scan --include-host-hygiene`:**
   - Study directory (with `--scripts verify_blackwell_study.py`): **`PASS (exit 0)`** (`62` files, `5` `.py`, `6` `.json`, `r4_scripts_checked=1`, `r4_scripts_passed=1`, `leak_count=0`, `path_findings_count=0`, `pycache_count=0`, `bare_assert_count=0`, `json_error_count=0`).
   - Primary report (`BREV_BLACKWELL_PTX_REPORT.md`): **`PASS (exit 0)`** (`1` file, `0` findings).

---

## 2. Raw Receipt Verification Ledger

| Subsystem | Observed Raw Receipt / Source Evidence | Report / Verdict Claim | Audit Status |
|---|---|---|---|
| **Cost & Wall Time** | `brev_provision_start.txt` `1796336344`, `brev_delete_start.txt` `1796339815` (`3,471 s` -> `$3.891130`), `brev_delete_done.txt` `1796339832` (`3,488 s` -> `$3.910188` at `$4.035744/hr`) | `$3.8911` / `$3.9102` (`<= $12.00`) | **PASS** (math) / **FAIL** (`P1-1`, `P2-11`) |
| **GPU Ground Truth** | `results/gpu_summary.csv:2` `NVIDIA RTX PRO 6000 Blackwell Server Edition, 12.0, 97887 MiB, 595.112.07, 600.00 W`; `results/nvidia_smi_q.txt` | RTX PRO 6000 Blackwell, `sm_120`, `97,887 MiB`, `600 W` | **PASS** (values) / **FAIL** (`G1` unread, `P1-1`) |
| **Teardown (`brev ls`)** | `brev_ls_post_delete_zero.txt` + live `$HOME/.local/bin/brev ls` (`No instances in org aska`) | `BREV_INSTANCES=0` | **PASS** (live) / **FAIL** (`G1` unread, `P1-1`) |
| **Arm A1 Registers & SASS** | `holoemit_blackwell_receipt.json` `8/8/10` (unmod), `12/14/12` (vec), `0` spills; `holoemit_unmodified_sm_120.sass.txt` (`120` insns, `LOP3.LUT=21`, `ULOP3.LUT=9`, `POPC=6`, `UPOPC=4`, `LDL=0`, `STL=0`) | Same | **PASS** |
| **Arm A1 Lean Body & Parity** | All 3 Lean bodies intact in `holoemit_vec_sm_120.ptx`; `65,536`-word (`196,608` evals) `0` err, `fnv64=efff5bc400f37d25` | `REPORT:32` conflates unmod (`1,024` words / `3,072` evals) vs vec (`65,536` / `196,608`) | **FAIL** (`P1-10`, `P1-9`, `P2-2`, `P2-7`) |
| **Arm A2 Compiler Bug Claim** | `arm_a_blackwell_kernels_receipt.json:1039` has scalar `0.999969` (`32,767/32,768`); `23714` / `[8..11]` absent from all 62 study files; no PTX/SASS for `_triton_bw16_int_cvp_kernel` | `REPORT:86` claims `[8..11]` thread slice (`bi=23714`) | **FAIL (`P0-1`)** |
| **Arm A2 Triton `ptxas` Audit** | `arm_a_blackwell_kernels_receipt.json:1258,1278,1298,1318,1338` all have **`ptxas_rc: 255`** (`-arch=sm_120` rejected `.target sm_120a`); only `bw16_int_cuda` (`:1241`) has `ptxas_rc: 0` | `REPORT:79-85` presents `0` spill / regs without disclosing `ptxas_rc=255` fallback | **FAIL (`P1-3`)** |
| **Arm A2 Benchmarks & NVML** | `bf16` geomeans `1.9278`, `1.7365`, `1.5326` match; `f32` slot-median geomean `3.580640` (`STAGE1_VERDICT:339` `3.5806` vs `REPORT:100` `3.5807`); `38/38` NVML `thr=0`, `temp=37.0..51.0 C` | `3.5807x`, `17.5695x`/`21.6735x`/`34.3239x`, `45-51 C` | **FAIL** (`P1-5`, `P1-6`, `P1-8`, `P2-1`, `P2-3`, `P2-8`) |
| **Arm A3 `ncu` (`8/8` CSVs)** | All 8 CSVs match `STAGE1_VERDICT.json`: `nvfp4_g16` `1,463.94 GB/s` (`91.73%`), `holoemit` `1,428.64-1,460.47 GB/s` (`89.55-91.62%`), `dstar_u64_f32` `1,444.29 GB/s` (`90.50%`), `bw16` `67.06 GB/s` (`4.20%`, `86.90%` Mem), `0` local spill requests | Identical | **PASS** |
| **Arm B1 SQNR & B2 Gauge** | `70` projs (`BW_16^int + SIH-Col(k=4)`: `26.8739 / 28.0403 / 30.0813 dB`); `10/10` MLP FP64 err `4.44e-16..7.11e-14`; `V->O` `GL(128)` / `Diag(256)` / `O(256)` obstructions exact | Identical (except `0.0002 dB` diff in `P2-9`) | **PASS** (`P2-9`, `P2-12`) |
| **Arm B3 WikiText-2 & NVML** | `Qwen3.5` NVFP4 `-63.01%` (`1.947729`), `Gemma-4` INT4 `-83.72%` (`3.237414`), `21/21` NVML `thr=4`; **`arm_b:1141` Sinkhorn dead in B3 (`sih=14/37/0` is `SIH-Col`, NOT Sinkhorn)**; `Ministral-3` (`NVFP4`/`INT4`) & `Gemma-4` (`NVFP4`) `zero_op_gauge` > `baseline_id` | `REPORT:200,211` attributes B3 degradation to `"Sinkhorn degrades W_down"` | **FAIL** (`P1-4`, `P1-7`, `P2-6`, `P2-10`, `P2-14`) |

---

## 3. Verified Findings (`P0: 1 | P1: 10 | P2: 14`)

### `P0` — Critical Receipt & Soundness Defect (`1`)

1. **`P0-1` — Non-receipted compiler-bug localization (`bi=23714`, `[8..11]` thread slice) and missing PTX/SASS artifact for `_triton_bw16_int_cvp_kernel`.**
   - **Evidence:** `BREV_BLACKWELL_PTX_REPORT.md:86` asserts: *"2D `(8,16)` loop-carried `tl.where(better[:, None], ...)` diverged on a 4-element `[8..11]` thread slice (`bi=23714`), emitting an illegal non-`BW_16^int` vector!"*. Searching the entire `$HOME/Projects/expedition/studies/brev_blackwell_ptx/` tree for `23714`, `bi=`, or `[8..11]` yields **zero** hits. In `remote/arm_a_blackwell_kernels.py:1094-1112`, the diagnostic computes only the aggregate scalar `bw16_triton_member_rate` (`0.999969` = `32,767/32,768` groups at `arm_a_blackwell_kernels_receipt.json:1039`), never records a failing group index, failing 16D vector, thread-slice dump, or control ablation (`num_warps=1` / `BLOCK_G=1`), and never passes `_triton_bw16_int_cvp_kernel` to `audit_triton_compiled_kernel` (`:1121-1128`), leaving **zero PTX/SASS receipts** for the allegedly miscompiled Triton kernel.
   - **Impact:** Headline Achievement #2 (`REPORT:33`) and the Tier-3/4 research motivation (`REPORT:69`) assert specific hardware-forensic localization values (`bi=23714`, `[8..11]`) that exist in no raw artifact. (While the scalar rate `0.999969` is genuinely receipted and Triton `3.6.0` warp-level codegen on `(8,16)` is a plausible hypothesis, the specific localization is unverified and unreceipted.)
   - **Remediation:** Either capture and archive the failing group index, exact 16D output vector, `_triton_bw16_int_cvp_kernel` PTX/SASS dumps, and a minimal isolation ablation on Blackwell `sm_120`, OR strip the unreceipted `bi=23714` / `[8..11]` localization claim and report strictly the receipted `0.999969` (`32,767/32,768`) parity failure.

---

### `P1` — Blocking Verification, Provenance, Methodology, & Gate Gaps (`10`)

1. **`P1-1` — `G1_blackwell_sm120_silicon_and_budget` verifies no silicon, no teardown, and no environment receipts.**
   - **Evidence:** `verify_blackwell_study.py:226-233` reads only three epoch integers (`brev_provision_start.txt`, `brev_delete_start.txt`, `brev_delete_done.txt`), and `:445` emits a hardcoded string literal `"aws g7e.2xlarge (NVIDIA RTX PRO 6000 Blackwell Server Edition, 97887 MiB, sm_120)"`. The verifier never opens `results/gpu_summary.csv`, `results/nvidia_smi_q.txt`, `brev_ls_post_delete_zero.txt`, `results/start_utc.txt`, `results/end_utc.txt`, or tool version receipts. `test_blackwell_study.py:135-138, 173-174` confirms a copied directory lacking `brev_ls_post_delete_zero.txt` passes all 7 gates.
   - **Remediation:** Parse and assert `gpu_summary.csv` (`compute_cap == 12.0`, `97887 MiB`, `600.00 W`), `nvidia_smi_q.txt`, `brev_ls_post_delete_zero.txt` (`No instances in org aska` / `null`), and `start_utc`/`end_utc` consistency inside `G1`.

2. **`P1-2` — `SHA256SUMS` (`61` pinned files) is never verified by `verify_blackwell_study.py`.**
   - **Evidence:** `verify_blackwell_study.py:236, 509-516` hashes only `6` JSON/PTX files (plus `8` NCU CSVs and `7` SASS files), never opening `SHA256SUMS`. Thus `55` of `61` entries (`remote/*.py`, `run_all_blackwell.sh`, `test_blackwell_study.py`, `verify_blackwell_study.py`, `brev_ls_post_delete_zero.txt`, `gpu_summary.csv`, `nvidia_smi_q.txt`, `*.ptx`, `*.cu`) are unchecked by `verify_blackwell_study.py` despite `REPORT:227` citing `61/61 OK`.
   - **Remediation:** Read `SHA256SUMS` in `verify_study()`, verify every entry's SHA-256 against disk (excluding self), and fail closed on any missing/mismatched entry.

3. **`P1-3` — `ptxas -v` failed (`ptxas_rc = 255`) on ALL `5/5` Triton kernel audits; register/spill provenance misreported.**
   - **Evidence:** `results/arm_a2_kernels/arm_a_blackwell_kernels_receipt.json:1258, 1278, 1298, 1318, 1338` all record **`"ptxas_rc": 255`** (`dstar_had163_bf16`, `dstar_had163_f32`, `dstar_u64_bf16`, `dstar_u64_f32`, `nvfp4_g16`); only `bw16_int_cuda` (`:1241`) has `"ptxas_rc": 0`. Triton emits `.target sm_120a` (`dstar_u64_bf16_sm_120.ptx:6`), whereas `remote/arm_a_blackwell_kernels.py:694-695` runs `ptxas -arch=sm_120 -v ...` with `check=False`, ignores `returncode=255`, falls back at `:703` to Triton's own cubin for `cuobjdump`, and falls back at `:727-730` to `compiled.n_regs` (`ptxas_registers == triton_n_regs`: `72/72`, `83/83`, `86/86`, `84/84`, `21/21`) with `0` default stack/spill bytes. `BREV_BLACKWELL_PTX_REPORT.md:79-85` omits the `ptxas_rc=255` failure entirely.
   - **Remediation:** Target `-arch=sm_120a` when `.target sm_120a` is emitted, enforce `ptxas_rc == 0` in `verify_blackwell_study.py`, or accurately label Triton's `compiled.n_regs` / `cubin` provenance.

4. **`P1-4` — Part B3 `full_stack_sih_col_sinkhorn` NEVER runs Power-Sinkhorn (`arm_b:1141` dead code), falsifying the report's `"Sinkhorn degrades W_down"` causal explanation and confounding `bw16_g16__full_stack_bw16`.**
   - **Evidence:** In `remote/arm_b_real_31b_32b_quant.py`, `use_sih_sink` (`:1082`) is never referenced in `(A)` or `(B)`. At `:1141`, `if arm_name == "sinkhorn_up_only_ablation":` is dead code because `sinkhorn_up_only_ablation` is absent from `arm_schedule` (`:1219-1233`). Therefore Part B3 `full_stack_sih_col_sinkhorn` executes the `else:` `D*_down` bilinear folding path (`:1148-1151`), and `(C)` (`:1181-1185`) applies `quantize_weight_with_sih_col(..., k_col=4)` on `sih=14` (`Ministral-3`), `sih=37` (`Qwen3.5`), and `sih=0` (`Gemma-4`) non-MLP-down projections (since `down_proj` and `up_proj` are already skipped at `:1164`). Consequently:
     - `BREV_BLACKWELL_PTX_REPORT.md:200, 211` (*"sih=14/37 — Sinkhorn degrades W_down"*, *"full_stack_sih_col_sinkhorn proves empirically that W_up-only Power-Sinkhorn folding should not be applied to W_down"*) misattributes a `SIH-Col(k=4)` regression to Sinkhorn on `W_down`. (Part B2 `:820-831` *did* test `W_up`-only Sinkhorn on 10 MLP blocks, which really degraded `W_down` SQNR.)
     - `bw16_g16__full_stack_bw16` (`:1082, 1181`) ALSO inherits `SIH-Col(k=4)` (`sih=14` on `Ministral-3`, `sih=37` on `Qwen3.5`), confounding `BW_16^int` in Part B3 without an unconfounded `bw16_g16__d_star_u64_zero_op_gauge` baseline (`bw16_g16` appears worse than `nvfp4_g16__baseline_id` on all 3 models).
   - **Remediation:** Rename Part B3 `full_stack_sih_col_sinkhorn` to `full_stack_sih_col_dstar_bilinear`, remove the false Part B3 `"Sinkhorn degrades W_down"` causal claim, isolate why `SIH-Col(k=4)` hurt Part B3 NLL despite raising B1 SQNR, and add a clean `bw16_g16__d_star_u64_zero_op_gauge` arm without `SIH-Col`.

5. **`P1-5` — Arm A2 FP32 baseline (`unfused_gsr64_f32`) includes an avoidable per-call `.to(torch.float32)` allocation/cast and undercounts `rw_bytes_a` (`14` vs `22` B/elem).**
   - **Evidence:** `remote/arm_a_blackwell_kernels.py:1171` executes `torch.mul(x_b.to(torch.float32), d_f, out=tmp_f)` inside the timed closure, allocating and writing a fresh `(m, k)` FP32 tensor every call (`2 B` read + `4 B` write = `6 B/el`) before `torch.mul` (`8 B/el`) and `torch.matmul` (`8 B/el`), totaling **`22 B/el`** rather than `rw_bytes_a = n_el * 14` (`:1191`). On `2048x14336`, `unfused_tm_ms = 0.44975 ms` implies **`1,436.18 GB/s`** (`~90%` of GDDR7 roofline) at `22 B/el` vs the reported `913.93 GB/s`.
   - **Remediation:** Benchmark `torch.mul`/`matmul` from pre-cast FP32 inputs (or fuse/preallocate cast cleanly), charge `22 B/el` if the BF16->FP32 cast step is timed, and disclose the cast traffic behind the `3.58x` headline.

6. **`P1-6` — `bf16_dstar_had163_vs_block16` compares two different orthogonal transforms (`walsh16_t_bf16` vs `h16_t_bf16`).**
   - **Evidence:** `remote/arm_a_blackwell_kernels.py:1158-1168` passes `walsh16_t_bf16` (`build_walsh_np(16)`, `:1038, 1048`) to `unfused_h16_bf16`, whereas `fused_h16_bf16` passes `h16_t_bf16` (`build_had163_np()`, `:1034, 1042`). `BREV_BLACKWELL_PTX_REPORT.md:99` omits that the baseline and fused kernels use different 16x16 matrices.
   - **Remediation:** Pass `h16_t_bf16` to `unfused_h16_bf16` (matching operator), or relabel `bf16_dstar_had163_vs_block16` explicitly as cross-transform.

7. **`P1-7` — `G7_3family_real_wikitext2_and_r5_controls` fails to gate headline NLL improvements, `INT4` B1 ordering, or Part B3 regression rows.**
   - **Evidence:** `verify_blackwell_study.py:341-405` extracts `b1_i4` (`:343`) and echoes it (`:414-415`) without any inequality check, and in Part B3 checks only `bf16["ppl"] < 40.0`, `r5_wrong_inv`, `r5_shuffled_cal`, `exp(mean_nll)`, and NVML. It never verifies `zero_op_gauge < baseline_id` or `nll_loss_cut_pct > 0` (`:486-495`), nor checks `full_stack_bw16` or `s14_u64` — silently passing even when `d_star_u64_zero_op_gauge` is worse than `baseline_id` on `Ministral-3` (`NVFP4`: `2.081749 > 2.078177`; `INT4`: `2.092727 > 2.088854`) and `Gemma-4` (`NVFP4`: `3.267646 > 3.244190`), and when `bw16_g16__full_stack_bw16` is worse than `nvfp4_g16__baseline_id` on all `3/3` models.
   - **Remediation:** Gate `INT4` B1 ordering (`D*+U_64 > S14+U_64 > Id`), gate positivity on headlined NLL cuts (`> 0`), and explicitly check and report architecture-conditional Part B3 pass/regression criteria in `STAGE1_VERDICT.json`.

8. **`P1-8` — Arm A2 `quant_benchmarks` bypass Thue-Morse moment checks, speedup rederivation, and throttle counting in `verify_blackwell_study.py`.**
   - **Evidence:** `verify_blackwell_study.py:297-301` invokes only `verify_nvml_record` for the `3` `quant_benchmarks` (`6` NVML streams), skipping `verify_thue_morse_moments(qrec["schedule"])`, slot-median `speedup_x` rederivation (`34.3239x`, `21.6735x`, `17.5695x` are echoed unchecked at `:462-463`), and `nvml_a2_thr_nonzero` accumulation (`:288-291`). (Independent check confirmed all 3 `speedup_x` values and `throttle_mask_or = 0` on disk, but the verifier gate skips them.)
   - **Remediation:** Run `verify_thue_morse_moments`, slot-median `speedup_x` rederivation (`<= 5e-4`), and throttle-mask accounting across all `quant_benchmarks`.

9. **`P1-9` — Local Lean `4.36.0` verification claims (`24/24` theorems, `{propext, Quot.sound}`, `leanchecker --fresh RC=0`) have zero archived receipts in `studies/brev_blackwell_ptx/`.**
   - **Evidence:** `BREV_BLACKWELL_PTX_REPORT.md:44-48` reports `lake build` (`RC=0`), `leanchecker --fresh HoloEmit` (`RC=0`), and `AxiomAudit.lean` (`24/24` in `{propext, Quot.sound}`), yet `studies/brev_blackwell_ptx/` contains no `.lean` file, `lake build` log, `leanchecker` log, or `AxiomAudit` output. `verify_blackwell_study.py:124-140` re-implements the same Python bitwise spec as `holoemit_blackwell_harness.py:40-77` rather than anchoring to a Lean receipt.
   - **Remediation:** Archive the pinned `holoemit@e0e843e3a118` commit/build/leanchecker/axiom-audit receipt inside `studies/brev_blackwell_ptx/` (and `SHA256SUMS`), or qualify §2.1 explicitly as an external repo cross-reference.

10. **`P1-10` — Executive Summary (`REPORT:32`) misattributes vectorized `65,536`-word (`196,608` evals) exhaustive parity to unmodified Lean PTX.**
    - **Evidence:** `BREV_BLACKWELL_PTX_REPORT.md:32` states: *"Unmodified `holoemit@e0e843e3a118` Lean-emitted PTX ... assembled cleanly for `sm_120` ... and executed with `0` mismatches across all `65,536` 16-bit inputs (`196,608` total evaluations)"*. In `remote/holoemit_blackwell_harness.py:415, 512`, unmodified PTX ran only on `1,024` head/tail words (`3,072` evaluations), whereas `65,536` words (`196,608` evals) ran on the derived `holoemit_vec_sm_120.ptx` wrapper (`:433-460`, properly distinguished at `REPORT:56-57`).
    - **Remediation:** Correct `REPORT:32` to distinguish `1,024` words (`3,072` evals) on unmodified PTX from `65,536` words (`196,608` evals) on exact-body vectorized PTX.

---

### `P2` — Minor Hardening, Precision, & Disclosure Findings (`14`)

1. **`P2-1` — Arm A2 temperature range misstated:** `REPORT:91` states `45–51 C`; `arm_a_blackwell_kernels_receipt.json` `peak_temp_c` spans `37.0–51.0 C` (`37.0 C` / `38.0 C` at `2048x5120 bf16_dstar_u64_vs_gsr64`).
2. **`P2-2` — `"CUDA-event"` timing claim inaccurate:** `REPORT:60` says `"CUDA-event median repeat timings"`, whereas `holoemit_blackwell_harness.py:485-488` uses host `time.perf_counter()` + `drv.sync()` (zero `cuEvent*` calls).
3. **`P2-3` — `1`-ULP geomean rounding discrepancy (`3.5807x` vs `3.5806`):** `REPORT:33, 100` (`3.5807x`, matching `arm_a_blackwell_kernels_receipt.json:1361` from per-shape `speedup_x` -> `3.580652`) differs from `STAGE1_VERDICT.json:339` (`3.5806`, recomputed from rounded `slot_median_ms` -> `3.580640`), masked by `5e-4` tolerance at `verify_blackwell_study.py:293`.
4. **`P2-4` — Hardcoded throttle literal & non-bitmask count:** `verify_blackwell_study.py:478` hardcodes `"hw_or_thermal_throttles": 0` (actual check lives in `verify_nvml_record:208`), and `:288-291` counts `throttle_mask_or != 0` under `"arm_a2_sw_power_cap_records"` instead of `(throttle_mask_or & 4) != 0`.
5. **`P2-5` — Algebraic tautology in `verify_nvml_record`:** `verify_blackwell_study.py:216-218` checks `e_j ≈ avg_w * wall_s` and `tok_per_j ≈ total_tok / e_j`, repeating the exact formulas computed at `arm_a_blackwell_kernels.py:560, 579`; additionally validate `sample_count >= 35`, `energy_j_per_tok`, and `wall_s` consistency.
6. **`P2-6` — Arm B3 NVML window pads short evals with repeated first-batch passes:** `arm_b_real_31b_32b_quant.py:405-412` loops `test_chunks[:batch_size]` until `2.15 s` and sums padded tokens into `nvml.total_tokens`. On `Ministral-3-14B` `bf16_reference`, `n_tokens = 16,352` (`16` real batches) vs `nvml.total_tokens = 27,594` (`27` steps = `40.7%` padding), mixed silently on the same row as clean `tok/s` at `REPORT:195`.
7. **`P2-7` — `"3,072 stratified words"` misnomer:** `holoemit_blackwell_harness.py:415` tests `1,024` contiguous head/tail words (`0..511`, `65024..65535`) x `3` kernels (`3,072` evals), skipping `512..65023`.
8. **`P2-8` — `"Pure pass fusion"` precision mismatch:** `unfused_sameop_u64_bf16` (`arm_a_blackwell_kernels.py:1136, 1150`) passes BF16 `d_b`, whereas `fused_u64_bf16` (`:1155`) uses FP32 `d_f`, so `bf16_dstar_u64_vs_unfused_u64` (`1.7365x`) differs numerically in scale precision.
9. **`P2-9` — `"0.0001 dB"` overstatement:** `REPORT:183` claims `d_star_u64_plus_gfb_zero_down_scale` matches `d_star_u64_r05` `"to 0.0001 dB"`, whereas `Gemma-4` `L2` (`29.7654` vs `29.7656`) and `L57` (`28.4754` vs `28.4756`) differ by `0.0002 dB`.
10. **`P2-10` — Unreceipted `BF16 PPL = 6,375` & `R5` attribution:** `REPORT:191` cites unframed `Gemma-4-31B-it` `BF16 PPL = 6,375` with zero archived receipt, and attributes detection to `R5_SHUFFLED_CAL_NOT_WORSE` (`arm_b:1256` checks `r5_shuffled_cal > d_star_u64`, not chat framing).
11. **`P2-11` — Minor environment/billing provenance gaps:** `REPORT:14` claims `nvdisasm` without `results/cuda_tools.txt` recording it; `$4.035744/hr` (`verify:28`) and instance ID `sc2tmycj0` (`REPORT:21`) lack an archived Brev describe/billing receipt; `results/start_utc.txt` (`22:36:45Z`) is captured before `apt-get`/`uv` setup (`run_all_blackwell.sh:21-46`), so `2,380 s` includes setup time.
12. **`P2-12` — Undisclosed Arm B scope limits:** Part B2 FP64 equivalence checks use `16`-row subsets (`arm_b:785, 915`); Part B3 `"ALL-LAYER"` quantizes decoder-layer `self_attn`/`linear_attn`/`mlp` linears (`discover_layer_linears`) while leaving `embed_tokens`, `lm_head`, norms, and non-decoder modules in BF16; B2 `sig_v` uses 16 synthetic prompts post-`v_norm`/post-`gate` (`arm_b:874-880`) whereas B3 `v_out_sq_mean` hooks raw `v_proj` outputs (`arm_b:1030-1033`) on WikiText-2.
13. **`P2-13` — Thin verifier test/mutation coverage:** `test_blackwell_study.py` exercises `4` tamper mutations (`test_07`) and no negative mutations for `gpu_summary.csv`, `brev_ls_post_delete_zero.txt`, `SHA256SUMS`, `quant_benchmarks`, `ptxas_rc`, `lean_body_sha256`, or B3 gauge improvement; `aletheia mutate` `32/32` covers `25` helper/guard lines while `g1_ok..g7_checks_ok` (`L233..441`) emit zero AST mutants because they are compound boolean assignments rather than `require_ok` calls.
14. **`P2-14` — Report completeness & table omissions:** (a) `BREV_BLACKWELL_PTX_REPORT.md` is not in `SHA256SUMS` (`61` entries vs `62` study files); (b) `int4_g64__full_stack_sih_col_sinkhorn` (`2.111340` / `2.005774` / `3.237414`) is omitted from §5.3 despite existing in all 3 receipts; (c) `Qwen3.5` `nvfp4_g16__s14_u64` and `nvfp4_g16__d_star_u64` tie identically at `1.947752` NLL / `7.0129` PPL (`0.009496` delta) without explanation; (d) §1.2 omits that `Ministral-3` (`NVFP4`, `INT4`) and `Gemma-4` (`NVFP4`) `zero_op_gauge` score worse than `baseline_id` and `bw16_g16__full_stack_bw16` trails `nvfp4_g16__baseline_id` on all 3 models.

---

## 4. R1 Closure Exit Criteria

Before promoting `EXP-BREV-BLACKWELL-PTX` (`R2` cross-architecture audit):
1. Close **`P0-1`** (either archive failing index/vector + `_triton_bw16_int_cvp_kernel` PTX/SASS + isolation run, or retract `bi=23714`/`[8..11]` and retain strictly the receipted `0.999969` failure rate).
2. Close **`P1-1..P1-10`** (`G1` silicon/teardown/UTC gates, full `SHA256SUMS` verification, `ptxas_rc=0` / `-arch=sm_120a` or honest provenance disclosure, Part B3 `SIH-Col` attribution fix + clean `bw16_g16__d_star_u64_zero_op_gauge` baseline if re-run or honest scope/naming fix if offline, FP32 baseline cast & `rw_bytes` fix/disclosure, `had163` vs `walsh16` baseline fix/disclosure, `G7` & `quant_benchmarks` gating, Lean receipt archive or explicit cross-ref qualification, and §1.2 unmodified-vs-vec parity fix).
3. Close **`P2-1..P2-14`** (including breaking `g1_ok..g7_checks_ok` into `require_ok(...)` assertions so `aletheia mutate` covers all 7 kill gates).
4. Re-verify `3x -I -B`, `aletheia mutate 100%`, `aletheia audit-check 0`, `sha256sum -c`, `BREV_INSTANCES=0`, and pass blinded cross-architecture `R2` audit (`0` Claude, `$0` extra GPU unless explicitly approved).
