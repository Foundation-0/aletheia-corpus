I have completed the audit. All 63 files inspected; every headline number traced to raw receipts.

---

# VERDICT: FAIL
# SEVERITY_SUMMARY: P0: 1 | P1: 10 | P2: 14

**Rationale.** The quantitative core largely reproduces: cost arithmetic, all 8 NCU captures, all 4 Thue‑Morse geomeans, all 70 B1 SQNR rows, all B2 gauge errors, and both headline NLL cuts recompute exactly from disk. But the headline "live compiler bug catch" is supported by a **fabricated diagnostic** that exists in no artifact, the B3 "Sinkhorn degrades `W_down`" conclusion is drawn from an arm that **never runs Sinkhorn**, `ptxas` **failed (rc=255) on all 5 Triton audits** while the report claims a ptxas audit, and G1/G7 leave the silicon, teardown, hash manifest, and headline NLL improvements **entirely ungated**.

---

## Verification Ledger

| Area | Raw receipt / code evidence | Report / verdict value | Status |
|---|---|---|---|
| Cost & wall clock | `brev_provision_start.txt:1` `1796336344`; `brev_delete_start.txt:1` `1796339815`; `brev_delete_done.txt:1` `1796339832` → 3471 s / 3488 s; ×4.035744/3600 = **3.891130 / 3.910188** | `$3.8911` / `$3.9102`, cap `$12.00` | **PASS** |
| Workload window | `results/start_utc.txt:1` `22:36:45Z`; `end_utc.txt:1` `23:16:25Z` → 2380 s | `2,380 s` | PASS (label caveat P2‑11) |
| GPU ground truth | `gpu_summary.csv:2` `12.0`, `97887 MiB`, `595.112.07`, `600.00 W`; `nvidia_smi_q.txt:10,12,112,198` | RTX PRO 6000 Blackwell Server Ed., sm_120, 600 W | PASS (values) / **FAIL** (G1 never reads them) |
| Teardown | `brev_ls_post_delete_zero.txt:6` `BREV_INSTANCES=0` | `BREV_INSTANCES=0` | PASS (value) / **FAIL** (ungated) |
| A1 registers / spills | `holoemit_blackwell_receipt.json` entries `8/8/10`, vec `12/14/12`, all spills 0 | same | **PASS** |
| A1 SASS (independently recounted) | `holoemit_unmodified_sm_120.sass.txt` LOP3.LUT=21, ULOP3.LUT=9, POPC=6, UPOPC=4, LDL/STL=0 | `21/9`, `6/4`, `0/0`, 120 insns | **PASS** |
| A1 Lean-body preservation | `holoemit_vec_sm_120.ptx:167-247` byte-identical to `kernels/holoemit.ptx:135-206` (all 3 bodies) | "byte-for-byte" | PASS (value) / **FAIL** (ungated) |
| A1 exhaustive parity | receipt `exhaustive_65536_total_evals 196608`, `mismatches 0`, `fnv efff5bc400f37d25` | same | **PASS** |
| A1 **unmodified** coverage | receipt `unmodified_stratified_words_tested: 3072`; harness `test_words = range(512)+range(65024,65536)` = **1024 words × 3** | report:32 "all `65,536` … `196,608`" | **FAIL** (P1‑10) |
| A1 "CUDA-event" timing | harness uses `time.perf_counter()`+`drv.sync()`; **no `cuEvent*` anywhere** | report:60 "CUDA-event median" | **FAIL** (P2‑2) |
| A3 NCU (all 8 CSVs) | 1460.47/1447.24/1428.64 GB/s @ 91.62/90.76/89.55%; nvfp4 1463.94 @ 91.73%, 606.752 µs, 21 regs; bw16 67.06 @ 4.20%, 96 regs; dstar 1212.48/1257.39/1444.29 | identical to verdict G4 | **PASS** |
| A2 speedups / tok/J | receipt `bw16_int_2048x5120.speedup_x 34.3239`, `nvfp4…21.6735`; tok/J 8816.074/234.721=**37.5598**, 36330.884/1803.806=**20.1412** | `34.3239x`, `37.560x`, `20.14x` | **PASS** (values) / **FAIL** (not rederived, P1‑8) |
| A2 geomeans | recomputed from slot medians: 1.9278 / 1.7365 / 1.5326 / **3.5806** | report `3.5807`, verdict `3.5806` | **FAIL** (P2‑3) |
| A2 ptxas audit | receipt `ptxas_rc: 255` at lines **1258, 1278, 1298, 1318, 1338**; PTX `.target sm_120a` vs `-arch=sm_120` | report §3.1 "ptxas … 0 spill" | **FAIL** (P1‑3) |
| A2 NVML 38/38 | all `throttle_mask_or: 0` (incl. 6 quant records), 43–44 samples, wall ≥2.15 s | `38/38`, `throttle=0` | **PASS** |
| A2 temperature | receipt `peak_temp_c` **37.0** (line 354), **38.0** (line 333) … 51.0 | report:91 "`45–51 C`" | **FAIL** (P2‑1) |
| A2 compiler-bug localization | grep `23714` across all 63 files → **only** `BREV_BLACKWELL_PTX_REPORT.md:86` | "4-element [8..11] slice (bi=23714)" | **FAIL** (P0‑1) |
| B1 SQNR (70 projs) | Ministral 26.8739 / Qwen 28.0403 / Gemma 30.0813 (BW16 k4); all 27 summary rows match | identical | **PASS** |
| B2 gauge f64 | max 7.105427e‑14 (Gemma L2), min 4.440892e‑16; 10/10 blocks | `4.44e-16..7.11e-14` | **PASS** |
| B2 V→O 3-way | Qwen O_err 14.07/17.61/71.17, GL SQNR 4.69/1.32/−5.36; Gemma Diag_err 134.748/48.279, O_err 0.125/0.039 | identical | **PASS** |
| B3 −63.01% | Qwen (1.947729−1.938256)/(1.963864−1.938256) → **63.0076%** | `−63.01%` | **PASS** (value) / **FAIL** (ungated) |
| B3 −83.72% | Gemma (3.237414−3.234186)/(3.254015−3.234186) → **83.7209%** | `−83.72%` | **PASS** (value) / **FAIL** (ungated) |
| B3 non-headlined rows | Ministral zero_op **2.081749 > id 2.078177**; Gemma nvfp4 zero_op **3.267646 > id 3.244190**, d_star **3.300145** | disclosed in §5.3 table only | PASS (disclosed) / P2‑14 |
| B3 NVML 21/21 | all `throttle_mask_or: 4`; 7 records/model × 3 | `21/21 thr=4` | **PASS** |
| B3 NVML token accounting | Ministral `n_tokens 16352` vs `nvml.total_tokens 27594`, `steps 27` (16 real) | undisclosed | **FAIL** (P2‑6) |
| B3 Sinkhorn attribution | `arm_b:1141` branch unreachable; `1148` `L_g = 1.0/d_down_opt`; `1219-1233` schedule omits it | report:184,200 "Sinkhorn degrades `W_down`" | **FAIL** (P1‑4) |
| SHA256SUMS | 61 entries; verifier hashes only 6 files + PTX constant | report:227 "`61/61 OK`" | **FAIL** (P1‑2) |
| Lean / formal proofs | **no** `.lean`, lake log, leanchecker or AxiomAudit artifact in snapshot | report:47 `24/24`, `{propext, Quot.sound}` | **FAIL** (P1‑9) |

---

## Findings

### P0

**P0‑1 — Fabricated compiler-bug localization presented as measured evidence.**
`BREV_BLACKWELL_PTX_REPORT.md:86`: *"diverged on a 4-element `[8..11]` thread slice (`bi=23714`)"*.
A grep for `23714|bi=|warp_slice|thread_slice` across all 63 files returns **exactly one hit — that report line**. The producing code (`remote/arm_a_blackwell_kernels.py:1097-1112`) computes only a scalar: `bw16_triton_member_rate = float(valid_tri.float().mean())`. No receipt field, no per-vector index, no thread-slice dump exists. `_triton_bw16_int_cvp_kernel` is never passed to `audit_triton_compiled_kernel`, so there is **no PTX/SASS artifact for the allegedly buggy kernel** either.
*Impact:* headline achievement #2 (report:33) and the Tier‑3/4 research motivation (report:69) rest on an invented observation. The rate `0.999969` is real; its mechanism and localization are not evidenced.
*Fix:* delete the `bi=23714`/`[8..11]` claim, or produce the actual failing-vector index, the kernel's PTX/SASS, and an isolation experiment (`num_warps=1`, `BLOCK_G=1`, cross-arch/cross-Triton-version control). Gate the bug claim on those artifacts.

### P1

**P1‑1 — G1 `blackwell_sm120_silicon_and_budget` verifies no silicon, no teardown, no environment.**
`verify_blackwell_study.py:226-233` reads only the three `brev_*.txt` epoch integers; `g1_ok = (t_start < t_del <= t_done) and (usd_to_done <= 12.0) and (wall_to_done_s <= 9000)`. The `sku` at `:445` is a **hardcoded string literal**. Grep confirms the verifier never references `gpu_summary`, `nvidia_smi_q`, `brev_ls`, `start_utc`, `end_utc`, or any tool-version file.
*Proof:* `test_blackwell_study.py:150-155` copies only `kernels/`, `results/`, and 3 brev files; the clean copy passes at `:174-176` — so `brev_ls_post_delete_zero.txt` and `brev_provision_ready.txt` are provably unread.
*Fix:* parse `gpu_summary.csv` (compute_cap==12.0, memory==97887 MiB, power==600 W), assert `BREV_INSTANCES=0` in `brev_ls_post_delete_zero.txt:6`, cross-check `start_utc/end_utc` against the epoch window, and pin tool versions.

**P1‑2 — `SHA256SUMS` is never verified.**
Report:227 claims *"61/61 OK"*. `verify_blackwell_study.py:504-511` hashes 6 files and compares `holoemit.ptx` to a hardcoded constant; the manifest is never opened. 55 of 61 pinned files are unchecked.
*Fix:* read `SHA256SUMS`, recompute every listed digest, fail on any mismatch/missing/extra file.

**P1‑3 — `ptxas` failed (rc=255) on all 5 Triton audits; register/spill provenance misreported.**
Receipt `ptxas_rc: 255` at lines **1258, 1278, 1298, 1318, 1338** (only `bw16_int_cuda` at :1241 is `0`). Cause: Triton emits `.version 8.8 / .target sm_120a` (`dstar_u64_bf16_sm_120.ptx:5-6`) but `arm_a_blackwell_kernels.py:694` invokes `ptxas -arch=sm_120` with `check=False`. `:703` then falls back to Triton's own cubin and `:727` falls back to `compiled.n_regs` — confirmed by `ptxas_registers == triton_n_regs` for all five (72/72, 83/83, 86/86, 84/84, 21/21).
*Impact:* report §3.1 (lines 81‑87) and the module docstring (`arm_a:5`) claim a *"Native Blackwell ptxas -v … audit (regs, 0 spill)"*. Those numbers are Triton self-reports. The failure is invisible in report and verdict and ungated.
*Fix:* use `-arch=sm_120a`, `check=True`, gate `ptxas_rc == 0`, and label the fallback provenance explicitly.

**P1‑4 — B3 `full_stack_sih_col_sinkhorn` never applies Sinkhorn; the report's causal conclusion is unsupported.**
`arm_b_real_31b_32b_quant.py:1141` (`if arm_name == "sinkhorn_up_only_ablation"`) is **dead code** — that arm is absent from `arm_schedule` (`:1219-1233`). All scheduled arms take `:1148` `L_g = 1.0 / d_down_opt` (D\* bilinear). `use_sih_sink` (`:1082`) is assigned and never read.
Yet report:200 annotates the B3 rows *"Sinkhorn degrades `W_down`"* and report:184 claims the B2 finding *"directly explain[s] why … `d_star_u64_zero_op_gauge` dominates `full_stack_sih_col_sinkhorn` in Part B3"*. The B3 degradation is caused by SIH‑Col(k=4) (`sih=14/37/0`), not Sinkhorn. (The B2 negative result at report:184 *is* genuine — `full_stack_sih_col_sinkhorn_gfb_sqnr_db` really uses `L_sink`/`R_sink`.)
*Fix:* rename the B3 arm to `full_stack_sih_col_dstar_bilinear`, remove the Sinkhorn attribution from §5.3, and either schedule `sinkhorn_up_only_ablation` or drop the dead branch.

**P1‑5 — FP32 baseline is a strawman; the `3.58x` headline is inflated by an avoidable full-tensor cast.**
`arm_a_blackwell_kernels.py:1171`: `torch.mul(x_b.to(torch.float32), d_f, out=tmp_f)` allocates a fresh (m,k) FP32 tensor **every call**. The fused kernel reads BF16 and converts in-register. Actual baseline traffic is 22 B/el (cast 6 + mul 8 + matmul 8), but `:1191` charges `rw_bytes_a = n_el * 14`, omitting the matmul's 8 B/el. At 2048×14336 the baseline's true rate is ~1436 GB/s (≈90% of the 1594 GB/s roofline) vs the reported 913.93 GB/s — i.e. the baseline is already near roofline and the "speedup" is mostly avoided traffic.
*Fix:* compare FP32-from-FP32 (or fold the cast into the mul), correct `rw_bytes_a` to 22, and disclose the cast in §3.2.

**P1‑6 — `bf16_dstar_had163_vs_block16` compares two different matrices.**
Baseline `unfused_h16_bf16` (`:1158-1163`) passes `walsh16_t_bf16` (Walsh‑16, built at `:1048`); the fused `fused_h16_bf16` (`:1154-1157`) passes `h16_t_bf16` (Had.16.3 from `HAD163_ROW_NEG_MASKS`). These are distinct orthogonal transforms. The `1.5326x` geomean is therefore not a same-op fusion comparison, and this is undisclosed.
*Fix:* use `h16_t_bf16` in the baseline, or relabel the pair as cross-transform.

**P1‑7 — G7 never gates the headline NLL improvements or INT4/BW16 B1 ordering.**
`verify_blackwell_study.py:343-360` reads `b1_i4` but only checks `b1_nv`/`b1_bw`; `:414-415` merely echoes INT4 values. `:395-404` checks R5 collapse, shuffled-cal, `ppl < 40`, and NVML — but **never requires `zero_op_gauge` to beat `baseline_id` or `d_star_u64`**. `nvfp4_excess_loss_cut_pct` / `int4_excess_loss_cut_pct` are computed and reported without any positivity gate. A regression to −50% would still yield `G7 PASS`.
*Fix:* add `require_ok(cut > 0)` for the two headline combos, gate INT4/BW16 `D* > S14 > Id`, and gate `full_stack_bw16` / `s14_u64` / `d_star_u64` rows.

**P1‑8 — Quantizer benchmarks bypass rederivation, Thue‑Morse, and throttle accounting.**
`verify_blackwell_study.py:297-301` calls only `verify_nvml_record` for the 6 quant streams. Unlike the 16 rotation pairs (`:275-295`), it does **not** rederive `speedup_x` from slot medians, does **not** call `verify_thue_morse_moments`, and does **not** increment `nvml_a2_thr_nonzero`. The headline `34.3239x` / `21.6735x` / `17.5701x` are copied verbatim. (I rederived them manually from `slot_medians_ms` — all correct, and all 6 masks are 0 — but the gate does not.)
*Fix:* extend the rederivation/schedule/throttle loop to `quant_benchmarks`.

**P1‑9 — Formal-verification claims have zero receipts in the snapshot.**
Report:47 claims `lake build RC=0`, `leanchecker --fresh RC=0`, `24/24` theorems in `{propext, Quot.sound}`, `0 sorryAx`. No `.lean` source, build log, leanchecker output, or `AxiomAudit` artifact exists among the 63 files. The FNV "reference" at `verify_blackwell_study.py:60-92` re-implements the *same* Python spec as `holoemit_blackwell_harness.py:63-89`, so the check is self-consistent, not independently grounded in the Lean proof.
*Fix:* archive the Lean source, `lake build`/`leanchecker` logs and axiom dump, or explicitly downgrade §2.1 to an out-of-snapshot reference.

**P1‑10 — Executive summary misattributes exhaustive parity to the unmodified certified PTX.**
Report:32: *"Unmodified … executed with `0` mismatches across all `65,536` 16-bit inputs (`196,608` total evaluations)"*. Receipt: `unmodified_stratified_words_tested: 3072`; harness `test_words = list(range(512)) + list(range(65536-512, 65536))` → **1024 distinct words × 3 kernels**, launched 1-thread-per-word. Exhaustive 65,536 coverage belongs to the **vectorized wrapper** (correctly stated at report:57). Overstates the certified artifact's coverage 64×.
*Fix:* move the exhaustive claim to the vectorized row in §1.2 and state the unmodified coverage as 1,024 words / 3,072 evals.

### P2

**P2‑1 — Temperature range wrong.** Report:91 "`45–51 C`"; receipt `peak_temp_c` = **37.0** (line 354) and **38.0** (line 333). Actual 37–51 C.

**P2‑2 — "CUDA-event" timing is false.** Report:60. Harness uses `time.perf_counter()` + `drv.sync()`; grep for `cuEvent|EventRecord|EventElapsed` returns nothing. Host wall-clock includes launch overhead.

**P2‑3 — Report/verdict geomean disagree.** Report:100 `3.5807x` vs `STAGE1_VERDICT.json → kill_gates.G3.rederived_geomeans.f32_dstar_u64_vs_gsr64 = 3.5806`. True geomean of the receipt's rounded speedups ≈ 3.58065 (rounding boundary); the 5e‑4 tolerance at `verify:283` masks it.

**P2‑4 — Hardcoded / miscounted throttle fields.** `verify:478` `"hw_or_thermal_throttles": 0` is a literal (the real check lives in `verify_nvml_record`). `verify:289-291` counts *any* nonzero mask as "sw_power_cap" rather than testing bit 4.

**P2‑5 — Tautological NVML gates.** `verify:216` checks `e_j ≈ avg_w*wall_s` where `avg_w := e_j/wall_s` (`arm_a:404`); `verify:217-218` checks `tok_per_j ≈ total_tok/e_j`, the identical formula at `arm_a:406`. Both can only fail on rounding, not on physics.

**P2‑6 — Arm B NVML window padded with repeated first-batch inference.** `arm_b:405-410` re-runs `test_chunks[:batch_size]` until 2.15 s and adds those tokens. Ministral `bf16_reference`: `n_tokens 16352` vs `nvml.total_tokens 27594`, `steps 27` vs 16 real batches — **40.7% padding**. Gemma/Qwen have 0%. Report:196 mixes clean `tok/s` with padded `tok/J` in one row, undisclosed.

**P2‑7 — "3,072 stratified words" is a misnomer.** Report:56. It is 1,024 distinct head/tail words × 3 kernels; `range(512)+range(65024,65536)` is a contiguous head/tail slice, not stratified, and skips the middle 64,512 words.

**P2‑8 — "Pure pass fusion" is not numerically identical.** Unfused baselines use BF16 scales `d_b` (`arm_a:1145,1150,1159`) while fused kernels use FP32 `d_f` (`:1140`). The `1.7365x` `vs_unfused_u64` pair therefore compares different functions.

**P2‑9 — "matches … to 0.0001 dB" overstated.** Report:183. Gemma L2 `29.7656` vs `29.7654` and L57 `28.4756` vs `28.4754` → max diff **0.0002 dB**.

**P2‑10 — `BF16 PPL = 6,375` unsubstantiated.** Report:191. Grep finds `6375` only in that line; no unframed run is archived. The attribution to `R5_SHUFFLED_CAL_NOT_WORSE` (which compares shuffled-cal vs `d_star_u64`, not framing) is not mechanistically supported.

**P2‑11 — Unevidenced environment/provenance details.** `nvdisasm` version claimed (report:14) but `cuda_tools.txt` records only ptxas/cuobjdump/ncu. `$4.035744/hr` and instance `sc2tmycj0` (report:17) appear in no artifact — the rate is hardcoded at `verify:24`. `start_utc.txt` is written *before* apt/venv setup (`run_all_blackwell.sh:21-46`), so "2,380 s GPU workload" includes provisioning.

**P2‑12 — Undisclosed scope limits.** B2 FP64 invariance uses 16-row subsets only (`arm_b:785`, `:915`). "ALL-LAYER" quantization excludes embeddings, `lm_head` and final norm (`discover_layer_linears` walks decoder layers only). B2 `sig_v` (synthetic prompts, post-norm/post-gate) differs from B3 `v_out_sq_mean` (WikiText-2, raw `v_proj` output), so the verified gauge is not the applied gauge.

**P2‑13 — Thin negative-control coverage.** 7 tests / 4 tamper mutations (`test:157-171`). No mutation covers G1 hardware, teardown, `SHA256SUMS`, quant throttle masks, gauge-improvement positivity, `lean_body_sha256`, or `ptxas_rc`. Report:218's `32/32 aletheia mutate` has no archived output.

**P2‑14 — Presentation anomalies.** (a) Report itself is absent from `SHA256SUMS` (61 entries; report is the 63rd file). (b) The `int4_g64__full_stack_sih_col_sinkhorn` B3 row is omitted from §5.3 though present in all 3 receipts (Ministral 2.11134, Qwen 2.005774). (c) Qwen `nvfp4_g16__s14_u64` and `nvfp4_g16__d_star_u64` both report `mean_nll 1.947752 / ppl 7.0129 / delta 0.009496` — identical to 6 dp for two nominally different gauges (plausibly `_geomean_norm` absorbing a near-constant `w_rms`, but unexplained). (d) §1.2 headlines only the two positive NLL cuts; Ministral and Gemma NVFP4 zero-op gauges are *worse* than `baseline_id` (disclosed in §5.3, absent from the summary).

---

### Confirmed-sound (no finding)

Cost/spend arithmetic to 4 dp; all 8 NCU CSVs byte-match the verdict; `div.rn.f32` present in `nvfp4_g16_sm_120.ptx:115,138,139` (the `tl.div_rn` fix is real); all 3 Lean bodies verbatim in the vec PTX; `secded_heal`'s `is_ded = (syn!=0) && !p_all` is provably equivalent to the spec's `(p_all==0 && pos!=0)`; `verify_bw16_membership` and `build_rm14_np` are correct (RM(1,4), 32 codewords); `rot64`/`unrot64` and the GL/Diag/O `V→O` gauges cancel exactly; `restore_model_weights_from_disk` runs before every arm and BF16 is measured pre-quantization (no cumulative contamination); Gemma's top-10 outliers are all `down_proj`, correctly explaining `sih=0`; `ABBABAAB` moments are genuinely zero; corpora SHA-256 differ across cal/eval/train/test; `strict_json_loads` rejects duplicate keys, NaN/Inf and CRLF; `require_ok(overall_pass)` makes the verifier fail-closed.

**Note on the compiler-bug hypothesis:** it is *credible* — BW₁₆ membership is structurally guaranteed by `cand = 2·f + cw` (so `cand mod 2 ∈ RM(1,4)` always) plus the parity correction, meaning approximate division alone cannot break it; only a misapplied `is_odd[:,None] & is_max` broadcast or a row-mixed `best_cand` can. But "credible" is not "demonstrated", and P0‑1/P1‑3 stand.

*Audit performed read-only (`glob`, `grep_search`, bounded `read_file` slices ≤450 lines). No files were created or modified.*
