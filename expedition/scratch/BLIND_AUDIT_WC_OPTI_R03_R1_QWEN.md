# Independent Adversarial Audit — Round 03 (`experiments/round_03_nvfp4_multitrack/`)

VERDICT: NEEDS-FIX
COUNTS: P0=0 | P1=7 | P2=8

## Executive Summary

**Mathematical soundness: PASS.** I re-derived every headline figure by hand from the raw arrays in `results.json` (no shell, per rules). All 12 E2E stage×point combos reproduce `median_step_ms`, `mean_step_ms`, `std_step_ms` (sample stdev, n−1), `tokens_per_second_per_gpu = steady_tokens / Σ raw_step_times_s[5:]`, and both speedup ratios; VRAM deltas, loss relative diffs, the 6-decimal P2a/K128 loss identities, 2-pt/3-pt geomeans (`3.0563x`, `1.1653x` raw / `1.1664x` clamped), `k1152` `11.930x`, 24L `9.528/14.281/37.675/57.222x` + cut %, P3 `1.556/1.560x`, all 16 `*-cpu16` rows + geomeans (`1.2252/1.2251/1.3007/1.1542/5.6567x`), and the `$2.6463 + $0.5465 = $3.1928 ≤ $3.50` ledger all check out. Residual mismatches are ≤0.001 knife-edge rounding from 6-decimal/4-decimal stored inputs, inside `verify.py`'s `2e-4` tolerance. **No wrong math, no fabricated numbers, no secrets/home-paths/internal tags** in the bundle or supporting files.

**Scope honesty (N0): PARTIAL.** The big disclosures are accurate and present (EP=1 frozen overlay vs stock `ep_size>=2` gate, REPORT.md:21; P3 BF16 `max|Δlogp|=0.2130` vs FP32-Round02 caveat, REPORT.md:86; CPU16 `$0.0465` sub-cap overage, results.json:40 + honest_scope). But several material scope/verification gaps are **undisclosed**: the row-0/boundary probes run on **8 experts** while the headline claims "ALL 128 Experts"; MXFP8 banks have no dedicated audit entry; NVML `J/step` is a **whole-subprocess-wall** metric (inflated by load/compile and the anomalous `76.381432 s` p2b step-1) presented beside steady-window speedups; prereg kill gates `signals > 1.25%` and `PINNED_CPU_LIMIT <= 1.05` are **never measured**; `cpu_count=32` contradicts the "16-vCPU" label; the B1 `>=1.50x` target is missed (`1.2252x`) and its HALO-`datasets.map` mechanism is replaced by a synthetic direct sweep without acknowledgment; and prereg arms A1/A3/A4-E2E/full-grid/`--repeats 3` are unrun without disclosure. `verify.py` is a **purely positive** checker that copies (rather than re-derives) most kernel/benchmark speedups and contains **no R5/negative-control self-test**, so guard deletion would go undetected. These are P1 verification/scope/reporting gaps, not integrity failures → **NEEDS-FIX**.

*Audit limitation:* upstream `scripts/benchmarks/reference/compare.py` is not vendored in this workspace (glob `**/compare.py` → none); the recording→`results.json` flattening script is also absent. E2E conventions were therefore inferred from `steady_n=20`/`raw_step_times_s[5:]` and confirmed numerically.

---

## P0 — Critical / Integrity / Wrong Math

**None.** All re-derivations match; hygiene scan clean; no fabricated or arithmetically wrong headline value found.

---

## P1 — Significant Verification / Scope / Reporting / Parity Gap

**P1-1. `verify.py` has no fault-injection / negative-control self-test (guard-deletion vulnerable).**
- Evidence: `verify.py:50-217` is entirely positive assertions; the only `raise` paths trigger on bad data, never on a mutated-good fixture. The R5 controls live in the GPU suite (`modal_round3_h200_suite.py:186-216`) and one negative control in `tests/test_opti_r3.py:131-135` (`ep_lazy_loading=False` must raise) — neither is exercised by `verify.py`.
- Impact: Deleting any guard (e.g., the median check at `verify.py:84`, the budget sum at `:120-126`, or a `hard_gates` entry at `:197-201`) still yields `status: PASS`. R5 rigor is asserted by the prereg (§3.7) but not self-tested in the deterministic verifier.
- Fix: Add meta-tests that deep-copy `results.json`, perturb one field per guard (median, tok/s, loss pct, budget, digest, leak, geomean), and assert `verify()` raises; run them under the same `3x -I -B`.

**P1-2. `verify.py` copies headline speedups instead of re-deriving them, and leaves many derived fields unverified.**
- Evidence: `k1152_single_dequant_speedup_x` = `k1["speedup_x"]` (`verify.py:169`), 24L = `l24[...]["speedup_vs_stock_x"]` (`:172-173`), P3 = `q3[...]["speedup_x"]` (`:175-176`) — all tautological copies, never recomputed from `stock_eager_ms/k128_triton_ms` (results.json:1587/1557), `dequant_wall_ms`, or `flat/tree_fwd_bwd_ms`. CPU16 geomeans use stored per-row `speedup_x` (`:139-141`), not `ref_s/opt_s`. `tokens_per_second_per_gpu` is used as-given for ratio checks (`:85,103`) but never re-derived from `raw_step_times_s`. Grep confirms `verify.py` never references `mean_step_ms`, `std_step_ms`, `mean_loss_2_25`, `joules_per_step`, `dequant_cut_pct`, `total_faults`, or `max_inter_layer_tier0_bytes`. `geomean_pinned_1t_primary14_x`/`tokenization_x` (results.json:2303-2304) are absent from `derived_summary`. NVML fields are presence-only (`:94-98`), no arithmetic check.
- Impact: A fabricated `11.930x`/`57.222x`/`1.560x`, a wrong `mean/std`, an inconsistent `tok/s`, or broken NVML arithmetic would pass as long as the copied value matches `derived_summary`. The verifier under-checks the very numbers the REPORT headlines.
- Fix: Re-derive k1152/24L/P3 speedups from raw ms; re-derive `tok/s = steady_tokens/Σsteady`, `mean/std` (sample), `mean_loss_2_25`, per-row cpu16 `ref_s/opt_s`, primary14/tokenization geomeans, NVML `joules/25`, `/3600`, `/tokens`, reciprocal, and `energy/wall`; assert `total_faults==caught_count==6` and `max_inter_layer_tier0_bytes==0`.

**P1-3. Row-0 audit scope overclaim (8 vs 128 experts) + MXFP8 audit coverage gap.**
- Evidence: `modal_round3_h200_suite.py:151-152` — "Audit first 8 experts … `n_exp: int = 8`"; `audit_nvfp4_bank_row0` probes `bank.data[:8]`, so `row0_ref_max_abs`/`boundary_tile_max_abs`/`passed` are **8-expert** metrics. Only `full_bit_exact = torch.equal(w_stock, w_k128)` (`:164`) is 128-wide. REPORT.md:64 headline: "Δ=0.0 BIT-EXACT on **ALL 128 Experts**" cites the 8-expert `row0_ref_max_abs=0.0`/`boundary_tile_max_abs=0.0` alongside `full_128e_bit_exact=true`. All three `row0_audits` and `k1152_single_dequant` are `quant_format:"nvfp4"` (results.json:1658/1677/1696/1580), yet `real_bank_format_counts` shows 8 MXFP8 banks (`dn:mxfp8:K1152:4`, `gu:mxfp8:K2304:4`, results.json:1643/1645) with **no** row-0/boundary or single-dequant parity entry.
- Impact: The "ALL 128 Experts" row-0/boundary claim is broader than the evidence (probes = 8 experts; 128-wide only for the separate `torch.equal`). MXFP8 K=1152 cure is exercised in the 24L lifecycle/E2E and CPU unit test (`test_opti_r3.py:54-62`) but lacks dedicated audit/benchmark evidence in the bundle.
- Fix: Reword headline to "full 128-expert `torch.equal` Δ=0.0; row-0/boundary probes on 8 experts per bank"; add MXFP8 row-0 + K1152 single-dequant entries (or explicitly scope the audit claim to NVFP4).

**P1-4. NVML energy window = whole subprocess wall, not steady steps; cross-stage `J/step` deltas not apples-to-apples (undisclosed).**
- Evidence: `modal_round3_h200.py:147` `nvml.start()` → `:151` `subprocess.run(compare.py measure)` → `:163` `nvml.stop(steps=n_steps, total_tokens=tot_tok)`. Energy integrates the **entire** subprocess wall (load + compile + all 25 steps + teardown), then `joules_per_step = energy/25`. Timing/tok/s use steady steps 6..25. The p2b stage has step-1 `76.381432 s` (results.json:1365) and `wall_s 246.576` vs Σstep≈201.8 s; full_stack `wall_s 108.645` vs Σstep≈66.3 s. REPORT.md:39 headlines "`1,642.08 J` (`-52.82%` vs NVFP4, `-25.64%` vs BF16)" and INDEX.md:11 repeats it, beside steady-window speedups, with no window caveat.
- Impact: `J/step`/`tok/J` are dominated by differing one-time startup overheads (p2b's 76 s step-1 inflates its `3,329.31 J/step` ~1.9× over steady), so the energy deltas are not steady-state efficiency comparisons. The verbatim variance disclaimer covers thermal noise, not this window mismatch.
- Fix: Either window NVML to the steady step interval (start/stop around steps 6..25) or explicitly label `J/step`/`Wh` as whole-run and disclose the startup inclusion; don't present whole-run energy deltas as steady efficiency.

**P1-5. Preregistered kill gates unmeasured (`signals`, `PINNED_CPU_LIMIT`) + `cpu_count=32` vs "16-vCPU".**
- Evidence: `signals > 1.25%` KILL (PREREGISTRATION.md:68) — no `signals` field anywhere in `results.json`/`verify.py` (grep: only prereg). `PINNED_CPU_LIMIT <= 1.05` (PREREGISTRATION.md:39/60/77) — only a docstring aspiration at `arrow_tok_pack.py:34`; `pinned_worker_env()` (`:33-35`) sets env vars but nothing measures the ratio; grep across bundle/suite finds no measurement. `hardware.cpu16.cpu_count=32`, `sched_affinity=32` (results.json:1414-1415) vs REPORT.md:14 "`16-vCPU`" and `cpu=16` request (`modal_round3_cpu16.py:72`); `n_cpus=len(os.sched_getaffinity(0))` (`cpu16_suite.py:193`) → 32, `n_threads=min(16,32)=16`.
- Impact: Two fail-closed KILL gates cannot be demonstrated; the CPU hardware label is factually inconsistent with the recorded 32 logical CPUs / affinity 32 (no pinning to 16 evidenced).
- Fix: Record `signals` from `judging.py` and enforce ≤1.25%; measure and record `PINNED_CPU_LIMIT` (workers×threads / allocated CPUs) ≤1.05; reconcile "16-vCPU" with `cpu_count=32` (state requested cores vs exposed logical CPUs and the actual pinning).

**P1-6. B1 mechanism unmeasured (synthetic direct sweep, not HALO `datasets.map(num_proc=16)`) and `>=1.50x` target missed without acknowledgment.**
- Evidence: PREREGISTRATION.md:60 B1 = "Amortizing worker startup inside HALO's `datasets.map(num_proc=16)` … `>= 1.50x`". The delivered suite `_run_direct_p1_sweep` (`cpu16_suite.py:77`) times `reference_three_pass_tokenize_pack` (`:120`) vs `tokenize_and_pack_arrow` in-process on 250 docs + a single Rayon subprocess (`:42-75`); grep finds no `datasets.map`/`num_proc`/`HALO_DATASET_NUM_PROC` in the suite. The launcher still prints a vestigial `live_halo_preparation_16t` key (`modal_round3_cpu16.py:106`) that `run_round3_cpu16_all` never produces. Result `1.2252x` (results.json:2302) < `1.50x`; REPORT.md:113 reports the geomean without flagging the miss or the mechanism substitution.
- Impact: The central B1 hypothesis (HALO-integrated startup amortization) is not actually tested; the reported speedup is a standalone P1-vs-3-pass ratio, and the prereg target failure is silent.
- Fix: Either run the live HALO `num_proc=16` path and report it, or explicitly re-scope B1 in REPORT honest scope as a direct-kernel benchmark, state the `>=1.50x` miss, and remove the dead `live_halo_preparation_16t` print.

**P1-7. Unrun preregistration arms not disclosed in honest scope.**
- Evidence: PREREGISTRATION.md:24 A1 (`ep4`/`ep8` `>=1.40x` E2E, `b=max`/12.8k unlock), :26 (full `1k..32k` `b=1,b=max` `--repeats 3` grid), :31 A3 (`>=1.12x` E2E on 9s/19s dequant-bound steps), :34 A4 (`>=1.04x` `gpt-oss-20b-sft-ep2` E2E). `results.json` contains only EP=1 `inkling2-mini-sft-lora-1gpu` at `1024/8192/16384 x1` (single 25-step runs, no `repeats`), the `Qwen3-4B` P3 microbench, the 24L dequant microbench, and cpu16. No `ep4/ep8`, `gpt-oss`, `gemma` GPU E2E, `b=max`, `32k`, or repeat-median data. REPORT.md:21 honest scope covers only the EP=1 overlay.
- Impact: A3's `>=1.12x` E2E and A1/A4 E2E hypotheses are neither met nor declared unrun; the 24L microbench is not an E2E step-time result; the `0.99x` repeat-median anti-regression gate (PREREG:75) has no repeat data to enforce.
- Fix: Add an explicit "unrun / deferred arms" subsection listing A1/A3/A4-E2E, full grid, `b=max`, `32k`, `--repeats 3`, and the repeat-median gate status; don't imply multi-track GPU E2E coverage from microbenches.

---

## P2 — Minor / Precision / Hygiene Polish

**P2-1. Knife-edge rounding masked by verifier tolerances.** `1024x1 bf16` tok/s stored `1112.41` (results.json:212) re-derives to `1112.40499` from 6-decimal times (boundary `1112.405`); loss pcts `0.0652/0.0179/0.0504` vs re-derived `0.0651/0.0180/0.0505`; cpu16 `gemma tok speedup_x 0.994` vs `0.4813/0.4845=0.9934`, several rayon `speedup_vs_1t_ref_x` ±0.001. All attributable to unrounded inputs and within `verify.py` `abs_tol=2e-4` (`:84-90`) / geomean-from-rounded (`:139`). Benign, but the tolerance hides input-rounding drift. Fix: store full-precision intermediates or tighten tolerance and document the rounding source.

**P2-2. Sparse NVML samples + synthetic token normalization.** `k1152` k128 `sample_count: 1` (results.json:1568) → single-sample rectangle (`nvml_harness.py:122`); 24L steady/step1/tier0 = 2/3/7 samples over 78/118/312 ms windows; 24L uses synthetic `total_tokens=8192` (`h200_suite.py:297`) for a dequant-only bench. `0.440 J/call` rests on one instantaneous 253.18 W reading. Fix: lengthen microbench windows or report sample-count confidence; label 24L tok/J as synthetic.

**P2-3. 24L "steady" cache stats are cumulative, mixed with per-run dequant counts.** `s_24g_step1` and `s_24g_steady` share `c_24g` (`h200_suite.py:345-346`), so steady `tier1_hits:408`/`misses:120` (results.json:1465) accumulate step1+steady (576=2×288), while `actual_dequants:48`/`dequant_cut_pct:83.33` are per-run. Unlabeled semantics. Fix: reset stats between runs or label cumulative fields.

**P2-4. Trapezoidal integration omits edge windows.** `_integrate_joules` (`nvml_harness.py:119-127`) sums `[first_ts,last_ts]` only; `[t0,first]` and `[last,t1]` (≤~50 ms each at 20 Hz) are dropped, while `mean_watts=energy/wall_s` (`:110`) uses full wall. Minor under-count bias. Fix: add endpoint rectangles or document the convention.

**P2-5. "ALL FOUR LIVE" lacks glu/head firing counters.** REPORT.md:39 / `all_four_hooks_fired_live` (`verify.py:112-116,168`) check only `p2a_calls/p2b_attnres/p2b_msggate/k1152_warnings`. `glu_combine`/`fused_head` are enabled via env (`modal_round3_h200.py` `R3_STAGES_ENV`) but `_parse_hook_telemetry` (`:79-99`) parses no glu/head counter. The claim is inferred, not instrumented. Fix: add glu/head firing counters or rename the gate to "P2a+P2b+K128 live".

**P2-6. `<=25 min` prereg invocation self-cap exceeded.** PREREGISTRATION.md:80 enforces `<=25 min`; container `R3_H200_TIMEOUT_S=2160` (36 min, `modal_round3_h200.py:22`), self-guard `timeout=1860` (31 min, `:281`), r2 actual `1692.147 s` = 28.2 min (results.json budget). The binding `<30 min` HALO rule is met; the stricter prereg cap is not. Fix: align the enforced timeout to ≤25 min or amend the prereg.

**P2-7. cpu16 r2 wall exceeds current container cap.** `round3-cpu16-r2 wall_s 1226.0` (results.json:18) vs `R3_CPU16_TIMEOUT_S=240` (`modal_round3_cpu16.py:19`); r3/r4 "tuning" (175 s/90 s) implies the cap changed across runs, unreconciled in the bundle. Fix: record per-run timeout/cap provenance.

**P2-8. Gemma timed rows are BOS-less; digest parity is opt-vs-synthetic-ref.** The 250/1500-doc rows use `add_special_tokens=False` (`cpu16_suite.py:120-126`, `arrow_tok_pack._encode_batch`), so `436f382c9f58`/`671c5e8a9438` omit BOS; `GEMMA4_CONTRACT BOS=2` is validated only in a separate 32-doc probe (`cpu16_suite.py:101-114`). Parity is against `reference_three_pass_tokenize_pack`, not a live HALO run. Fix: clarify that cpu16 digest parity is internal ref-vs-opt and that BOS=2 is probe-validated, not in the timed rows.

*Hygiene note:* `mlabs` Modal profile alias (REPORT.md:11, results.json hardware.provider) is benign provenance, not a credential. No `/home/`, `ghp_/hf_` tokens, `sk-`, `AKIA`, passwords, or `Track S#/EXP-Q#/SOP-#/CS-#/AUDIT-#/[REDACTED_EXCLUDED:peer_doc]/374` tags found in the bundle, the seven `src/wc_opti` files, or the four `modal_round3_*` runners.

---

## Verification Matrix

| Dimension | Status | Evidence (re-derived / observed) |
|---|---|---|
| E2E `8192x1` (6 stages) | PASS | med/mean/std (n−1) + tok/s + ratios all match: bf16 `2987.32/3006.09/84.71`, `2725.14`; nvfp4 `5908.35/5908.18/3.09`, `1386.55`; full `2379.15/2378.86/4.22`, `3443.67`, `2.4836x`/`1.2637x`; Res Δ `-32.074` (55.594−87.668). results.json:706-1440 |
| E2E `1024x1` (3 stages) | PASS (caveat P2-1) | bf16 `920.88/920.53/25.91`, tok/s `1112.41` (re-derives 1112.405); full `910.95/923.10/84.90`, `1109.30`, `3.7610x`/`0.9972x`; Res Δ `-9.511`. results.json:111-480 |
| E2E `16384x1` (3 stages) | PASS | bf16 `6256.38/6258.42/4.96`, `2617.91`; full `4984.80/4983.81/4.49`, `3287.45`, `1.2558x`, Δ`-57.722`; tier0 `5218.73/5219.82/4.96`, `3138.81`, `1.1990x`, Δ`-79.695`. results.json:481-705 |
| Geomeans | PASS | 2-pt √(3.761·2.4836)=`3.0563`; 3-pt raw (0.9972·1.2637·1.2558)^⅓=`1.1653`; clamped (1·1.2637·1.2558)^⅓=`1.1664`. verify.py:146,165-167 |
| Loss parity / 6-dec identity | PASS | `glu_head`≡`p2a` and `p2b`≡`full` raw_losses identical; 16384 full≡tier0 identical; rel-diffs match within 2e-4. results.json:1006-1440, 593-705 |
| Row-0 audit | GAP (P1-3) | `full_128e_bit_exact=true` (128-wide) but probes `n_exp=8`; all 3 entries NVFP4; 8 MXFP8 banks unaudited. h200_suite.py:151-164; results.json:1643-1697 |
| `K=1152` single dequant | PASS math / GAP verify | 20.0918/1.6841=`11.930x`; warnings 1→0; Δ=0.0. Copied not re-derived (verify.py:169); NVML sample_count=1 (P2-2). results.json:1556-1590 |
| 24L lifecycle | PASS math / GAP verify | 4451.511/{467.196,311.715,118.156,77.794}={9.528,14.281,37.675,57.222}; cuts 0/0/33.33/75/83.33%; T0 0 B. Copied (verify.py:172-173); cumulative stats (P2-3). results.json:1442-1555 |
| §3.2 GRPO P3 | PASS math / FAIL prereg parity | 555.935/357.237=`1.556x`, 1000.217/641.082=`1.560x`; compression 2.143/2.400; leak `0.0`; VRAM +25.7/−927.3. BF16 max|Δlogp| `0.212984` ≫ prereg `5e-4` (PREREG:34) — honestly disclosed (REPORT:86). results.json:2306-2398 |
| 16/16 `*-cpu16` | PASS math / GAP scope | All rows + geomeans `1.2252/1.2251/1.3007/1.1542/5.6567` reproduce; 16/16 digests exact; glimmer≡spark hashes. B1 mechanism synthetic + `>=1.50x` missed (P1-6); primary14/tok geomeans unverified (P1-2). results.json:1698-2305; cpu16_suite.py:77-185 |
| Budget | PASS | 0.0227+2.134+0.4896=`2.6463`; 0.0965+0.3441+0.0491+0.0253+0.0315=`0.5465`; total `3.1928`≤3.50; rate×wall matches ($4.54/hr, $1.0103/hr). CPU16 `$0.50` sub-cap exceeded by `$0.0465` (disclosed). results.json:2-62 |
| `verify.py` R1–R5 | GAP (P1-1, P1-2) | JSON hardening sound (`_reject_dup_keys`:20, `_parse_float_finite`:28, `parse_constant`:57, CRLF:52, `_strict_eq` type discipline:38). Positive-only; no negative control; copies speedups; mean/std/tok-s/NVML arithmetic/`mean_loss_2_25`/`total_faults`/`max_inter_layer_tier0_bytes`/primary14+tok geomeans unverified; REPORT check = 18 literal needles + disclaimer (`:208-214`); PREREG never read. |
| NVML Energy | GAP (P1-4, P2-2/4) | Trapezoid correct over samples; thread/lock/shutdown safe (`nvml_harness.py:89-104`, join+`not is_alive()` pre-`nvmlShutdown`). E2E window = full subprocess wall (h200 runner:147-163) ≠ steady; `J/step` inflated by startup/76 s p2b step-1. Disclaimer verbatim identical (`nvml_harness.py:14-17` ≡ `verify.py:14-17` ≡ results.json `energy_disclaimer` ≡ REPORT §5 ≡ PREREG §3.6). |
| Hygiene / Leak Scan | PASS | No home paths, tokens, secrets, or internal tracking tags in bundle / 7 src files / 4 runners (grep clean). `mlabs` profile alias benign. `check_submission_readiness.py:48-60` forbidden-pattern set covers these. |

**Bottom line:** the numbers are right and the kernels are correct and bit-exact; the bundle needs (a) a self-testing, re-deriving `verify.py`, (b) honest re-scoping of the row-0/128-expert, MXFP8, "all-four-live", energy-window, and 16-vCPU claims, (c) measurement of the `signals`/`PINNED_CPU_LIMIT` kill gates, and (d) explicit acknowledgment of the missed B1 target and unrun A1/A3/A4-E2E arms. No P0 integrity or math failure.
