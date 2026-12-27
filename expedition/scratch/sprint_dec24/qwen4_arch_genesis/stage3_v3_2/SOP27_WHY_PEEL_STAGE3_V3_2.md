# SOP-25 Expectation-Mismatch Inversion & SOP-27 Recursive Why-Peel — Stage-3 v3.2 Live RTX 3080 Run

**Run identity:** `run_id = stage3-v32-20261226T223344Z-324539-22387` · device `NVIDIA GeForce RTX 3080 Laptop GPU` · mode `gpu_stage3_v3_2_fc_static_deep` · `overall_status = FAIL` · `prior_overall_status = FAIL_SCIENTIFIC_GATES` · `guarded_run_rc = 2` · `finalized = true` · `post_exit_vram_mib = 2.0` · `target_algorithmic_flops = 10,630,969,950,208` (executed-FLOP equal-work currency) · `slot_seconds = 140` · `eq_work_flop_tol = 0.0005` · allocator ceiling 5,632 MiB / headroom 512 MiB / physical cap 6,144 MiB · `use_wd_csd = true` · all fused backends `triton`.
**Artifact:** `gpu_run_r1/stage3_v3_2_gpu_results.json` (126,267 B, read-only). **Evaluator:** `kg_validator_v3_2.py` (sealed, independent replay). All sub-conjunct verdicts below were confirmed by a line-traced replay (`sys.settrace` on `_evaluate`, no project file modified, `PYTHONDONTWRITEBYTECODE=1`).

**Gate scoreboard (identical in `kill_gates` and `prior_kill_gates`):**

| Gate | Seed 370 | Seed 371 | Proximal failing conjunct (traced) |
|---|---|---|---|
| KG-V3.2-1 | **FAIL** | **FAIL** | `_beats_both` quality margins (all structural records valid: `all_work_time_ok = True` both seeds) |
| KG-V3.2-2 | PASS | PASS | — |
| KG-V3.2-3 | **FAIL** | **FAIL** | `sparse_ok = False` (`token_prune_ratio` 0.4408/0.4395 < 0.96); `speed_ok` short-circuited but arithmetically false (0.905x/0.904x vs 2.0x) |
| KG-V3.2-4 | **FAIL** | PASS | Seed 370 only: `qwen4_mini` `trained_bf16_520_causal_leak = 0.9375 ≠ 0` |

---

## 1. Exact gate definitions (from `kg_validator_v3_2.py` + `FC_NET_V3_2_PREREG.md`)

- **KG-V3.2-1** = `all_work_time_ok` ∧ `_beats_both(EqW)` ∧ `_beats_both(EqT)`. `all_work_time_ok` requires: exact param counts vs sealed LEDGER (962,916 / 963,044 / 962,944 / 962,944); curriculum `copy8_1500_then3`, LR `cosine_0.0025_warm64_floor0.1`, loss `sqrt_token_ce`, `wd_1d_zero`; symmetric untimed warmup ≥ 2 steps identical across all arms; valid EqW/EqT/same-data eval dicts (bpb = nats/ln2, macro = mean of 8 tasks); `eq_time_train_s ∈ [138, 140]`; exact EqW examples `= round(TARGET / exec_flops_per_seq)`; exact algorithmic/executed FLOP ledgers (EqT includes entropy charge `6·96·256·257` per entropy example); `|exec_eqw − TARGET|/TARGET ≤ 5e-4`; seen/steps modular consistency; step-0 FlopCounterMode profiler parity (exact `mm`/`sdpa_fwd`/`sdpa_bwd` per arm); llama `flash` backend. `_beats_both` requires, for **both** EqW and EqT evals, at **both** L=256 and L=1024: `llama_nats − prim_nats ≥ 0.05` **and** `qwen_nats − prim_nats ≥ 0.05` (margin `m = 0.05` nats).
- **KG-V3.2-2** = primary EqT `copy_uniform@256 ∈ [0.90, 1]` ∧ `copy_uniform@1024 ∈ [0.50, 1]` ∧ `arith_binary@1024 ∈ [0.99, 1]`.
- **KG-V3.2-3** = `all_vram_ok` (all peak train/eval/decode/reserved ≤ 5,632 MiB; device_used ≤ 6,144 MiB; continuous 50 Hz `nvml_v2` ≥ 85% of `50 × train_only_s` samples; hierarchical peak consistency) ∧ `all_eager_ok` (exact eager records: 4,096 prefill, 128 decode steps, 5 repeats, all pruning fields exactly 0, `certified_delta = 0`, argmax 1.0, repeat/diag diffs 0) ∧ `all_graphs_ok` (graph-capable arms = all except qwen4_mini: captured, FC backend `triton_fused_bf16_alibi_decode` / llama `math_fp32_step`, logit err ≤ 0.50, argmax ≥ 0.99 as exact step fraction, repeat diff 0; qwen graph record must be `None`) ∧ `sparse_ok` (primary only: `sparse_gather_bf16` + `triton_fused_sparse_gather` + fp32 accum + `hybrid_alibi_joint_pos_nope_kmeans` + head policy `[joint_pos_kmeans ×2, spherical_kmeans ×2]`; WD-CSD `invariance_err_fp64 ≤ 1e-11`, `max_cond_L ∈ [1, 16]`; `total_causal_token_evals = 2,130,176` exact; `pruned ≤ 2,096,128`; `prune_auto_gate_threshold = 0.96`; **`token_prune_ratio ∈ [0.96, 1.0]`**; exact per-head bijective cluster-archive proof; `certified_delta = 0.001 ± 1e-12`; 128 local-cert queries, 0 violations; e2e logit err ≤ 0.50, e2e argmax ≥ 0.99; `pruning_enabled_gate = True`) ∧ `speed_ok` (primary **exact-graph** median ≥ **2.00 ×** max(llama graph median, qwen eager median)) ∧ `vram_rel_ok` (primary max(graph, sparse) peak ≤ max(llama graph, qwen eager) peak).
- **KG-V3.2-4** = per arm: `train_integrity_ok`, `post_teardown_allocated_bytes = 0`, `post_teardown_reserved_mib < 50` and ≤ peak reserved; integrity dict with `causal_leak_dtype = float64`, FC HD checks (chunk 32, fp32 accum, `pre_norm`, `triton_fused_hd`), log-temp count (4 FC / 0 baselines) in [−10, 10], finite params/grads, zero dead tensors, `leak_ok`, **`trained_causal_leak ∈ [0, 0.0]`** (FP64 tol exactly 0), **`trained_bf16_520_causal_leak ∈ [0, 0]`**, `archive_sound_ok`, `pass`; plus summary `post_exit_vram_mib < 50`.

---

## 2. Exact observed metrics

### 2.1 Training records (both seeds; `warmup_steps_untimed = 2` on all arms)

| Seed | Arm | Steps | Seen ex. | EqW ex. | EqT ex. | Train s | ms/step | Alg FLOPs EqW | Exec FLOPs EqW | Alg FLOPs EqT | Exec FLOPs EqT | Entropy ex. (@s, peak) | Peak train/eval/decode/reserved/device MiB | nvml samples |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| 370 | fc_static_deep_v3_2 | 9,370 | 149,920 | 5,584 | 149,920 | 139.9983 | 14.941 | 8,664,303,796,224 | 10,630,935,347,200 | 232,620,419,973,120 | 287,050,653,761,536 | 43,008 (@98.0006, 0.0049999977) | 258.59 / 103.90 / 189.73 / 292 / 544.94 | 7,838 |
| 370 | fc_v3_nope_warm | 9,402 | 150,431 | 5,583 | 150,431 | 139.9981 | 14.890 | 8,663,849,828,352 | 10,630,129,188,864 | 233,442,879,012,864 | 287,988,810,186,752 | 41,312 (@98.0060, 0.0049999979) | 256.58 / 97.45 / 164.29 / 290 / 542.94 | 8,111 |
| 370 | llama | 12,416 | 198,656 | 6,176 | 198,656 | 139.9991 | 11.276 | 10,370,917,859,328 | **10,630,969,950,208 (= TARGET)** | 333,588,901,920,768 | 341,953,686,274,048 | 0 | 162.35 / 95.34 / 93.23 / 210 / 452.94 | 7,296 |
| 370 | qwen4_mini | 1,796 | 28,721 | 8,961 | 28,721 | 139.9659 | 77.932 | 9,172,503,687,168 | 10,630,727,073,792 | 29,398,892,802,048 | 34,072,660,672,512 | 0 | 694.52 / 443.96 / 728.43 / 854 / 1,104.94 | 7,855 |
| 371 | fc_static_deep_v3_2 | 7,048 | 112,768 | 5,584 | 112,768 | 139.9817 | 19.861 | 8,664,303,796,224 | 10,630,935,347,200 | 174,974,249,730,048 | 215,914,262,560,768 | 32,304 (@98.0144, 0.0049999850) | 258.59 / 103.90 / 154.06 / 292 / 556.94 | 8,208 |
| 371 | fc_v3_nope_warm | 8,153 | 130,447 | 5,583 | 130,447 | 139.9876 | 17.170 | 8,663,849,828,352 | 10,630,129,188,864 | 202,431,169,363,968 | 250,022,601,097,216 | 43,520 (@98.0118, 0.0049999946) | 256.58 / 97.45 / 174.48 / 290 / 554.94 | 7,348 |
| 371 | llama | 12,829 | 205,264 | 6,176 | 205,264 | 139.9891 | 10.912 | 10,370,917,859,328 | **10,630,969,950,208 (= TARGET)** | 344,685,246,676,992 | 353,328,273,293,312 | 0 | 162.35 / 95.34 / 93.23 / 210 / 474.94 | 7,427 |
| 371 | qwen4_mini | 1,966 | 31,441 | 8,961 | 31,441 | 139.9570 | 71.189 | 9,172,503,687,168 | 10,630,727,073,792 | 32,183,092,113,408 | 37,299,485,540,352 | 0 | 694.52 / 443.96 / 728.43 / 852 / 1,116.94 | 7,834 |

Step-0 profiled FLOPs/seq (all exact vs validator formulas): primary mm 1,421,672,448 / sdpa_fwd 33,685,504 / sdpa_bwd 84,213,760 / total 1,539,571,712; nope mm 1,422,262,272 / total 1,540,161,536; llama mm 1,426,587,648 / sf 167,772,160 / sb 419,430,400 / total 1,721,335,808; qwen mm 963,379,200. Backend efficiency **η = alg/exec FLOPs: primary 0.815009, nope 0.815028, llama 0.975538, qwen 0.862829** (exec/alg overhead: primary 1.226981, llama 1.025075). Seed-to-seed EqT currency noise: primary steps 9,370→7,048 (**−24.8%**), nope −13.3%, llama +3.3%, qwen +9.5% (laptop-GPU clock variance).

### 2.2 Eval metrics (lm_nats / macro_acc; tasks at L=256 = 1x, L=1024 = 4x OOD — **no 2x/8x/16x records exist**; prereg specifies 256 and 1024 only)

| Seed | Eval | Arm | nats@256 | nats@1024 | macro@256 | macro@1024 | copy_uniform@256 → @1024 |
|---|---|---|---|---|---|---|---|
| 370 | EqW | primary | 1.844287 | 1.798413 | 0.6906 | 0.6861 | 0.99774 → 0.99381 |
| 370 | EqW | nope | 1.825853 | 1.854104 | 0.2253 | 0.2413 | 0.00496 → 0.00497 |
| 370 | EqW | llama | 2.035019 | 2.398925 | 0.2314 | 0.2440 | 0.00857 → 0.00575 |
| 370 | EqW | qwen | **1.789808** | 1.810283 | 0.2626 | 0.2487 | 0.00722 → 0.00431 |
| 370 | EqT | primary | 1.259493 | 1.220380 | 0.7111 | 0.7210 | **1.00000 → 0.99989** |
| 370 | EqT | nope | 1.254488 | 1.227110 | 0.7248 | 0.7295 | 1.00000 → 0.99801 |
| 370 | EqT | llama | 1.306648 | 2.933546 | 0.3036 | 0.2448 | 0.05235 → 0.00951 |
| 370 | EqT | qwen | 1.498815 | 1.523895 | 0.2718 | 0.2568 | 0.07265 → 0.03294 |
| 370 | same-data@2,048 | primary | 2.098996 | 2.072299 | 0.6404 | 0.5760 | 0.99684 → 0.97446 |
| 370 | same-data@2,048 | nope | 2.091097 | 2.118592 | 0.1920 | 0.1865 | 0.00542 → 0.00409 |
| 371 | EqW | primary | 1.886257 | 1.777805 | 0.7062 | 0.6975 | 0.99844 → 0.99501 |
| 371 | EqW | nope | 1.852676 | 1.835533 | 0.2561 | 0.2486 | 0.00662 → 0.00499 |
| 371 | EqW | llama | 2.066286 | 2.606228 | 0.2488 | 0.2386 | 0.00740 → 0.00567 |
| 371 | EqW | qwen | **1.802676** | 1.784225 | 0.2470 | 0.2495 | 0.00818 → 0.00725 |
| 371 | EqT | primary | 1.321352 | 1.247950 | 0.7230 | 0.7210 | **1.00000 → 1.00000** |
| 371 | EqT | nope | 1.315735 | 1.243296 | 0.7227 | 0.7232 | 1.00000 → 0.99807 |
| 371 | EqT | llama | 1.343771 | 2.896888 | 0.2795 | 0.2299 | 0.04441 → 0.01315 |
| 371 | EqT | qwen | 1.529357 | 1.516275 | 0.7092 | 0.6307 | 0.99610 → 0.76303 |
| 371 | same-data@2,048 | primary | 2.159983 | 2.069455 | 0.6516 | 0.5913 | 0.99649 → 0.97926 |
| 371 | same-data@2,048 | nope | 2.170212 | 2.132997 | 0.2360 | 0.2406 | 0.00429 → 0.00567 |

Primary EqT full 8-task vector (256/1024): seed 370 — recall_exact 1.0/0.99902, recall_fuzzy 0.97656/0.96582, copy_uniform 1.0/0.99989, copy_struct 0.99907/0.99796, state_parity 0.39063/0.5, state_nonabelian 0.21875/0.20313, arith_binary 1.0/1.0, arith_decimal 0.10417/0.10234; seed 371 — 1.0/1.0, 0.93164/0.90430, 1.0/1.0, 1.0/0.99790, 0.46875/0.5, 0.28125/0.26563, 1.0/1.0, 0.10268/0.09995. (state_parity/nonabelian and arith_decimal sit near chance for all arms — not gate-relevant.)

### 2.3 4K decode records (field `window_bytes_per_s` is a misnomer: harness computes `128 steps / wall_seconds` = **steps/s**)

| Seed | Arm | Eager steps/s (prefill s) | Graph steps/s (capture s, logit err) | Sparse steps/s | Graph/eager | Sparse/eager |
|---|---|---|---|---|---|---|
| 370 | primary | 191.18 (0.0412) | 1,719.05 (0.0374, 0.0625) | 106.68 | 8.99x | 0.558x |
| 370 | nope | 163.53 (**1.7060** — JIT anomaly) | 1,744.41 (0.0539, 0.0) | — | 10.67x | — |
| 370 | llama | 253.10 (0.0113) | 1,899.37 (0.0430, 0.0) | — | 7.50x | — |
| 370 | qwen | 126.64 (0.0840) | None (not graph-capable) | — | — | — |
| 371 | primary | 127.35 (0.0424) | 1,721.32 (0.0499, 0.0625) | 66.63 | 13.52x | 0.523x |
| 371 | nope | 191.06 (0.0382) | 1,733.52 (0.0482, 0.0625) | — | 9.07x | — |
| 371 | llama | 180.34 (0.0053) | 1,903.39 (0.0351, 0.0) | — | 10.56x | — |
| 371 | qwen | 141.32 (0.0791) | None | — | — | — |

Decode ms/step (graph): primary 0.5817/0.5810; llama 0.5265/0.5254. Throughput ratio llama/primary = 1.1049/1.1058 ≈ executed-FLOPs ratio primary/llama = **1.106014**. All graph/eager and sparse/dense argmax matches = 1.0; all repeat/diag diffs = 0.0; graph logit errs ≤ 0.0625 ≤ 0.50.

### 2.4 Certified WD-CSD sparse prune (primary only; gate threshold 0.96, delta 0.001)

| Seed | Pruned tok evals | token_prune_ratio | Pruned cluster evals | cluster_prune_ratio | max cluster | certified_delta | local cert (queries/violations/max_ratio) | WD-CSD inv_err_fp64 / max_cond_L | e2e err / argmax | pruning_enabled_gate |
|---|---|---|---|---|---|---|---|---|---|---|
| 370 | 938,998 / 2,130,176 | **0.440808** | 29,639 / 65,536 | 0.452255 | 114 | 0.001 | 128 / 0 / 0.032101 | 1.449461843854592e-14 / 6.765690 | 0.125 / 1.0 | **False** |
| 371 | 936,309 / 2,130,176 | **0.439545** | 29,268 / 65,536 | 0.446594 | 86 | 0.001 | 128 / 0 / 0.030491 | 1.531967130877176e-14 / 6.939416 | 0.125 / 1.0 | **False** |

Per-head cluster-eval prune ratios — seed 370: head 0 (joint_pos_kmeans) 15,655/16,384 = **95.55%**, head 1 (joint_pos_kmeans) 13,105/16,384 = **79.99%**, head 2 (spherical_kmeans) 0/16,384 = **0%**, head 3 (spherical_kmeans) 879/16,384 = **5.36%**; seed 371: 95.32% / 82.23% / 0.11% / 0.98%. All cluster bookkeeping (per-head bijective archive proof, divisibility, retention floors) passed (`clus_ok = pr_tok_clus_ok = ph_ok = True`); WD-CSD certification itself passed (`wd_ok = True`).

### 2.5 Integrity / KG-4 cells

FP64 causal-leak probe (L=32, cuts 1,3,4,7,13,19,27): **0.0 on all 4 arms × both seeds**. BF16 probe (L=520, cuts 256, 257, 512, 513, 514): **0.0 on 7 of 8 (arm, seed) cells; qwen4_mini seed 370 = 0.9375** (`leak_ok = False`, `integrity.pass = False`). All arms: `post_teardown_allocated_bytes = 0`, `post_teardown_reserved_mib = 0.0`, dead tensors `[]`, params/grads finite, `archive_sound_ok = True`; FC arms: HD chunk 32, fp32 accum, pre_norm, `triton_fused_hd`, 4 log-temps in range. `post_exit_vram_mib = 2.0 < 50` both seeds.

---

## 3. Why each gate passed/failed — exact conjunct arithmetic

**KG-V3.2-1 (FAIL both seeds).** Traced: `all_work_time_ok = True` on both seeds (every structural record exact). Failure is exclusively in `_beats_both`. Margins (baseline − primary, need ≥ +0.05):

| Comparison | Seed 370 | Seed 371 |
|---|---|---|
| EqW L=256 vs llama | +0.190732 OK | +0.180029 OK |
| EqW L=256 vs qwen | **−0.054478 FAIL** (qwen better) | **−0.083581 FAIL** (qwen better) |
| EqW L=1024 vs llama | +0.600512 OK | +0.828423 OK |
| EqW L=1024 vs qwen | **+0.011870 FAIL** | **+0.006420 FAIL** |
| EqT L=256 vs llama | **+0.047155 FAIL** | **+0.022419 FAIL** |
| EqT L=256 vs qwen | +0.239322 OK | +0.208005 OK |
| EqT L=1024 vs llama | +1.713166 OK | +1.648938 OK |
| EqT L=1024 vs qwen | +0.303515 OK | +0.268326 OK |

Three of eight comparisons fail per seed, in two distinct families: (a) **EqW vs qwen4_mini at both lengths, both seeds** — at equal *executed* FLOPs qwen sees **8,961 examples vs the primary's 5,584 (1.6048x)** because its executed FLOPs/seq are 37.7% lower (1,186,332,672 vs 1,903,820,800); qwen's LM nats at 8,961 examples match/beat the primary's at 5,584. (b) **EqT L=256 vs llama** — llama trains **1.325x (seed 370: 198,656 vs 149,920) / 1.820x (seed 371: 205,264 vs 112,768)** more examples in the same 140 s (11.28/10.91 vs 14.94/19.86 ms/step), canceling the primary's per-example edge at L=256 to +0.047/+0.022 nats < 0.05. Note the primary *does* win decisively where the comparison is unconfounded: EqT L=1024 vs llama **+1.65 to +1.71 nats**, vs qwen **+0.27 to +0.30 nats**, and EqT macro@1024 0.7210 vs llama 0.2448/0.2299.

**KG-V3.2-2 (PASS both seeds).** Primary EqT: `copy_uniform@256 = 1.0` (≥ 0.90), `copy_uniform@1024 = 0.999889 / 1.0` (≥ 0.50), `arith_binary@1024 = 1.0` (≥ 0.99). Margins are enormous; the gate tested exactly the primary's strength (variable-lag induction retained 1x→4x).

**KG-V3.2-3 (FAIL both seeds).** Traced: `all_vram_ok = all_eager_ok = all_graphs_ok = clus_ok = pr_tok_clus_ok = ph_ok = wd_ok = sp_mode_ok = True`. Two independent failing families: (a) **proximal cause** `sparse_counts_ok = False` → `sparse_ok = False`: `token_prune_ratio = 0.440808 / 0.439545 < 0.96` (and `pruning_enabled_gate = False`, which the harness derives from the same condition `tok_ratio ≥ gate_thr`). Every other sparse evidence item passed (delta exactly 0.001, zero violations, WD-CSD invariance ~1.5e-14 ≤ 1e-11, cond_L 6.77/6.94 ∈ [1,16], e2e err 0.125 ≤ 0.50, argmax 1.0, exact cluster archive). (b) `speed_ok`/`vram_rel_ok` were **never evaluated** (validator short-circuits on `sparse_ok`), but arithmetically: speed needs primary graph ≥ 2.00 × max(llama graph, qwen eager) = 2 × 1,899.37 = **3,798.73** (seed 370) / 2 × 1,903.39 = **3,806.78** (seed 371); observed **1,719.05 / 1,721.32 → 0.9051x / 0.9043x — short by 2.21x**, and the primary is absolutely *slower* than llama's graph. `vram_rel_ok` would have passed (189.73 ≤ 728.43; 154.06 ≤ 728.43).

**KG-V3.2-4 (FAIL seed 370, PASS seed 371).** Sole failing cell: `qwen4_mini` seed 370 `trained_bf16_520_causal_leak = 0.9375` (gate requires exactly 0.0 on **all** arms) → `leak_ok = False`, `integrity.pass = False` → `kg4 = False`. Seed 371: all four arms 0.0/0.0/pass → gate passes; `post_exit_vram_mib = 2.0 < 50` both seeds. The FP64 probe (L=32) was 0.0 everywhere — but FP64 was **never probed at L=520**, so the artifact cannot distinguish a BF16 mantissa-boundary rounding divergence from a length-dependent causality bug beyond position 512 (cuts straddle 2⁹ = 512 at L=520). 0.9375 = 15/16 ≈ 0.9–1.9 BF16 ULPs at logit magnitude 64–256, consistent with (not proof of) a rounding-boundary effect. The failing arm is the **qwen4_mini baseline**, not the primary (primary = 0.0 both seeds).

---

## 4. SOP-25 Expectation-Mismatch Inversion — one equation per failed gate

**KG-V3.2-1 — hidden scaling assumption: "executed FLOPs ∝ algorithmic FLOPs across arms" (equal backend efficiency η).**
`EqW_examples(arm) = round(TARGET / exec_f(arm)) = round(TARGET · η(arm) / alg_f(arm))` with η = alg/exec. The gate assumes η equal ∀ arms; observed η = {primary 0.815009, nope 0.815028, llama 0.975538, qwen 0.862829} — a 19.7% spread (llama vs primary). The "equal-work" currency is therefore secretly **equal (algorithmic FLOPs × 1/η)** — a backend-efficiency-weighted comparison, not an architecture comparison. Inverted margin equation: `Δnats_EqW vs qwen = nats_qwen(8,961 ex) − nats_prim(5,584 ex) = −0.0545 / −0.0836 (L=256)` — negative because qwen's lower alg_f (1.024G vs 1.552G) *and* higher η buy 60.5% more examples per executed FLOP. The EqT family inverts through wall-clock: `Δnats_EqT@256 vs llama = nats_llama(1.325x/1.820x more examples in 140 s) − nats_prim = +0.047 / +0.022 < 0.05` — throughput asymmetry (flash vs HD+ALiBi backend, 11.0–11.3 vs 14.9–19.9 ms/step) cancels the per-example quality edge at 1x.

**KG-V3.2-3a (prune) — hidden symmetry assumption: "trained attention mass distribution ≈ synthetic fixture distribution".**
`prune_ratio(ε) = |{(h,q,k) : cum_cert_mass(h,q,k) ≤ ε}| / 2,130,176`; gate assumes `prune_ratio(0.001) ≥ 0.96`, calibrated on the CPU synthetic fixture (98.4375% per prior findings). Observed `prune_ratio(0.001) = 0.4408 / 0.4395`. The inversion isolates the false symmetry per head policy: joint_pos_kmeans heads prune 80–96% of cluster evals, spherical_kmeans heads prune **0–5%** — the trained model's heads 2/3 keep diffuse attention mass that no ε=0.001 certificate can remove.

**KG-V3.2-3b (speed) — hidden optimization assumption: "decode step time ∝ context-attention work O(N·d·L_attn), so 1 attention module vs llama's 5 layers yields ≥ 2x".**
`t_step(arm) = t_fixed(arm) + c·N·d·L_attn(arm)`; gate assumes `t_fixed ≈ 0`. Observed `t_prim = 0.5817 ms > t_llama = 0.5265 ms` with `L_attn = 1 vs 5` → `t_fixed(primary) > t_fixed(llama) + 4·c·N·d`: the primary's fixed per-step cost (HD state update + Conv2-K + fused ALiBi decode dispatch) exceeds llama's entire 4-layer attention saving at N=4,096, width 128. Proven bounds closing the peel: dense algorithmic-FLOPs ratio llama/primary = **1.0822** caps any FLOPs-proportional dense speedup at ≤ 1.08x; `roofline.py` proves sparse crossover `N*(width=128, skip=½) = 35,575 > 4,096` (observed sparse/eager = 0.558x/0.523x at N=4K, consistent); executed-FLOPs ratio 1.1060 ≈ observed throughput ratio 1.1049/1.1058.

**KG-V3.2-4 — hidden precision assumption: "BF16 rounding preserves causality for all trained weights".**
`leak_bf16(W, L=520) = max_{cut ∈ {256,257,512,513,514}} ‖logits_{<cut}(x) − logits_{<cut}(x')‖_∞ = 0` required ∀ arms. Observed: 0.9375 for exactly one (arm, seed) cell (qwen4_mini, seed 370), 0.0 for the other seven. The assumption fails weight-dependently at mantissa-boundary cuts — a numerical edge case, not a uniform architectural property.

---

## 5. SOP-27 Recursive Why-Peel (T1 implementation/harness · T2 environment/calibration · T3 method/gate-design · T4 proven physical/mathematical bound)

**KG-V3.2-1 peel:** L0 gate failed both seeds → L1 all structural records exact (`all_work_time_ok = True`); failure isolated to 3 of 8 margin cells → L2 EqW-vs-qwen cells driven by example asymmetry 5,584 vs 8,961 (η confound); EqT@256-vs-llama cell driven by throughput asymmetry (llama 1.33–1.82x more examples/140 s) → L3 why η lower for FC (0.815 vs 0.976): HD Triton kernel + `efficient_bf16_alibi` backend overhead (exec/alg 1.227 vs 1.025) — T1 candidate, not further isolable from the artifact; why llama throughput higher: flash backend, no HD/Conv2-K per-step work → L4 **bedrock: none proven.** No bound prevents the primary from winning on algorithmic-FLOP-normalized quality — and it does win where unconfounded (EqT@1024: +1.65–1.71 nats vs llama, +0.27–0.30 vs qwen). **Verdict: T3 (currency confound: executed-FLOPs and wall-clock both embed backend efficiency) + T1 (FC backend efficiency gap) + one genuine residual shortfall (EqT@256 vs llama, +0.022–0.047 < 0.05 — real, small, and noisy: seed-371 primary throughput dropped 24.8%). NOT T4.**

**KG-V3.2-3 peel:** L0 failed both seeds → L1 proximal cause `sparse_ok = False` (prune ratio < 0.96); speed conjunct short-circuited but arithmetically false (0.90x vs 2.0x); all VRAM/eager/graph/WD-CSD/cluster evidence passed → L2 why 44% not 96%: per-head split — joint_pos_kmeans heads prune 80–96%, spherical_kmeans heads 0–5%; the 96% threshold was calibrated on the synthetic CPU fixture (98.4375%), not on trained-model attention statistics → L3 why speed 0.90x: primary graph decode does *more* executed work per step (ratio 1.106) and its fused FC decode path carries higher fixed per-step cost than llama's `math_fp32_step` (0.582 vs 0.527 ms/step) → L4 **bedrock (proven): (i) `roofline.py` crossover(128, ½) = 35,575 > 4,096 — no sparse win exists at width 128 below N = 35,575 (width 512 → 8,894; width 1024 → 4,447); (ii) dense alg-FLOPs ratio 1.0822 bounds FLOPs-proportional dense speedup ≤ 1.08x; (iii) observed sparse/eager 0.52–0.56x at N=4K confirms the model.** The 2x@4K/width-128 target lies outside the proven feasible region. **Verdict: prune shortfall = T3 (threshold calibrated on synthetic fixture, not trained statistics) with an open T1/T4 component (whether training can sharpen heads 2/3 mass — unproven from artifact); speed shortfall = T4 for the claim "v3.2 yields 2x decode at 4K/width-128" (falsified, roofline- and ledger-bounded) and T3 for the gate (mis-scaled target — the validator's own comment states sparse speedups belong at width ≥ 1024 / N ≥ 16K+).**

**KG-V3.2-4 peel:** L0 seed 370 FAIL / seed 371 PASS → L1 sole failing cell: qwen4_mini seed-370 BF16 L=520 leak 0.9375; 7 of 8 cells 0.0; FP64 L=32 0.0 everywhere; teardown/post-exit clean both seeds → L2 probe loads *trained* weights → manifestation is weight-dependent; cuts straddle 512 at L=520 → L3 the artifact cannot distinguish (a) BF16 mantissa-boundary rounding divergence (0.9375 ≈ 1 ULP at |logit| ~128) from (b) a length-dependent causality bug beyond position 512 in the qwen4_mini baseline (QSA block indexer / GDN), because FP64 was probed only at L=32 → L4 **bedrock: none proven either way.** **Verdict: T1/T2 (baseline-arm numerical implementation friction, Law 2) pending one CPU-only FP64 L=520 probe on the seed-370 qwen checkpoint; NOT attributable to the primary architecture (primary 0.0 both seeds — Law 4 excluded for the primary).**

**KG-V3.2-2 peel (passed):** L0 pass both seeds → L1 margins enormous (1.0/0.9999/1.0 vs 0.90/0.50/0.99) → L2 mechanism: H2 initialization (Q copied into K, Conv2-K residual taps (1, −1), log-temperature −0.45) + ALiBi/NoPE hybrid gives variable-lag induction essentially at init, retained 1x→4x (copy_uniform retention ~100%) → L3 but the NoPE control reaches parity by EqT (below) — the gate measures end-of-slot state where the control has caught up → L4 bedrock: none; gate passed as designed.

**Cross-cutting peel (deepest finding) — primary vs NoPE control at EqT:** seed 370 macro@1024 0.7210 vs 0.7295, nats@256 1.2595 vs 1.2545 (nope better); seed 371 macro@1024 0.7210 vs 0.7232, nats@256 1.3214 vs 1.3157, nats@1024 1.2479 vs 1.2433 (nope better on both). The primary's advantage is **exclusively early**: same-data@2,048 macro@1024 0.5760/0.5913 vs nope 0.1865/0.2406; EqW@5,584 macro@1024 0.6861/0.6975 vs nope 0.2413/0.2486. Peel: the v3.2 deltas (2 ALiBi heads, Conv2-K, H2 init) are an **injected inductive bias at initialization** (prior knowledge), not an end-state architectural advantage at 140 s/width 128 — the NoPE control acquires the same skill from data by ~130K examples. The claim "hybrid positional/conv bias beats plain NoPE at equal time" is **empirically falsified on both seeds at this scale** (Law-4-grade falsification of that specific design claim; mechanism open); the claim "hybrid bias improves early sample efficiency" is **confirmed** (EqW/same-data macro gaps 0.29–0.45).

---

## 6. Law 2 (prototype/harness friction) vs Law 4 (structural obstruction)

| Finding | Classification | Evidence |
|---|---|---|
| FC backend efficiency η = 0.815 vs llama 0.976 (exec/alg 1.227 vs 1.025) | **Law 2** (kernel/backend efficiency, repairable in principle) | LEDGER + profiled step-0 FLOPs; confounds KG-1 EqW currency |
| qwen4_mini BF16 L=520 leak 0.9375 (seed 370 only) | **Law 2** (baseline-arm numerical friction; T1/T2 pending FP64 L=520 bisect) | §2.5; primary clean both seeds |
| nope seed-370 eager prefill 1.7060 s (41x primary) | **Law 2** (first-call JIT; outside timed window, no gate effect) | §2.3 |
| EqT currency noise across seeds (primary steps −24.8%) | **Law 2** (laptop-GPU clock variance; moves EqT margins ~0.025 nats) | §2.1 |
| 2x exact decode @ width 128 / N=4K | **Law 4** (roofline-proven infeasible region: N* = 35,575; dense ledger bound 1.08x) | §4 KG-3b; `roofline.py` |
| Sparse win @ N=4K / width 128 | **Law 4** (crossover 35,575 > 4,096; observed 0.52–0.56x) | §2.3–2.4 |
| 96% prune @ ε=0.001 on trained model | **T3 gate-calibration** (fixture-derived threshold) over an **open** architectural question (heads 2/3 diffuseness) | §2.4 per-head split |
| Primary ≈ NoPE control at EqT (both seeds) | **Empirical falsification of the hybrid-advantage claim** at this scale (Law-4-grade for that claim; not a proven bound) | §5 cross-cutting |
| Primary's genuine wins (EqT@1024 vs both baselines; KG-2; early sample efficiency) | **Real architectural signal**, currently masked by gate currency confounds | §3 |

---

## 7. Sharpest falsifiable next step — repair or kill (with Arch-Genesis v4 CDQI comparison)

1. **KILL (do not repair): the "2x exact 4K decode @ width 128" claim and the 96%-prune@ε=0.001 threshold as gate criteria for this architecture class at this scale.** Re-scope speed gates to the roofline-proven regime (width 512 → N* = 8,894; width 1024 → N* = 4,447; validator's own comment: width ≥ 1024 / N ≥ 16K+). Re-derive the prune threshold from the *trained* model's `prune_ratio(ε)` curve (measure ε ∈ {1e-2, 1e-3, 1e-4}) instead of the synthetic fixture. Both are proven-bound-driven retractions, not tuning.
2. **REPAIR (validator-level, zero GPU time): de-confound KG-1's currency.** Report margins at equal *algorithmic* FLOPs alongside executed (η-confound removal) and replace the uniform 0.05-margin-across-lengths assumption with length-stratified margins. From the existing artifact: EqT margins vs qwen already pass at both lengths both seeds (+0.208 to +0.303); vs llama pass @1024 (+1.65/+1.71) and fail @256 (+0.047/+0.022) — so even a perfect currency repair leaves exactly one genuine shortfall cell (llama@256 EqT), which must be reported as a real (small, noise-sensitive) 1x-LM parity result, not hidden.
3. **REPAIR (CPU-only, one command): FP64 L=520 causal-leak probe on the seed-370 qwen4_mini checkpoint with op-level bisection** (freeze each sublayer in FP64 one at a time). If the leak vanishes under any single FP64 sublayer → T1 BF16 rounding, fix the baseline's precision path; if it persists in FP64 at L=520 → a genuine length-boundary causality bug in the qwen4_mini baseline (T4 for that baseline) — replace the baseline. Either outcome is sharply falsifiable without GPU time.
4. **STRATEGIC — Arch-Genesis v4 CDQI comparison.** v3.2's three structural shortfalls map one-to-one onto CDQI v4's design claims (`arch_genesis_v4_carbon/ARCH_GENESIS_V4_SPEC.md`): (i) **decode/context scaling** — v3.2 is proven no-win below N = 35,575 @ width 128; CDQI claims **100% KV DRAM bypass on unmatched Markovian queries** via sink-boosted WD-CSD v6 quotient routing + O(d_h²) Frobenius-capped HouseholderDelta (decode work ~independent of N) — directly attacks the KG-3b bedrock; (ii) **attention diffuseness / prune ratio** — v3.2's spherical-kmeans heads retain ~99–100% of mass at ε=0.001; CDQI's CSOT tombstoning + null-sink routing claims to concentrate mass — attacks KG-3a; (iii) **OOD 1x→16x** — v3.2 measured only 1x/4x and its NoPE control reached EqT parity, so durable OOD induction is unproven; CDQI's GMN delay-simplex fiber + symmetric log-cardinality κ(t) claims exact 1-layer induction without RoPE across 1x→16x+ (Recall-vs-Overwrite impossibility bypass). **Recommendation: do not spend another blind v3.2 GPU slot against the same gates.** Either (a) re-scope gates per (1)–(2) and rerun v3.2 once to confirm its genuine quality wins (EqT@1024 vs both baselines, KG-2, early sample efficiency) under a de-confounded currency, or (b) pivot the decode/prune/long-OOD program to CDQI v4, whose design claims target exactly the proven v3.2 bedrock. The keep-worthy v3.2 result is **early sample efficiency** (EqW macro@1024 0.69–0.70 vs NoPE control 0.24–0.25 at 5.6K examples) — if small-scale sample efficiency is the program goal, the sharpest test is one controlled follow-up with η-matched backends (or algorithmic-FLOP currency), not another 140 s blind slot.

---

## 8. Proven bounds vs. open hypotheses (explicit separation)

**Proven (from artifact + sealed validator + roofline.py):** all gate arithmetic in §3; η spread 0.815–0.976; EqW example asymmetry 5,584 vs 8,961/6,176; EqT throughput asymmetry 1.33–1.82x; prune ratios 0.4408/0.4395 with per-head split; speed ratios 0.905x/0.904x vs 2.0x required; sparse crossover N* = 35,575 @ width 128; dense alg-FLOPs bound 1.0822x; qwen seed-370 BF16 leak 0.9375 with FP64 L=32 = 0.0 everywhere; primary-vs-NoPE EqT parity on both seeds; primary EqT@1024 wins (+1.65–1.71 nats vs llama, +0.27–0.30 vs qwen).
**Open (not determinable from the artifact; zero speculation offered):** the op-level mechanism of the qwen4_mini BF16 L=520 leak (FP64 was never probed at L=520); whether training can sharpen spherical-kmeans head mass to raise `prune_ratio(0.001)`; whether FC backend η can be raised toward llama's 0.976 by kernel engineering; whether the primary's EqT@256-vs-llama shortfall (+0.022–0.047 nats) is stable across more seeds given the observed ±25% EqT currency noise; 2x/8x/16x OOD behavior (no records exist).
