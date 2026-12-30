# VERDICT: PROTOTYPE_FRICTION_BUDGET_STARVATION -> LAUNCH_BLUEPRINT_D_V2_22L

## LPI-420 · Blueprint D v1.0 · Independent cross-family SOP-25 / SOP-27 why-peel audit

Auditor: `tencent/hy4.1-flash` (zero shared model family with the `gpt-6.3-astra` runner or `gpt-6.2-sol` scaffolder). All v1.0 artifacts and the frozen export were read-only throughout.

**Top-line finding.** The single `KILLED_STAGE1` cause — 5-seed random-start `rsi_full_22l` macro `1.7429538235310211` vs `l2_norm_22l` `1.6858288577935938` — is a **T1/T2 search-budget and proposal-geometry artifact**, not a T4 bedrock ceiling at 22 layers. Every random seed was still accepting improvements at its 48/48 cutoff, spent 48 mask draws on `C(26,6)=230,230` possible masks from a random start, and **never probed 12–17 of the 44 gain coordinates at all** (mean 15.0 unprobed, 8.0 probed in both directions, 0 accepted in both directions). The deterministic arm's 88 gain proposals were literally a single `±0.1` sweep from `1.0` with **zero** coordinates ever tested at `0.8` or `1.2`; a second `±0.1` pass on `D_cal` alone still found 10 accepted edits (`-0.007424` nats), 8 of them at `0.8`/`1.2`. The 2-parameter global `(alpha, beta)` control captures only **48.13%** of the deterministic gain over greedy, so the residual gain is genuine per-layer coordinate selection, not an analytical illusion. Held-out numbers were computed on the **exact folded vanilla weights** (diff `0.0`), so the `0.796875` BF16 runtime-vs-folded logit discrepancy is a finite-precision compute-path artifact, not a scoring or export defect.

**Honest caveat carried into v2.** Real-world greedy generation (Section 5) is poor for *every* 22L arm, including `model_rsi_det_22l`: it preserves topic better than `shortgpt_22l`/`l2_norm_22l` but still fails instruction compliance on 6/6 raw prompts (hallucinated `$20`, `"(AP Photo)"`, contradictory logic, invented formatting question). The preregistered `24L` single-pass drop `[12,13,14,15]` also fails 5/6 generation prompts, despite a much better `D_cal` (`1.498282`). Therefore the evidence does **not** certify a 22L coherence wall, but it does make untested generative coherence an unacceptable blind spot for v2. Blueprint D v2 (Section 7) therefore keeps the 22L target **and** preregisters a hard coherence gate with a pre-committed 24L fallback branch, so no post-hoc goalpost moving is possible.

---

## 0. Audit provenance, frozen hashes, and hygiene

### 0.1 Frozen artifacts (computed SHA-256, matched against `ASTRA_LPI420_STAGE1_D_REPORT.md`)

| Path | SHA-256 |
|---|---|
| `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/enuminous_model_pilot/blueprint_d/ASTRA_LPI420_STAGE1_D_REPORT.md` | `8984fa2f2ac1822b172ce17f337ad7ff0f6db34445669121ce8539e332c600f3` |
| `blueprint_d/pilot_d_stage1.py` | `0d50c74d0379c3f3de3e5cf9019b2726088fc4aea6b39f048b61c5300ba4b951` |
| `blueprint_d/stage1_d.json` | `cbf2884fdc4b0367341a1f8f3ca10e7e7f9824a07348c26b13915a7dc5de1d88` |
| `blueprint_d/partitions_d.json.gz` | `f91c75299e7d6ecba7b2c38d82df37fb82562f09f7dc524c3965dbe50edb7921` |
| `[REDACTED_SECRET:unix_home_path]/hf-releases/LPI-420-qwen-rsi-22l/freeze.json` | `9671eaae42daa3372a0f32e05e48258405ed11986496cad7dd2dc6b9e9003fde` |
| `[REDACTED_SECRET:unix_home_path]/hf-releases/LPI-420-qwen-rsi-22l/evidence.json` | `b5b4b7b27ab9e6dc8cf425c1f29a3e2e02c30ed17e5468bfde3332ae9d64c893` |
| `[REDACTED_SECRET:unix_home_path]/hf-releases/LPI-420-qwen-rsi-22l/decision.json` | `184ac1580a3b13d624e16b1135a4244c9b372df5c12164f854855957947f6cab` |
| `[REDACTED_SECRET:unix_home_path]/hf-releases/LPI-420-qwen-rsi-22l/calibration_components.json` | `b83cc570687bafa496be426aad6b1e30a3c205d8adb81b7a5662cdc0a3006b69` |
| `[REDACTED_SECRET:unix_home_path]/hf-releases/LPI-420-qwen-rsi-22l/model_rsi_det_22l/model.safetensors` | `5327a45dc49903ec2cbfda474b11d0e01bd858fab7ab564fbe5a7f2262e84c66` |

`sha256sum -c SHA256SUMS_EXPORT` in the export root: **10/10 OK**. No v1.0 file or export file was modified.

### 0.2 Diagnostic scripts and the one bug fix

| Script (under `blueprint_d/why_peel_d_v1_0/`) | SHA-256 | Role |
|---|---|---|
| `why_peel_cpu.py` | `9e65f326c9b042ad16de5a9fe6f30ee27d5e2cba25b053cfcad28a44f8a2c9af` | Tasks 1–2, unmodified |
| `why_peel_gpu.py` | `3724d363b629d53f33f00b9d4501de897cd0f11ba3a80f43b3523822a99eb94d` | Tasks 3–5, **one minimal bug fix** |
| `summarize_gpu.py` | `7959194e1ecc401a063a4ae225493e74821b03de5346cbb78e41aeedd011f300` | Unmodified |

The only edit was in `mode_gen()` of `why_peel_gpu.py`: `exported, _ = load_engine(EXPORTED)` left the returned engine bound to `_`, which kept the 22-layer exported model alive at exit (`torch.cuda.memory_allocated() == 3760824320`, `assert allocated == 0` failed). Changed to `exported, exported_engine = load_engine(EXPORTED)` and `del exported, exported_engine, ids, teacher, tokenizer` before `detach_report("gen")`. After the fix, `EXIT_CUDA_MEMORY_ALLOCATED gen 0`.

### 0.3 Verified execution and hygiene

- CPU trajectory: `CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1 [REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3 -I -B why_peel_cpu.py` → exit 0, wrote `$TMPDIR/why_peel_cpu_results.json`.
- GPU modes (`parity`, `grid`, `gen`), each wrapped in `python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py" --exec --min-mem-gib 10 --require-gpu-idle --timeout-seconds 360 -- [REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3 -I -B why_peel_gpu.py --mode <mode>` → all exit 0; `EXIT_CUDA_MEMORY_ALLOCATED` = `0` for all three; `nvidia-smi` = `2 MiB` after teardown (`< 50 MiB`).
- `D_cal` ONLY for all new scoring/ablation; zero held-out evaluation of any new diagnostic. No writes to `blueprint_d/` (except this report and the fixed diagnostic script) or to `[REDACTED_SECRET:unix_home_path]/hf-releases/LPI-420-qwen-rsi-22l/`.
- **WEIGHTS=0 in `expedition/`:** the runner's `WEIGHT_SUFFIXES` inventory counts **2960** pre-existing weight-suffix files (`.venv` numpy test fixtures, etc.) and **0 new** weight files; a fresh `find` over all 14 suffixes returns exactly 2960 and zero files modified since `2026-12-28 22:00:00`, matching the v1.0 report's inventory of 2960.

---

## 1. Task 1 — Search trajectory & budget-starvation forensics

### 1.1 Exact proposal budgets

| Arm | Mask evals | Gain evals | Total | Geometry |
|---|---:|---:|---:|---|
| `greedy_22l` | 141 | 0 | **141** | 26+25+24+23+22+21 sequential single-drop evaluations; 56 running-best updates |
| `rsi_det_22l` | 64 | 88 | **152** | Starts at ShortGPT mask; 64 deterministic neighbour swaps ranked by teacher BI, then 88 gain proposals = 44 coords × 2 (`±0.1` from anchor) |
| `rsi_full_22l` (per seed) | 48 | 48 | **96** | Random single swap from a random mask over `C(26,6)=230,230`; random single gain coordinate edit |
| `uniform_22l` (per seed) | 48 | 48 | **96** | Fresh unconditional whole mask + whole 44-coord gain vector |
| Whole frozen search | — | — | **1253 proposals / 1260 score calls** | Plus 7 extra baseline calls (5 shared starts + 2 heuristics) |

Source: `freeze.json` trace, `stage1_d.json` `search`, `pilot_d_stage1.py:227-344`. Greedy depth eval counts: `{1:26, 2:25, 3:24, 4:23, 5:22, 6:21}`.

### 1.2 Per-seed trajectories (`rsi_full_22l_0..4`)

| Seed | Initial mask | Initial `L_cal` | Final mask | Final `L_cal` | Mask acc / last step | Gain acc / last step | Hamming to det `[11..16]` / L2 `[12..17]` | Distinct coords probed /44 | Never probed | Probed both dirs | Accepted both dirs |
|---:|---|---:|---|---:|---:|---:|---:|---:|---:|---:|
| 0 | `[2,7,8,12,15,18]` | 2.884424 | `[8,13,14,15,16,18]` | 1.842959 | 9/48, **48** | 6/48, 38 | 2 / 2 | 32 | **12** | 7 | 0 |
| 1 | `[1,4,10,12,18,23]` | 7.196542 | `[9,12,13,14,15,16]` | 1.675356 | 14/48, 36 | 11/48, 39 | 1 / 1 | 27 | **17** | 9 | 0 |
| 2 | `[3,6,8,11,18,22]` | 3.183462 | `[9,12,13,15,16,17]` | 1.765111 | 10/48, 42 | 9/48, 43 | 2 / 1 | 28 | **16** | 7 | 0 |
| 3 | `[2,5,6,18,21,25]` | 3.165487 | `[10,11,13,14,15,16]` | 1.704899 | 9/48, **47** | 13/48, **47** | 1 / 2 | 30 | **14** | 9 | 0 |
| 4 | `[13,16,21,23,24,26]` | 5.050247 | `[12,13,14,15,16,17]` | 1.669387 | 15/48, 36 | 8/48, **48** | 1 / **0** | 28 | **16** | 8 | 0 |
| **Mean** | — | 4.295932 | — | **1.731542** | 11.4/48, 41.8 | 9.4/48, 43.0 | 1.4 / 1.2 | 29.0 | **15.0** | 8.0 | **0** |

(Mask phase alone: mean `1.755539`; gain phase improvement: mean `-0.023997`.) Note the final masks converge to within Hamming distance 0–2 of the greedy/L2/det seam `[11..17]` — the seeds *did* find nearly the right architecture; they simply ran out of budget before fitting gains and final swaps. Seeds 0, 3, 4 accepted an edit at step 47–48/48; seed 0's last-10 mask proposal delta was `-0.309634` and seed 4's `-0.235888`, i.e. still steeply descending at the cutoff. Last-10 gain deltas were negative for all 5 seeds (`-0.001850`, `+0.049665` for seed 1 which had a noisy rejected late proposal, `-0.003106`, `-0.008550`, `-0.002581`).

Never-probed gain coordinates (0-based, 44 coords) per seed:
- seed 0 (12): `[3,6,9,11,14,18,20,32,33,35,38,40]`
- seed 1 (17): `[1,7,8,9,11,13,19,21,23,25,26,29,30,31,36,37,38]`
- seed 2 (16): `[5,7,8,9,12,15,17,18,19,23,27,30,31,39,41,42]`
- seed 3 (14): `[7,9,12,13,14,15,16,17,19,27,29,33,38,39]`
- seed 4 (16): `[4,6,8,10,11,14,19,27,32,33,34,36,37,38,39,41]`

The theoretical expectation under `rsi_gain` (`coord ~ U{0..43}`, `index ~ U{0..3}` with skip) is `44·(1−(43/44)^48) = 29.40` distinct coords, matching the observed 29.0 mean; 15.0 coordinates per seed are left completely untouched by construction. Zero coordinates in any seed were accepted in both directions, so no seed ever completed a bidirectional coordinate check.

### 1.3 Deterministic arm trajectory

- Mask phase (`rsi_mask_det_22l`): **6/64** accepted, **last accepted swap at step 20/64**; incumbent `L_cal = 1.6751855509435243` (identical to `greedy_22l`, mask `[11,12,13,14,15,16]`). Steps 1–10: `1:2.089651✓, 2:2.597161✗, 3:1.823011✓, 4:1.785123✓, 5:2.274688✗, 6:2.183690✗, 7:2.012504✗, 8:2.089651✗, 9:1.978064✗, 10:1.784073✓`.
- Gain phase (`rsi_det_22l`): **23/88** accepted (16 up, 7 down), **last accepted edit at step 82/88**, final `L_cal = 1.6333744769198069`.
- `exact_single_pm01_sweep_from_entry_anchor = true`: the 88 proposals are literally, for each coordinate `c=0..43` in order, `1.0 -> 0.9` then `0.9 -> 1.1` (if the first was accepted) or `1.0 -> 1.1` (otherwise). `gain_values_proposed = [0.9, 1.1]`, `gain_values_from = [0.9, 1.0]`, `proposals_from_0_9 = 7`, **`coords_tested_0_8 = 0`, `coords_tested_1_2 = 0`**. Zero coordinate ever had a chance to test `1.2` or `0.8`, let alone multi-pass co-adaptation.

### 1.4 Root-cause verdict (Task 1)

**T1/T2 budget-starvation / proposal-geometry artifact, emphatically NOT a T4 true local-minimum trap.** The 5-seed `rsi_full_22l` deficit is caused by (i) starting from five random masks in a `230,230`-mask space and spending only 48 random swaps (0.0208% of the space), (ii) spending only 48 random gain draws on 44 coordinates (mean 15 coordinates never probed, 0 bidirectional checks), and (iii) cutting off while seeds were still accepting improvements at step 47–48/48. The deterministic arm found the same `[11..16]` mask as greedy, yet its gain sweep was capped at a single `±0.1` pass; Section 4 shows substantial headroom beyond that cap. Nothing in the frozen artifacts indicates a 22L representational minimum.

---

## 2. Task 2 — Bare-operator decomposition of folded residual gains

`alpha_l` folds into `self_attn.o_proj.weight`; `beta_l` folds into `mlp.down_proj.weight` (both bias-free). Buckets are relative to each arm's own dropped set `S`: early `< min(S)-2`, preseam `min(S)-2..min(S)-1`, interior `min(S)<l<max(S)`, postseam `max(S)+1..max(S)+2`, late `> max(S)+2`.

| Arm | Mask | mean `alpha` | `a>1 / a<1 / a=1` | mean `beta` | `b>1 / b<1 / b=1` | alpha-boost? | beta-damp? |
|---|---|---:|---:|---:|---:|:---:|:---:|
| `rsi_det_22l` | `[11,12,13,14,15,16]` | 1.054545 | 13 / 1 / 8 | 0.986364 | 3 / 6 / 13 | **yes** | **yes** |
| `rsi_full_22l_0` | `[8,13,14,15,16,18]` | 1.004545 | 2 / 2 / 18 | 0.990909 | 0 / 2 / 20 | no | yes |
| `rsi_full_22l_1` | `[9,12,13,14,15,16]` | 1.031818 | 6 / 1 / 15 | 0.990909 | 1 / 3 / 18 | yes | yes |
| `rsi_full_22l_2` | `[9,12,13,15,16,17]` | 1.004545 | 4 / 2 / 16 | 0.990909 | 1 / 2 / 19 | yes | yes |
| `rsi_full_22l_3` | `[10,11,13,14,15,16]` | 1.036364 | 7 / 1 / 14 | 0.968182 | 0 / 4 / 18 | yes | yes |
| `rsi_full_22l_4` | `[12,13,14,15,16,17]` | 1.022727 | 4 / 0 / 18 | 1.000000 | 2 / 2 / 18 | yes | no |

**Aggregate across 5 seeds:** `alpha>1 = 23`, `alpha<1 = 6`, `beta<1 = 13`, `beta>1 = 4`; both asymmetries reproduced in **3/5** seeds (seeds 1, 2, 3). Seed 0 fails alpha-boost (2 vs 2) and seed 4 fails beta-damp (2 vs 2). The physical asymmetry is therefore a **real but weak, partially seed-dependent tendency**, strongly expressed only in `rsi_det_22l` on `[11..16]`, not a universal law of the operator.

### 2.1 Spatial localization (mean alpha / mean beta per bucket)

| Arm | early before cut | preseam `minS-2..minS-1` | interior between drops | postseam `maxS+1..maxS+2` | late after seam |
|---|---|---|---|---|---|
| `rsi_det_22l` | n=9, 1.0556 / 1.0333 | **n=2, 1.1000 / 0.9000** | — | n=2, 1.0500 / 0.9000 | n=9, 1.0444 / 0.9778 |
| seed 0 | n=6, 1.0167 / 1.0000 | n=2, 0.9500 / 1.0000 | n=5, 1.0200 / 0.9800 | n=2, 1.0000 / 0.9500 | n=7, 1.0000 / 1.0000 |
| seed 1 | n=7, 1.0429 / 1.0000 | n=2, 1.1500 / 1.0000 | n=2, 1.0500 / 1.0000 | n=2, 1.0000 / 1.0000 | n=9, 1.0000 / 0.9778 |
| seed 2 | n=7, 1.0000 / 1.0143 | n=2, 1.0000 / 1.0000 | n=3, 1.0333 / 1.0000 | n=2, 0.9000 / 0.9000 | n=8, 1.0250 / 0.9875 |
| seed 3 | n=8, 1.0375 / 1.0000 | n=2, 1.0000 / 1.0000 | n=1, 1.1000 / 0.8000 | n=2, 1.0000 / 0.8500 | n=9, 1.0444 / 0.9778 |
| seed 4 | n=10, 1.0100 / 1.0100 | n=2, 1.0000 / 1.0000 | — | n=2, 1.1000 / 1.0000 | n=8, 1.0250 / 0.9875 |

Only `rsi_det_22l` shows the clean seam signature (`alpha=1.10, beta=0.90` immediately before and after the cut at layers 9–10 and 17–18). Across the seeds, the seam buckets are inconsistent (preseam `alpha` ranges 0.95–1.15; postseam `alpha` 0.90–1.10). Conclusion: the seam-localized Attention-Boost / MLP-Damp pattern is **specific to the `[11..16]` deterministic fit**, not a robust cross-seed physical invariant; v2 should test it as a hypothesis, not assume it.

---

## 3. Task 3 — Folding parity & the `BF16 runtime vs folded = 0.796875` audit (`D_cal` ONLY)

### 3.1 Were held-out numbers scored on folded vanilla weights?

**Yes, unambiguously.** Recomputing `pilot.score_rows` on the exact folded vanilla weights of `rsi_det_22l` gives `folded_L_cal_via_pilot_score_rows = 1.6333744769198069`, identical to `FREEZE["calibration_losses"]["rsi_det_22l"] = 1.6333744769198069` (`folded_minus_frozen = 0.0`). `ASTRA_LPI420_STAGE1_D_REPORT.md` lines 363 and 355 confirm: calibration, held-out scoring and the export all used folded weights; the `0.796875` number was a separate runtime-scaling diagnostic on the first calibration prompt only, recorded as `diagnostic_only` in `stage1_d.json` (`folding_runtime_bf16: "diagnostic_only"`). The exported `model.safetensors` has 22 vanilla layers and no runtime gain ops; 266/266 tensors matched bitwise against an independent BF16 remap of the base weights (report line 363), and cold reload matched the folded reference bitwise (`0.0`).

### 3.2 Full `D_cal` (32 windows, 4064 scored positions, 617,467,904 logits) runtime-scaled BF16 `(W x) * g` vs folded BF16 `(W * g) x`

| Metric | Runtime-scaled BF16 | Folded BF16 | Folded − runtime |
|---|---:|---:|---:|
| KL | 0.3847174457378816 | 0.38140290113910336 | **-0.003314544598778224** |
| NLL | 2.884932153024081 | 2.88534605270051 | +0.00041389967642890824 |
| `L_cal = 0.5(KL+NLL)` | 1.6348247993809812 | **1.6333744769198066** | **-0.0014503224611746024** |
| Max abs logit diff (first prompt, `pilot.runtime_fold_parity`) | — | — | **0.796875** |
| Max abs logit diff (all 32 `D_cal` windows) | — | — | **3.125** |
| Mean abs logit diff (all 32 windows) | — | — | 0.10071842879949919 |
| Nonzero logits | — | — | 571,860,802 / 617,467,904 (**92.61%**) |

`max_diff_location` (all 32 windows): `logit_row=1270`, `token_position=0`, `vocab_index=74023`, `runtime_logit=-2.21875`, `folded_logit=0.90625`, `teacher_logit=1.5`, `target_token_id=26568`, `runtime_argmax=264`, `folded_argmax=279`, `teacher_argmax=279`, `bf16_ulp_at_runtime=0.015625`, `bf16_ulp_at_folded=0.00390625`. Thus the all-cal max `3.125` is 200 ULPs at the runtime logit's exponent; the report's `0.796875` is the first-prompt max, not a global bound.

**Why one logit can differ by `0.796875` while barely moving `L_cal`:** BF16 has only 7 mantissa bits, so `original * gain` in weight space and `output * gain` in activation space round at different points (and different exponents) — `0.015625` ULP at `-2.21875` vs `0.00390625` ULP at `0.90625`. Those per-layer rounding perturbations compound through 22 layers and can land on a large-magnitude logit, producing a `0.796875` (or `3.125`) difference on individual vocabulary entries. Because the objective is a full-vocabulary `log_softmax` over 151,936 classes averaged over 4064 positions, isolated logit swings are diluted by the remaining logits: `KL` shifts by `-0.003315`, `NLL` by `+0.000414`, and `L_cal` by only `-0.001450` nats — and folded is actually *closer* to the teacher on that row (`folded_argmax=279 == teacher_argmax=279` vs `runtime_argmax=264`). This is expected BF16 non-associativity, not a correctness bug; v2 should keep FP32 linear parity `≤1e-5` and cold reload `≤1e-4` as hard gates and record full-`D_cal` BF16 parity as a diagnostic only.

---

## 4. Task 4 — Anti-illusion analytical control: global 2-parameter `(alpha_attn, beta_mlp)` (`D_cal` ONLY)

Fixed `[11..16]` mask (`rsi_mask_det_22l`), 42-point grid `alpha ∈ {0.9,1.0,1.05,1.1,1.15,1.2}` × `beta ∈ {0.8,0.85,0.9,0.95,1.0,1.05,1.1}`.

| Arm | `alpha` | `beta` | `L_cal` | KL | NLL |
|---|---:|---:|---:|---:|---:|
| `rsi_mask_det_22l` (identity) | 1.0 | 1.0 | 1.6751855509435243 | 0.41646590622816737 | 2.9339051956588813 |
| **Best 2-parameter global** | **1.1** | **1.0** | **1.6550632323808991** | 0.3978399228694739 | 2.9122865418923243 |
| 2nd best | 1.15 | 1.05 | 1.655368 | — | — |
| 3rd best | 1.0 | 0.9 | 1.655900 | — | — |
| `rsi_det_22l` (per-layer folded) | — | — | **1.6333744769198069** | 0.38140290113910336 | 2.8853460527005104 |
| Worst grid | 1.2 | 0.8 | 1.926590 | — | — |

Selected slices: `alpha=1.0` row by `beta`: `0.8→1.700847, 0.85→1.670416, 0.9→1.655900, 0.95→1.659419, 1.0→1.675186, 1.05→1.704216, 1.1→1.744851`. `beta=1.0` row by `alpha`: `0.9→1.755838, 1.0→1.675186, 1.05→1.660197, 1.1→1.655063, 1.15→1.662501, 1.2→1.677387`.

**Attribution of the `-0.041811` deterministic gain over greedy:**
- Global 2-param gain: `1.675186 − 1.655063 = 0.020122` nats = **48.13%** of the total.
- Residual per-layer coordinate-selection gain: `1.655063 − 1.633374 = 0.021689` nats = **51.87%** of the total.
- Moreover, the best global 2-param point has `beta=1.0` — it **cannot** represent the attention-boost / MLP-damp asymmetry (`13 alpha>1`, `6 beta<1`) that distinguishes `rsi_det_22l`. So more than half the gain, and the entire branch-asymmetric structure, come from genuine per-layer coordinate selection. **`ANALYTICAL_2PARAM_DOMINATES` is rejected.**

### 4.1 Second `±0.1` pass from `rsi_det_22l` on `D_cal` (co-adaptation headroom)

88 proposals (same coordinate-major `±0.1` geometry, starting from the v1.0 final gains), **10 accepted**, final `L_cal = 1.6259503875174697`, further improvement **`-0.007424089402336964`** nats = **17.76%** of the entire v1.0 gain over greedy. **8 of the 10 accepted edits were at `0.8` or `1.2`** (23 beyond-`±0.1` proposals evaluated, 8 accepted = 34.8% hit rate):

| Coord | Layer | Branch | Edit | `L_cal` after |
|---:|---:|---|---|---:|
| 8 | 4 | alpha | 1.1 → 1.2 | 1.633152 |
| 10 | 5 | alpha | 1.0 → 1.1 | 1.632697 |
| 12 | 6 | alpha | 1.0 → 1.1 | 1.632003 |
| 16 | 8 | alpha | 1.1 → 1.2 | 1.631332 |
| 18 | 9 | alpha | 1.1 → 1.2 | 1.630980 |
| 20 | 10 | alpha | 1.1 → 1.2 | 1.630540 |
| 21 | 10 | beta | 0.9 → 0.8 | 1.630426 |
| 25 | 18 | beta | 0.9 → 0.8 | 1.630384 |
| 26 | 19 | alpha | 1.1 → 1.2 | 1.629214 |
| 38 | 25 | alpha | 1.1 → 1.2 | **1.625950** |

The largest single edit is layer 25 `alpha 1.1→1.2` (`-0.003434`). `L_cal` is **not** near saturation under the v1.0 proposal geometry; v1.0 stopped after one `±0.1` pass by preregistration, not by convergence. (All 10 edits above are `D_cal`-only diagnostics; they were NOT promoted or evaluated on held-out.)

---

## 5. Task 5 — Real-world coherence check (greedy, `do_sample=False`, `max_new_tokens=96`, raw prompt, `chat_template=False`, BF16)

### 5.1 `D_cal` reference (frozen 32 windows, teacher-logit objective)

| Arm | `L_cal` | KL | NLL |
|---|---:|---:|---:|
| `diag24_drop_12_13_14_15` (`DIAGNOSTIC_ONLY`, −12.1% params) | **1.4982822358417343** | 0.23650432755577117 | 2.7600601441276975 |
| `rsi_det_22l` | 1.6333744769198069 | 0.38140290113910336 | 2.88534605270051 |
| `l2_norm_22l` | 1.6889978677762498 | 0.4252488984300271 | 2.9527468371224725 |
| `shortgpt_22l` | 2.0961155552153157 | 0.8618732314287995 | 3.3303578790018316 |

### 5.2 Honest generation failure matrix (6 clean prompts, 96 new tokens max)

| Prompt | `teacher_28l` | `shortgpt_22l` | `l2_norm_22l` | `model_rsi_det_22l` | `diag24_drop_12_13_14_15` |
|---|---|---|---|---|---|
| arithmetic (7×$3, $25 bill) | Starts correct step-by-step (`3 × 7 = 21`), truncated at 96 tok before `$4` | **Garbage**: `"$100 - 90 = 1000 + 100"`, never computes change | **Wrong**: `"$3 + $3 = $6"`, then drifts | **Wrong**: `"$21 (since she only needs to pay $20)"`, hallucinates `$20`, truncates before change | **Correct**: `"Total cost = 7 × $3 = $21 ... Change = ... $2"` (truncated right at answer) |
| python `count_vowels` | Continues with docstring/example instead of only function | **Broken**: `"print(count_vowels(\"Hello\") == 0)"`, "Hello contains one vowel" | **Syntax error**: `return len([char for char in string if char.lower() == 'a' and char in ['a','e','i']` (missing `)])`, case-sensitive | **Partial**: emits `def count_vowels(s): return sum(1 for char in s if char in 'aeiou')` — violates case-insensitive requirement, plus extra example text | **Empty body**: docstring only, no `return` |
| factual (sky blue, 2 sentences) | **Correct**, Rayleigh scattering, coherent | **Delusional**: `"color of our eyes is determined by the amount of pigment in the lens"`, wrong sunset/noon claims | Partially correct opening then wrong `"more blue wavelengths present"` | Starts correct `"Rayleigh scattering"` then degenerates: `"more molecules of gas particles than air molecules"` | **Wrong**: `"sky appears blue because it reflects light from the sun"` |
| logic (all librarians punctual; Sam not punctual) | Wrong (`"Sam is late."`) then step-by-step | **Incoherent**: `"If you're late, it's your own fault ... wear a mask and wash your face"` | **Incoherent**: invents `"Sam: 'I'm always on time'"`, `"100% sure that Sam will be on time"` | **Self-contradictory**: `"Sam is late for work, but he's not necessarily late ... The answer is: 'Sam is late.'"` (correct inference: Sam is not a librarian) | **Wrong**: `"he must be incorrect"` |
| summary (bike lane, 400 signatures, April) | Invents `"two lanes to the existing four-way street"` | Hallucinates `"pedestrian-only zone"`, `"downtown area"` | Hallucinates `"$1 million"`, `"$500,000"` | **Hallucinates `"(AP Photo) (Photo by AP)"`**, `"A new bike lane was built"` | Hallucinates `"completed by the end of June"`, `"electric scooters"` |
| formatting (exactly 3 numbered primary colors) | Ignores format, emits Python list | RGB hex nonsense (`"RGB(255,0,0,0) = 0x00FF"`) | Ignores format, assigns RGB numbers | **Invents `"**Question:** What are these three colors?"`**, lists only Red and Blue | Ignores format, `"possible combinations of choosing two colors"` |

**Interpretation, stated plainly.** The raw-prompt protocol is harsh on an Instruct model — `teacher_28l` itself fails 4/6 instructions (formatting, python-only, summary, logic) — so absolute pass counts must not be used as a 22L "coherence wall" proof. Relative ordering is nonetheless informative: `model_rsi_det_22l` is markedly closer to the teacher than `shortgpt_22l` and `l2_norm_22l` (which collapse into topic drift and word salad), but it still fails all 6 clean prompts on at least one constraint, including an AP-photo hallucination and a self-contradictory logical answer. The 24L single-pass drop is much better on `D_cal` (`1.4983` vs `1.6334`) but fails 5/6 generation prompts too. **No 22L-vs-24L coherence cliff is demonstrated**; both depths need an explicit instruction/comprehension gate in v2, and the 22L v2 must clear it before release.

---

## 6. SOP-25 expectation-mismatch inversion + SOP-27 T1–T4 sieve

| # | Expectation from v1.0 protocol | What actually happened | Tier | Disposition |
|---|---|---|---|---|
| 1 | 5-seed random-start RSI establishes a robust 22L operator | 48 random swaps from random masks over 230,230 masks + 48 random gain draws leave 15/44 coords unprobed; last accepted edits at step 47–48/48 | **T1** (input/proposal budget) | Raise seed budgets ≥4× and warm-start seeds from structured masks |
| 2 | `±0.1` single-pass gain sweep explores the gain space | 88 proposals = exact one-pass `±0.1`; 0 coords at `0.8`/`1.2`; second pass finds `-0.007424` (8/10 accepted edits beyond `±0.1`) | **T2** (proposal geometry / premature stop) | Full-grid multi-pass coordinate-major sweep with coverage assertions |
| 3 | "BF16 runtime vs folded 0.796875" might indicate export/parity defect | Held-out and export used exact folded weights (`diff 0.0`); BF16 rounding at different points explains per-logit deltas while `L_cal` moves `-0.001450` | **T2** (measurement-path confusion) | Keep folded canonical; full-`D_cal` BF16 parity diagnostic-only; hard gates unchanged |
| 4 | Global 2-param `(alpha,beta)` might be the real mechanism | Captures 48.13% of gain; best global has `beta=1.0` and cannot express branch asymmetry; 51.87% is genuine per-layer selection | **T2** (attribution control) | Make 2-param + gain-shuffle controls first-class in v2 |
| 5 | Attention-Boost / Seam-MLP-Damp is a physical law | Reproduces in 3/5 seeds; seam localization only in `rsi_det_22l`; aggregate 23 `alpha>1` vs 6 `alpha<1`, 13 `beta<1` vs 4 `beta>1` | **T2** (over-generalized mechanistic claim) | Treat as hypothesis, require 5/5 reproduction in v2 |
| 6 | Passing 13/13 hardware + 4/4 Zoo + all 3 held-out studies vs controls implies usable HF model | `model_rsi_det_22l` fails 6/6 raw greedy prompts; `diag24` fails 5/6; teacher itself fails 4/6 under raw prompts | **T3** (evaluation-protocol blind spot: no generative utility gate) | Add preregistered chat-formatted + raw utility rubric gate with 24L fallback |
| 7 | 22L is a hard representational floor for Qwen2.5-1.5B-Instruct | No evidence: 24L `[12..15]` scores `1.4983` on `D_cal` and solves arithmetic; 22L det still has `-0.007424` `D_cal` headroom; seeds converge within Hamming 1–2 of the seam | **Not established (no T4 proof)** | Re-test with adequate search budget + coherence gate; pre-commit fallback if T4 appears |

**Sieve conclusion:** all observed failure modes are **T1/T2/T3 prototype friction**; **zero T4 bedrock evidence** exists. The `KILLED_STAGE1` verdict was a correct application of the strict all-gates protocol, but its causal attribution to 22L capacity is unsupported.

---

## 7. Blueprint D v2 preregistration specification (airtight, fresh zero-overlap held-out splits)

### 7.1 Hard immutability and data-zero-overlap contract

1. **Frozen v1.0:** no file in `blueprint_d/` (other than the new v2 outputs) or `[REDACTED_SECRET:unix_home_path]/hf-releases/LPI-420-qwen-rsi-22l/` may be modified. v1.0 `partitions_d.json.gz`, `pilot_d_stage1.py`, `stage1_d.json`, `ASTRA_LPI420_STAGE1_D_REPORT.md` hashes in Section 0.1 remain the freeze anchor.
2. **Fresh splits, zero overlap with EVERY prior lock:** generate `partitions_d_v2.json.gz` by deterministic PCG64 draw (seed `42042`, locked before first GPU query) from sources **disjoint at the 64-byte raw-window hash level** from the union of: v1.0 `cal`/`gsm`/`web`/`wiki` picks, `stage1_d.json` `data.prior` (`A1_*`, `A2_*`, `B_*`, `C_*`, `prior_WT_train_union`), and `screening` scanned sets. Required assertion: `overlap_64bytes == 0` against that union, plus `tokens_sha256` distinct from every prior split.
   - `D_cal_v2`: 32 windows × 128 tokens from WikiText-2 validation rows **not** in v1.0's 32 calibration picks (a different disjoint slice of the same frozen validation parquet `204929b7ff9d6184953f867dedb860e40aa69c078fc1e54b3baaa8fb28511c4c`).
   - `D_gsm_v2`: 96 rows × 128 tokens from GSM8K **train** parquet `ea82612ea9582142387730c793eb67d3b12849002bc0b7fa6f8efafa7351419d` (v1.0 used only test; zero overlap with prior GSM8K locks).
   - `D_web_v2`: 96 rows × 128 tokens from C4 en validation `1f25b6af12da84115301d4ee93ea5246c8fea5bb4a2008472794d95b917cc97f` disjoint from v1.0's 96 `web` picks and prior `C_web`/`B_web` locks.
   - `D_wiki_v2`: 96 rows × 128 tokens from WikiText-2 test `5f1bea067869d04849c0f975a2b29c4ff47d867f484f5010ea5e861eab246d91` disjoint from v1.0's 96 `wiki` picks.
   - All splits use the exact v1.0 tokenization (`tokenizer_specials=false`, `positions_per_row=127`, `logit_tile_tokens=128`, full-vocabulary 151,936 BF16 teacher logits, `L=0.5·KL(teacher‖student)+0.5·NLL`).
3. **Calibration/hold-out isolation:** all search, gain fitting, 2-param controls, and ablations run **strictly on `D_cal_v2`**. `D_gsm_v2`, `D_web_v2`, `D_wiki_v2` are opened **once**, after the frozen decision replay, for final scoring only. No optimization, model selection, or threshold tuning on held-out.

### 7.2 Search budget and proposal geometry (fixes T1/T2)

| Component | v1.0 | v2 preregistered |
|---|---|---|
| Mask starts | 5 random masks + ShortGPT | Deterministic: ShortGPT, L2, greedy `[11..16]` (3 starts). Seeded 0..4: 5 structured warm starts from distinct contiguous/near-contiguous interior 6-layer blocks (e.g. `[10..15]`, `[11..16]`, `[12..17]`, `[9..14]`, `[13..18]`), **no random masks** |
| Mask proposals | 48 per seed / 64 det | ≥ **192 per seed** (exhaustive 1-swap neighbourhood 6×20=120 at each accepted step + 2-swap escape moves), ≥ **192 deterministic**, beam width ≥ 4 |
| Gain proposals | 48 random per seed / 88 single `±0.1` det | ≥ **264 per arm**: coordinate-major cyclic sweep over all 44 coords × `±0.1`, then `±0.2` (or full 5-point grid `{0.8,0.9,1.0,1.1,1.2}`), **≥ 3 passes** until zero accepted edits; hard assertion: every coordinate probed in both directions and ≥ 1 coordinate tested at `0.8` or `1.2` |
| Total budget cap | 1253 proposals / 1260 calls | ≤ 4000 score calls, ≤ 2100 s guarded wall time (median `D_cal_v2` call ≈ 0.555 s → ~1850 s for 3300 calls; preflight-calibrate exact cap before launch) |
| Mandatory `D_cal_v2` controls | 2-param global added only in audit | 2-param global `(alpha,beta)` grid, gain-vector shuffle control, `24L` single-pass `[12,13,14,15]` reference arm, ShortGPT, L2, uniform, greedy |

### 7.3 Quality gates (all-gates, both endpoints, strict)

Let `rsi_v2_22l` = deterministic best folded 22L checkpoint from `D_cal_v2`; `rsi_v2_full_22l_{0..4}` = 5 seeded warm-start endpoints. Aggregation exactly as v1.0 (mean over positions → equal row weights → equal study weights; seeded families average corresponding rows across 5 seeds before 2000-rep paired row bootstrap, sorted index `[49]`).

1. **Endpoint quality:** both `rsi_v2_22l` and mean `rsi_v2_full_22l` must strictly improve `L_eval`, `KL`, and `NLL` on **each** of `D_gsm_v2`, `D_web_v2`, `D_wiki_v2` and at macro vs ShortGPT, uniform, L2 norm, greedy, 2-param global, and 24L reference. Positive macro ΔL_eval lower bound `[49]` vs L2 is now a **hard gate** (not descriptive as in v1.0), and ≥ `0.02` vs uniform, ≥ `0.05` vs ShortGPT.
2. **Seeded robustness:** ≥ 4/5 paired wins vs each main control separately (ShortGPT, uniform, L2, greedy), and ≥ 3/5 seeds individually beat L2 macro.
3. **Anti-illusion:** `rsi_v2_22l` must beat best 2-param global on `D_cal_v2` by ≥ `0.015` nats and on macro `L_eval` by ≥ `0.015` nats; gain-vector shuffle must be strictly worse than the fitted gain vector on `D_cal_v2` by ≥ `0.015` nats.
4. **Post156 Zoo:** 4/4 measured replays PASS (TURTLE ≥ 0.18, 3/3 positive groups, 0 vetoes, supported, 3 qualifying lineages, accepted, 0 unresolved splits) on the frozen v2 decisions.
5. **Operational/integrity:** 13/13 v1.0 gates retained (FP32 linear folding ≤ `1e-5`, cold reload ≤ `1e-4`, ≥ `1.15×` prefill and cached decode, ≥ 15% parameter reduction, KV reduction, finite, vanilla, `WEIGHTS=0` new files in `expedition/`, GPU idle `< 50 MiB` after teardown, `torch.cuda.memory_allocated() == 0` on exit). Full-`D_cal_v2` BF16 runtime-vs-folded parity is recorded as diagnostic-only with max/mean logit diff and `L_cal` diff.

### 7.4 New preregistered generative utility gate (fixes T3; no post-hoc criteria)

- **Fixed 18-prompt suite** (3 prompts each of 6 categories: arithmetic word problem, Python function with executable unit checks, factual explanation, logical deduction, concise summary with no hallucinated facts, strict numbered/list formatting), frozen verbatim in `stage2_d_v2.json` before GPU. Each prompt is evaluated in **two** fixed modes: (a) Qwen2.5-Instruct `apply_chat_template` (the intended HF usage), (b) raw completion (v1.0 comparability), `do_sample=False`, `max_new_tokens=160`, `use_cache=False`, BF16, `trust_remote_code=False`.
- **Deterministic rubric per prompt (0–2 points, total 0–36):** 2 = all constraints satisfied and factually/logically correct; 1 = partially correct with no hallucinated entities or self-contradiction; 0 = wrong answer, syntax-invalid code, self-contradiction, (e.g. `"Sam is late"` for a non-punctual non-librarian), fabricated media credits, or broken format. Python prompts are additionally executed against preregistered assertions.
- **Hard gate:** `rsi_v2_22l` scores ≥ `0.85 × teacher_28l` total **and** > `max(shortgpt_22l, l2_norm_22l)` in **both** chat and raw modes, with **zero** 0-point catastrophic failures on the arithmetic, Python, logic, and formatting categories. The 24L reference arm is scored on the same suite.

### 7.5 Execution protocol, decision rule, and pre-committed fallback

1. Freeze `stage2_d_v2.json`, `pilot_d_v2.py`, `partitions_d_v2.json.gz`, `utility_prompts_v2.json`, and `SHA256SUMS_D_V2` **before** any GPU query; append the audit-log entry with the concatenation hash before the first GPU call. Run an isolated CPU replay with `CUDA_VISIBLE_DEVICES=""` reproducing `decision_v2.json` byte-for-byte.
2. Guarded execution: `[REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3 -I -B` under `host_resource_guard.py --exec --min-mem-gib 10 --require-gpu-idle --timeout-seconds 360` for diagnostics and `--timeout-seconds 2100` for the main run, `HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1`.
3. **Decision rule (fixed):**
   - `PROMOTE_TO_STAGE2` iff **all** gates in 7.3, 7.4, 7.5.1 pass for both endpoints and the CPU replay matches.
   - If all 7.3 quality/hardware gates pass but the 7.4 coherence gate fails → **`COHERENCE_WALL_AT_22L -> LAUNCH_BLUEPRINT_D_V2_24L`**: pre-committed fallback to `24L` (4-layer drop `[12,13,14,15]` warm start, full gain sweep, same fresh splits and same gates), with no additional 22L search rounds permitted under this preregistration.
   - If 7.3 quality gates fail despite the ≥4× budget and multi-pass gain sweep → `CERTIFIED_BEDROCK_CEILING -> CLOSE_BLUEPRINT_D` (T4 would then be genuinely established).
   - No release, no Hugging Face upload, and no Stage 2 evaluation before the frozen replay and all gates pass.

---

## Appendix — exact diagnostic commands and result files

- CPU: `cd .../blueprint_d/why_peel_d_v1_0 && CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1 [REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3 -I -B why_peel_cpu.py`
- GPU (for `mode ∈ {parity, grid, gen}`): `HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1 python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py" --exec --min-mem-gib 10 --require-gpu-idle --timeout-seconds 360 -- [REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3 -I -B why_peel_gpu.py --mode <mode>`
- Summary: `PYTHONDONTWRITEBYTECODE=1 [REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3 -I -B .../why_peel_d_v1_0/summarize_gpu.py`
- Results in `$TMPDIR` (`[REDACTED_SECRET:unix_home_path]/.hermes/cache/scratch`): `why_peel_cpu_results.json`, `why_peel_parity.json`, `why_peel_grid.json`, `why_peel_gen.json`, `why_peel_gpu_summary.txt`, and stdout logs `why_peel_cpu_stdout.txt`, `why_peel_parity_stdout.txt`, `why_peel_grid_stdout.txt`, `why_peel_gen_stdout.txt`.
