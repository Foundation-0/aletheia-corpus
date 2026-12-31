# ASTRA-76: Low-DOF Semantic-Logit Calibration (`<= 48` Params) + Context Noise Cancellation ($\Delta\phi = \phi(p,c) - \phi(\emptyset,c)$) + Deterministic Provenance Replay (`DET-ORDER`)

Work directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/astra76_semcal_noisecancel`
Reference sibling studies (READ-ONLY — do NOT modify!):
- `../astra75_det_order_wedge` (`SYNTHETIC75.json`, `DISJOINTNESS_AUDIT.json`, `src/det_order75.py` / `src/run_gpu75.py`, frozen `Qwen2.5-1.5B-Instruct` archive `989aa7980e4cf806f80c7fef2b1adb7bc71aa306`, exact 6,696-query eval populations)
- `../astra74_margin_k4_adjudicator` (`MGC3(ln 2)` exact cyclic-permutation debiasing & sibling benchmark suites)

## Scientific Motivation (SOP-25 Orthogonality Discovery from `ASTRA-75`)
`ASTRA-75` isolated an **exact orthogonality** on frozen `Qwen2.5-1.5B-Instruct` (`0` backbone edits):
- **Raw hidden-state probe `W_edge` (`6,146` params on `h_raw ∈ R^1536`) + `DET-ORDER`:**
  - Crushed nonbinding/decoy rejection: **`72/72` DOC**, **`1,556/1,600` (`97.25%`) T1–T3**, **`781/801` (`97.5%`) edit_stress**; lifted `DOC 44→60/72`, `T1–T3 200→445/648`, `edit_stress 0→149/216` at **`95.43 ms` (`11.24×` speedup)** and flat `2,970.48 MiB` VRAM across `16K..512K`.
  - **Collapsed on OOD (`64/360`, `17/72` @ 512K):** rejected `479/876` genuine OOD writes (`Logbook listing 49/329`, `"friend" in logbook 2/115`) because `6,146` ridge parameters on raw `1,536`-d hidden states overfit the synthetic training genre/register subspace!
- **Zero-weight `MGC3(ln 2) + DET-ORDER` (backbone semantic log-odds):**
  - Preserved OOD generalization: **`842/876` (`96.1%`)** true OOD writes (`Logbook listing 320/329`, `"friend" 110/115`) -> **`317/360` OOD-58** & **`62/72` OOD-512K**.
  - Failed nonbinding rejection (`44/1,600` short, `6/801` edits) because a single uncalibrated 3-way `A/B/C` prompt suffers frozen-1.5B `A`-prior bias and conflates *propositional content* with *epistemic framing / negation / retraction*.

## Core Bare Operator (`SEM-CAL + NOISE-CANCEL + DET-ORDER`)
Project EVERY candidate edge `(p, c)` (preceding framing context `p` + candidate clause `c` for slot `(s, r, v)`) into the frozen backbone's **low-dimensional, domain-invariant semantic logit space** $\Phi(p, c) \in \mathbb{R}^K$ ($K \le 12$) — **ZERO raw hidden-state probing!** — and apply **exact context noise cancellation** ($\Delta\phi(p,c) = \phi(p,c) - \phi(\emptyset,c)$) to cancel genre/entity/relation nuisance $g(c)$ verbatim:

1. **Frozen Backbone Semantic Log-Odds Vector $\Phi(p, c)$ (Zero Backbone Edits):**
   Extract exact FP32 centered log-odds from compact, domain-agnostic, zero-shot semantic queries on frozen `Qwen2.5-1.5B-Instruct` (batched in ONE compact GPU batch per query/edge for low latency!):
   - **Block A — Original `MGC3` 3-class centered log-odds** `(z_write, z_retract, z_nonbind)` (from `ASTRA-74/75`'s cyclic-debiased 3-class prompt, with `ln 2` margin fast-path or full 3-cycle debiasing — check latency budget cleanly!).
   - **Block B — Decomposed Binary Epistemic Log-Odds (Yes/No contrast, option-order balanced or centered):**
     - `q_assert(p, c)`: Does the passage commit `s.r = v` as an actual current fact? (`log P(Yes) - log P(No)`)
     - `q_nonbind(p, c)`: Is `s.r = v` negated, hypothetical, counterfactual, hearsay, questioned, drafted, or rejected? (`log P(Yes) - log P(No)`)
     - `q_retract(p, c)`: Does the passage revoke, cancel, delete, or invalidate a prior value of `s.r`? (`log P(Yes) - log P(No)`)
   - **Block C — Exact Context Noise Cancellation ($\Delta\phi$, PI Observer Noise Cancellation Principle):**
     Evaluate the SAME 3 binary epistemic queries (or `q_assert`, `q_nonbind`, `q_retract`) on the **isolated clause without framing context** `(\emptyset, c)` (whenever `p` is non-empty; `0` identically when `p` is empty!) and compute the exact difference:
     $$\Delta q_j(p, c) = q_j(p, c) - q_j(\emptyset, c), \quad j \in \{\text{assert}, \text{nonbind}, \text{retract}\}.$$
     *Why this kills genre overfitting:* Any genre/lexical/entity bias $g(c)$ (e.g., terse `"Logbook listing"` or `"friend"`) appears equally in $q_j(p, c)$ and $q_j(\emptyset, c)$ and **cancels out in $\Delta q_j$**, isolating pure framing/retraction shift caused by $p$!
   - **Optional compact interaction features (kept strictly within `K <= 15` so total `W_cal` parameters `3 * (K + 1) <= 48`!):** e.g., `has_prev` indicator `1[p != empty]` and/or `q_assert - q_nonbind` — verify exact parameter count **`<= 48` FP32 scalars**!

2. **Strictly Zero-Overlap Training (`SYNTHETIC75` Corpus, Zero Eval Leakage):**
   - Reuse the EXACT verified zero-overlap `SYNTHETIC75.json` corpus (or extend ONLY with fresh synthetic records verified by the exact same `DISJOINTNESS_AUDIT.json` script to have **`0` overlap** across entities, values, relations, masked templates, word 4-grams, masked 4-grams, and Qwen BPE 4-grams against ALL 13 evaluation populations!).
   - **CRITICAL ANTI-OVERFITTING DESIGN:** Remember why `SYNTHETIC75` train/val matters: include BOTH framed (`p != empty`) AND unframed (`p == empty`, including terse/tabular/list-style declarative records that are **strictly lexically disjoint** from OOD!) true writes AND nonbinding/retraction records in the synthetic split — while keeping **`DISJOINTNESS_AUDIT.json` = `0` across ALL 13 eval populations** (including `DEV74`, `DOC-FRAME-72`, `T1–T3`, `edit_stress`, `OOD-58`, `OOD-16K..512K`, and scrambled controls)!
   - Fit $W_{\text{cal}} \in \mathbb{R}^{3 \times (K+1)}$ (`<= 48` params) via exact L2-regularized multinomial logistic regression (convex, deterministic L-BFGS / Newton-CG, hyperparameter $\lambda$ selected strictly on `SYNTHETIC75` validation split ONLY — **ZERO eval data touched during design, prompt tuning, or $\lambda$ selection!**).
   - **Freeze `W_cal` BEFORE touching any eval query!**

3. **Exact Deterministic Graph Replay (`DET-ORDER`) & Matched Ablations (Single Guarded GPU Run!):**
   - Reuse exact deterministic tape-order provenance replay (`pos(e)` exact integer state machine, `0` LLM pairwise passes).
   - Evaluate ALL arms from the SAME cached forward logits in **ONE** guarded RTX 3080 run (`host_resource_guard.py --exec --min-mem-gib 10 --require-gpu-idle`, real 5 ms NVML polling, `cuda:0` init pre-`reset_peak_memory_stats`, `< 50 MiB` teardown):
     1. **`SEM-CAL + NOISE-CANCEL + DET-ORDER` (SOLE PREREGISTERED PRIMARY):** full $\Phi(p,c)$ including $\Delta q$ context cancellation (`<= 48` FP32 params).
     2. **`SEM-CAL-NO-DELTA + DET-ORDER` (Matched Ablation 1):** identical fit WITHOUT $\Delta q$ channels (directly tests whether context noise cancellation strictly improves OOD + framing!).
     3. **`MGC3(ln 2) + DET-ORDER` (Zero-Weight Reference):** exact `ASTRA-75` zero-weight reference.
     4. **`FIXED + DET-ORDER` (Legacy Control):** exact `ASTRA-75` fixed-prompt control.
   - **Honest Rule:** ZERO post-hoc threshold tuning, ZERO fallback switching, ZERO cherry-picking! Report the preregistered primary verdict honestly even if a gate fails, and run full 7-bucket error audit (`AUDIT76.json`) + per-OOD-genre breakdown (`Logbook listing`, `Consular log`, `Notary certification`).

## Preregistered Falsifiable Kill Gates (`PREREGISTRATION_GPU76.json`, SHA-256 Sealed Pre-GPU!)
- **`KG-1` (Exactness, Disjointness & Budget):**
  - `<= 48` FP32 adapter parameters, `0` backbone weight updates, verified unchanged frozen `Qwen2.5-1.5B-Instruct` SHA-256.
  - `DISJOINTNESS_AUDIT.json`: **`0`** overlap across entities, values, relations, masked templates, word 4-grams, masked 4-grams, and BPE 4-grams against all 13 eval populations.
  - `0` exact replay residual, `100%` mutation kill (`0` survivors, `0` misattributed, RO-safe), `3x R4` byte-identical (`-I -B`, `-I -O -B`, `-I -B -W error`), `0` bare `assert`s.
- **`KG-2` (Framing & Edit Resolution):**
  - `DOC-FRAME-72 >= 64/72`, `<= 2` decoy answers, `<= 2` order flips.
  - `edit_stress >= 180/216` (strictly beating `MGC3 0/216` and `ASTRA-75 W_edge 149/216`).
- **`KG-3` (Simultaneous Short + OOD + 512K Generalization — ZERO OOD Collapse!):**
  - `T1–T3 >= 540/648` (strictly beating `ASTRA-75 445/648`).
  - `OOD-58 >= 324/360` (`>= 90.0%`, beating `MGC3 317/360` and crushing `ASTRA-75 W_edge 64/360`!).
  - `OOD-512K >= 65/72` (`>= 90.3%`).
- **`KG-4` (Speed, Flat VRAM, Nulls & Real NVML Telemetry):**
  - Peak PyTorch allocated VRAM `<= 3,300 MiB`, **`0 B` OOD peak range** across `16K..512K`.
  - Mean `512K` latency `< 150 ms`; mean edit latency `< 200 ms` (still `> 5×` faster than `ASTRA-74`).
  - Scrambled nulls: `<= 2/648` short and `<= 2/360` OOD.
  - Real 5 ms NVML board power trace (`nvml_avg_power_w`, `energy_j_per_tok`, `energy_tok_per_j`, `energy_wh_run` + board-only disclaimer), `memory_allocated() == 0`, post-exit `nvidia-smi < 50 MiB`.

## Execution Protocol (2 Phases)
1. **Phase 1 (CPU-only, `CUDA_VISIBLE_DEVICES=""`):**
   - Implement exact replay, feature extractor, convex `<= 48`-param calibrator, disjointness audit, verification suite, RO-safe mutation suite, `run_r4.py`, dry-run rehearsal, and `PREREGISTRATION_GPU76.json` + SHA-256 + `SHA256SUMS.txt`.
   - Verify `3x R4` PASS, `100%` mut kill, `0` overlap, dry-run PASS before GPU admission!
2. **Phase 2 (Single Guarded RTX 3080 Run):**
   - Execute via `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/host_resource_guard.py --exec --min-mem-gib 10 --require-gpu-idle --timeout-seconds 1500 -- ...` using `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B` (`HF_HUB_OFFLINE=1`).
   - Run independent CPU replay verifying all 6,696 scored rows, NVML energy integrals, `AUDIT76.json`, `CROSSCHECK76.json`, `DELIVERY_SHA256SUMS.txt`, and write **`ASTRA76_SEMCAL_NOISECANCEL_REPORT.md`**!
