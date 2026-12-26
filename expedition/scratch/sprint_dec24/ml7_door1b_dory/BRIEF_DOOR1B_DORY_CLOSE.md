# `@door-closer` Strike — Door 1B (`ML-7-CLOSE`): Dory 2.0-4B Lossless Looped-`O` + Empirical-Bayes Damped Clipping (`gpt-6.3-astra`)

## Strict Constraints (FAIL-CLOSED)
- **STRICT `H4` (PERMANENT):** ZERO Claude models/CLIs/references anywhere.
- **Profile:** `[REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/profiles/closer.md` (terminal closure strike for Door 1!).
- **Hardware (`$0` Offline RTX 3080 `8 GiB` VRAM):**
  - Venv: `[REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3 -I -B`
  - Env: `HF_HUB_OFFLINE=1 PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True`
  - **K-06 GPU Guard (MANDATORY):** Wrap ALL GPU runs with:
    `python3 -I -B [REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py --exec --min-mem-gib 12 --require-gpu-idle --timeout-seconds 900 -- [REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3 -I -B ...`
  - Peak GPU VRAM strictly **`<= 6.0 GiB`**, `memory_allocated() == 0` on exit, `nvidia-smi < 50 MiB` idle after run.
  - **ZERO host-path leaks (`[REDACTED_SECRET:unix_home_path]`) in code or reports** (use `os.path.expanduser("~/.cache/huggingface/hub")`).
- **Output Dir:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/ml7_door1b_dory/`

## Primary `T^0` Source & Spec (READ FIRST!)
Read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/ml7_door1_closer/SOP27_WHY_PEEL_DOOR1.md` (151L) and `FINDINGS_PEEL_DOOR1.md` (14L) verbatim, plus reuse the verified streaming infrastructure from `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/ml7_door1_closer/door1_ml7_closer.py` (fixing the `L372` `4a^2 -> 4a` + omitted $\Delta W^2$ bug noted in M1!).

## Exact Door 1B Experiment on Cached `nvidia--NVIDIA-Nemotron-Labs-Dory2.0-4B-BF16`
1. **Balanced Calibration Set (`CAL_2048`):**
   - `>= 2,048` tokens strictly balanced **50% natural prose / Wikipedia-style essays + 50% STEM / math / Python code** (completely disjoint from eval!). Fixes Cycle 1's 575-tok STEM-only calibration bias.
2. **Fresh Held-Out Evaluation Suite (Completely Disjoint from `CAL_2048` AND Cycle 1):**
   - **`EVAL_12` (`>= 2,400` held-out tokens):** 12 disjoint blocks — **6 OOD natural prose / narrative / history / technical-writing blocks** + **6 STEM / math / Python / algorithm blocks**. Report **pooled NLL, OOD-prose NLL, STEM NLL, pooled KL(`BF16 || Q`), OOD-prose KL, and Top-1 agreement** separately!
   - **`GEN_12` (Native Thinking ON!):** 12 held-out multi-step arithmetic / logic / symbolic / code exact-answer tasks formatted via Dory's **native `chat_template.jinja`** with thinking enabled and **`max_new_tokens = 1024`** (stopping at native EOS), fixing Cycle 1's truncation `0/6` floor! Verify `BF16_REF >= 10/12` FIRST (fail-fast check before running quantized gen arms; if a prompt is genuinely too hard for BF16, audit why, never leak answers!).
3. **Exact 8 Arms + Matched Nulls (Equal Bit Budget: `+0.25 bpw` rel. `W_in` = exact same `35,328` `W6` rows, `0` extra bits for clipping!):**
   - **Baselines:**
     1. `BF16_REF` (exact BF16 reference)
     2. `W4_RTN` (uniform symmetric per-group `g=128` W4 on all linear layers)
   - **Proposed Door 1B Methods (incorporating M1 + M2 lossless fixes from `SOP27_WHY_PEEL_DOOR1.md`):**
     3. **`D1B_CLIP_ONLY`** (`0` extra bits! Family-split lossless clipping ONLY: pure isotropic `H=1, f ∈ [0.84, 1.00]` on sparse `W_down`; Empirical-Bayes damped $\tilde H = H + \lambda \bar H$ with $\lambda = 1.0 > 4/7, f_{\min}=0.84$ on dense `O`/`QKV`/`W_in`; `GDP_gate` unclipped!)
     4. **`D1B_O_DAMP`** (Family-split damped clipping + `35,328` `W6` rows allocated across `O` projections by bits-normalized loop-weighted saved diagonal loss!)
     5. **`D1B_CROSS_DAMP`** (Family-split damped clipping + `35,328` `W6` rows allocated **globally across ALL projections (`O`, `QKV`, `W_in`, `W_down`)** by bits-normalized loop-weighted saved diagonal loss — letting the exact law choose the cross-projection split automatically!)
     6. **`D1B_CROSS_DAMP_KV8`** (Same as best of `D1B_O_DAMP`/`D1B_CROSS_DAMP` + `KV_Q8` GQA KV cache verification on `GEN_12` & `EVAL_12`!)
   - **Matched Nulls (Strict Equal Bit Budget + Holm-Bonferroni across 5 seeds!):**
     7. `NULL_ISO_CLIP` (isotropic `H=1, f>=0.84` clipping everywhere, no W6 rows — isolates Empirical-Bayes damping vs isotropic!)
     8. `NULL_RAND_O` (family-split damped clip + random `35,328` `O` rows upgraded `W4->W6`, **5 independent seeds**!)
     9. `NULL_UNIF_O` (family-split damped clip + uniform equal-fraction `W6` rows across all `O` layers ignoring loop multiplicity `1x` vs `4x`!)
     10. `NULL_WIN_FIXED` (family-split damped clip + fixed `W_in` trace pullback using the CORRECTED derivative `4a` + $\Delta W^2$ — testing whether fixing the `L372` bug rescues `W_in` or whether `O`/cross-projection still decisively wins!)

## Preregistered Ship Gates (`KG-D1B-1..4`)
- **`KG-D1B-1`:** `BF16_REF` scores **`>= 10/12`** on native-`<think>` `GEN_12` (`max_new_tokens=1024`).
- **`KG-D1B-2` (KL + Strict Pooled & OOD-Prose NLL Win):** Best of `D1B_O_DAMP` / `D1B_CROSS_DAMP` cuts pooled `KL(BF16 || Q)` by **`>= 30.0%`** vs `W4_RTN` **AND strictly reduces BOTH pooled NLL AND OOD-prose NLL** vs `W4_RTN` (`ΔNLL_pooled < 0` and `ΔNLL_prose < 0`, zero OOD regression!).
- **`KG-D1B-3` (Beats ALL Matched Nulls):** Beats `NULL_ISO_CLIP`, `NULL_UNIF_O`, `NULL_WIN_FIXED`, AND beats `NULL_RAND_O` on `5/5` seeds (Holm $p < 0.05$ on both KL and NLL; report exact seed-by-seed values and exact sign/permutation p-values!).
- **`KG-D1B-4` (`GEN_12` Live Accuracy + Memory/R4):** `D1B_CROSS_DAMP` / `D1B_O_DAMP` matches or beats `W4_RTN` on `GEN_12` (within `<= 1` task of `BF16_REF`), peak VRAM `<= 6.0 GiB`, `memory_allocated() == 0` on exit, and `--self-test` passes R4 3/3 (`-I -B`, `-I -O -B`, `-I -B -W error`, 0 bare asserts, 0 warnings).

## Cycle-2 Contingency (If Any Gate Trips)
If `D1B_O_DAMP` / `D1B_CROSS_DAMP` achieves `>= 25%` KL cut but trips either `>= 30%` KL or OOD-prose NLL, do ONE fast targeted sweep (`λ ∈ {0.75, 1.0, 2.0}`, `f_min ∈ {0.84, 0.88}` or bits-per-row `O`+`QKV` cap) on the same eval ONLY if time remains (`< 750s` elapsed) and report BOTH the preregistered primary result AND the diagnostic ablation honestly (never cherry-picking!).

## Deliverables (in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/ml7_door1b_dory/`)
1. `door1b_dory_close.py` (clean, standalone, zero host paths, `--self-test` R4 3/3 verified!)
2. `results_door1b_dory.json` (full metrics: pooled/prose/STEM NLL & KL, Top-1, `GEN_12` per-task outputs, per-layer W6 row allocation histogram, VRAM peaks, Holm p-values)
3. `DOOR1B_DORY_REPORT.md` (concise technical report + exact allocation breakdown across looped vs non-looped layers)
4. `FINDINGS.md` (`<= 30` lines: complete results table, gate verdicts `KG-D1B-1..4`, allocation % in looped layers, R4 3/3 + VRAM receipts, SHA-256s, and terminal verdict `SHIP_READY` | `PARTIAL` | `FALSIFIED`)
5. `SHA256SUMS`
