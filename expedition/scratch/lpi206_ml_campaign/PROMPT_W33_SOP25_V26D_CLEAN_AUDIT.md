# W33 (Read-Only Forensic Audit): SOP-25 + SOP-27 Peel on W32 Tidepool v2.6d Results

Read `/tmp/tidepool_v26d_stage/src` (specifically the `--v26d-clean` implementation, `v25_clean`, `v26d_orth`, `v26d_rand_null`, and `suffix_bpb` / `R_ret` evaluation) AND `[REDACTED_SECRET:unix_home_path]/hf-datasets/lpi239_fable_slice/stage3b_v26d_clean_lock/receipt.json` + `slices.csv`.
Do NOT modify any source files and do NOT run any multi-minute benchmark!

## Exact Four Questions to Answer with File:Line Evidence (T1-T4 False-Bedrock Sieve)
1. **`v26d_rand_null` Forward & Backward Wiring:** Does `v26d_rand_null` add `B_rand` into the forward logits (a genuine frozen random orthogonal reservoir bypass), OR is `B_rand` only used for `R_ret` projection while the forward/backward pass is identical to `v25_clean`? Explain quantitatively why `v26d_rand_null` had `~2.5%` slower steps/slice than `v25_clean` on quiet rounds 2-8 (`573-585` vs `593-603`) yet `suffix_bpb = 3.14648` vs `v25_clean`'s `3.22885` (`-0.08237 BPB`!).
2. **`suffix_bpb` Evaluation Protocol:** Is `suffix_bpb` (`eval_sites = 1024`) computed on an IDENTICAL fixed held-out validation slice across all 3 arms, or does it depend on each arm's step counter / RNG state / stream offset? Check the exact code lines!
3. **Matched-Step & Full Generation Eval (`mix_bpb`, `det_bpb`, `G5`) Capabilities:** What exact CLI flags does `/tmp/tidepool_v26d_stage/tidepool_v26d` support for (a) matched-step evaluation (e.g. `--max-steps 5350` or `--steps`), and (b) full held-out `mix_bpb`, `det_bpb`, `G5` evaluation (not just `1024`-site `suffix_bpb`)?
4. **T1-T4 False-Bedrock Peel Verdict:** Classify the `W32` result (`v26d_rand_null 3.1465 < v26d_orth 3.1618 < v25_clean 3.2288`, `R_ret_excess = +0.0653`, `same_gradient = +0.0636`) honestly under T1 (prototype/eval/RNG wiring), T2 (metric swap: `1024`-site `suffix_bpb` vs full `mix_bpb`/`det_bpb`/`G5`, equal-wall-clock vs matched-step), T3 (dual/null flip: frozen orthogonal reservoir vs trainable orthogonal bypass), and T4 (what is certified vs what still requires a matched-step + multi-seed + full-eval run).

## Required Deliverables (ZERO em/en dashes `U+2014`/`U+2013`!)
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/SOP27_WHY_PEEL_W32_V26D_CLEAN.md` (complete T1-T4 forensic report with exact `file:line` citations)
2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/RECEIPT_W33_SOP25_V26D_CLEAN_AUDIT.md` (`<=18L` concise verdict + exact `file:line` answers to Questions 1-4).
