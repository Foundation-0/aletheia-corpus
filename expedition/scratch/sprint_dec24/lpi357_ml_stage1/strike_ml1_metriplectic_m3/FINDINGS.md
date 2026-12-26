# LPI-357 Strike ML-1 · Stage 1 · no joint promotion
CPU FP64 on cached BF16 top-left 256×256 crops. Synthetic states, frozen projections, seeds 101/202/303/404/505. No trained LM or game evaluation.
Dory recurrent A/C tensors in cycle order
- `model.layers.14.mixer.out_proj.weight` and `model.layers.15.mixer.down_proj.weight`
- `model.layers.19.mixer.o_proj.weight` and `model.layers.20.mixer.down_proj.weight`
Gemma B uses `model.language_model.layers.{4,5,6,7,8,9,10,11}.mlp.down_proj.weight`. A replicates on 4–7. JSON lists source revisions, offsets and crop hashes.

## KG-ML1A · FALSIFIED
Mean K8 W4 cosine loss against common clean, in combined / skew / gradient order
- Dory 0.003322321 / 0.006160648 / 0.007599300. Worst clean relative L2 9.541183%.
- Gemma 0.003631923 / 0.006697223 / 0.008394452. Worst clean relative L2 9.921830%.
Both cleared ≥15% vs both controls in 5/5 seeds, but only 0/5 against each arm’s own clean run. Both exceeded 5% overhead.
Whole-input sign null 2/5, exact one-sided p=0.8125 on each model. Correction-only sign null 5/5, p=0.03125. Both Haar nulls 5/5.
Dory combined K8 repeated / isolated kick ratios 13.154957 / 1.846992, mean W4 Jacobian radius 1.158663, common hidden-softmax KL 0.0185334.

## KG-ML1B · PARTIAL · wall verified, depth escape FALSIFIED
30 cells (5 seeds × p=16/64/128 × τ=0.15/0.50). Maximum positive rank-4/16 advantage 0 / 0 at tolerance 1e−10.
Unit key and target, additive values, no downstream gain. At τ=0.15 and sin θ=0.5, single-layer error 0.925. L8 ceiling 8×0.15×0.5=0.60.
Fixed-angle L8 recovery 60%, max anchor drift 2.918e−16, 0/15 reached 90%. Varying-angle recovery 41.7799–68.0356%.
Fixed L8 mean error 0.400000 vs equal-total single 0.400000, random16 0.824967, naive additive ≈0 (mean max anchor drift 0.341555), anchor-capped naive 0.966394.

## KG-ML1C · PARTIAL · PROMOTE_TO_STAGE2 vs plain RMSNorm only
85 triples, same dense work, A8 projection inputs/outputs, FP64 state. A3 zero bit changes in 2,160 suffix checks, planted read detected.
K8 mean crest / relative L2 vs own FP, in ball | plain RMSNorm | RMSNorm + BoundedLLG order
- W8A8 2.073159 / 0.00834851 | 3.681397 / 0.01046506 | 1.724527 / 0.01063498
- W4A8 2.075734 / 0.11342775 | 3.676492 / 0.11844546 | 1.725724 / 0.14361993
Ball won 6/8 comparisons. BoundedLLG had lower crest twice. Stage-2 PR target `Moissanite-Labs/weft` #557, add a causal H³ ablation with matched trained byte-loss and recall tests.
R4 PASS · `[REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3 -I -B run_strike_ml1.py --r4` · max RSS 75,024 KiB. See `r4.tsv`.
All three modes, JSON and stdout SHA-256 `734000bb381be8b5b75b404d9f9d1841c32ef2725f4a88a0d1903bc130a2aee8`.
