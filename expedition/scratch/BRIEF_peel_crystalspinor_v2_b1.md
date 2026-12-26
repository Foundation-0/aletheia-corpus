# Brief: SOP-25 x SOP-27 Why-Peel + T1-T4 Sieve on `CrystalSpinor v2` `B1` Kill (`LPI-345` / `LPI-347`)

CPU-only. ZERO GPU usage. ZERO Claude (H4 strictly enforced). ZERO git push.

## Target
Inspect `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/crystalspinor_v2_probe/{CRYSTALSPINOR_V2_RECEIPT.md,STAGE1_VERDICT.json,crystalspinor_v2.py,verify_a3_b1_fploss.py}` and `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/retro_peer1224/ASTRA_STAGE2B_FRONTIER_SYNTHESIS.md` (section B1).

## Core Mathematical / ML Surprise to Peel
In `CrystalSpinor v2` Stage-1 byte-sequence associative memory benchmark:
- `A3` (per-row causal activation quantization) **PASSED** (`0` prefix logit leakage vs `1,536` W8A8 / `892` Q1.15 global leakage; `max_future_grad = 0.0`).
- `fp_loss + BoundedLLG` **PASSED** (K=6->8 drift improved on all 3 seeds, Lyapunov `-1.14..-0.90`, kick recovery `97.3%-98.9%`).
- `B1` (unit-ball balanced outer-product memory update `M <- M + (v - M u) u^T` with bounded norm attenuation) matched the exact synthetic random-vector expectation `R8 = 1732076671/2147483648` within `0.82 SE`, YET **FAILED** the learned byte-recall gate (`delta=80, scaled=80, balanced=78` out of `768`, vs shuffled/random controls `64/48`). Also note: `Q1.15` had `0` active current-token VJPs through hard stores vs `23` for FP32/W8A8.

## Mandatory 4-Test False-Bedrock Sieve (SOP-25 x SOP-27)
1. **T1 (Prototype / Capacity / Under-training / Bug Split):**
   - Measure directly on CPU from `crystalspinor_v2.py` / `STAGE1_VERDICT.json`: (a) did 48 AdamW updates on 39,346 params leave learned address vectors $u_t$ nearly collinear / under-trained (so ALL three arms sat near the `80/768 ≈ 10.4%` floor)? (b) did `B1`'s repeated-vector attenuation factor attenuate reinforcement when the same address-value pair repeats? (c) why did `Q1.15` have `0` active VJPs (missing straight-through estimator vs hard quantization)?
2. **T2 (Basis / Metric / Representation Swap):**
   - Construct a pure exact-$\mathbb{Q}$ (`fractions.Fraction`) CPU comparison separating (i) **repeated identical address-vector reinforcement**, (ii) **distinct orthogonal/nearly-orthogonal address-vector associative memory**, and (iii) **correlated collinear address-vector interference**. Compute exact retrieval SNR / exact margin ratios for `delta`, `scaled delta`, and `B1 balanced` across all three regimes.
3. **T3 (Dual / Quotient / Inversion Flip):**
   - Derive the exact algebraic boundary on Gram inner-product overlap $\rho = \langle u_1, u_2 \rangle$ and write multiplicity $m$ where `B1 balanced` strictly dominates unnormalized delta vs where it strictly loses, plus the minimal structural recommendation (decouple `A3 + fp_loss + BoundedLLG` for a clean `Moissanite-Labs/weft` PR vs what associative-memory regime actually needs `B1`).
4. **T4 (True-Bedrock Certificate or `FALSE_BEDROCK_SUSPECT`):**
   - Verify every exact rational identity with a 0-shared-code exact-$\mathbb{Q}$ script `verify_b1_peel_q.py` across `3x -I -B`, `-I -O -B`, and `-I -B -W error` (byte-identical stdout).
   - State honestly whether the learned-retention kill is a **T1/T2 benchmark-regime mismatch (`FALSE_BEDROCK_SUSPECT` for distinct-address associative memory, TRUE algebraic obstruction for repeated collinear writes)** and give a concrete Go/No-Go recommendation for shipping `A3 + fp_loss + BoundedLLG` cleanly to `Moissanite-Labs/weft`.

## Deliverables
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/crystalspinor_v2_probe/verify_b1_peel_q.py` (verified across `3x -I -B`, `-I -O -B`, `-I -B -W error`).
2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/crystalspinor_v2_probe/SOP27_WHY_PEEL_CRYSTALSPINOR_V2.md`.
3. Mark the cluster peeled:
   `python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/breakthrough_autopeel_check.py" --mark-peeled sprint_dec24_crystalspinor_v2_probe__surprise`
4. Concise receipt (`<=25 lines`) at `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/crystalspinor_v2_probe/PEEL_B1_RECEIPT.md`.
