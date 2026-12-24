# Task: SOP-27 Retrodictive Why-Peel + SOP-25 Expectation-Mismatch Inversion on Full 1,244-Tensor Direction-1 Findings

**STRICT `H4` COMPLIANCE:** Zero Claude. CPU-only.

## Inputs to Read
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/tomographic_specializer/full_run/FINDINGS_DIR1_FULL1244.md`
2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/tomographic_specializer/full_run/REPORT_DIR1_FULL1244.md`
3. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/tomographic_specializer/full_run/INKLING2_SPECIALIZATION_BLUEPRINT.json`
4. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/stage1_inkling2_tomography/FINDINGS.md`

## Required Analysis (Strictly Grounded in Exact Measured Numbers — Law 4 & Law 5!)
Apply **SOP-27 (Retrodictive Future-Back Inversion & Recursive "Why?" Peeling)** + **SOP-25 (Expectation-Mismatch Inversion)** + **SOP-22/LPI-95 (5-Lens Neighbor Excavation `U-1..U-5`)** to ALL 5 verified Direction-1 empirical findings:
1. **Surprise #1 — Anti-Concentration + Universal Router Coupling (`Gini = 0.0091` in `L0–19` vs `7.6×` jump to `Gini = 0.0696` in `L20–23`, while router↔expert Spearman $\rho \approx 0.80$ across ALL 24/24 layers!):**
   - Strip labels (`Stage A -> B`): what exact optimization/gradient-flow mechanism causes uniform expert magnitude across 2,560 early/looped experts (`Gini=0.0091`) yet tight $\rho=0.81$ router↔expert co-adaptation, followed by a `7.6×` specialization jump in `L20–23` MXFP8 (`top10/bot10=1.565`) inside frozen E8M0 octaves (`79.5%` E8M0 unchanged)?
   - Future-Back Inversion: standing in the solved future where Model Specializers are white-box, what standard MoE fine-tuning / MoE quantization default looks obviously wrong now?
2. **Surprise #2 — Addressing > Readout (`Q > K > O > V`: `0.595 > 0.530 > 0.439 > 0.408`) + Loop-Erasure Dominance (`forget > gain > down`: `0.611 > 0.552 > 0.461`, `87.4%` rank-64 saturation, `cos = -0.00021` inter-channel orthogonality):**
   - Peel *"Why?"* layer by layer until buildable yield hits 0 or physical/information-theoretic bedrock (e.g., Landauer/Shannon routing capacity vs residual-stream conservation!).
   - Concrete falsifiable prediction for `SiliQuant` (why protecting `Q, K, forget, gain` & `L20–23` mantissa bits while aggressively quantizing `V, down, vision_backbone` directly addresses the `SilInkling-3.0` `-5pp` reasoning cliff!).
3. **Surprise #3 — 23-Layer Vision Backbone Bitwise Freeze (`ΔW ≡ 0.00000`) + Surgical Projector (`0.0256`) + Vocabulary Tool/Unused-Slot Activation (`<|unused_200051|> = 2.0457`, `math/LaTeX 0.412 > digits 0.404 > code 0.397 > English 0.350 > multilingual 0.245`, `embed↔lm_head` $\rho = 0.8827$):**
   - What exact **Zero-Cost Delta-Compression / Diff-Checkpointing / Delta-Quantization** unlocks fall straight out of this? (e.g., storing post-training deltas with bitwise-frozen vision elision + sparse vocab delta + protected control-plane!)
4. **Surprise #4 — Hadamard Gaussian Tail Stability (`FWHT B=256`: excess kurtosis `-0.00158 -> -0.00535` in Attn BF16, `-0.00249 -> -0.00488` in MXFP8 Experts):**
   - Why does RL/SFT post-training preserve (even slightly improve) FWHT Gaussianity (`atlas-lean#41883` finite-sample concentration)? What exact quantization theorem / barrier does this unlock for `SiliQuant`?
5. **5-Lens Neighbor Excavation (`U-1..U-5`):**
   - `U-1` compositional multiply, `U-2` parameter-free invariant, `U-3` $N^*$ crossover break, `U-4` dual `LOCK x KEY` (connecting back to `SiliQuant` FormA/FormB + `transverse-interp`), `U-5` depth-2 concrete Stage-1 kill-gated experiment!

## Required Outputs
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/tomographic_specializer/full_run/SOP27_WHY_PEEL_FULL.md` (complete layered analysis).
2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/tomographic_specializer/full_run/SOP27_WHY_PEEL_SUMMARY.md` (**STRICTLY `<= 35` lines**, crisp executive summary with exact numbers, bedrock stopping point, and top 3 falsifiable unlocks!).
