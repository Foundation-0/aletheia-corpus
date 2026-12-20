You are executing Strike W4-A-SYNTH (LPI-207): Completing the Master SOP-25 x SOP-27 Recursive Why-Peel Report & Receipt from the ALREADY-COMPUTED, 3x R4-VERIFIED Controlled Null Probe (`w4a_results.json`).

IMPORTANT — DO NOT RE-RUN THE HEAVY PROBE!
The prior Astra 6.3 run ALREADY completed 100% of the computation, verified identical JSON across all 3 R4 modes (`-I -B`, `-I -O -B`, `-I -B -W error`), and passed the 0-bare-assert AST check before hitting its wall-clock deadline while drafting the markdown report.
Verify quickly on disk (no re-running PyTorch forward passes unless a quick 2s SHA-256 / JSON-parsing script is needed!):
- Probe script: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/scripts/probe_w4a_homeostasis_nulls.py` (check exact filename in `scratch/lpi206_ml_campaign/scripts/`)
- Verified results: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/w4a_results.json` (and any `w4a_r4_*.json` if present)
- Prior log tail (for exact 3x R4 run timings/SHAs if needed): `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/w4a_sop27_master_peel.log`
- Prior reports under `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/`: `REPORT_T1_INKLING2_SPECIALIZER.md`, `REPORT_W2B_INKLING2_24LAYER_ANATOMY.md`, `REPORT_T2_MATH_TO_ML_OPTIMIZERS.md`, `REPORT_T3_INTERP_BREAKTHROUGHS.md`, `REPORT_W2C_UNIVERSAL_CATHEDRAL_INTERP.md`, `REPORT_W3A_CARTAN_CIRCUITS.md`, `REPORT_W3B_CAUSAL_CATHEDRAL_SURGERY.md`.

YOUR TASK (FAST, RIGOROUS, COMPLETE):
1. Write a small Python summarizer script in `scratch/` to extract EVERY exact metric, null comparison, spectral signature, Entry Norm Ignition ratio, common-mode vs centered rank-1 causal KL, and SHA-256 hash from `w4a_results.json` (never guess or round carelessly!). Also verify 0 bare asserts on the probe script via AST.
2. Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/SOP27_WHY_PEEL_NEURAL_ARRANGEMENT_MASTER.md` containing:
   - **Full SOP-25 x SOP-27 Recursive Why-Peel + Four-Test False-Bedrock Sieve (`T1` prototype/bug split, `T2` basis/metric/representation swap, `T3` dual/quotient/inversion flip, `T4` explicit true-bedrock certificate OR `FALSE_BEDROCK_SUSPECT` open boundary)** for EVERY major surprise across the campaign:
     1. W2-C: Hyperbolic token clouds (`delta_E ~ 0.014-0.020`, `0/103` positive spherical excess) on `79-96%` angular updates (`S^{d-1}`).
     2. W3-A + W4-A Controlled Nulls: 58-59% symmetric `W_O W_V` (exact spectral/copying/suppression origin vs random/permuted null!) AND Attn-MLP anti-alignment / radial cancellation (EXACT verdict from `w4a_results.json`: true learned homeostasis vs Pre-RMSNorm algebraic effect vs exact split!).
     3. W3-B + W4-A Controlled Diagnostics: AdamW Entry `sphere-lock` catastrophe (`0.89-1.27 nats`) vs `Hone-Muon-600Cell` calm (`0.0055 nats`) via exact Entry Norm Ignition (`||h_l||`, `||Δh_perp||/||h_l||`)!
     4. W3-B + W4-A Common-Mode Test: Mid-stack causal `rank=1` collapse (`smol L1/L8/L16`, `hone L6/L9`) vs Exit `>64` explosion — EXACT verdict from `w4a_results.json` (is `rank=1` batch-mean common-mode shift or token-varying signal?!)!
     5. T1 / W2-B: Three-Regime Post-Training Law (`Inkling-2-Mini`: full-rank `r_eff ~ 1300` orthogonal expert sphere diffusion + 3x exit-ward Gini growth vs `r_eff ~ 60` loop-core K-controllers).
   - **Unified Mathematical Theory of Neural Internal Arrangement (The Puzzle Artwork):** Coordinate-free synthesis sharply separating (i) universal geometry across optimizers, (ii) AdamW-specific Entry Norm Ignition vs Muon/600-cell spherical calm, and (iii) learned functional circuits.
   - **3 Concrete, Falsifiable Cathedral-Homeostasis Architectural Primitives** (exact equations, quantization/compute/stability payoff, and exact Stage-1 kill gates).
3. Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/RECEIPT_W4A.md` (STRICTLY <= 25 lines: exact headline numbers & verdicts for EVERY W4-A controlled null test, T4 certification table, R4/AST verdict, and exact SHA-256 hashes of probe script, `w4a_results.json`, and `SOP27_WHY_PEEL_NEURAL_ARRANGEMENT_MASTER.md`).
