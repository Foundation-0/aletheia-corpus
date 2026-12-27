# FINDINGS — DEC-26 Portal Excavation: `tensor-xray` + `LastKV`

**Portal A:** `jacksonjp0311-gif/tensor-xray` v1.0.1 (MIT, 401KB, numpy-only, created 2026-12-26, 7★/2🍴, 1 branch, 0 PRs, 0 issues). Zero-download weight forensics via HTTP Range + pure-NumPy SVD.
**Portal B:** "Last Layer Key-Value Cache is All You Need" — Cai et al., UW-Madison + Adobe, COLM 2026 ER Workshop Spotlight. **No code repo linked.**

**A-operators:** PR=(Σσ²)²/Σσ⁴; k95; BBP spike (s1/s2≥2.2, s1/bulk≥2.5); blind surgery α̂=-⟨ΔWᵀu,Wᵀu⟩/‖Wᵀu‖², R²_proj; thin-QR σᵢ(sBA)=σᵢ(sR_BR_Aᵀ) <1e-11; Pythagorean leak ‖QᵀΔW‖²=‖L_surg‖²+‖L_quant‖²; 16+ GGML dequantizers; static logit-lens.
**A-bugs (SOP-23, verified):** ① `safetensors_xray.py:1328` NameError `E4M3FN_LUT`→`_E4M3FN_LUT` (local FP8 no-scale path). ② Remote/local FP8 scale naming mismatch (`:265` `.scale` vs `:1318` `_scale_inv`). ③ BBP on 5-decimal-rounded svals → ~5% s1/s2 error. ④ 1D/2D SVD schema mismatch. ⑤ Unguarded float64 Gram for min_dim>4096.
**A-author-graph (198 public repos):** `cortex-artificial-cognition` (40MB, origin), `WeightBridge` (90MB), `WeightCrack` (29MB), `aperture` (GGUF residual capture), `pallium`, `Ablagent` (FP8/MXFP8), plus 4 independent paper-audit repos (NeurIPS/ICML/MLSys counterexamples).

**B-equations:** Eq.3 `A^ℓ_t=Attn(q^ℓ_t,[k^L_{<t};k^ℓ_t],[v^L_{<t};v^ℓ_t])`; Eq.6-7 blend `K̃=(1-α)K^ℓ+αK^L`; Eq.9-10 `M_LastKV=T+(L-1)C` vs `M_Trans=LT`, ratio=`1/L+(1-1/L)(C/T)`.
**B-numbers:** 760M/128K KV: 18.0→1.875 GiB (**9.6×**, not 24× — C/T term). RULER avg 124M: LastKV 20.05 vs Trans 16.52; 760M: 34.3 vs 34.2. 8B HumanEval: 44.63 vs 30.39. Train overhead: +10-13% @C4K, +111% @C1K. Recurrence ablation: long avg 17.52→9.43 w/o feedback. Boundary NLL spike Δ₁=+1.20 nats w/o blending.
**B-failures:** 124M PTL LastKV 3.1067 > Trans 3.0869 (worse). 760M RULER@4K: 39.2 < 41.7 (worse short-range). No dual-loop/recurrent-depth architecture tested. Training memory NOT bounded by Eq.10.

**CONVERGENCE:**
- **BBP→LUT4 cliff predictor:** Run `compute_bbp_spike_metrics` on BF16 L35.down_proj (Spark-X2.6-4B) + L21.down_proj (Nanbeige4.3-3B) BEFORE quantizing. s1/s2≥2.2 → intrinsic outlier → predicts cliff. **EXP-1 kill gate:** Spearman ρ<0.5 BBP-vs-MSE → falsified.
- **LastKV≈dual-loop:** Chunk-level recurrence (LastKV) is isomorphic to layer-level recurrence (Dory/Nanbeige 22L×2). "Last layer" undefined for dual-loop. **EXP-2 kill gate:** >5% RULER drop from within-loop KV sharing → falsified for dual-loop.
- **Pythagorean→Loyal Puli 4-bit KV:** Split 4-bit KV error into directional (rank1_share) vs isotropic (quant_noise_share). >70% quant → outlier-aware LUT won't help; >30% rank1 → codebook rotation recovers. **EXP-3 kill gate:** quant_noise>90% AND <50% PPL recovery via LUT → pivot to 5-bit.
- **WD-CSD×LastKV:** Orthogonal axes (token-prune × layer-share) compose multiplicatively → up to ~100× combined KV reduction. But LastKV needs retraining; WD-CSD is inference-only.

**Law-4 caveats:** tensor-xray is same-day v1.0.1 with confirmed bugs — all thresholds untuned. LastKV is workshop spotlight, no code, no independent repro. "1/L" is asymptotic (measured 9.6×). BBP calibrated on Q4_K noise, not LUT4. Dual-loop breaks LastKV premise.
