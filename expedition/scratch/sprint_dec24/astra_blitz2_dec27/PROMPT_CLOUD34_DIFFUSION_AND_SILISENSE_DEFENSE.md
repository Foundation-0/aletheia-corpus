# CLOUD34 — Discrete Diffusion-LM + LoopedWSP Hybrid Decoding & Spectral Mask-Invariance Defense for SiliSense

You are a frontier diffusion-modeling mathematician, adversarial-robustness researcher, and inference-systems engineer executing on Codex Cloud.

## Direct Post-Blitz Context
The PI flagged high-signal leads for our post-blitz diffusion & security/interpretability (`SiliSense`) work:
1. **Diffusion-LM / Parallel Masked-Diffusion Decoding** (inspired by `arXiv:2411.14449v2` and parallel/block diffusion trajectories): breaking the `1-token-per-forward-pass` autoregressive memory-bandwidth bottleneck on `8 GiB` RTX 3080 and `M1 Max`!
2. **Mask-Based Invisible Backdoor & Perturbation Sensitivity** (inspired by J. Shin, ICIP 2024 *"Mask-Based Invisible Backdoor Attacks on Object Detection"* & spectral sensitivity probing): turning invisible-mask sensitivity into a **principled spectral/mask-invariance defense & anomaly detector** inside `SiliSense` (detecting hidden triggers, backdoors, quantization-induced mode collapse, and stealthy prompt/vision perturbations!).
3. **Convergence With `LoopedWSP` & `SphereMap v4`:** Combining parallel masked-diffusion block refinement with looped weight-space depth (`LoopedWSP`) and LUT-4 quantization so each weight read from DRAM refines `B = 16..64` tokens simultaneously!

## Mission: Exact Mathematical Synthesis + Runnable CPU Prototypes (Zero Hand-Waving!)
1. **Part 1 — Parallel Block-Diffusion x `LoopedWSP` Arithmetic-Intensity & Convergence Theory:**
   - Prove the exact **memory-bandwidth multiplier theorem**: comparing autoregressive decode (`1` token per weight pass, arithmetic intensity `AI ~ 1 FLOP/byte`) vs `B`-token parallel masked-diffusion + `T`-step looped weight reuse (`AI ~ B \cdot T`), proving exact speed/quality Pareto conditions under which `B`-token parallel denoising beats autoregressive speculative decoding on 8 GiB RTX 3080 and M1 Max!
   - Derive an exact **Confidence-Coupled Remasking & Contraction Criterion** (using exact entropy/KL-divergence contraction bounds) preventing parallel token-collision errors (two dependent tokens unmasked simultaneously with incompatible syntax/semantics) — plus exact integration with our **Deterministic Graph Co-Layer** as an exact parallel constraint checker!
2. **Part 2 — Spectral Mask-Invariance Auditing Engine for `SiliSense` (Defensive Backdoor & Perturbation Tomography):**
   - Formulate the exact mathematical operator behind invisible mask-based triggers: a sparse high-frequency or orthogonal-subspace mask `M \odot \delta` that stays below spatial/L_p visibility thresholds while exciting a high-gain singular direction of an internal attention/conv Jacobian (`||J (M \odot \delta)|| / ||M \odot \delta|| \gg \sigma_{\mathrm{bulk}}`).
   - Design an exact, calibration-free **Randomized Structured-Mask Spectral Probe** (using Walsh-Hadamard / Rademacher / low-discrepancy golden-angle masks!) that detects anomalous singular-value spikes and mask-triggered phase transitions in `O(k)` forward passes without knowing the trigger pattern!
3. **Runnable Exact Python Prototypes Executed Inside Your Cloud Container:**
   - **Prototype A:** Exact parallel block-diffusion + collision-aware remasking simulator on structured constrained sequences (comparing AR vs naive parallel diffusion vs graph-checked confidence-coupled diffusion across exact validity, steps, and simulated DRAM reads!).
   - **Prototype B:** Exact `SiliSense` Spectral Mask-Invariance Detector tested on clean vs planted-invisible-backdoor linear/nonlinear feature blocks with ROC-AUC, false-positive rate, and matched random-mask nulls!
4. **100% Self-Contained Output:** Embed all exact derivations, proofs, executed Python code + real metrics, and ready-to-compile `Init`-only Lean 4.37.1 (`import Init` ONLY, zero Mathlib, zero `sorry`, zero custom axioms) proofs of the arithmetic-intensity bound and spectral-probe detection separation lemma!
