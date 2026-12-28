# Preregistration: LPI-411 — Point-Observer Medium Deconvolution & Channel-Noise Inversion for Inference

- **Timestamp (UTC):** `2026-12-28T07:02:00Z`
- **Status:** `ALIVE` (auto-dispatched to parallel pure-math/physics & ML-mapping frontier workers per SOP-12 & Raz's Opus-math -> Astra-ML collaboration workflow)
- **Originating PI Insight:** A physical observer only collects information at its local spacetime point and infers remote structure by accounting for, cancelling, and reversing distortions and noise introduced by the intervening medium and interactions (`y = H(x) + eta`). Map the established scientific mathematical machinery for medium-noise inversion rigorously onto inference components (tokenizer, embeddings, residual stream, attention/KV, quantized weights, readout, adaptive depth) without vocabulary smuggling (Law 5).

## Two-Track Architecture
1. **Track A (Pure Math & Physics Inverse Theory — `OPUS56_LPI411_INVERSE_THEORY.md`):**
   - Exact domain-free mathematical & physical taxonomy of scientific local-observer medium-inversion operators, optimality theorems, exact condition-number / SNR thresholds, reversible vs irreversible (`ker H`, DPI, isotropic white-noise) obstruction theorems, Bayt al-Hikma historical calibration invariants (SOP-16), and SOP-27 recursive "Why?" peel to bedrock.
2. **Track B (Exact-Operator Inference Mapping & Falsifiable GPU Strike 11 Design — `ASTRA_LPI411_INFERENCE_MAPPING.md`):**
   - Steelman + adversarial Law-5 audit of every inference stage against the exact forward-medium test (`y = H(x) + eta`).
   - Explicitly kill non-invertible or merely metaphorical analogies.
   - Design 3 concrete, zero-bloat, immediately falsifiable RTX 3080 experiments (with matched scrambled/random-projection nulls, paired wall-clock & NVML board-energy checks, and exact quality/speed kill gates) targeting `SphereMap v4`, `Dory-2.0-4B` / `Qwen`, and looped adaptive-depth settling.

## Falsification Kill Gates (Global)
- **K1 (Law-5 Anti-Smuggling Gate):** Any candidate inference mechanism MUST write an explicit measurable forward medium operator `H` (or structured noise covariance `Sigma_eta`) and prove/verify non-trivial anisotropy or systematic bias against a matched isotropic/scrambled null; pure vocabulary analogies are REJECTED.
- **K2 (Information-Theoretic Boundary Gate):** Any proposed inversion MUST explicitly identify what lies in `ker(H)` (irreversibly lost) vs the conditioned/correlated subspace (recoverable without violating Data Processing Inequality).
- **K3 (End-to-End Silicon Gate, downstream GPU_STRIKE11):** Candidate inference equalizers MUST beat both uncalibrated baseline AND matched random/shuffled-calibration null on held-out windows (KL / raw PPL / retrieval / accuracy) at `<= 1.02x` latency overhead (or strictly faster via Kalman-SNR early exit).
