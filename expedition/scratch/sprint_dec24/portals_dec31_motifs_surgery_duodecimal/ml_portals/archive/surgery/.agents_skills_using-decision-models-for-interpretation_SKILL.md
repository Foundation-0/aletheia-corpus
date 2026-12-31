---
name: using-decision-models-for-interpretation
description: Read raw Qwen/Qwen3.5-9B residual activations with same-backbone Cloudflare/clef-flash and hand sub-layer dissection to linear probes and forward causal ablation.
---

1. Pair `Qwen/Qwen3.5-9B` with untouched same-backbone `Cloudflare/clef-flash` via `microscope.reader`; skip cross-model linear bridges and mid- or late-layer injection.
2. Inject norm-matched residual vectors into Layer 1 using 8 evenly spaced layers (`[0, 4, 8, 12, 16, 20, 24, 28]` x 16 tokens) for broad monitoring, single-layer `L16` for early `<think>` stalls, or a single-pass 256-token span for global trace detection; never cram all 31 adjacent layers densely.
3. Gate every raw activation buffer with an unsupervised 64-component PCA, unit Mahalanobis, and norm-profile filter (`microscope.manifold`) fit strictly on mixed unlabeled normal prompts and clean generations; never use the decision model's semantic coherence logit as a noise filter.
4. Separate global detection (single-pass 256-token scan) from onset localization: run constant-context 4-quadrant coarse-to-fine temporal search (`microscope.temporal_search`, 4 coarse plus 4 fine windows) instead of prompting the decision model to pick a quadrant in one shot.
5. Stop raw activation reading at the residual stream; do not inject isolated attention or MLP deltas into untouched `Cloudflare/clef-flash`.
6. Hand localized layers, sub-layer attribution, direction ranking, and pre-rollout patch collateral checks to closed-form covariance-regularized ridge probes and whitened difference-in-means (`microscope.probes`).
7. Confirm causal mechanisms with blind forward causal ablation—clamping primary sites to detect redundant downstream backup circuits and abstaining with zero edits when no local handle exists—rather than local-gradient attribution patching, which fails on saturated threshold units.
8. Treat every activation-reader and linear-probe score as advisory until verified on held-out evaluations of cleanly disk-merged weights under official non-greedy sampling.
