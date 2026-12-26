# LPI-206 Track 1: Inkling-2 Base → post-trained tensor diff

## Preregistered result

**PASS**, target 02, CPU: all 1244/1244 matched names, shapes, dtypes and extents; 760 tensors contain at least one changed byte. Mean of the 12 paired layer gaps = 0.25588035686901628; exact one-sided sign-exchangeability p = 0.000244140625 = 1/4096. Criterion: gap ≥ 0.10 and p ≤ 0.05. A sign-exchangeability null is an assumption, not a randomized experiment. The program's route is **prompt-only**, since the independent audit flag was not supplied. A passed statistical gate is not an audited SFT recommendation. The 12 per-layer gaps are `[0.14107436474760332, 0.21900003936952167, 0.2671417510531932, 0.29966919051564156, 0.27100723014701844, 0.2511286586409435, 0.21083826038365633, 0.3337365530597495, 0.30331566464346693, 0.262201468021684, 0.24919281044543432, 0.2622582914002826]`.

Per-layer median controller shifts average 0.545774867003; matched 12 router weight shifts average 0.289894510134; ratio of those means 1.88266713554. Pooling sums of squares across the same controller panel and router weights gives relative shifts 0.58669409357 and 0.294730692466 respectively (ratio 1.99061077983). These are different estimands from the registered mean gap.

## Model and methods

The cached config specifies 24 physical text layers, hidden 2304, 128 routed experts with top 8, and 3 passes through `core_start=6, core_end=18`, a half-open interval: layers 6–17. Pre = 0–5, post = 18–23. Treating layer 18 as core would misassign it; the preregistered loop also explicitly uses `range(6, 18)`. Vision and other non-layer tensors are shown separately. Gate rank is 64. This is weight-space evidence only: it does not measure activation routing, causal contribution, benchmark quality, or sensitivity to quantization.

The precise local checkpoint paths are `[REDACTED_SECRET:unix_home_path]/.cache/huggingface/hub/models--thinkingmachines--Inkling-2-Mini-Base/snapshots/b733a3f3232b24bf3f8015d80ca16705d972d40a/model-00001-of-00001.safetensors` and `[REDACTED_SECRET:unix_home_path]/.cache/huggingface/hub/models--thinkingmachines--Inkling-2-Mini/snapshots/c9d028302cd0f035fdf8e7e91f089a4ce94d2195/model-00001-of-00001.safetensors`. Both safetensors were read in 2 MiB chunks with float64 accumulation, independently verified name, dtype, shape, extent and length, and no checkpoint writes. Ratios are numerical floating-point evaluations over all entries, not symbolic exact arithmetic. Cosines and per-tensor squared norms are in `inkling2_1244_analysis.json`; zero denominators are null. Category BF16 pooled shift is sqrt(sum Δ² / sum base²), not an average of ratios. Category medians weight tensors equally. Threshold rankings are sensitive to small base norms. BF16/F32 are decoded numerical tensors; FP8 tensors are NVFP4 block scales; U8 expert tensors are packed 4-bit codes. U8 relative and cosine figures in the JSON describe **unsigned stored byte values**, not dequantized weights. Packed U8, FP8 scales, and BF16 must not be combined into a claimed model-wide weight-space norm. The full dequantized expert-weight ΔW is not calculated, so expert-versus-controller or core-versus-pre/post *all-weight* norms cannot be inferred from these numbers. Changed bytes do not establish changed model behavior.

## Exact classification counts and BF16 shifts

| Group | tensors | changed tensors | BF16 tensors | pooled BF16 relative shift | median BF16 tensor shift |
|---|---:|---:|---:|---:|---:|
| core_6_17 | 464 | 428 | 356 | 0.19421313 | 0.420795338 |
| outside_llm_layers | 476 | 56 | 426 | 0.304825132 | 0 |
| post_18_23 | 144 | 134 | 106 | 0.12966443 | 0.177796154 |
| pre_0_5 | 160 | 142 | 106 | 0.158412554 | 0.19763435 |


| Group | tensors | changed tensors | BF16 tensors | pooled BF16 relative shift | median BF16 tensor shift |
|---|---:|---:|---:|---:|---:|
| attention_other | 200 | 200 | 200 | 0.167840441 | 0.131451928 |
| attention_qkvo | 96 | 96 | 96 | 0.519946494 | 0.495285888 |
| controller | 144 | 144 | 144 | 0.586694094 | 0.549522908 |
| embedding_norm_head | 64 | 60 | 64 | 0.304901037 | 0.0685094193 |
| moe_experts | 176 | 136 | 0 | — | — |
| moe_router | 48 | 24 | 24 | 0.272133974 | 0.27452809 |
| other | 516 | 100 | 466 | 0.0442956381 | 0 |


For the requested alternative inclusive grouping (core 6–18, post 19+), BF16 pooled shifts are 0.194371432654 and 0.124230422503; core/pre = 1.22699513217, core/post = 1.5646041343. These are a descriptive partition rather than the registered loop boundary.

The BF16 pooled core/pre/post relative-shift ratios are 1.22599582633 and 1.49781347732, respectively. They apply only to BF16 tensors in the listed regions, include different tensor types and sizes, and are not evidence that the core carries that share of total updates. The controllers are included in core. `attention_other` and `other` prevent silently assigning every tensor to Q/K/V/O, norms, or experts.

## Largest relative BF16 tensor shifts

- `model.llm.layers.6.controllers.k.forget_weight`: 0.769342724825; cosine 0.745480755.
- `model.llm.layers.5.attn.wr_du.weight`: 0.754751008421; cosine 0.718651837.
- `model.llm.layers.6.attn.wr_du.weight`: 0.713329830975; cosine 0.74856229.
- `model.llm.layers.8.controllers.k.forget_weight`: 0.711496861783; cosine 0.78047452.
- `model.llm.layers.10.controllers.k.forget_weight`: 0.711282555532; cosine 0.783476286.
- `model.llm.layers.4.attn.wq_du.weight`: 0.694399956936; cosine 0.761404492.
- `model.llm.layers.3.attn.wq_du.weight`: 0.693091632763; cosine 0.762295863.
- `model.llm.layers.7.attn.wr_du.weight`: 0.690375580823; cosine 0.764397439.
- `model.llm.layers.1.attn.wq_du.weight`: 0.689098642519; cosine 0.765018792.
- `model.llm.layers.1.attn.wr_du.weight`: 0.688533239886; cosine 0.765567013.

Largest numeric stored tensors including FP8 scales (excluding packed U8):

- `model.llm.layers.6.controllers.k.forget_weight` (BF16): 0.769342724825.
- `model.llm.layers.5.attn.wr_du.weight` (BF16): 0.754751008421.
- `model.llm.attn_res.attn_queries.5` (F32): 0.7444564708.
- `model.llm.layers.6.attn.wr_du.weight` (BF16): 0.713329830975.
- `model.llm.layers.8.controllers.k.forget_weight` (BF16): 0.711496861783.
- `model.llm.layers.10.controllers.k.forget_weight` (BF16): 0.711282555532.
- `model.llm.layers.4.attn.wq_du.weight` (BF16): 0.694399956936.
- `model.llm.layers.3.attn.wq_du.weight` (BF16): 0.693091632763.
- `model.llm.layers.7.attn.wr_du.weight` (BF16): 0.690375580823.
- `model.llm.layers.1.attn.wq_du.weight` (BF16): 0.689098642519.

## Representative full singular spectra

- `model.llm.layers.10.controllers.attn.down_weight`, [64, 4608]: energy top-1 0.0268281157, top-8 0.193965517, top-32 0.636477235; entropy effective rank 60.3247779. Exact full-matrix SVD up to floating-point precision, not a sampled spectrum.
- `model.llm.layers.6.mlp.gate.weight`, [128, 2304]: energy top-1 0.0749435671, top-8 0.217139642, top-32 0.491592779; entropy effective rank 99.5566155. Exact full-matrix SVD up to floating-point precision, not a sampled spectrum.

## SilInkling comparison and implications

The local `ahrazzle/SilInkling-2-Mini-FormA` snapshot contains only its README, not model tensor shards, so a tensor-level comparison is impossible offline. Its model card describes L6–17 controller refinement, 168 protected BF16 loop tensors, 3-bit targets for L0–19 experts and 4.5-bit L20–23 exit experts; these are card claims, not independently verified measurements here.

For SiliKling-v2, test controller- and router-protected mixed precision first, with layer- and tensor-specific ablations and an equal-byte baseline. Do not infer that low post-training shift makes an expert safely quantizable: stability of the base function, activation distribution, accumulated error over three passes and task quality matter independently. Since expert weights are already NVFP4-packed, expert comparisons require validated block-scale and outer-scale dequantization before selecting a low-bit policy. Keep sensitive attention, norms, embeddings and exit experts eligible for protection; the data do not justify high precision *only* for controllers and routers. Evaluate calibration loss, held-out task performance, routing changes, speed and memory before a deployment recommendation.

For specialization, compare a controller-only LoRA or targeted update against router-only, attention-only and expert baselines at equal parameter/compute budgets; SVD concentration suggests testable ranks only for the specific matrices shown. For REINFORCE-K, evaluate a matched frozen-base controller/router update and monitor reward, KL, effective sample size, and out-of-band importance weights; no RL gain or variance guarantee follows from a static weight diff. The `--audit-pass` switch requires an independent data/split/metric review and was deliberately not asserted.

## Reproducibility and checks

`exp_ml205_02_seed205.json` is unmodified stdout of the registered script; CPU runtime and the timer are recorded there. The independent scan reproduced every registered changed-byte count; its scored relative norms agree to at most 1.11e-16. Smoke's artificial deterministic paired fixture passed under `-I -B`, `-I -O -B`, and `-I -B -W error`; timings differ and are not a parity criterion. The analysis script has no bare asserts. Both multi-GB commands used the required offline, CPU-only resource guard. No downloads, cloud calls or checkpoint writes were made.
