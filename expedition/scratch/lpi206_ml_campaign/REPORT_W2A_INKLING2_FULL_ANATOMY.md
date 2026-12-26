# W2-A Inkling-2 expert anatomy: partial, blocked before checkpoint scan

**Status: INCOMPLETE.** The decoder and a synthetic three-mode check exist. At least two 128-expert NVFP4 tensors have completed; the full expert scan, requested full spectra and permutation tests remain incomplete. The first attempt waited for another guarded experiment; the first tensor subsequently ran under the resource guard. No model-wide conclusion is yet warranted. The check's R4 parity is only a synthetic decoding test, not parity of the checkpoint-wide numeric summary. Peak RSS has not been measured.

## Checkpoint-specific format

The two safetensors paths are recorded verbatim in `decode_inkling2_nvfp4_experts.py` and the Track 1 report. The final snapshot's `hf_quant_config.json` declares 40 NVFP4 expert matrices, 2 per layer for layers 0–19: `model.llm.layers.{L}.mlp.experts.w13_weight` (gate/up) and `w2_weight` (down). Their companion tensors are `_scale` (F8_E4M3, one per 16 weights), `_amax` (F32, 128 per-expert values) and `_outer_scale_denominator` (F32 scalar). For example, L0 w13 packed shape is [128,2304,1152] and scale shape [128,2304,144]. The checkpoint does **not** use the hypothesized `weight_scale_2` convention for these matrices. The config specifies `weight_scale_format: amax_denominator` and `weight_block_shape: [1,16]`. The local independent implementation `scratch/track2b_v2/converged_v2_packer.py` uses low nibble first and multiplies each decoded E2M1 value by its FP8 block scale and expert-specific amax/denominator. The synthetic test checks those conventions; it is not an independent comparison against the model runtime.

Layers 20–23 use MXFP8, eight expert matrices with F8_E4M3 weights and U8 exponent scales. The local reference implementation decodes 32 consecutive weights per UE8M0 scale, `2**(code-127)`; the checkpoint scales have shape [128,2304,72] for w13 and [128,2304,36] for w2. The configuration describes `[32,32]` weight blocks, while the stored scale shape and reference implementation support per-row 32-element scaling; this discrepancy should be independently checked against the original model runtime before treating exit-layer dequantization as validated. Never apply the NVFP4 nibble decoder to these layers.

## First completed tensors: preliminary results

`model.llm.layers.0.mlp.experts.w13_weight`, pooling all 128 routed experts, has relative Frobenius shift **0.747886720587882**, nibble flip rate **0.8387833598219319**, and base/final cosine **0.7234547664136153**. Its scale-only, code-only and interaction terms contribute approximately 0.12342906, 1.06139033 and -0.18481939 of delta squared norm, respectively, using the explicitly ordered decomposition Δ = q_base(s_final - s_base) + (q_final - q_base)s_final. This decomposition is order-dependent; terms can exceed one or be negative. Delta-energy Gini across its 128 experts is **0.04498450945791044**; the 13 highest-energy experts carry **0.11354223169966149** of its delta energy. The layer 0 down projection also has relative shift **0.7494115413015383**, nibble flip rate **0.839183192194244**, and cosine **0.7223833364448015**. The gate/up pre-loop tensor is close in relative shift to the 0.769342724825 maximum BF16 controller tensor and exceeds the pooled 0.58669409357 controller category, but these are different pooling units. It does not establish the result for other layers or factual storage.

## What remains known and what does not

Track 1's pooled BF16 relative Frobenius shifts were 0.58669409357 for controllers, 0.519946494 for its attention Q/K/V/O category and 0.272133974 for router weights. Its registered paired comparison had p=0.000244140625 under the stated sign-exchangeability null, not a randomized training experiment. Its core/post BF16 ratio 1.49781347732 is a comparison of pooled relative norms, not update-energy share across all tensors. Track 1's existing byte counts indicate all 40 NVFP4 U8 weight tensors and eight MXFP8 F8 weight tensors changed in storage; this does not measure dequantized shifts. The query `model.llm.attn_res.attn_queries.5` is F32 with shape [2304], not BF16 and not a matrix: SVD-based rank claims for it depend on an arbitrary reshape.

## Why-peeling and false-bedrock sieve, preliminary

- T1, observation: stored expert weights and scales changed; selected controller and attention BF16 weights have substantial relative shifts. This is static weight-space evidence.
- T2, competing explanations: a high byte flip rate can coexist with small numeric changes; scale changes and code changes interact, so their squared norms do not add without the cross term. Relative shifts do not alone tell which category carries the greatest absolute update energy.
- T3, missing discriminators: actual dequantized core/pre/post and gate-up/down shifts, per-expert update-energy concentration, radial versus angular decomposition, singular spectra and properly calibrated matched nulls are not available until the guarded scan and spectral calculations finish. The nine-permutation exploratory null implemented in the script has minimum attainable p=0.1; it cannot support a 0.05 significance claim and needs more draws for confirmatory inference. The decoder's three-mode synthetic check does not validate the real-checkpoint output.
- T4, bedrock boundary: learned routing, memory-loop control, factual storage, and causal mechanisms cannot be localized by weight differences alone. Activation-conditioned routing, behavioral interventions, matched controls and held-out factual evaluations are needed. There is no evidence here yet for choosing low-rank, angular, radial or sparse-expert explanations.

## Reproduction and outstanding work

The actual guard in this workspace is `publish/aletheia-corpus/expedition/plugins/aletheia-research/scripts/host_resource_guard.py`; the requested `scripts/host_resource_guard.py` does not exist at the workspace root. When its heavy slot is free, run the expert scan with:

```sh
python3 -I -B publish/aletheia-corpus/expedition/plugins/aletheia-research/scripts/host_resource_guard.py --exec --min-mem-gib 12 -- [REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3 -I -B scratch/lpi206_ml_campaign/decode_inkling2_nvfp4_experts.py
```

Each completed tensor is checkpointed in `w2a_expert_analysis.json`; reruns resume. Run `--summary` after a complete scan and compare its outputs across the three R4 modes; `--spectral` separately computes full spectra with 9 entry-shuffle permutations per matrix, which is computationally expensive and not confirmatory. Validate the decoder against an independent runtime, measure peak RAM, increase null draws, and review results before drawing W2-A conclusions.
