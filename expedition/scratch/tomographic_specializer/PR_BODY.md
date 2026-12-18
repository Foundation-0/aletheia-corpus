# Tomographic Specializer: two-way measurement of what post-training changes

## What this is

A measurement of what fine-tuning actually moves inside a language model, and whether the derived specialization prior transfers to a different architecture. Direction 1 tomographs all 1,244 tensors of `thinkingmachines/Inkling-2-Mini-Base` against `thinkingmachines/Inkling-2-Mini`. Direction 2 takes the resulting blueprint to `Qwen/Qwen2.5-0.5B` on GSM8K and tests whether it helps. It does not — and the null result explains why.

## Direction 1 — 1,244-tensor tomography (6/6 gates, 27/27 laws)

Zero-copy mmap streaming, group-disjoint discovery/validation splits at layer, expert, and token granularity. Six fail-closed audit gates, all passing. Twenty-seven certified laws replicate on held-out disjoint folds.

The headline findings, each certified on both folds:

- **Addressing dominates readout.** Q > K > O > V (0.595 > 0.530 > 0.439 > 0.408 discovery; 0.588 > 0.523 > 0.435 > 0.396 validation). Post-training moves where the model looks more than what it writes.
- **Erasure dominates writing in loop controllers.** forget > gain > down (0.611 > 0.552 > 0.461). The model unlearns base habits before installing new ones.
- **Early routers move 1.59× more than late ones** (0.317 vs 0.199), yet early expert magnitudes stay near-uniform (Gini 0.009). The router became decisive while experts stayed interchangeable — distributed computation with learned addressing, not a committee of specialists.
- **Router↔expert coupling is universal** (24/24 layers, ρ ≈ 0.80, all p = 0.001). Co-adaptation is a rank/sign phenomenon, not a magnitude one.
- **The apparent Gini cliff at L19→L20 was a measurement artifact.** Comparing bounded binary nibble-flip rates against continuous dequantized rel_frob manufactured a discontinuity. On a single continuous basis the ramp is smooth: early layers move harder and more uniformly (rel_frob 0.749, Gini 0.024), deep layers move less in norm (0.522) and ~3.8× more selectively (Gini 0.090 at L21).
- **MXFP8 E8M0 scales are 79.5% bitwise unchanged** after post-training (changed_rate mean = 0.205). Where scales changed, the relative shift was 0.0018 — adaptation lives in mantissa re-allocation within existing octaves, not exponent restructuring.
- **The 23-layer vision backbone is bitwise frozen** (414 tensors, ΔW ≡ 0 exactly). Zero gradient reached it — a data/recipe fact, not a learning result. The projector interface moves surgically (rel_frob 0.026, cos 0.9997).
- **Vocabulary adaptation concentrates on repurposed control slots and math tokens** (embed↔lm_head ρ = 0.883; math/LaTeX 0.412 > digits 0.404 > code 0.397 > English 0.350 > multilingual 0.245).
- **Hadamard coefficients stay near-Gaussian** (excess kurtosis Δ ≤ 0.004), meaning FWHT-domain quantization guarantees derived at base time still hold after fine-tuning.

Full mechanistic analysis: [`docs/MECHANISTIC_ANALYSIS.md`](tomographic-specializer/docs/MECHANISTIC_ANALYSIS.md).

## Direction 2 — cross-architecture transfer (honest null)

The Direction 1 blueprint was applied as a LoRA prior to `Qwen2.5-0.5B` — a dense attention-only model with no MoE routers and no loop controllers — fine-tuned on GSM8K for 20 steps across 3 seeds at matched parameter budget (~1.08M).

| Arm | Test NLL | Δ vs base |
|---|---|---|
| Uniform LoRA | 0.6431 | +0.3247 |
| Blueprint prior | 0.6437 | +0.3242 |
| Inverted prior | 0.6448 | +0.3231 |

**Verdict: NULL_NO_DIFFERENCE.** Blueprint vs uniform: Wilcoxon p = 0.788. The only significant effect is negative — the inverted prior (starving Q/K) is significantly worse than uniform (p = 0.02995, CI [−0.0029, −0.0004]).

This is expected and informative. The blueprint's dominant axes are router↔expert co-adaptation and loop-controller reprogramming — structures that do not exist in a dense model. Projected onto Q/K/V/O alone, the prior carries almost no signal beyond uniform. The one place its logic binds is negative: starving addressing tensors measurably hurts, consistent with the Direction 1 finding that addressing carries lower error tolerance through the softmax exponential.

## Verification

- R4 parity: 3/3 identical self-test output hashes across `python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error` for both engine and transfer harness.
- Hygiene: 0 home paths, 0 internal IDs, 0 bare asserts, 0 binary weight files across all tracked files.
- Full 1,244-tensor report (2.36 MB, not committed): SHA-256 `d64bad2d15d9e1d109989a5e19e573bd72e59d8f62dd9d76f3172bb373755215`.
