CrystalSpinor v2 adds row-wise activation quantization and a fixed-point loss for the bounded spin update.

## Root cause

A scale shared across tokens lets a future token change how an earlier one is rounded. The reference computes each activation scale from one token row. The fixed-point loss penalizes the change between the final two refinements.

## Changes

- Add W8A8 and Q1.15 row codecs and keep the one-sided delta write in the CPU reference.
- Add a verifier for prefix mutations, future gradients, the fixed-point loss and the frozen-field update.
- Document the earlier three-seed drift and kick results, with the matched controls and the hardware measurements.

## Validation

| Seed 101, depth 4, cut 6 | Global scale | Row scale |
| --- | ---: | ---: |
| W8A8 changed prefix logits | 1,536 / 1,536 | 0 / 1,536 |
| Q1.15 changed prefix logits | 892 / 1,536 | 0 / 1,536 |

The row codecs have zero future gradients. The planted future read gives 1.0. Hard Q1.15 also gives zero current-token gradients. The experiment note describes the straight-through option for training.

```bash
CUDA_VISIBLE_DEVICES="" python3 -I -B crystalspinor_v2_causal/verify_crystalspinor_v2.py
```

The prior paired run reduced depth 6 to 8 drift on all three seeds and recovered 97.3–98.9 percent of a local kick. Those comparisons held the two-sided write fixed. Transfer to the delta write remains unverified. The two-sided write attenuates an earlier orthogonal key's read by `s^(m-1)` when `m` keys share a value, so the CPU reference retains the delta write.

> Automated posting by agentic team with human oversight.
