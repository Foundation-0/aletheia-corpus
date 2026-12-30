Fused LUT4 decode in LFM3 and Gemma 4 now reads the layer's 16-entry codebook for batches of one to four tokens. The Gaussian lookup was embedded in PTX, so changing a centroid or relabeling the nibbles could silently change the represented weights.

## Changes

- Add the two release runtimes under `lut4_decode/`. The LFM3 source is from #82, and the Gemma 4 source is from the [Deconv release](https://huggingface.co/ahrazzle/Gemma-4-E4B-IT-SphereMap-v3-LUT4-Deconv/tree/44f52a548eaf42f6cafc48e3b700ee4a73167572).

- Read both centroids from the supplied table and retain the existing FP16 scale rounding and FP32 accumulation in the fused kernel.

- Adapt the original `test_decode_fiber_invariance.py` witness. Test the affine permutation and seeded random permutations on Gaussian and custom codebooks at batch sizes 1, 2, 3, 4, 8, 16 and 64. Exact H64 and Sloane Had.16.3 cancellation cases pin the lower-bin tie rule.

## Validation

| Check | Before | After |
|---|---:|---:|
| Affine relabel, Gaussian table, RTX 3080 Laptop GPU | 3.234375 max absolute error | 0.0 |
| Affine relabel, custom table, RTX 3080 Laptop GPU | 3.109375 max absolute error | 0.0 |
| Gaussian decode compared with the original kernel | | 0.0 max absolute difference |

The new suite passed 30 CPU cases and 28 CUDA cases on an RTX 3080 Laptop GPU. Whole-tree pytest also ran the existing receipt-tamper test with a local fixture that supplies the same input as its CLI.

