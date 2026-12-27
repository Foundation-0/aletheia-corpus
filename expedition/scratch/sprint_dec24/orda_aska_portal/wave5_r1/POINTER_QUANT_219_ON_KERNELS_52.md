The cross-silicon LUT and ANE `Q15.16` test bundle is live at https://github.com/Moissanite-Labs/quant/pull/219 (`feat/cross-silicon-lut-q15-16-bridge`, commit `08b6c33fb18d`).

- **Test bundle (`79 KB`):** `experiments/cross-silicon-lut-q15-16-bridge/ane_q15_16_and_lut_vectors.json` (`a11252946fc4`), reproducible via `generate_ane_test_vectors.py --check`.

- **`Q15.16` safety vectors (`CE1`-`CE5`):** Includes a `K = 12288` `L6.down_proj`-matched SwiGLU spike (`S_l1 = 38448.5` at `A_max = 160`) cured to `32760.1` by `alpha = 0.85205` (FP16 `0x3ad1`).

- **Packed CoreML/`sm_86` tiles:** Five `64x128` low-nibble-first `constexpr_lut_to_dense` tiles carrying FP32 and exact `Q15.16` RNA reference outputs.

- **Pre-rotation gain:** `H_64` rotation lifts synthetic outlier `S63-4b` from `13.59` to `21.39 dB` (`+7.81 dB`) and `64x64` `Tile4b` from `12.98` to `18.72 dB` (`+5.74 dB`).

The branch `feat/cross-silicon-lut-q15-16-bridge` is ready to fetch for the M1 Max ANE `constexpr_lut_to_dense` preflight against these vectors.
