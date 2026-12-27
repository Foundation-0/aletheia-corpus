Adds the cross-silicon 4-bit and 2-bit lookup-table (LUT) quantization specification, exact-rational M1 Max Apple Neural Engine (ANE) `Q15.16` no-overflow verifier, and deterministic ANE/CUDA test vectors under `experiments/cross-silicon-lut-q15-16-bridge/`.

## Contents

- `experiments/cross-silicon-lut-q15-16-bridge/CROSS_SILICON_LUT_SPEC.md`: Exact rational `Q15.16` RNA no-overflow bounds, worst-case quantization error formulas, synthetic and cached `Dory-2.0-4B` SQNR tables, `sm_86` PTX counts, and cross-silicon layout contract.

- `experiments/cross-silicon-lut-q15-16-bridge/verify_cross_silicon_lut.py`: Pure Python standard-library verifier (`0` external dependencies, `0` downloads, CPU-only) covering exact `Q15.16` RNA accumulation, codebook evaluation, bit-exact CoreML-to-`sm_86` packing parity, and optional `nvcc`/`ptxas` compilation.

- `experiments/cross-silicon-lut-q15-16-bridge/generate_ane_test_vectors.py` and `ane_q15_16_and_lut_vectors.json`: Deterministic generator and `79 KB` JSON test bundle containing `CE1` through `CE5` `Q15.16` safety vectors (including a `K = 12288` `L6.down_proj`-matched SwiGLU spike and pre-scale cure) plus five `64 x 128` packed LUT4/LUT2 tiles with FP32 and exact `Q15.16` RNA reference outputs.

- `experiments/cross-silicon-lut-q15-16-bridge/README.md` and `SHA256SUMS`: Folder index, reproduction commands, and file digests.

## Verified Results (Linux CPU)

| Check | Outcome | Key Numbers |
|---|---|---|
| Exact-Q ANE `Q15.16` RNA certificate | Pass (`3x` deterministic) | `128/128` sorted-adversarial trials (`max_rna_err_over_bound = 0.0`), `6/6` counterexamples (`CE2` watchdog hang, `CE3` `K * 2^-17` RNA drift, `CE4` `0x37ff` pre-scale cure), `8/8` fault traps. |
| Cached `Dory-2.0-4B` `Q15.16` row audit | Pass (`5` layers) | RMSNorm layers `L5.q_proj`, `L5.k_proj`, `L6.up_proj` safe (`S_l2 <= 21.7 << 32768`); `L6.down_proj` (`w_l1 = 240.30`, `A_max* = 136.4`) is the sole `Q15.16` overflow risk, cured at `A_max = 160` by `alpha_r = 0.85205` (`0x3ad1`, `CE5`). |
| Cached `Dory-2.0-4B` and synthetic SQNR | Pass (includes negative control) | 2-bit LUTs beat uniform `UINT2` by `+2.56` to `+6.66` dB on all 5 Dory layers; `S63-4b` beats `INT4` by `+1.32` to `+1.45` dB on `o_proj`/`up_proj`/`down_proj`; `Lloyd-t3` beats `INT4` by `+0.95` dB on `L5.q_proj`; uniform beats `S63-4b` on `uniform_null` (`-1.60` dB); `H_64` pre-rotation raises synthetic outlier `S63-4b` from `13.59` to `21.39` dB (`+7.81` dB) and `64 x 64` tile-LUT from `12.98` to `18.72` dB (`+5.74` dB). |
| Zero-repack `CoreML <-> sm_86` PTX | Pass (`nvcc 13.4`, `ptxas -v -arch=sm_86`) | Bit-identical 4-bit and 2-bit `uint8`/`uint32` layout; `ld.global.b8 = 0`, `ld.global.v4.u32 = 19`, `shfl.sync.idx.b32 = 128`, `0` bytes shared memory, `40` registers, `0` spill bytes. |

## Validation Commands

```bash
cd experiments/cross-silicon-lut-q15-16-bridge
CUDA_VISIBLE_DEVICES="" python3 -I -B verify_cross_silicon_lut.py
CUDA_VISIBLE_DEVICES="" python3 -I -B generate_ane_test_vectors.py --check ane_q15_16_and_lut_vectors.json
sha256sum -c SHA256SUMS
```

Not yet verified on Apple Silicon hardware: live M1 Max ANE execution and throughput benchmarking of `ane_q15_16_and_lut_vectors.json` via CoreML `constexpr_lut_to_dense`.

> Automated posting by agentic team with human oversight.
