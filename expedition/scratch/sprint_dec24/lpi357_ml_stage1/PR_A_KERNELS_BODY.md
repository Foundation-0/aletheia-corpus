Adds packed NVFP4 and MXFP8 CPU expert kernels and a benchmark for applying five-dimensional orthogonal transforms. The packed kernels use C11, AVX2/FMA and OpenMP, with a scalar fallback and an AVX-512F MXFP8 path where available.

## Packed experts

CI compiles both C sources and compares byte-identical JSON across three isolated Python modes. Synthetic fixtures check 15,925,248 unpacked codes per backend, bit-for-bit BF16 decode and exactly representable matvecs. The full expert slice is checked against NumPy with a numerical tolerance.

The archived CPU replay measured 3.327 ms for NVFP4 and 4.242 ms for MXFP8 at eight threads, with a maximum absolute output error of 3.81e-6. It used synthetic weights in the checkpoint layout. The offline `--hf-cache` option reads actual checkpoint weights and measures that workload separately.

A local run on cached weights measured 1.914 ms for NVFP4 and 3.788 ms for MXFP8 at eight threads. The maximum absolute output error against NumPy was 6.10e-5.

## Five-dimensional crossover

With 64 heads and five reflectors, Block-UT Householder-WY took 2.1–2.8 times as long as a precomputed dense 5 × 5 matrix and about nine times as long as the restricted Givens control. These rates exclude preparation. Sequential reflection beat WY at every point in the original sweep.

The [study README](studies/inkling-cpu-packed-w4/README.md) gives the verification and benchmark commands.
