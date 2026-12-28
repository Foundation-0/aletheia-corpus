# SphereMap v4 CPU receipt

The delivery is in [deliverable](deliverable/README.md). All work stayed in this workspace.
No GPU, PyTorch, checkpoint load or model download was used.
The run used Python 3.12.16, NumPy 2.5.5, GCC 16.2.1 and Lean 4.37.1.
CUDA visibility was empty, OMP and BLAS threads were set to two and bytecode writes were disabled.

## Evidence

- The [benchmark](deliverable/BENCHMARK.md) covers 480 synthetic matrices, 20 arms and 12 seed clusters.
- Mean held-out squared error was 0.8066% for Dory v3, 0.6266% for LUT-4 and 0.5861% for mixed 4.
- Both 4.25-bit formats beat v3 on all 480 cases. LUT-4 also beat RTN, NF4, FP4 and signed Hadamard INT4.

- LUT-3 averaged 2.3580%. It beat the matched 3-bit extension and lost to 4-bit v3.
- Twelve nonlinear trials covered grouped-query attention and routed plus shared experts.
- Nine CPU test groups passed. Both encoders agreed byte for byte across 307,200 weights.
- The C++17 build passed with -O3 -std=c++17 -Wall -Wextra -Werror.

- All 23 Init-only theorems passed lake build --wfail and leanchecker --fresh -v SphereMap.
- The strict apros gate with duplicate checks passed on all four delivery documents.
- All 28 entries passed sha256sum -c SHA256SUMS after cleanup.

- The manifest digest is 30100355c9838c54d886cc63345f64fa5d65935285fcec12cb694ec93a37abfd.

## Limits

Diagonal gains cancel on compatible paths. Dense layers can amplify quantization errors.
The guard selected smoothing 89 times and improved 82 held-out scores. The phase null was inconclusive.
The [post-pause specification](deliverable/POST_PAUSE_GPU_BENCH_SPEC.md) includes CUDA and Metal commands.
Only CPU export and shared arithmetic were tested. Device speed and checkpoint quality remain open.
