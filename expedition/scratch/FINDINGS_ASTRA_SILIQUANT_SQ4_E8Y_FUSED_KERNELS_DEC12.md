# SQ4_E8Y packed inference · 12 December 2026
PR https://github.com/Moissanite-Labs/siliquant/pull/151 · feat/sq4-e8y-fused-linear · a9a72cd3d6d7cabfc765cf2775a7620a7d92f161
GitHub reports the PR mergeable with all 11 checks passing. Standalone bundle smoke-tested and wheel contents verified.
The release loader expands at load time. Fused C11 and Triton keep all quantised projections packed and compute (X D_a⁻¹) H₈ once.
Validated both checkpoint headers (200 Qwen, 342 Gemma), four full projections one at a time and batches 1/2/3/4/8/32/128. No full checkpoint loaded.
FP32 maximum absolute errors were 9.78e-6 AVX-512F and 8.94e-6 AVX2. Original FP32/BF16 unpack and stored scales matched exactly on 192-row slices.
BF16 output differs when rounding after the dot. AVX-512F differed on 1,742,557/4,101,120 elements (max 0.125). Tiled backend="reference" matched all.
Core i9-11900H, 1 thread, medians of nine interleaved calls. B1 took 1.63–5.04 ms (5.62–6.01 GB/s), 1.59–1.72× vs BF16 and 1.81–2.05× vs FP32.
B32 took 16.12–51.61 ms, 2.00–2.21× vs BF16 and 0.87–1.02× vs FP32. Four threads sped up packed decode 2.43–2.99×.
One-time full projection unpack in 128-row Python tiles cost 86–124× a B1 call and 8.27–12.50× a B32 call. See docs/sq4_e8y_cpu.jsonl.
Strict C11, ASan/UBSan, three-mode CPU parity, mutations, miniature Transformers prefill/cache and aletheia audit-check PASS. WEIGHTS=0.
Host guard blocked GPU use. Triton CPU interpreter passed and 32 binaries compiled for SM80/86/89/90. CUDA timing, parity and model quality remain open.
## ml-flagship-hf-builder
Check out the PR and run make e8y-bundle. Copy the four build/e8y/ files to both release roots. Keep the packed shards unchanged.
Install compatible CUDA PyTorch, Triton, NumPy, safetensors, Accelerate and Transformers (tested with 5.24). Existing loader import and arguments work.
For CPU build beside the runtime with cc -std=c11 -O3 -Wall -Wextra -Werror -Wpedantic -fopenmp -fPIC -shared sq4_e8y.c -lm -o libsq4e8y.so
Set QWEN and GEMMA to the release directories. Run from the PR checkout on H200 after checking resources.
`python3 -I -B harness/bench_sq4_e8y.py --device cuda --model-dir "$QWEN" --model-dir "$GEMMA" --chunk-rows 128 --repeats 25 --time-batches 1 2 4 8 32 128`
Run python3 -B siliquant_e8y_runtime.py verify . in each release. Recheck generation and held-out quality, refresh receipts and SHA256SUMS before publishing.
No changes made to staged or live HF repositories.
