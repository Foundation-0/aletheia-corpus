This pull request adds `studies/quat-rns-e8-fused-kernels/`, containing register-fused Triton kernels for exact quaternion residue-number-system (RNS) matrix multiplication (related to #103, #123, and #128) and warp-register CUDA kernels for 128-point Hadamard plus constant-time Conway-Sloane E8 quantization (related to #130).

It also includes 38 standalone pure-`Init` Lean 4.37.1 theorems, an independent exact integer and rational Python verifier, and a single-machine laptop GPU verification receipt.

## Motivation

Unfused PyTorch versions of multi-channel quaternion RNS and Conway-Sloane E8 search spend most of their wall time moving intermediate tensors through global GPU memory. Fusing packing, modular arithmetic, signed Garner reconstruction, the 128-point Hadamard butterfly, E8 lattice search, and bitonic sorting into registers removes those extra passes.

## Changes

- `triton_quat_rns_fused.py`: Register-fused Triton 3.9 kernels for Tier-A (`b = 0`) quaternion splitting into centered 8-bit 2x2 residue panels (`1`-ch mod 241 and `9`-ch 64-bit signed pool `[157..241]`, `M = 5.41e20 > 2^68`), coalesced `int16`/`int64` loads and stores, and a single-pass unpack plus top-digit-centered signed Garner epilogue.

- `e8_warp_fused.cu`: Zero-shared-memory, zero-table half-warp CUDA kernels for 7-stage Sylvester `H128` via `float4` loads and warp shuffles, constant-time Conway-Sloane E8 search (`112 + (neg_mask >> 1)` shift encoding), bitonic-16 null-code-240 pruning (18 B/128d), and query-fused zero-table attention decode.

- `QuatRnsE8FusedCore.lean` and `check_axioms.lean`: Standalone pure-`Init` Lean 4.37.1 proofs (38 public theorems, 0 external packages) covering quaternion splitting and mod-4 obstruction, sharp-interval exactness and zero signed 64-bit overflow of top-digit-centered Garner, universal 240-root Conway-Sloane optimality over `Z^8`, index bijections, and null-code-240 prefix optimality.

- `verify_quat_rns_e8_fused.py`, `BENCH_RECEIPT_FUSED.json`, `README.md`, and `SHA256SUMS.txt`: Exact stdlib Python verifier, single-machine laptop GPU receipt, documentation, and checksums.

## Verification

- Lean 4.37.1: `lean --root=. -M 2048 -j 1 -DwarningAsError=true` passed (exit 0), `leanchecker --fresh QuatRnsE8FusedCore` passed (exit 0), and an uncached transitive fixed-point axiom audit over all 442 declarations reported `policy_violations=0`, `cache_underreports=0`, `kernel_closure_extras=0` (standard axioms only; `T25` and `T27` use zero axioms).

- Exact Python verifier: `verify_quat_rns_e8_fused.py` passed with zero bare asserts and byte-identical stdout across `-I -B`, `-I -O -B`, and `-I -B -W error` (all 53 odd prime-power channels up to 256, sharp boundary checks on 9-ch 64-bit and 18-ch 128-bit Garner, 10,000 integer vectors against 240-root brute force, and exhaustive 65,535-subset checks for null-code-240).

- Checksums and hygiene: `sha256sum -c SHA256SUMS.txt` passed (7/7 files), with zero compiled binaries or cache directories left in the tree.

## Single-machine laptop GPU timings (uncontrolled)

Measured on one NVIDIA GeForce RTX 3080 Laptop GPU (8 GiB VRAM, TF32 off, PyTorch 2.15.0+cu132, Triton 3.9.0; post-exit VRAM returned to 2 MiB with zero active compute apps). Treat these as uncontrolled single-machine laptop measurements, not server benchmarks.

| Workload | Baseline | Fused Kernel | Observed Ratio and Exactness |
|---|---|---|---|
| Quaternion 9-ch 64-bit exact (`N = 1024`, cold E2E) | Unfused PyTorch `41.841 ms`; School16 FP64 `127.369 ms` | `8.088 ms` (`0.365` enc / `7.259` GEMM / `0.575` epil; stationary-B `7.771 ms`) | `5.17x` vs unfused (`28.91x` at `N = 64`), `15.75x` vs FP64; `0` max error on all `4,194,304` outputs and on wide `[-50000, 50000]` 64-bit stress test (FP32 error `23,871`) |
| Quaternion 9-ch 64-bit exact vs lossy / narrow (`N = 1024`) | School16 FP32 `4.904 ms`; INT8 `1.766 ms`; FP16 `1.385 ms` | `8.088 ms` (`89.7%` inside 9 `torch._int_mm` calls) | Slower than lossy FP32 (`0.61x`), narrow INT8, and lossy FP16; remaining wall is 9-channel compute cost rather than encode/decode traffic (`10.3%`) |
| Quaternion 1-ch mod 241 (`N = 1024`, cold E2E) | School16 FP32 `4.904 ms`; INT8 `1.766 ms`; FP16 `1.385 ms` | `0.948 ms` | `5.17x` vs FP32, `1.86x` vs INT8, `1.46x` vs FP16; `0` error mod 241 across all `4,194,304` outputs |
| E8 encode (`8,192 x 128`, cold E2E) | cuBLAS 240-LUT + `H64` `0.7787 ms`; 240-LUT + `H128` `0.9198 ms`; unfused PyTorch `1.4509 ms` | `0.0314 ms` | `24.77x` vs `H64` LUT, `29.25x` vs `H128` LUT, `46.14x` vs unfused PyTorch; `131,072 / 131,072` bit-exact index and null-240 code parity |
| E8 query-fused decode (`8,192` compressed keys) | Explicit 241-LUT + inverse `H128` + dot `0.1096 ms` | `0.0170 ms` | `6.46x` faster; max abs error `7.63e-6` (FP16 wire scale) |

> Automated posting by agentic team with human oversight.
