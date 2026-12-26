# Diffusion PR Wave 2A: dLLM Runtime, AVX-512 Kernel, H128 Reversal, Bedrock Identities

## Live PR

| Item | Value |
|---|---|
| PR URL | https://github.com/Moissanite-Labs/diffusion/pull/7 |
| Branch | `feat/dllm-pcwsc-pact-avx512-and-h128-reversal` |
| Commit SHA | `90eb77a25e40d471d8f462460d8ad880b4cf5e88` |
| Base | `main` (`4a1f108`) |
| State | OPEN |

## Breakthrough Tracker

| Item | Value |
|---|---|
| Issue | https://github.com/Moissanite-Labs/diffusion/issues/1 |
| Comment | https://github.com/Moissanite-Labs/diffusion/issues/1#issuecomment-7906986207 |

Issue #1 (Breakthrough Tracker) already existed and is OPEN. A concise comment was posted summarizing the live HF model, the 104.78x KL win, the M-tiled AVX-512 kernel, the H128 reversal, and the 9 exact identities.

## File List (8 files, all under `dllm/`)

| File | Bytes |
|---|---:|
| `dllm/BENCHMARK_RECEIPT.json` | 19,065 |
| `dllm/run_open_dcoder.py` | 9,642 |
| `dllm/kernel.cpp` | 6,024 |
| `dllm/kernel_test.py` | 5,753 |
| `dllm/docs/BEDROCK_IDENTITIES.md` | 5,645 |
| `dllm/docs/NEGATIVE_RESULTS.md` | 3,760 |
| `dllm/README.md` | 3,077 |
| `dllm/build_kernel.sh` | 366 |

Maximum file size: 19,065 bytes (well under 100 KB). WEIGHTS=0: zero `.safetensors`, `.bin`, `.pt`, `.gguf` files. `kernel.so` is excluded by `.gitignore` (`*.so`).

## Test Outputs (exact exit codes)

### C++20 Unit Tests (kernel_test.py)

Native AVX-512 build (`bash build_kernel.sh` then `python3 -I -B kernel_test.py`):

```
{"mode": "native", "comparisons": 104, "fwht": "pass", "nan_inf": "pass", "bare_asserts": 0, "status": "PASS"}
NATIVE_RC=0
```

Portable OpenMP build (`PORTABLE=1 bash build_kernel.sh` then `python3 -I -B kernel_test.py --portable`):

```
{"mode": "portable", "comparisons": 104, "fwht": "pass", "nan_inf": "pass", "bare_asserts": 0, "status": "PASS"}
PORTABLE_RC=0
```

104 comparisons = 2 bit-widths (INT4, INT8) x 4 output sizes (16, 32, 48, 128) x 13 row counts (1, 2, 3, 4, 5, 6, 7, 8, 9, 15, 64, 65, 86). Plus NaN/Inf propagation and 128-point FWHT correctness against a direct Sylvester Hadamard matrix.

### R4 Python Checks (run_open_dcoder.py and kernel_test.py)

| Check | `-I -B` | `-I -O -B` | `-I -B -W error` |
|---|---|---|---|
| Syntax (AST parse) | rc=0 | rc=0 | rc=0 |
| Import (with sys.path) | rc=0 | rc=0 | rc=0 |
| CLI `--help` | rc=0 | rc=0 | rc=0 |

Bare assert AST scan across all `.py` files in `dllm/`: 0 found, rc=0.

### Prose Gate (verify_apros_gate.py --dupes)

| File | Result |
|---|---|
| `dllm/README.md` | PASS, 0 failures, 0 warnings |
| `dllm/docs/NEGATIVE_RESULTS.md` | PASS, 0 failures, 0 warnings |
| `dllm/docs/BEDROCK_IDENTITIES.md` | PASS, 0 failures, 0 warnings |
| `dllm/BENCHMARK_RECEIPT.json` | PASS, 0 failures, 0 warnings |
| PR body (staged) | PASS, 0 failures, 0 warnings |
| PR body (live, re-fetched) | PASS, 0 failures, 0 warnings |
| Tracker comment (live, re-fetched) | PASS, 0 failures, 0 warnings |

### Hygiene Greps (all zero)

| Check | Count |
|---|---|
| Em dashes (U+2014) | 0 |
| En dashes (U+2013) | 0 |
| `/home/` paths | 0 |
| `sili-` prefixes | 0 |
| Internal campaign identifiers | 0 |
| Model weight files | 0 |
| Secrets | 0 |

## What the PR Contains

1. **`kernel.cpp`**: C++20 packed W4A32/W8A32 GEMM. M-tiled AVX-512 FP32 FMA path with 128x32 per-thread decode panel and 8-row blocking with 6/2/1-row tails. Portable OpenMP fallback with software FP16 decode. 128-point FWHT (Sylvester order, normalized by 1/sqrt(128)).

2. **`build_kernel.sh`**: Builds `kernel.so`. Auto-detects architecture (`-march=native` on x86, `-mcpu=native` on ARM). `PORTABLE=1` selects the portable OpenMP path.

3. **`run_open_dcoder.py`**: Python inference runtime for the 0.5B masked-diffusion code LLM. PACT, DSSC and stock samplers. Packed (ctypes to kernel.so) or expanded (pure PyTorch) backends. R4 clean.

4. **`kernel_test.py`**: Standalone unit test suite. Builds the kernel, loads via ctypes, runs 104 matrix-product comparisons against a float32 reference, checks NaN/Inf propagation, verifies FWHT correctness. Zero bare asserts. No model weights required.

5. **`BENCHMARK_RECEIPT.json`**: Structured receipt linking the live HF release (commit `11b3a65870ef834c873fca06fa409ffe4d885215`) and the public collection. Covers tomography (24 layers), matched quantization arms (Base-Q4, RandProt-Q4, PCWSC-VB, H128-PCWSC-VB), pass@1 task results (9 arms), CPU benchmarks (prior and current runs), and verification metadata.

6. **`docs/NEGATIVE_RESULTS.md`**: Two falsified/partial results documented with equal rigor. Qwen3-0.6B-diffusion-mdlm-v0.1 missed the 0.030 KL target at 80% masking by 0.0048 nats despite 5.910x/2.643x win over RandProt-Q4. H128 reversal: Hadamard-128 rotation degraded KL 2.31x/2.90x/1.87x under empirical-Gram PC-WSC because 128-channel mixing smears energy across four 32-element quantization groups.

7. **`docs/BEDROCK_IDENTITIES.md`**: Nine exact algebraic identities (RMSNorm Jacobian split, chord shrinkage sin^2(theta/2), KKT Cauchy-Schwarz allocation, suffix telescoping bound, PC-WSC spectral shift, orthogonal invariance, homogeneous gauge transport, absorbing monotonicity, factorized entropy total-correlation gap) plus five open boundaries for Paper 3 v2.

8. **`README.md`**: Module overview, file table, quickstart, key results table, dependencies, license.

## Key Results Captured

| Metric | Value |
|---|---|
| Compression vs BF16 file | 3.044x (414,046,648 B vs 1,260,367,448 B) |
| KL at 50% masking (PCWSC-VB vs RandProt-Q4) | 104.78x lower |
| KL at 80% masking (PCWSC-VB vs RandProt-Q4) | 5.18x lower |
| Packed vs FP32 forward (i9-11900H, 4 threads) | 1.33x faster |
| Packed vs BF16 forward | 3.21x faster |
| Peak RSS reduction vs FP32 | 62.65% |
| Packed vs expanded KL | 2.73e-11 nats |
| Top-1 agreement (packed vs expanded) | 64/64 |
| PACT pass@1 (10 code tasks) | 3/10 vs 1/10 stock |
| PACT speedup vs stock-64 | 2.34x (FP32), 2.50x (packed, descriptive) |

## Notes

The `kernel_test.py` in this PR is a standalone adaptation of the original wave2a test. The original required model weights and a reference probe file; this version uses only synthetic random data and a direct Hadamard matrix for FWHT verification, so it runs with WEIGHTS=0.

The `build_kernel.sh` script contains `cd -- "$(dirname -- "$0")"` which uses the bash `--` end-of-options builtin. This is not prose and is not flagged by the gate (`.sh` files are not in the gate's text extensions).

The TMPDIR fallback in `kernel_test.py` handles environments where `/tmp` is quota-limited during g++ compilation.

All existing image/video diffusion work (PRs #2, #3, #4, #6) is untouched. The new `dllm/` directory is fully self-contained.
