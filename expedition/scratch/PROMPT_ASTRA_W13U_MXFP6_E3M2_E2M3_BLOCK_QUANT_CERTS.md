# Exact Certificate & AVX-512F Verification Engine: `Moissanite-Labs/mxfp6-e3m2-e2m3-block-quant-certs`

Build, verify, and publish a brand-new, self-contained **public Apache-2.0** repository for exact OCP Microscaling MXFP6 (`E3M2` and `E2M3`) 6-bit block-floating-point quantization certificates and bit-exact SIMD kernels:
- GitHub repo: **`Moissanite-Labs/mxfp6-e3m2-e2m3-block-quant-certs`** (create publicly under `Moissanite-Labs` with `gh repo create Moissanite-Labs/mxfp6-e3m2-e2m3-block-quant-certs --public --description "Exact rational certificates and AVX-512F verification kernels for OCP MXFP6 E3M2 and E2M3 microscaling block quantization, E8M0 shared scales, and dynamic-range vs precision crossovers"`).
- Local workspace: `[REDACTED_SECRET:unix_home_path]/Projects/mxfp6-e3m2-e2m3-block-quant-certs`

## Core ML Sub-Byte Microscaling Certificate Domains (Exact `int`/`fractions.Fraction` Oracle — ZERO Floats in Proofs!)
1. **Exact OCP MXFP6 (`E3M2` vs `E2M3`) Complete 64-Codeword Enumeration & Sharp Relative-Error Ceilings:**
   - Exact rational enumeration of ALL $2^6 = 64$ bit patterns for both OCP MXFP6 formats (no NaN/Inf encodings per OCP MX spec!):
     - **`FP6_E3M2`** (1 sign, 3 exp bias=3, 2 mantissa): max normal $= 28$, min normal $= 1/4$, min subnormal $= 1/16$, proving exact **Sharp Normal Relative Error Ceiling** $\max |Q(x)-x|/|x| = 1/9$ (achieved uniquely at the lower midpoint $1 + 1/8 = 9/8$!) and exact uniform bin-width doubling across all 7 normal binades!
     - **`FP6_E2M3`** (1 sign, 2 exp bias=1, 3 mantissa): max normal $= 7.5 = 15/2$, min normal $= 1$, min subnormal $= 1/8$, proving exact **Sharp Normal Relative Error Ceiling** $\max |Q(x)-x|/|x| = 1/17$ (achieved uniquely at $1 + 1/16 = 17/16$!) — almost **`2×` finer relative precision** than `E3M2`, at the exact cost of a `28 / 7.5 = 56/15` smaller dynamic range!
   - Exact **Shared `E8M0` Block-Scale (`B = 32`) Accounting & `6.25` bpw Law**: prove exact bits-per-element $= 6 + 8/32 = 25/4 = 6.25$ bpw (`25` bytes per 32-element block: `24` bytes of packed 6-bit codes + `1` byte `E8M0` power-of-two scale), exact scale-selection rule $s = 2^{\lfloor \log_2 \max|x| \rfloor - e_{\max}}$ avoiding overflow while utilizing the top binade, and exact zero-rounding-loss of the shared scale (`E8M0` is an exact power of 2)!
2. **Exact `E3M2` vs `E2M3` Dynamic-Range / Precision Crossover & Double-Rounding Obstruction:**
   - Construct explicit exact rational 32-element blocks proving BOTH directions of strict dominance:
     - **Heavy-tailed outlier block** (1 large element + 31 small elements separated by `> 60×`): `E2M3` underflows all 31 small elements to `0` (`100%` relative error on 31/32 entries!), whereas `E3M2` represents all 32 entries with bounded error!
     - **Incoherent / Hadamard-rotated flat block** (elements within `[1, 7.5]`): `E2M3` achieves strictly lower exact MSE (`~4×` smaller squared quantization error!) than `E3M2`!
   - Exact **Double-Rounding Obstruction**: construct an explicit rational value where intermediate rounding to `binary16` before `FP6_E2M3` produces a strictly worse codeword than direct exact-to-`E2M3` tie-to-even rounding!
3. **Exact Packed 6-Bit Encoding + Strict C11 + ASan/UBSan + Scalar / AVX2 / AVX-512F Engine:**
   - Implement exact 4-codes-into-3-bytes (`24`-bit) MXFP6 `E3M2`/`E2M3` pack/unpack, exact round-to-nearest-even quantization from scaled integers, and exact `E3M2`/`E2M3` block dot-product dequantization kernels in strict C11 with Scalar (`-fno-tree-vectorize`), AVX2, and AVX-512F paths.
   - Prove **0 differing bits** across Scalar, AVX2, and AVX-512F against the exact rational oracle across exhaustive 64-codeword LUTs and thousands of 32-element MX blocks, kill `100%` of injected Python and native mutations, and benchmark 7-trial CPU-time medians (`OMP_NUM_THREADS=1`).

## Mandatory Build, Audit & Publishing Hygiene
- `Makefile` with `make check` running: exact Python certificate generator + verifier in all 3 strict modes (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`), `SHA256SUMS` byte-exact regeneration check, strict C11 + ASan + UBSan build & bit-exact SIMD + mutation suite, and 7-trial benchmark.
- Clean `README.md` (natural British technical prose, **0 internal IDs**, **0 host paths**, **0 model/vendor/CLI names**, `WEIGHTS=0`, Apache-2.0 `LICENSE`).
- Push clean `main` to `Moissanite-Labs/mxfp6-e3m2-e2m3-block-quant-certs`, verify in a fresh anonymous `/tmp` clone (`make check` with `OMP_NUM_THREADS=1`), remove `/tmp` clone, and pass `aletheia audit-check` cleanly (`0` bare assertions, `0` warnings, `0` `__pycache__`, `0` leaks).
- Write a `<=20`-line receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_W13U_MXFP6_E3M2_E2M3_BLOCK_QUANT_CERTS_DEC12.md` with repo URL, remote SHA, exact theorem/counterexample counts, mutation kill counts, SIMD speedups, and `audit-check` verdict.
