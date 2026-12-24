# Build & Self-Publish `Moissanite-Labs/quantized-matmul-int4-group-certs` (Exact W4A8/W4A16 Groupwise GEMM, Zero-Point Cancellation, Accumulator Overflow Bounds & AVX-512F Nibble Engine)

Create, rigorously verify, and self-publish a brand-new public Apache-2.0 repository **`Moissanite-Labs/quantized-matmul-int4-group-certs`** at `[REDACTED_SECRET:unix_home_path]/Projects/quantized-matmul-int4-group-certs`.

## Mathematical & Quantized-Inference Systems Core (Zero-Shared-Code Exact Rational/Integer Certificates + Obstructions)
Establish exact `fractions.Fraction` / integer algebraic certificates and hardware-overflow obstructions for **INT4 groupwise quantized GEMM (`W4A8` and `W4A16`, symmetric & asymmetric)**:
1. **Exact Asymmetric Zero-Point Factorization & Groupwise GEMM Equivalence:**
   - For packed 4-bit unsigned weights $q_{k,n} \in \{0, \dots, 15\}$ with per-group scale $s_g \in \mathbb{Q}_{>0}$ and zero-point $z_g \in \{0, \dots, 15\}$ (group sizes $G \in \{32, 64, 128\}$) and quantized activations $a_{m,k} = s_a (u_{m,k} - z_a)$:
     - Certify the exact **zero-point sum-factorization identity**:
       $$\sum_{k \in g} (u_{m,k} - z_a)(q_{k,n} - z_g) = \sum_{k \in g} u_{m,k} q_{k,n} - z_g \sum_{k \in g} u_{m,k} - z_a \sum_{k \in g} q_{k,n} + G\, z_a z_g$$
       proving exact `0` rational residual between dense float-dequantized matmul and fused integer dot-product + precomputed row/col sum corrections!
     - Certify exact **signed-4-bit (`[-8, 7]`) vs unsigned-4-bit (`[0, 15]` with offset `8`) bit-bijection** (`q_signed = q_unsigned - 8` exact equivalence with `0` residual!) and exact **nibble-packing bijectivity** (`byte = (hi << 4) | (lo & 0xF)`) across arbitrary even/odd dimension padding!
2. **Exact Accumulator Overflow Thresholds & Wraparound Obstruction Certificates:**
   - Prove sharp worst-case signed/unsigned inner-dimension overflow boundaries in exact `int`:
     - Signed `int4 ∈ [-8, 7]` × signed `int8 ∈ [-128, 127]`: single product max magnitude `8 × 128 = 1024`:
       - **`int16` accumulator (`max 32,767`)** overflows sharply at **$K = 32$** (`32 × 1024 = 32,768` wraps to **`-32,768`** in two's complement — exact bit-wraparound witness!!),
       - Unsigned `uint4 ∈ [0, 15]` × signed `int8 ∈ [-128, 127]`: max magnitude `15 × 128 = 1920`, `int16` wraps sharply at **$K = 18$** (`18 × 1920 = 34,560 > 32,767`!),
       - **`int32` accumulator (`max 2,147,483,647`)**: exact safe threshold $K \le 2,097,151$ (`int4 × int8`) and $K \le 1,118,481$ (`uint4 × int8`), proving zero overflow for all practical LLM group sizes!
   - Certify exact **per-group vs per-tensor quantization error envelope** ($\|W - \hat{W}\|_\infty \le \frac{1}{2} s_g$ for round-to-nearest!) and construct explicit **single-outlier per-tensor collapse witnesses** proving that a single $100\times$ weight outlier inflates per-tensor step size by $100\times$ across the entire row while groupwise ($G=32$) confines the inflation to 1 group!
3. **Exact Binary16 Scale-Underflow & Asymmetric Offset-Bias Obstructions:**
   - Construct explicit **IEEE-754 binary16 dequantized-sum cancellation & subnormal scale underflow witnesses** where fp16 accumulation of groupwise partial sums drops tail groups (`sum + eps == sum` when ratio exceeds `2^11`), whereas exact integer-accumulated group reduction + fp32/exact rational outer scale preserves full accuracy!

## Independent Native C11 + AVX2 + AVX-512F Verification & Benchmarking Engine
- Build a strict C11 (`-std=c11 -Wall -Wextra -Werror -Wpedantic`) native verifier + SIMD engine with **scalar**, **AVX2**, and **AVX-512F** implementations (`__attribute__((target(...)))` + runtime CPUID dispatch, clean compile with ASan + UBSan) covering:
  1. Exact packed-nibble `uint8_t` (two 4-bit weights per byte!) unpack + `int8_t` activation groupwise `int32_t` GEMM (`W4A8`) with exact asymmetric zero-point correction (**zero differing bits** across scalar, AVX2, AVX-512F, and Python integer oracle!).
  2. Exact `int64_t` integer-scaled groupwise rescaled outer accumulation across multiple groups ($G = 32, 64, 128$) (**zero differing bits**!).
- Include full mutation testing (Python + C fault/corruption injection), deterministic dataset generation (`data/*.jsonl` + exact `SHA256SUMS`), and single-command `make check` (`OMP_NUM_THREADS=1`, peak RSS well below `1 GiB`).

## Verification, Hygiene & Self-Publishing Rules (STRICT)
- Run Python verification in ALL 3 strict modes: `python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error` (0 bare `assert`s, 0 `__pycache__` committed, 0 warnings).
- Run `aletheia audit-check [REDACTED_SECRET:unix_home_path]/Projects/quantized-matmul-int4-group-certs` and ensure `PASS` (`WEIGHTS=0`, 0 host paths `[REDACTED_SECRET:unix_home_path]`, 0 secrets, 0 internal IDs, 0 model/vendor names in README/code!).
- Write README in crisp, direct technical prose (no hype, no filler).
- Create public repo `Moissanite-Labs/quantized-matmul-int4-group-certs` (`gh repo create Moissanite-Labs/quantized-matmul-int4-group-certs --public --description "Exact integer/rational, W4A8/W4A16 zero-point factorization, overflow threshold, and AVX-512F nibble-GEMM certificates"`), push clean `main`, verify a fresh public clone in `/tmp` passes `make check` cleanly, and remove the temp clone afterward.
- Write a `<=24`-line verification receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_W8U_QUANTIZED_MATMUL_INT4_GROUP_CERTS_DEC11.md` with exact remote commit SHA, counts, speedup numbers, sanitizer + 3-mode + `audit-check` verdicts.
