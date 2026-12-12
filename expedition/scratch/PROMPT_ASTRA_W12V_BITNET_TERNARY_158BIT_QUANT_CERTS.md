# Exact Certificate & AVX-512F Verification Engine: `Moissanite-Labs/bitnet-ternary-158bit-quant-certs`

Build, verify, and publish a brand-new, self-contained **public Apache-2.0** repository:
- GitHub repo: **`Moissanite-Labs/bitnet-ternary-158bit-quant-certs`** (create publicly under `Moissanite-Labs` with `gh repo create Moissanite-Labs/bitnet-ternary-158bit-quant-certs --public --description "Exact rational certificates and AVX-512F verification kernels for BitNet b1.58 ternary quantization, base-3 trit packing, and multiplier-free GEMV"`).
- Local workspace: `[REDACTED_SECRET:unix_home_path]/Projects/bitnet-ternary-158bit-quant-certs`

## Core Mathematical & Systems Certificate Domains (Exact `int`/`fractions.Fraction` Oracle — ZERO Floats in Proofs!)
1. **Exact `{-1, 0, +1}` Ternary Quantization & `absmean` Scaling Certificates:**
   - Exact BitNet b1.58 `absmean` scale $\gamma = \frac{1}{mn}\sum_{i,j} |W_{ij}|$ and exact rational rounding $Q(W_{ij}) = \operatorname{clip}(\operatorname{round}(W_{ij}/\gamma), -1, +1) \in \{-1, 0, +1\}$, proving exact multiplier-free inner product $\langle \gamma Q(w), x \rangle = \gamma (\sum_{Q_j = +1} x_j - \sum_{Q_j = -1} x_j)$ (pure integer additions/subtractions + a single outer scale!).
   - Exact **outlier-induced dead-zone collapse obstruction**: construct exact matrices where a single heavy outlier increases $\gamma$ above $2 \max_{j \ne j^*} |W_j|$, forcing ALL non-outlier weights to round to `0` (`99%+` catastrophic rank-1 collapse!), AND **exact tie-breaking / half-way rounding asymmetry obstruction** comparing round-half-to-even vs round-half-away-from-zero at $|W_{ij}|/\gamma = 1/2$!
2. **Exact Base-3 Trit Packing (`5` Trits/Byte, `1.60` vs `2.00` bpw) & Bit-Exact LUT Equivalence:**
   - Exact bijection $\{-1, 0, +1\}^5 \leftrightarrow \{0, 1, \dots, 242\} \subset \{0, \dots, 255\}$ (`3^5 = 243 <= 256`), proving exact `1.60` bits/weight vs naive `2.00` bits/weight (`20%` exact memory reduction, `13` invalid byte codes `243..255` detected as corruption!), exact information-theoretic entropy floor $\log_2 3 \approx 1.58496$ bits/weight (strict rational bounds $1584/1000 < \log_2 3 < 1585/1000$ via exact integer powers $2^{1584} < 3^{1000} < 2^{1585}$!), and exact 4-trit / 5-trit lookup-table (T-MAC / BitNet LUT) accumulation equivalence with zero rounding error!
   - Exact activation `absmax` `int8` quantization ($[-127, 127]$ symmetric) combined with ternary weights proving exact `int32` accumulator overflow threshold ($K \cdot 127 \le 2^{31}-1$ vs `int16` overflow counterexample at $K = 259$ where `259 * 127 = 32,893 > 32,767`!).
3. **Exact `binary32` Scale-Collapse / Accumulator Drift Witness:**
   - Exact demonstration of `binary32` floating-point non-associativity in naive FP32 dequantized ternary dot products vs exact bit-identical integer add/sub accumulation!
4. **Strict C11 + ASan/UBSan + Scalar / AVX2 / AVX-512F Native Verification Engine:**
   - Implement exact base-3 5-trit unpack + multiplier-free ternary GEMV + 4-trit LUT accumulation in strict C11 with Scalar (`-fno-tree-vectorize`), AVX2, and AVX-512F paths.
   - Prove **0 differing bits** across Scalar, AVX2, and AVX-512F across thousands of packed ternary weight rows & `int8` activations, kill `100%` of injected Python and native mutations (including all `13` illegal byte codes `243..255`!), and benchmark 7-trial CPU-time medians (`OMP_NUM_THREADS=1`).

## Mandatory Build, Audit & Publishing Hygiene
- `Makefile` with `make check` running: exact Python certificate generator + verifier in all 3 strict modes (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`), `SHA256SUMS` byte-exact regeneration check, strict C11 + ASan + UBSan build & bit-exact SIMD + mutation suite, and 7-trial benchmark.
- Clean `README.md` (natural British technical prose, **0 internal IDs**, **0 host paths**, **0 model/vendor/CLI names**, `WEIGHTS=0`, Apache-2.0 `LICENSE`).
- Push clean `main` to `Moissanite-Labs/bitnet-ternary-158bit-quant-certs`, verify in a fresh anonymous `/tmp` clone (`make check` with `OMP_NUM_THREADS=1`), remove `/tmp` clone, and pass `aletheia audit-check` cleanly (`0` bare assertions, `0` warnings, `0` `__pycache__`, `0` leaks).
- Write a `<=20`-line receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_W12V_BITNET_TERNARY_158BIT_QUANT_CERTS_DEC11.md` with repo URL, remote SHA, exact theorem/counterexample counts, mutation kill counts, SIMD speedups, and `audit-check` verdict.
