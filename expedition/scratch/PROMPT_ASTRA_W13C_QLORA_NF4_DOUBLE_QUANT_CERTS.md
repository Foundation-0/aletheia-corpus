# Exact Certificate & AVX-512F Verification Engine: `Moissanite-Labs/qlora-nf4-double-quant-certs`

Build, verify, and publish a brand-new, self-contained **public Apache-2.0** repository:
- GitHub repo: **`Moissanite-Labs/qlora-nf4-double-quant-certs`** (create publicly under `Moissanite-Labs` with `gh repo create Moissanite-Labs/qlora-nf4-double-quant-certs --public --description "Exact rational certificates and AVX-512F verification kernels for QLoRA NF4 quantile codebooks, double quantization bit accounting, and blockwise dequantized LoRA equivalence"`).
- Local workspace: `[REDACTED_SECRET:unix_home_path]/Projects/qlora-nf4-double-quant-certs`

## Core ML Quantization & Systems Certificate Domains (Exact `int`/`fractions.Fraction` Oracle — ZERO Floats in Proofs!)
1. **Exact 4-Bit NormalFloat (`NF4`) Asymmetric Quantile Codebook & Zero-Exactness Certificates:**
   - Exact rational 16-level `NF4` codebook verification ($-1 = q_0 < q_1 < \dots < q_7 = 0 < \dots < q_{15} = +1$ with `7` strictly negative levels, exact `0`, and `8` strictly positive levels), exact Voronoi midpoint decision boundaries $m_k = (q_k + q_{k+1})/2$, exact monotonicity & strict positive spacing, AND **exact asymmetric zero-preserving vs symmetric 16-level `INT4` zero-bias obstruction** (an even 16-level symmetric codebook cannot include `0` without discarding one level or breaking symmetry!).
   - Exact comparison of NF4 vs uniform INT4 quantization MSE on exact rational discrete Gaussian/binomial bell-curve weight distributions, PLUS **exact heavy-tail / uniform-distribution counterexample obstruction** proving NF4 is strictly WORSE than uniform INT4 when weights are uniform or bimodal (non-Gaussian)!
2. **Exact Double Quantization (`DQ`) Memory Accounting & Blockwise Scale-Isolation Laws:**
   - Exact bits-per-parameter accounting: raw `4`-bit weights + `FP32` scale per block of size $B_1 = 64$ costs $4 + 32/64 = 4.50$ bpw (`9/2`); adding second-level `FP8` quantization of first-level scales in blocks of $B_2 = 256$ with `FP32` second-level scale reduces overhead from `1/2` bpw (`0.50`) to `8/64 + 32/(64*256) = 1/8 + 1/512 = 65/512 = 0.126953125` bpw — an exact saving of **`191/512 = 0.373046875` bpw** (`74.6%` metadata reduction)!
   - Exact **Blockwise Outlier Isolation Theorem**: a single outlier of magnitude $M$ in a weight tensor of size $N$ corrupts at most $B_1$ weights under blockwise absmax scaling vs all $N$ weights under tensor-wise scaling, AND **exact double-quantization scale-rounding error compounding bound** proving worst-case dequantization error $|\hat{s} \hat{q} - s q| \le |s| \epsilon_q + |\hat{q}| \epsilon_s$!
   - Exact **Frozen NF4 Base + Low-Rank Adapter Equivalence**: $(D(W_{\mathrm{NF4}}) + \frac{\alpha}{r} B A) x = D(W_{\mathrm{NF4}}) x + \frac{\alpha}{r} B (A x)$ exact rational linearity vs **exact naive merge-then-requantize drift obstruction** ($D(Q_{\mathrm{NF4}}(D(W_{\mathrm{NF4}}) + \Delta W)) \ne D(W_{\mathrm{NF4}}) + \Delta W$!).
3. **Exact `binary32` Block-Scale Tie-Flip Witness & Strict C11 + ASan/UBSan + Scalar / AVX2 / AVX-512F Engine:**
   - Construct exact midpoint inputs where `binary32` normalization `w / absmax` flips the NF4 bin index relative to exact `Fraction` midpoint comparison.
   - Implement exact nibble unpack (`2` 4-bit weights per byte) + NF4 LUT dequantization + double-quantized scale reconstruction + dot product kernels in strict C11 with Scalar (`-fno-tree-vectorize`), AVX2, and AVX-512F paths.
   - Prove **0 differing bits** across Scalar, AVX2, and AVX-512F over thousands of packed NF4 blocks, kill `100%` of injected Python and native mutations, and benchmark 7-trial CPU-time medians (`OMP_NUM_THREADS=1`).

## Mandatory Build, Audit & Publishing Hygiene
- `Makefile` with `make check` running: exact Python certificate generator + verifier in all 3 strict modes (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`), `SHA256SUMS` byte-exact regeneration check, strict C11 + ASan + UBSan build & bit-exact SIMD + mutation suite, and 7-trial benchmark.
- Clean `README.md` (natural British technical prose, **0 internal IDs**, **0 host paths**, **0 model/vendor/CLI names**, `WEIGHTS=0`, Apache-2.0 `LICENSE`).
- Push clean `main` to `Moissanite-Labs/qlora-nf4-double-quant-certs`, verify in a fresh anonymous `/tmp` clone (`make check` with `OMP_NUM_THREADS=1`), remove `/tmp` clone, and pass `aletheia audit-check` cleanly (`0` bare assertions, `0` warnings, `0` `__pycache__`, `0` leaks).
- Write a `<=20`-line receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_W13C_QLORA_NF4_DOUBLE_QUANT_CERTS_DEC11.md` with repo URL, remote SHA, exact theorem/counterexample counts, mutation kill counts, SIMD speedups, and `audit-check` verdict.
