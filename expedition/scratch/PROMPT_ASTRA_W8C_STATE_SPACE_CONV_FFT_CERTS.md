# Build & Self-Publish `Moissanite-Labs/state-space-conv-fft-certs` (Exact SSM Convolution–Recurrence Duality, NTT Wraparound Obstruction, Parallel Prefix Scan & SIMD Engine)

Create, rigorously verify, and self-publish a brand-new public Apache-2.0 repository **`Moissanite-Labs/state-space-conv-fft-certs`** at `[REDACTED_SECRET:unix_home_path]/Projects/state-space-conv-fft-certs`.

## Mathematical & Systems Core (Zero-Shared-Code Exact Rational/Modular + Independent C11 AVX2/AVX-512F Engine)
Establish exact, bit-reproducible algebraic certificates and obstructions for **State-Space Models (S4 / Mamba / HiPPO / Linear RNNs)**:
1. **Exact Recurrence–Convolution Duality (`fractions.Fraction` & Exact Prime NTT $\mathbb{Z}/p\mathbb{Z}$, $p = 998244353$):**
   - For diagonal, companion, and dense multi-state LTI SSMs $h_t = A h_{t-1} + B x_t,\; y_t = C h_t + D x_t$ ($h_0 = 0$), certify exact agreement $y_t = D x_t + \sum_{j=0}^{t} (C A^j B)\, x_{t-j}$ across both exact $\mathbb{Q}$ and exact prime-field NTT (`p = 998244353`, primitive root `g = 3`).
   - Certify exact **similarity invariance** of the impulse kernel $K_j = C A^j B$ and transfer function $H(z) = C(zI - A)^{-1}B + D$ under exact rational basis transforms $A' = P^{-1} A P, B' = P^{-1} B, C' = C P$ (diagonalization / modal form vs dense companion form!).
2. **Exact Circular-vs-Causal Wraparound Aliasing Obstruction:**
   - Construct exact rational & prime-field witnesses proving that circular NTT convolution of length $N_{\mathrm{circ}} < 2L - 1$ suffers exact nonzero tail-wraparound aliasing on $y_0, \dots, y_{2L-2-N_{\mathrm{circ}}}$ (closed-form aliasing residual!), while zero-padded length $N_{\mathrm{pad}} = 2^{\lceil \log_2(2L-1) \rceil} \ge 2L - 1$ yields **zero-residual exact agreement** with causal recurrence!
3. **Exact Selective SSM Parallel Prefix Scan (Blelloch Associativity) vs Floating-Point Drift Obstruction:**
   - For time-varying selective affine recurrences $h_t = a_t h_{t-1} + b_t$ (Mamba-style selective scans), formalize the exact associative monoid operator $(a_2, b_2) \circ (a_1, b_1) = (a_2 a_1, a_2 b_1 + b_2)$ over exact $\mathbb{Q}$ and exact modular rings $\mathbb{Z}/p\mathbb{Z}$:
     - Certify exact agreement between sequential scan, balanced binary Blelloch parallel prefix tree, and arbitrary adversarial parenthesizations (0 rational error!).
     - Construct explicit **binary32 / binary64 catastrophic drift, subnormal underflow, and unstable-eigenvalue ($|a| > 1$) blowup witnesses** showing exact bit-level divergence between sequential and parallel-tree scan in IEEE-754 float32 when $|a_t|$ oscillates near $1$ or mixes large/small transient scales!
4. **Exact Bilinear (Tustin) vs Forward-Euler Stability Certificates:**
   - Over exact $\mathbb{Q}$, certify that the Cayley/Tustin bilinear discretization $A_d = (I - \frac{h}{2}A)^{-1}(I + \frac{h}{2}A)$ maps every left-half-plane eigenvalue $\mathrm{Re}(\lambda) < 0$ strictly inside the unit disk ($|\lambda_d|^2 < 1$ via cleared-denominator algebraic identity!), whereas Forward Euler $I + hA$ exits the unit disk beyond $h > -2\mathrm{Re}(\lambda)/|\lambda|^2$ (exact instability witness!).

## Independent Native C11 + AVX2 + AVX-512F Verification & Benchmarking Engine
- Build a strict C11 (`-std=c11 -Wall -Wextra -Werror -Wpedantic`) native verifier + SIMD engine with **scalar**, **AVX2**, and **AVX-512F** implementations (`__attribute__((target(...)))` + runtime CPUID dispatch, clean compile with ASan + UBSan) covering:
  1. Exact modular NTT (`p = 998244353`) radix-2 Cooley–Tukey forward/inverse transform & zero-padded causal convolution (int64 / uint64 Montgomery or exact 64-bit modular arithmetic, **zero differing bits** across scalar, AVX2, and AVX-512F!).
  2. Exact modular parallel Blelloch associative prefix scan for batched selective SSM lanes (scalar vs AVX2 vs AVX-512F **zero differing bits** across all batch/length configs!).
- Include full mutation testing (Python + C fault/corruption injection), deterministic dataset generation (`data/*.jsonl` + exact `SHA256SUMS`), and a single-command `make check` (`OMP_NUM_THREADS=1`, peak RSS well below `1 GiB`).

## Verification, Hygiene & Self-Publishing Rules (STRICT)
- Run Python verification in ALL 3 strict modes: `python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error` (0 bare `assert`s, 0 `__pycache__` committed, 0 warnings).
- Run `aletheia audit-check [REDACTED_SECRET:unix_home_path]/Projects/state-space-conv-fft-certs` and ensure `PASS` (`WEIGHTS=0`, 0 host paths `[REDACTED_SECRET:unix_home_path]`, 0 secrets, 0 internal IDs like `Wave`/`Track`/`EXP-Q`/`SOP`/`LPI`/`AUDIT`, 0 model/vendor names in README/code!).
- Write README in crisp, direct technical prose (concise, concrete numbers, honest scope & exact equations, no hype or filler).
- Create public repo `Moissanite-Labs/state-space-conv-fft-certs` (`gh repo create Moissanite-Labs/state-space-conv-fft-certs --public --description "Exact rational, modular-NTT, and AVX-512F certificates for state-space recurrence-convolution duality and parallel prefix scans"`), push clean `main`, verify a fresh public clone in `/tmp` passes `make check` cleanly, and remove the temp clone afterward.
- Write a `<=24`-line verification receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_W8C_STATE_SPACE_CONV_FFT_CERTS_DEC11.md` with exact remote commit SHA, counts, speedup numbers, sanitizer + 3-mode + `audit-check` verdicts.
