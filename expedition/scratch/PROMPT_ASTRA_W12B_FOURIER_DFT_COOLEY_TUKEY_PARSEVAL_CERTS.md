# Build & Self-Publish `Foundation-0/fourier-dft-cooley-tukey-parseval-certs` (Exact Number-Theoretic Transform NTT & Cyclotomic DFT, Parseval-Plancherel Unitarity, Cooley-Tukey Radix-2 Butterfly, Convolution & Aliasing Obstructions & AVX-512F Engine)

Create, rigorously verify, and self-publish a brand-new public Apache-2.0 repository **`Foundation-0/fourier-dft-cooley-tukey-parseval-certs`** at `[REDACTED_SECRET:unix_home_path]/Projects/fourier-dft-cooley-tukey-parseval-certs`.

## Mathematical & Signal-Processing Core (Zero-Shared-Code Exact Rational/Integer Certificates + Obstructions)
Establish exact `int` / `fractions.Fraction` / exact cyclotomic & prime-field NTT algebraic certificates and obstructions for the **Discrete Fourier Transform (DFT), Number-Theoretic Transform (NTT), Cooley–Tukey Fast Fourier Factorization, Parseval–Plancherel Unitarity, and Nyquist Aliasing**:
1. **Exact Cyclotomic DFT ($\mathbb{Q}(\zeta_N)$) & Exact Prime-Field NTT ($\mathbb{F}_p$, $N \mid (p - 1)$) Unitarity, Inversion & Parseval–Plancherel Identity:**
   - Implement TWO completely independent exact algebraic DFT realizations with **ZERO floating-point error**:
     1. **Exact Cyclotomic Ring DFT** over $\mathbb{Q}[t] / (\Phi_N(t))$ for $N \in \{2, 3, 4, 6, 8, 12, 16\}$ (`\zeta_N` exact primitive $N$-th root of unity, exact conjugate $\overline{\zeta_N} = \zeta_N^{N-1}$!): certify exact Vandermonde orthogonality $F_N^* F_N = N I_N$, exact 4-periodicity $F_N^4 = N^2 I_N$ (`F_N^2` is exact reversal $x_k \mapsto N x_{-k \bmod N}$!), and **exact Parseval–Plancherel energy conservation**:
        $$\sum_{k=0}^{N-1} |\hat{x}_k|^2 = N \sum_{n=0}^{N-1} |x_n|^2$$
        (`0` cyclotomic residual!).
     2. **Exact Prime-Field NTT** over prime moduli $p = k \cdot 2^m + 1$ (e.g., $p = 998244353 = 119 \cdot 2^{23} + 1$, $p = 12289 = 3 \cdot 2^{12} + 1$, $p = 65537 = 2^{16} + 1$) for $N = 2, 4, 8, \dots, 256$: certify exact inverse $\mathrm{INTT}(\mathrm{NTT}(x)) = x$, exact Parseval inner-product conservation $\sum \hat{x}_k \hat{y}_{-k \bmod N} \equiv N \sum x_n y_n \pmod p$, and **exact circular convolution theorem**:
        $$\mathrm{NTT}(a \star_{\mathrm{circ}} b) \equiv \mathrm{NTT}(a) \odot \mathrm{NTT}(b) \pmod p$$
        agreeing with direct $O(N^2)$ circular convolution (`0` mismatches!) AND certifying **exact linear polynomial multiplication** via $2N$ zero-padding against direct $\mathbb{Z}[x]$ schoolbook multiplication (using CRT reconstruction across two NTT primes when coefficients exceed $p$)!
2. **Exact Cooley–Tukey Radix-2 Butterfly Factorization & Exact Discrete Uncertainty Principle (Donoho–Stark):**
   - Implement **independent $O(N \log N)$ iterative bit-reversal Cooley–Tukey radix-2 butterfly NTT** AND **$O(N^2)$ direct Vandermonde matrix-vector NTT**: certify **bit-for-bit identical outputs** across ALL $N \in \{2, 4, 8, 16, 32, 64, 128, 256\}$ and ALL random/adversarial input vectors (`0` mismatches!) + certify exact butterfly operation count $\frac{N}{2}\log_2 N$ butterflies!
   - Certify the **exact Donoho–Stark Discrete Uncertainty Principle** over $\mathbb{C}^N$ (via exact cyclotomic DFT $\mathbb{Q}(\zeta_N)$!) AND **Tao's prime-order Chebotarev stronger uncertainty principle** for prime $N = p$:
     - For ALL composite/general $N \ge 2$ and ANY nonzero vector $x \in \mathbb{Q}^N$:
       $$\|x\|_0 \cdot \|\hat{x}\|_0 \ge N$$
       with **exact equality** achieved by subgroup Dirac combs (`\|x\|_0 = d, \|\hat{x}\|_0 = N/d` for every divisor $d \mid N$ — picket-fence / Poisson summation identity!).
     - For **PRIME $N \in \{3, 5, 7, 11\}$**, certify **Tao's strictly stronger additive uncertainty theorem** (`2005`):
       $$\|x\|_0 + \|\hat{x}\|_0 \ge N + 1$$
       (verified exhaustively across sparse support patterns and proving constructively why no nontrivial Dirac comb exists for prime $N$!).
3. **Exact Nyquist–Shannon Aliasing Collision Obstruction, NTT Prime Divisibility Obstruction & Binary32 High-Dynamic-Range FFT Leakage Witness:**
   - **Nyquist–Shannon Aliasing Collision Obstruction:** Construct explicit distinct frequency bins $k_1 \neq k_2$ with $k_2 = k_1 + m N$ (and real cosine folding $k_2 = N - k_1$) proving constructively that their sampled sequences on $\{0, \dots, N-1\}$ are **identically equal** (`0` residual), so no inversion algorithm can distinguish them without bandlimiting below $N/2$!
   - **NTT Existence Divisibility Obstruction ($N \nmid (p - 1)$):** Prove constructively via Lagrange's theorem on $\mathbb{F}_p^\times$ that a length-$N$ primitive root of unity exists in $\mathbb{F}_p$ **if and only if $N \mid (p - 1)$**: exhibit explicit obstructions ($N = 8$ over $p = 13$ where $12 \not\equiv 0 \pmod 8$, proving $\nexists \omega \in \mathbb{F}_{13}$ of order $8$ by exhaustive verification over all $12$ nonzero elements!).
   - **Binary32 Large-DC + Tiny-Tone FFT Cancellation Witness:** Construct a length-$64$ signal $x_n = 2^{24} + \cos(2\pi \cdot 5 n / 64)$: in IEEE-754 `binary32`, adding the tiny AC tone onto the $2^{24}$ DC offset **completely erases the tone (`0.0` at bin 5 — `100%` signal loss!)**, whereas exact integer/NTT arithmetic recovers the bin-5 coefficient with `0` error!

## Independent Native C11 + AVX2 + AVX-512F Verification & Benchmarking Engine
- Build a strict C11 (`-std=c11 -Wall -Wextra -Werror -Wpedantic`) native verifier + SIMD engine with **scalar**, **AVX2**, and **AVX-512F** implementations (`__attribute__((target(...)))` + runtime CPUID dispatch, clean compile with ASan + UBSan) covering:
  1. Exact modular (`p = 998244353` and `p = 12289`) batched Cooley–Tukey radix-2 NTT butterfly stages + pointwise convolution verification against direct $O(N^2)$ circular convolution (**zero differing bits** across scalar, AVX2, and AVX-512F!).
  2. Exact modular Parseval inner-product conservation $\sum \hat{x}_k \hat{y}_{-k} \equiv N \sum x_n y_n \pmod p$ and batched Montgomery/Barrett modular multiplication checks (**zero differing bits**!).
- Include full mutation testing (Python + C fault/corruption injection), deterministic dataset generation (`data/*.jsonl` + exact `SHA256SUMS`), and single-command `make check` (`OMP_NUM_THREADS=1`, peak RSS well below `1 GiB`).

## Verification, Hygiene & Self-Publishing Rules (STRICT)
- Run Python verification in ALL 3 strict modes: `python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error` (0 bare `assert`s, 0 `__pycache__` committed, 0 warnings).
- Run `aletheia audit-check [REDACTED_SECRET:unix_home_path]/Projects/fourier-dft-cooley-tukey-parseval-certs` and ensure `PASS` (`WEIGHTS=0`, 0 host paths `[REDACTED_SECRET:unix_home_path]`, 0 secrets, 0 internal IDs, 0 model/vendor names in README/code!).
- Write README in crisp, direct technical prose (no hype, no filler).
- Create public repo `Foundation-0/fourier-dft-cooley-tukey-parseval-certs` (`gh repo create Foundation-0/fourier-dft-cooley-tukey-parseval-certs --public --description "Exact cyclotomic DFT and prime-field NTT, Cooley-Tukey radix-2 butterfly equivalence, Parseval-Plancherel, Donoho-Stark and Tao uncertainty, aliasing obstructions, and AVX-512F engine"`), push clean `main`, verify a fresh public clone in `/tmp` passes `make check` cleanly, and remove the temp clone afterward.
- Write a `<=24`-line verification receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_W12B_FOURIER_DFT_COOLEY_TUKEY_PARSEVAL_CERTS_DEC11.md` with exact remote commit SHA, counts, speedup numbers, sanitizer + 3-mode + `audit-check` verdicts.
