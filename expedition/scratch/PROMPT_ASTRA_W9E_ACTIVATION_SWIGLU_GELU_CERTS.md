# Build & Self-Publish `Moissanite-Labs/activation-swiglu-gelu-certs` (Exact SwiGLU/ReGLU `8/3` Parameter Parity, Gate-Up-Down Diagonal Scale Invariance, Dying-ReLU Trap & FP16 Product Overflow Obstructions + AVX-512F Engine)

Create, rigorously verify, and self-publish a brand-new public Apache-2.0 repository **`Moissanite-Labs/activation-swiglu-gelu-certs`** at `[REDACTED_SECRET:unix_home_path]/Projects/activation-swiglu-gelu-certs`.

## Mathematical & Neural Architecture Core (Zero-Shared-Code Exact Rational Certificates + Obstructions)
Establish exact `fractions.Fraction` / integer algebraic certificates and formal obstructions for **gated MLPs (SwiGLU, GEGLU, ReGLU, Bilinear) and smooth activations (SiLU, GELU, ReLU)**:
1. **Exact Parameter-Matched `8/3` Hidden-Width Ratio & Bilinear/ReGLU Scale-Invariance Certificates:**
   - Certify the exact parameter-budget identity matching a 2-matrix dense MLP ($2 d \, d_{\mathrm{dense}}$) with a 3-matrix gated MLP ($3 d \, d_{\mathrm{gated}}$):
     $$3 d \, d_{\mathrm{gated}} = 2 d \, d_{\mathrm{dense}} \iff d_{\mathrm{gated}} = \frac{2}{3} d_{\mathrm{dense}}$$
     yielding exact $d_{\mathrm{gated}} = \frac{8}{3} d$ for standard $d_{\mathrm{dense}} = 4 d$, alongside exact hardware-alignment rounding (multiples of `64`/`128`/`256`) and FLOPs-parity certificates across standard transformer model dimensions!
   - Certify exact **positive diagonal gauge invariance** of ReGLU (`ReLU(x W_g) ⊙ (x W_u) W_d`) and Bilinear-GLU (`(x W_g) ⊙ (x W_u) W_d`):
     - For ANY positive diagonal matrices $\Lambda_g, \Lambda_u \succ 0$ ($\Lambda_g, \Lambda_u \in \mathbb{Q}_{>0}^{h\times h}$), transforming $(W_g, W_u, W_d) \mapsto (W_g \Lambda_g, W_u \Lambda_u, (\Lambda_g \Lambda_u)^{-1} W_d)$ preserves the exact network output $f(x)$ identically (`0` rational residual!) for ALL $x \in \mathbb{Q}^d$ — and for general SwiGLU ($\operatorname{SiLU}(x W_g) \odot (x W_u) W_d$), prove exact invariance under $(W_g, W_u \Lambda_u, \Lambda_u^{-1} W_d)$ while constructing an explicit **non-homogeneity obstruction** proving scaling $W_g \mapsto \alpha W_g$ ($\alpha \neq 1$) does NOT commute out of $\sigma(\alpha z)$!
   - Certify exact **hidden-unit permutation invariance** ($P^\top P = I$) and exact **Bilinear/ReGLU exact gradient & Jacobian-vector product** identities in $\mathbb{Q}$!
2. **Exact Dying-ReLU Zero-Gradient Trap vs Non-Monotone Negative-Lobe Smooth Activations:**
   - Certify constructive **dying-ReLU trap witnesses**: any neuron with negative pre-activation across an entire batch has exact `0` activation AND exact `0` subgradient w.r.t. every weight/bias (permanently dead under SGD/Adam without external perturbation!), whereas rational Padé/piecewise-exact **SiLU / HardSwish / GELU analogs** preserve strictly nonzero gradient at negative pre-activations!
   - Certify the exact **non-monotonicity & global minimum property of HardSwish / rational-sigmoid SiLU** ($x \cdot \sigma_{\mathrm{rat}}(x)$ where $\sigma_{\mathrm{rat}}(x) = \frac{1}{2} + \frac{x}{2(1 + |x|)}$ or HardSwish $x \cdot \operatorname{clip}(\frac{x+3}{6}, 0, 1)$): prove exact rational minimum value (`-3/8` at `x = -3/2` for HardSwish!), strict negative lobe on $(-3, 0)$, and exact sign-flip of derivative across the stationary point!
3. **Exact FP16 / BF16 SwiGLU Quadratic-Product Overflow & Outlier-Amplification Obstructions:**
   - Prove constructively why **SwiGLU / Bilinear gated MLPs suffer quadratic activation growth** ($O(M^2)$ vs $O(M)$ for ReLU): for moderate pre-activations $g = u = 260$ (well below fp16 max `65,504`!), the elementwise gate-up product $g \cdot u = 67,600$ **overflows IEEE-754 binary16 to `+inf` -> `NaN` on down-projection**, whereas exact diagonal up/down rescaling $(W_u \Lambda^{-1}, \Lambda W_d)$ eliminates the overflow with `0` exact mathematical change!
   - Certify exact **weight-outlier smoothing / SmoothQuant-for-SwiGLU** error-reduction witnesses showing how diagonal balancing $\Lambda_u$ cuts INT8 up-projection quantization error sharply while leaving the exact function unchanged!

## Independent Native C11 + AVX2 + AVX-512F Verification & Benchmarking Engine
- Build a strict C11 (`-std=c11 -Wall -Wextra -Werror -Wpedantic`) native verifier + SIMD engine with **scalar**, **AVX2**, and **AVX-512F** implementations (`__attribute__((target(...)))` + runtime CPUID dispatch, clean compile with ASan + UBSan) covering:
  1. Exact `int64_t` integer-scaled batched ReGLU / HardSwish-GLU / Bilinear-GLU elementwise gating & down-projection accumulation (**zero differing bits** across scalar, AVX2, and AVX-512F!).
  2. Exact `int64_t` batched positive-diagonal gauge-equivalence check (`output(W_g, W_u, W_d) == output(W_g*L_g, W_u*L_u, W_d/(L_g*L_u))` cleared of denominators!) (**zero differing bits**!).
- Include full mutation testing (Python + C fault/corruption injection), deterministic dataset generation (`data/*.jsonl` + exact `SHA256SUMS`), and single-command `make check` (`OMP_NUM_THREADS=1`, peak RSS well below `1 GiB`).

## Verification, Hygiene & Self-Publishing Rules (STRICT)
- Run Python verification in ALL 3 strict modes: `python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error` (0 bare `assert`s, 0 `__pycache__` committed, 0 warnings).
- Run `aletheia audit-check [REDACTED_SECRET:unix_home_path]/Projects/activation-swiglu-gelu-certs` and ensure `PASS` (`WEIGHTS=0`, 0 host paths `[REDACTED_SECRET:unix_home_path]`, 0 secrets, 0 internal IDs, 0 model/vendor names in README/code!).
- Write README in crisp, direct technical prose (no hype, no filler).
- Create public repo `Moissanite-Labs/activation-swiglu-gelu-certs` (`gh repo create Moissanite-Labs/activation-swiglu-gelu-certs --public --description "Exact rational, SwiGLU/ReGLU gauge invariance, 8/3 parity, FP16 quadratic overflow, and AVX-512F gated-MLP certificates"`), push clean `main`, verify a fresh public clone in `/tmp` passes `make check` cleanly, and remove the temp clone afterward.
- Write a `<=24`-line verification receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_W9E_ACTIVATION_SWIGLU_GELU_CERTS_DEC11.md` with exact remote commit SHA, counts, speedup numbers, sanitizer + 3-mode + `audit-check` verdicts.
