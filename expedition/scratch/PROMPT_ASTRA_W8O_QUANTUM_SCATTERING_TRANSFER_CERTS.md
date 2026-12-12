# Build & Self-Publish `aska-physical/quantum-scattering-transfer-certs` (Exact 1D Transfer-Matrix Unitarity, Fabry–Pérot Resonant Tunneling, Kronig–Penney Band Gaps, Redheffer Star-Product & AVX-512F Engine)

Create, rigorously verify, and self-publish a brand-new public Apache-2.0 repository **`aska-physical/quantum-scattering-transfer-certs`** at `[REDACTED_SECRET:unix_home_path]/Projects/quantum-scattering-transfer-certs`.

## Mathematical & Quantum Mechanics Core (Zero-Shared-Code Exact Rational/Gaussian-Rational Certificates + Obstructions)
Establish exact `fractions.Fraction` / Gaussian-rational $\mathbb{Q}(i)$ algebraic certificates and numerical obstructions for **1D quantum scattering, transfer matrices, and Bloch band structure**:
1. **Exact Transfer-Matrix $\det M = 1$ & Flux Unitarity ($|R|^2 + |T|^2 = 1$) Certificates:**
   - Work in exact Gaussian rationals $\mathbb{Q}(i)$ using exact rational wavevectors $k \in \mathbb{Q}_{>0}$, rational $\delta$-barrier strengths $\Omega \in \mathbb{Q}$, and exact Pythagorean phase factors $e^{i\theta} = \frac{a^2 - b^2}{a^2 + b^2} + i \frac{2ab}{a^2 + b^2} \in \mathbb{Q}(i)$ ($|e^{i\theta}|^2 = 1$ identically, ZERO trig floats!).
   - Certify exact $\mathrm{SU}(1,1)$ / $\mathrm{SL}(2, \mathbb{Q})$ structure ($M^\dagger \sigma_z M = \sigma_z$, $\det M = 1$) across single $\delta$-barriers, piecewise-constant step/well barriers, and multi-layer heterogeneous stacks, certifying **exact probability-current unitarity** $|R|^2 + |T|^2 = 1$ and **reciprocity** ($T_L = T_R$) with `0` rational residual!
   - Certify exact **double-barrier Fabry–Pérot resonant tunneling**: construct exact Pythagorean cavity spacings where destructive reflection interference yields **exact $R = 0, |T|^2 = 1$** (`100%` transmission through two opaque barriers!) vs off-resonance exponential suppression!
2. **Exact Kronig–Penney / Bloch Floquet Passband vs Forbidden Band-Gap Certificates:**
   - For periodic $N$-cell Dirac-comb / layered unit-cell transfer matrices $M_{\mathrm{cell}} \in \mathrm{SL}(2, \mathbb{Q})$ ($\det M_{\mathrm{cell}} = 1$), certify exact **Cayley–Hamilton / Chebyshev $N$-cell power identity**:
     $$M_{\mathrm{cell}}^N = U_{N-1}(\tau) M_{\mathrm{cell}} - U_{N-2}(\tau) I, \qquad \tau = \frac{1}{2}\operatorname{tr}(M_{\mathrm{cell}})$$
     with exact `0` residual against direct $N$-fold matrix multiplication!
   - Certify exact algebraic band classification in $\mathbb{Q}$:
     - $|\tau| < 1$ (**allowed passband**): $|T_N|^2$ oscillates strictly bounded below by a positive passband floor and hits exact $|T_N|^2 = 1$ at resonant Bloch phases!
     - $|\tau| > 1$ (**forbidden band gap**): strict monotone growth of $|U_{N-1}(\tau)|$ proving exponential decay of transmission $|T_N|^2 \to 0$!
     - $|\tau| = 1$ (**band edge**): exact linear Jordan growth $M^N = N M - (N-1)I$ (exact algebraic decay $1/(1 + c N^2)$)!
3. **Exact Redheffer Star-Product Equivalence vs Binary32/Binary64 Transfer-Matrix Overflow Obstruction:**
   - Certify exact algebraic equivalence between multi-layer transfer-matrix chaining $M_1 M_2 \cdots M_N$ and **Redheffer star-product scattering-matrix composition** $S_1 \star S_2 \star \cdots \star S_N$ in exact $\mathbb{Q}(i)$ (`0` residual!).
   - Construct explicit **deep-evanescent-barrier binary32 / binary64 transfer-matrix instability witnesses** (e.g., $N = 32..64$ forbidden-gap cells where naive transfer-matrix multiplication explodes as $e^{+\kappa L} \sim 10^{38}$ -> `inf`/`NaN` and destroys $\det M = 1$ / unitarity $|R|^2 + |T|^2 \neq 1$, while Redheffer star-product composition stays strictly bounded inside the unit disk with $|R|^2 + |T|^2 = 1$ to machine precision!).

## Independent Native C11 + AVX2 + AVX-512F Verification & Benchmarking Engine
- Build a strict C11 (`-std=c11 -Wall -Wextra -Werror -Wpedantic`) native verifier + SIMD engine with **scalar**, **AVX2**, and **AVX-512F** implementations (`__attribute__((target(...)))` + runtime CPUID dispatch, clean compile with ASan + UBSan) covering:
  1. Exact `int64_t` Gaussian-integer / cleared-denominator $2\times 2$ transfer-matrix batched multiplication & determinant-preservation ($\det M = d^2$) check (**zero differing bits** across scalar, AVX2, and AVX-512F!).
  2. Exact `int64_t` batched Chebyshev $U_n(\tau)$ recurrence & Bloch band-gap discriminant $(4 - \operatorname{tr}^2)$ classification (**zero differing bits**!).
- Include full mutation testing (Python + C fault/corruption injection), deterministic dataset generation (`data/*.jsonl` + exact `SHA256SUMS`), and single-command `make check` (`OMP_NUM_THREADS=1`, peak RSS well below `1 GiB`).

## Verification, Hygiene & Self-Publishing Rules (STRICT)
- Run Python verification in ALL 3 strict modes: `python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error` (0 bare `assert`s, 0 `__pycache__` committed, 0 warnings).
- Run `aletheia audit-check [REDACTED_SECRET:unix_home_path]/Projects/quantum-scattering-transfer-certs` and ensure `PASS` (`WEIGHTS=0`, 0 host paths `[REDACTED_SECRET:unix_home_path]`, 0 secrets, 0 internal IDs, 0 model/vendor names in README/code!).
- Write README in crisp, direct technical prose (no hype, no filler).
- Create public repo `aska-physical/quantum-scattering-transfer-certs` (`gh repo create aska-physical/quantum-scattering-transfer-certs --public --description "Exact Gaussian-rational, transfer-matrix unitarity, Kronig-Penney band-gap, Redheffer star-product, and AVX-512F certificates"`), push clean `main`, verify a fresh public clone in `/tmp` passes `make check` cleanly, and remove the temp clone afterward.
- Write a `<=24`-line verification receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_W8O_QUANTUM_SCATTERING_TRANSFER_CERTS_DEC11.md` with exact remote commit SHA, counts, speedup numbers, sanitizer + 3-mode + `audit-check` verdicts.
