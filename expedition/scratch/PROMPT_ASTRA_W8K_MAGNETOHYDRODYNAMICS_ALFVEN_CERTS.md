# Build & Self-Publish `aska-physical/magnetohydrodynamics-alfven-certs` (Exact MHD Constrained-Transport $\nabla \cdot B = 0$, Elsässer Invariants, Fast/Alfvén/Slow Wave Ordering & AVX-512F Engine)

Create, rigorously verify, and self-publish a brand-new public Apache-2.0 repository **`aska-physical/magnetohydrodynamics-alfven-certs`** at `[REDACTED_SECRET:unix_home_path]/Projects/magnetohydrodynamics-alfven-certs`.

## Mathematical & Physical Core (Zero-Shared-Code Exact Rational Certificates + Obstructions)
Establish exact `fractions.Fraction` / integer algebraic certificates and obstructions for **ideal magnetohydrodynamics (MHD)**:
1. **Exact Elsässer Variable Energy & Cross-Helicity Certificates:**
   - For rational density $\rho = m^2$ ($m \in \mathbb{Q}_{>0}$), velocity $v \in \mathbb{Q}^3$, and magnetic field $B \in \mathbb{Q}^3$, define Elsässer variables $z^\pm = m v \pm B$ (cleared of square roots!).
   - Certify exact algebraic conservation identities:
     $$\|z^+\|_2^2 + \|z^-\|_2^2 = 2\left(\rho \|v\|_2^2 + \|B\|_2^2\right) = 4 E_{\mathrm{MHD}}, \qquad \|z^+\|_2^2 - \|z^-\|_2^2 = 4 m (v \cdot B) = 4 m H_c$$
   - Certify the exact **Cauchy–Schwarz Alfvénic bound** $|m H_c| \le E_{\mathrm{MHD}}$ with exact equality iff $z^+ = 0$ or $z^- = 0$ (pure unidirectional nonlinear Alfvén wave!), plus exact **Walén relation** across exact rotational discontinuities!
2. **Exact Constrained-Transport Discrete $\nabla_h \cdot B = 0$ Preservation vs Cell-Centered Monopole Obstruction:**
   - On 2D/3D staggered Yee-Evans–Hawley constrained-transport grids (face-centered $B_x, B_y, B_z$, edge-centered $E_x, E_y, E_z$), certify exact discrete identity $\nabla_h \cdot (\nabla_h \times E) \equiv 0$ over exact `Int` / `Fraction` for arbitrary edge EMF fields $E$, proving $\nabla_h \cdot B^{n+1} = \nabla_h \cdot B^n = 0$ across multi-step induction updates (`0` rational monopole residual!).
   - Construct explicit **unstaggered cell-centered finite-difference monopole obstructions** proving that naive centered differencing produces nonzero discrete magnetic divergence $\nabla_h \cdot B \neq 0$ and spurious unphysical Lorentz force component $B(\nabla_h \cdot B)$ parallel to $B$ (violating $J \times B \perp B$!).
   - Certify exact **Lorentz force orthogonality** $((\nabla_h \times B) \times B) \cdot B = 0$ and exact **Poynting flux energy identity** in cleared-denominator rational arithmetic!
3. **Exact Fast / Alfvén / Slow Magnetosonic Wave-Speed Ordering Theorem:**
   - For rational squared sound speed $a^2 = c_s^2 > 0$, squared Alfvén speed $b^2 = v_A^2 > 0$, and Pythagorean angle $(\cos\theta, \sin\theta) \in \mathbb{Q}^2$ ($\cos^2\theta + \sin^2\theta = 1$), consider the exact magnetosonic dispersion quadratic
     $$P(\lambda) = \lambda^2 - (a^2 + b^2)\lambda + a^2 b^2 \cos^2\theta = 0$$
   - Certify purely algebraically in exact $\mathbb{Q}$ (ZERO floating-point roots!):
     - Strict discriminant non-negativity $\Delta = (a^2 - b^2)^2 + 4 a^2 b^2 \sin^2\theta \ge 0$,
     - Exact sign certificate at the Alfvén root $\lambda_A = b^2 \cos^2\theta$: $P(\lambda_A) = -b^4 \cos^2\theta \sin^2\theta \le 0$, proving unconditionally without square roots that
       $$0 \le \lambda_{\mathrm{slow}} \le \lambda_A \le \lambda_{\mathrm{fast}} \le a^2 + b^2$$
     - Exact **parallel ($\sin\theta = 0$) degeneracy** ($\{\lambda_{\mathrm{slow}}, \lambda_{\mathrm{fast}}\} = \{\min(a^2,b^2), \max(a^2,b^2)\}$) and **perpendicular ($\cos\theta = 0$) collapse** ($\lambda_{\mathrm{slow}} = \lambda_A = 0, \lambda_{\mathrm{fast}} = a^2 + b^2$)!
4. **Exact Binary32 / Binary64 Induction Monopole Drift Witness:**
   - Exhibit explicit multi-step IEEE-754 binary32/binary64 constrained-transport curl updates with large background guide field $B_0 = 10^6$ + small perturbation $\delta B = 10^{-2}$ where floating-point rounding breaks exact flux cancellation ($\nabla_h \cdot B \neq 0$) while exact integer-scaled constrained transport preserves $\nabla_h \cdot B \equiv 0$ bit-for-bit across all steps!

## Independent Native C11 + AVX2 + AVX-512F Verification & Benchmarking Engine
- Build a strict C11 (`-std=c11 -Wall -Wextra -Werror -Wpedantic`) native verifier + SIMD engine with **scalar**, **AVX2**, and **AVX-512F** implementations (`__attribute__((target(...)))` + runtime CPUID dispatch, clean compile with ASan + UBSan) covering:
  1. Exact `int64_t` batched 2D/3D constrained-transport magnetic-face induction curl update & cell-divergence check (**zero differing bits** across scalar, AVX2, and AVX-512F, certifying exact `0` divergence!).
  2. Exact `int64_t` batched Elsässer energy, cross-helicity & magnetosonic discriminant certificate evaluation (**zero differing bits**!).
- Include full mutation testing (Python + C fault/corruption injection), deterministic dataset generation (`data/*.jsonl` + exact `SHA256SUMS`), and single-command `make check` (`OMP_NUM_THREADS=1`, peak RSS well below `1 GiB`).

## Verification, Hygiene & Self-Publishing Rules (STRICT)
- Run Python verification in ALL 3 strict modes: `python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error` (0 bare `assert`s, 0 `__pycache__` committed, 0 warnings).
- Run `aletheia audit-check [REDACTED_SECRET:unix_home_path]/Projects/magnetohydrodynamics-alfven-certs` and ensure `PASS` (`WEIGHTS=0`, 0 host paths `[REDACTED_SECRET:unix_home_path]`, 0 secrets, 0 internal IDs, 0 model/vendor names in README/code!).
- Write README in crisp, direct technical prose (no hype, no filler).
- Create public repo `aska-physical/magnetohydrodynamics-alfven-certs` (`gh repo create aska-physical/magnetohydrodynamics-alfven-certs --public --description "Exact rational, constrained-transport div(B)=0, Elsasser, magnetosonic ordering, and AVX-512F certificates for MHD"`), push clean `main`, verify a fresh public clone in `/tmp` passes `make check` cleanly, and remove the temp clone afterward.
- Write a `<=24`-line verification receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_W8K_MAGNETOHYDRODYNAMICS_ALFVEN_CERTS_DEC11.md` with exact remote commit SHA, counts, speedup numbers, sanitizer + 3-mode + `audit-check` verdicts.
