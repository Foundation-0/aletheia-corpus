# Build & Self-Publish `aska-physical/fluid-navier-stokes-poiseuille-certs` (Exact Hagen–Poiseuille & Couette Shear Balance, Helmholtz–Stokes Minimum Dissipation, MAC Staggered Projection vs Collocated Checkerboard Obstruction & AVX-512F Engine)

Create, rigorously verify, and self-publish a brand-new public Apache-2.0 repository **`aska-physical/fluid-navier-stokes-poiseuille-certs`** at `[REDACTED_SECRET:unix_home_path]/Projects/fluid-navier-stokes-poiseuille-certs`.

## Mathematical & Continuum-Fluid Core (Zero-Shared-Code Exact Rational Certificates + Obstructions)
Establish exact `fractions.Fraction` / integer algebraic certificates and discrete fluid-mechanics obstructions for **incompressible Stokes / Navier–Stokes laminar flows and discrete projection methods**:
1. **Exact Hagen–Poiseuille, Couette–Poiseuille & Annular Laminar Flow Certificates:**
   - Certify exact closed-form Hagen–Poiseuille channel and cylindrical pipe profiles ($u(y) = \frac{G}{2\mu} y(H-y)$, $u(r) = \frac{G}{4\mu}(R^2 - r^2)$) and mixed Couette–Poiseuille wall-driven flows in exact $\mathbb{Q}$: verify exact pointwise momentum balance $\mu \Delta u = -G$, exact no-slip boundary conditions, exact volumetric flow rate ($Q_{\text{chan}} = \frac{G H^3}{12\mu}$, $Q_{\text{pipe}} = \frac{\pi G R^4}{8\mu}$ rationalized without $\pi$), exact wall shear-force balance $\tau_w \cdot \text{Perimeter} = G \cdot \text{Area}$, and exact mechanical energy balance (pressure work rate $G Q = \Phi = \mu \int |\nabla u|^2$, `0` rational residual!).
   - Certify exact **backflow-onset threshold** in adverse-pressure-gradient Couette–Poiseuille flow ($U_{\text{wall}}$ vs $-G H^2/(2\mu)$) where wall shear reverses sign cleanly at an exact rational critical ratio!
2. **Exact Helmholtz–Stokes Minimum-Dissipation Theorem & Discrete MAC Helmholtz–Hodge Orthogonality:**
   - On discrete 2D Marker-and-Cell (MAC) staggered grids $(u_{i+1/2,j}, v_{i,j+1/2}, p_{i,j})$ with exact rational cell spacings $\Delta x, \Delta y \in \mathbb{Q}_{>0}$:
     - Prove exact discrete **adjoint duality** between MAC divergence $D$ and MAC gradient $G = -D^\top$ (zero boundary flux / periodic & no-slip wall cases), exact discrete **Helmholtz–Hodge orthogonal decomposition** $w = u_{\text{sol}} + G p$ with $D u_{\text{sol}} = 0$ and exact inner-product orthogonality $u_{\text{sol}}^\top (G p) = 0$ (`0` rational residual!), and exact **discrete kinetic-energy Pythagorean identity** $\|w\|^2 = \|u_{\text{sol}}\|^2 + \|G p\|^2$!
     - Certify **Helmholtz's Minimum Energy-Dissipation Theorem** for discrete creeping Stokes flow: for EVERY non-zero discrete solenoidal perturbation $\delta u$ ($D \delta u = 0$, zero boundary value), verify exact positive quadratic surplus
       $$\Phi(u^* + \delta u) - \Phi(u^*) = \mu \|L^{1/2} \delta u\|^2 > 0$$
       with `0` linear cross-term!
3. **Exact Collocated-Grid Checkerboard Pressure-Oscillation Obstruction & Binary32 Divergence Drift:**
   - Construct explicit **collocated-grid central-difference pressure-checkerboard obstructions**: on a uniform $N_x \times N_y$ collocated grid ($N_x, N_y$ even), prove constructively in exact $\mathbb{Q}$ that the non-constant checkerboard pressure field $p_{i,j} = (-1)^{i+j}$ lies identically in the **nullspace of the collocated central gradient** ($G_{\text{coll}} p = 0$ everywhere!), decoupling pressure from velocity and rendering the collocated discrete Laplacian $D_{\text{coll}} G_{\text{coll}}$ rank-deficient (exact 4-mode nullspace!), whereas the MAC staggered Laplacian $D_{\text{MAC}} G_{\text{MAC}}$ has exact 1D constant-only nullspace (`rank = N_x N_y - 1`)!
   - Exhibit explicit **binary32 / binary64 high-aspect-ratio Poiseuille / projection witnesses** where floating-point discrete divergence $D u$ and energy balance $G Q - \Phi$ drift while exact $\mathbb{Q}$ preserves `0` residual!

## Independent Native C11 + AVX2 + AVX-512F Verification & Benchmarking Engine
- Build a strict C11 (`-std=c11 -Wall -Wextra -Werror -Wpedantic`) native verifier + SIMD engine with **scalar**, **AVX2**, and **AVX-512F** implementations (`__attribute__((target(...)))` + runtime CPUID dispatch, clean compile with ASan + UBSan) covering:
  1. Exact `int64_t` integer-scaled batched MAC-grid discrete divergence ($D u$), discrete vorticity/curl, and discrete adjoint inner-product ($u^\top G p + (D u)^\top p = 0$) verification (**zero differing bits** across scalar, AVX2, and AVX-512F!).
  2. Exact `int64_t` batched Hagen–Poiseuille / Couette discrete stencil momentum & energy-dissipation verification (**zero differing bits**!).
- Include full mutation testing (Python + C fault/corruption injection), deterministic dataset generation (`data/*.jsonl` + exact `SHA256SUMS`), and single-command `make check` (`OMP_NUM_THREADS=1`, peak RSS well below `1 GiB`).

## Verification, Hygiene & Self-Publishing Rules (STRICT)
- Run Python verification in ALL 3 strict modes: `python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error` (0 bare `assert`s, 0 `__pycache__` committed, 0 warnings).
- Run `aletheia audit-check [REDACTED_SECRET:unix_home_path]/Projects/fluid-navier-stokes-poiseuille-certs` and ensure `PASS` (`WEIGHTS=0`, 0 host paths `[REDACTED_SECRET:unix_home_path]`, 0 secrets, 0 internal IDs, 0 model/vendor names in README/code!).
- Write README in crisp, direct technical prose (no hype, no filler).
- Create public repo `aska-physical/fluid-navier-stokes-poiseuille-certs` (`gh repo create aska-physical/fluid-navier-stokes-poiseuille-certs --public --description "Exact rational Hagen-Poiseuille, Helmholtz-Stokes minimum dissipation, MAC projection vs checkerboard obstruction, and AVX-512F fluid certificates"`), push clean `main`, verify a fresh public clone in `/tmp` passes `make check` cleanly, and remove the temp clone afterward.
- Write a `<=24`-line verification receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_W9G_FLUID_NAVIER_STOKES_POISEUILLE_CERTS_DEC11.md` with exact remote commit SHA, counts, speedup numbers, sanitizer + 3-mode + `audit-check` verdicts.
