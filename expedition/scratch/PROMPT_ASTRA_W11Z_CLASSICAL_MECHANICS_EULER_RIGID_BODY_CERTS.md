# Build & Self-Publish `aska-physical/classical-mechanics-euler-rigid-body-certs` (Exact Inertia Tensor Triangle Inequality, Euler Equations, Poinsot Ellipsoid Invariants, Dzhanibekov Intermediate-Axis Instability & AVX-512F Engine)

Create, rigorously verify, and self-publish a brand-new public Apache-2.0 repository **`aska-physical/classical-mechanics-euler-rigid-body-certs`** at `[REDACTED_SECRET:unix_home_path]/Projects/classical-mechanics-euler-rigid-body-certs`.

## Mathematical & Mechanics Core (Zero-Shared-Code Exact Rational/Integer Certificates + Obstructions)
Establish exact `int` / `fractions.Fraction` algebraic-geometric certificates and physical obstructions for **3D Rigid-Body Dynamics, Inertia Tensors, Torque-Free Euler Equations, Poinsot Ellipsoid Invariants, and the Tennis-Racket (Dzhanibekov) Theorem**:
1. **Exact Rigid-Body Inertia Tensor Realizability, Triangle Inequalities & Parallel-Axis (Steiner) Theorem:**
   - From exact rational point-mass configurations $\{(m_a, r_a)\}$ ($m_a > 0$, $r_a \in \mathbb{Q}^3$), construct exact inertia tensor $I_{ij} = \sum_a m_a (\|r_a\|^2 \delta_{ij} - r_{a,i} r_{a,j})$:
     - Certify **exact positive semidefiniteness** ($v^\top I v = \sum_a m_a \|r_a \times v\|^2 \ge 0$, strictly positive definite iff masses are non-collinear!) and exact **principal-moment triangle inequalities**:
       $$I_1 + I_2 \ge I_3, \qquad I_2 + I_3 \ge I_1, \qquad I_3 + I_1 \ge I_2$$
       with **exact equality** $I_1 + I_2 = I_3$ iff all masses lie in the planar $z = 0$ subspace (**Perpendicular-Axis Theorem**!! `0` rational residual!).
     - Certify the **exact 3D Parallel-Axis (Steiner) Tensor Theorem**: shifting origin by $d \in \mathbb{Q}^3$ relative to the exact center of mass $r_{\mathrm{cm}} = \frac{1}{M}\sum m_a r_a$ satisfies $I^{(d)}_{ij} = I^{(\mathrm{cm})}_{ij} + M (\|d\|^2 \delta_{ij} - d_i d_j)$ (`0` rational residual!) and proves constructively that $r_{\mathrm{cm}}$ uniquely minimizes $\operatorname{tr}(I)$ (`\operatorname{tr}(I^{(d)}) = \operatorname{tr}(I^{(\mathrm{cm})}) + 2 M \|d\|^2 > \operatorname{tr}(I^{(\mathrm{cm})})` for all $d \neq 0$!).
2. **Exact Torque-Free Euler Equations, Dual Casimir Conservation ($T, \|L\|^2$), Poinsot Ellipsoid Bounds & Exact Dzhanibekov Intermediate-Axis Linear/Nonlinear Instability:**
   - For principal moments $0 < I_1 < I_2 < I_3$ and body-frame angular velocity $\omega = (\omega_1, \omega_2, \omega_3) \in \mathbb{Q}^3$, define angular momentum $L = (I_1 \omega_1, I_2 \omega_2, I_3 \omega_3)$ and torque-free Euler vector field $\dot{L} = L \times \omega$:
     - Certify **exact instantaneous conservation of BOTH kinetic energy $2T = \sum I_k \omega_k^2$ AND angular momentum squared $\|L\|^2 = \sum I_k^2 \omega_k^2$**:
       $$\frac{d}{dt}(2T) = 2 \omega \cdot (L \times \omega) \equiv 0, \qquad \frac{d}{dt}(\|L\|^2) = 2 L \cdot (L \times \omega) \equiv 0$$
       (`0` rational polynomial residual across all $(\omega, I)$!).
     - Certify the **exact Poinsot energy-momentum inequality sandwich**: for ANY non-zero rigid-body state $\omega \neq 0$ with $0 < I_1 \le I_2 \le I_3$:
       $$2 I_1 T \le \|L\|^2 \le 2 I_3 T \quad \Longleftrightarrow \quad \frac{1}{I_3} \le \frac{2T}{\|L\|^2} \le \frac{1}{I_1}$$
       with exact equality at pure principal-axis spins!
     - Certify the **exact Intermediate-Axis (Dzhanibekov / Tennis-Racket) Stability/Instability Theorem** by TWO independent exact methods:
       1. **Exact linearized eigenvalue squared $\lambda^2$** around pure principal-axis spin $\omega = \Omega e_k$:
          - Axis $1$ ($I_1 < I_2 < I_3$): $\lambda_1^2 = -\Omega^2 \frac{(I_2 - I_1)(I_3 - I_1)}{I_2 I_3} < 0$ (**elliptic center, Lyapunov stable!**);
          - Axis $3$ ($I_1 < I_2 < I_3$): $\lambda_3^2 = -\Omega^2 \frac{(I_3 - I_1)(I_3 - I_2)}{I_1 I_2} < 0$ (**elliptic center, Lyapunov stable!**);
          - Axis $2$ ($I_1 < I_2 < I_3$): $\lambda_2^2 = +\Omega^2 \frac{(I_2 - I_1)(I_3 - I_2)}{I_1 I_3} > 0$ (**hyperbolic saddle, UNSTABLE!**)!
       2. **Exact nonlinear Arnold–Energy–Casimir Lyapunov definiteness**: the quadratic form $Q_k(\delta L) = \frac{1}{2}\sum_{j=1}^3 \left(\frac{1}{I_j} - \frac{1}{I_k}\right) \delta L_j^2$ is strictly **positive definite** on the transverse plane for $k = 3$, strictly **negative definite** for $k = 1$, and **indefinite hyperbolic** ($+ / -$ signature!) for $k = 2$, yielding the exact **heteroclinic separatrix planes**:
          $$I_1(I_2 - I_1) \omega_1^2 = I_3(I_3 - I_2) \omega_3^2!$$
          Verify exact Lie–Poisson splitting integrator (`splitting of the 3 exact principal-axis rotations`) conserves $\|L\|^2$ to **`0` rational residual** (exact Cayley rational rotations $R(t) = (I - t S)^{-1}(I + t S) \in SO(3, \mathbb{Q})$!!)!
3. **Exact Unphysical Inertia-Triple Obstruction, Non-Commutative 3D Finite-Rotation Obstruction & Explicit-Euler Energy-Blowup Witness:**
   - **Triangle-Inequality Violating Inertia Obstruction:** Exhibit positive diagonal triples $(I_1, I_2, I_3) = (1, 1, 3)$ (`I_1 + I_2 = 2 < 3 = I_3`) and prove constructively that NO non-negative mass distribution in $\mathbb{R}^3$ can realize them because $I_1 + I_2 - I_3 = 2 \sum m_a z_a^2 \ge 0$ unconditionally!
   - **3D Finite-Rotation Non-Commutativity Obstruction ($SO(3)$):** Exhibit exact rational Cayley rotation matrices $R_x, R_y \in SO(3, \mathbb{Q})$ proving $R_x R_y \neq R_y R_x$ (`\det = 1, R^\top R = I` exact, commutator $\|R_x R_y - R_y R_x\|_F^2 > 0$), proving constructively why 3D finite rotations cannot be represented as commuting vectors unlike infinitesimal angular velocity $\omega$!
   - **Explicit-Euler Energy/Casimir Drift vs Rational Cayley-Midpoint Conservation Witness:** Show that a single explicit-Euler step on torque-free Euler equations strictly inflates $\|L\|^2$ by $\|L_{n+1}\|^2 = \|L_n\|^2 + h^2 \|L_n \times \omega_n\|^2 > \|L_n\|^2$ (monotone blowup!), whereas exact rational midpoint / Cayley-Lie–Poisson splitting preserves $\|L\|^2$ identically (`0` rational drift)!

## Independent Native C11 + AVX2 + AVX-512F Verification & Benchmarking Engine
- Build a strict C11 (`-std=c11 -Wall -Wextra -Werror -Wpedantic`) native verifier + SIMD engine with **scalar**, **AVX2**, and **AVX-512F** implementations (`__attribute__((target(...)))` + runtime CPUID dispatch, clean compile with ASan + UBSan) covering:
  1. Exact integer/cross-multiplied batched inertia-tensor triangle inequalities, Poinsot sandwich $2 I_1 T \le \|L\|^2 \le 2 I_3 T$, and instantaneous $\omega \cdot (L \times \omega) = 0, L \cdot (L \times \omega) = 0$ conservation checks (**zero differing bits** across scalar, AVX2, and AVX-512F!).
  2. Exact `int64_t` batched Dzhanibekov stability sign certificates ($\lambda_1^2 < 0, \lambda_2^2 > 0, \lambda_3^2 < 0$) and separatrix residual $I_1(I_2 - I_1)\omega_1^2 - I_3(I_3 - I_2)\omega_3^2$ sweeps (**zero differing bits**!).
- Include full mutation testing (Python + C fault/corruption injection), deterministic dataset generation (`data/*.jsonl` + exact `SHA256SUMS`), and single-command `make check` (`OMP_NUM_THREADS=1`, peak RSS well below `1 GiB`).

## Verification, Hygiene & Self-Publishing Rules (STRICT)
- Run Python verification in ALL 3 strict modes: `python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error` (0 bare `assert`s, 0 `__pycache__` committed, 0 warnings).
- Run `aletheia audit-check [REDACTED_SECRET:unix_home_path]/Projects/classical-mechanics-euler-rigid-body-certs` and ensure `PASS` (`WEIGHTS=0`, 0 host paths `[REDACTED_SECRET:unix_home_path]`, 0 secrets, 0 internal IDs, 0 model/vendor names in README/code!).
- Write README in crisp, direct technical prose (no hype, no filler).
- Create public repo `aska-physical/classical-mechanics-euler-rigid-body-certs` (`gh repo create aska-physical/classical-mechanics-euler-rigid-body-certs --public --description "Exact rational rigid-body inertia triangle inequalities, Steiner parallel-axis theorem, Poinsot invariants, Dzhanibekov intermediate-axis instability, Cayley-SO(3) splitting, and AVX-512F engine"`), push clean `main`, verify a fresh public clone in `/tmp` passes `make check` cleanly, and remove the temp clone afterward.
- Write a `<=24`-line verification receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_W11Z_CLASSICAL_MECHANICS_EULER_RIGID_BODY_CERTS_DEC11.md` with exact remote commit SHA, counts, speedup numbers, sanitizer + 3-mode + `audit-check` verdicts.
