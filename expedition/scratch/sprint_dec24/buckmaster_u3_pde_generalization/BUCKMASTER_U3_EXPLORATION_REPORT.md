# Buckmaster `U-3` PDE Generalization: Bare-Operator Feasibility, Obstruction Matrix, and *Tupu* Polar Grading

**Workspace:** `scratch/sprint_dec24/buckmaster_u3_pde_generalization/`
**Exact Verifier:** `u3_pde_generalization_engine.py` (pure Python stdlib `int`/`fractions.Fraction`, `0` bare `assert`s, R4 3-mode byte-identical `stdout_sha256 = 585d75006f6e`, `body_sha256 = 65348e044662aeec`, `U3_PDE_GENERALIZATION_PASS`).

---

## 1. Five Bare Operators of Buckmaster's Self-Similar CAP Architecture

Stripped directly from `navier-stokes/lean/ExtendedCoerciveChallenge.lean` (`baseDensity`, `pieceEpsPos`, `pieceMuPos`, `transportPart`), `certificate/nsorbit/weights/tail.py`, `certificate/nsorbit/bounds/bernstein.py` (`SplineCells`), and `certificate/nsorbit/final.py`, the 3D Navier–Stokes computer-assisted blowup proof relies on five coupled operator pillars:

1. **O1 (Self-similar weighted drift):** For $u(x,t) = (T-t)^{-p} U(y, \sigma)$ ($y = x/(T-t)^\mu$, $\sigma = \text{DSS phase}$), integrating $\langle (p + s\mu) v + \mu(y\cdot\nabla)v, v\rangle_{L^2(|y|^{-2\beta})}$ gives exact origin damping
   $$\alpha_0(p, \mu, d, s, \beta) = p + s\mu - \frac{\mu(d - 2\beta)}{2}.$$
   In 3D NS ($p_u = 1/2, p_\omega = 1, \mu = 1/2, d = 3, \beta = 0$): $\alpha_u(0) = -1/4$ and **$\alpha_\omega(0) = +1/4$** — matching the exact literal `(1 / 4 - convZ cl y) * xo ^ 2` in `ExtendedCoerciveChallenge.lean:17`.
2. **O2 (Elliptic high-$k$ coercive shield):** Viscosity supplies `(convD - c) x2^2 + (1 - convD) xc^2` ($+\nu k^2 \to +\infty$), guaranteeing that the linearized operator has only **finitely many** unstable directions (`n_neg`) removable by finite-rank `CellLayer` Schur elimination.
3. **O3 (DSS glide parity & rotating-frame Doppler gap):** In `pieceEpsPos`/`pieceMuPos`, `frameFreq = 2\pi(l/P - a m n)` provides dispersive phase-separation along high $(n,l)$ modes, while discrete parity $R_*$ decouples symmetry sectors.
4. **O4 (Finite-rank block-Schur inertia):** Exact rational `LDL^T` / Sylvester inertia certifies coercivity of the coupled finite-dimensional core after projecting out unstable/symmetry modes.
5. **O5 (Static spatial Bernstein / polar enclosures):** Compactified $(t, x) \in [0, 1]^2$ with $t = r/(r+L_0)$, $x = \cos\theta$, and polar factor $Q(x) = \sqrt{1 - x^2}$ (`bounds/bernstein.py:203-209`, `tail.py:63-66` `_away_from_pole: 1 - x >= 1e-4`).

---

## 2. Exact `U-3` Feasibility & First-Obstruction Matrix

| Target PDE | Scaling $(p_\omega, \mu, d)$ | Smooth Origin Drift $\alpha_\omega(0)$ ($\beta=0$) | High-$k$ / High-$s$ Shield | DSS Doppler / Parity (`O3`) | Verdict & Exact First Obstruction |
| --- | --- | ---: | --- | --- | --- |
| **3D Viscous NS** (baseline) | $(1, 1/2, 3)$ | **$+1/4$** | $+\nu k^2$ (elliptic) | Full $(n, l)$ + glide $(-1)^n$ | **CLOSED BASELINE** (all 5 pillars intact) |
| **3D Viscous MHD** ($\nu,\eta>0$) | $(1, 1/2, 3)$, $p_B=1/2$ | **$+1/4$** | $+\nu k^2, +\eta k^2$ beats $\sigma$ for $k^2 > \sigma/\sqrt{\nu\eta}$ | Both $\varepsilon_B=\pm 1$ close for $\varepsilon_u=+1$ | **#1 DIRECT TRANSFER TARGET** — all 5 pillars survive; high-$k$ recovers PD `(2,0,0)` (`k^2=4, \sigma=2`) |
| **3D Ideal MHD** ($\nu=\eta=0$) | $(1, \mu, 3)$ free $\mu$ | $1 - \frac{3}{2}\mu$ | **NONE** (`(1,0,1)` at all $k^2$) | Continuous Alfvén spectrum $\pm i(\bar{B}\cdot k)$ | **BLOCKED** — zero high-$k$ recovery + Beltrami Casimir fiber $(1,0,1)$ + Alfvén continuum |
| **3D Hall MHD** ($\nu,\eta>0$) | $(1, 1/2, 3)$ | $+1/4$ | $(\eta - d_i\|\bar{B}\|_\infty) k^2$ | Only $\varepsilon_B = \det R_*$ closes | **BLOCKED WHEN $d_i\|\bar{B}\|_\infty \ge \eta$** — $O(k^2)$ whistler competes at same order as resistivity (`+1/2` vs `-1/2`) |
| **2D Viscous Boussinesq** | $(1, 1/2, 2)$, $p_\theta=3/2$ | $+1/2$ ($\theta$: $+1$) | $+\nu k^2$ | $\theta(Rx)=-\theta(x)$ | **NO BLOWUP (`N0`)** — unconditional global regularity (Cannon–DiBenedetto / Hou–Li) |
| **2D Inviscid Boussinesq** | $(1, \mu, 2)$, $p_\theta=2-\mu$ | $1 - \mu$ (**$-1$** at $\mu=2$) | $\Gamma_s = 1+(s-1)\mu + s\lambda_{\min}(\mathrm{Sym}\,\nabla\bar{U})$ | Half-plane boundary / CSS | **2 SHARP WALLS:** (1) smooth weight fails $\mu>1$ (needs Hardy $|y|^{-2\beta}$, $\beta > 1-1/\mu$, e.g. $\beta_{\text{crit}}=1/2$ at $\mu=2$); (2) infinite neg. spectrum if $-\lambda_{\min} \ge \mu$ (`+9` vs `-11` at $s=20$) |
| **3D Axisym. Euler w/ Swirl** | $(1, \mu, 3)$, $n=0$ | $1 - \frac{3}{2}\mu$ (**$0$** at $\mu=2/3$) | $\Gamma_s$ linear in $s$ (no $+\nu k^2$) | **`frameFreq = 0`** ($n=0$, CSS) | **2 SHARP WALLS:** (1) azimuthal Doppler vanishes identically; (2) smooth origin drift fails already at $\mu > 2/3$ (needs 3D Hardy $\beta > 3/2 - 1/\mu$; wall $r=1$ reduces to 2D inviscid Boussinesq; axis $r=0$ needs $C^{1,\alpha}$) |
| **1D De Gregorio ($a=1$)** | $(1, \mu, 1)$ | $1 - \mu/2$ | $\Gamma_s(0) = (\frac{s-1/2}{\alpha}-1)(c_0-1)$ | Odd $\omega$, CSS | **EXACT $C^1$ NO-GO:** $\alpha(\mu+a c_0) = c_0 - 1 \implies \mu \equiv -1 < 0$ for ALL $c_0$ at $a=\alpha=1$! Shrinking ($\mu>0$) requires cusp $\alpha<1$ & $c_0 > 1/(1-\alpha)$ ($c_0>2$ at $\alpha=1/2$) |
| **1D CLM ($a=0$) / small-$|a|$ gCLM** | $(1, 1, 1)$, $c_0=2$ | $-3/2$ ($s=0$), **$+1/2$ ($s=2$)** | $\Gamma_s(0) = s - 3/2 > 0$ for ALL $s \ge 2$ | Exact CSS $\bar{\omega} = \frac{-2y}{1+y^2}$ (21 pts exact) | **#2 DIRECT INVISCID PROTOTYPE** — only $s\in\{0,1\}$ unstable, smooth weight $\beta=0$ already coercive in $H^2$! |

### Key Structural Takeaways
- **Why viscous 3D MHD is the cleanest direct `U-3` generalization:** Viscosity + resistivity lock $\mu = 1/2$ and supply $+\nu k^2, +\eta k^2$ elliptic high-$k$ shielding, so the entire Buckmaster architecture (`baseDensity`, `pieceEpsPos`/`pieceMuPos`, DSS glide, finite-rank `CellLayer` Schur elimination) transfers directly by promoting scalar velocity blocks to $2\times 2$ velocity-magnetic blocks (with `Lorentz gap = 0` and both $\varepsilon_B = \pm 1$ sectors invariant under $\varepsilon_u = +1$).
- **Why inviscid Euler / Boussinesq require a genuine architectural upgrade:** Removing $+\nu k^2$ turns finite-rank Schur coercivity into an **infinite-frequency characteristic-expansion condition** $\mu > \sup_y (-\lambda_{\min}(\mathrm{Sym}\,\nabla \bar{U}(y)))$, AND shifts the origin drift negative once $\mu > d_{\text{crit}}$ ($2/3$ in 3D, $1$ in 2D), forcing singular Hardy weights $|y|^{-2\beta}$ (where Biot–Savart compactness fails and explicit singular-weight cancellations replace Buckmaster's smooth `convZ`).
- **Why 1D CLM / small-$|a|$ gCLM is the minimal inviscid testbed:** Smooth weight $\beta=0$ is ALREADY strictly coercive at $H^2$ ($\Gamma_s(0) = s - 3/2 > 0$ for $s \ge 2$), while De Gregorio ($a=1$) hits an exact 1-line algebraic no-go ($\mu \equiv -1$) for shrinking $C^1$ CSS profiles.

---

## 3. *Tupu* Quadratic Grading ($x = 1 - u^2$) on Buckmaster's Own Polar `SplineCells.Q`

In Buckmaster's production certificate (`certificate/nsorbit/bounds/bernstein.py:203-209` and `weights/tail.py:63-66`), the angular coordinate $x = \cos\theta \in [0, 1]$ encounters the square-root branch point of $Q(x) = \sqrt{1 - x^2}$ at the pole $x = 1$:

- `_away_from_pole` enforces $1 - x \ge h_{\min} = 10^{-4}$ for every interior knot.
- On the polar cell $[1 - h, 1]$, `SplineCells.Q` forms the constant ball radius $\operatorname{rad}(Q) = \frac{1}{2}\sqrt{2h - h^2} = O(h^{1/2})$, stalling at **`7.070891e-3`** at $h = 10^{-4}$ — and any Markov-MVT Legendre derivative bound $\|Q^{(k)}\|_\infty$ diverges to $+\infty$ on any cell touching $x = 1$.

Applying the **exact *Tupu* Radon–Nikodym quadratic grading $x = 1 - u^2$** ($u \in [0, 1]$) transforms $Q(u) = u\sqrt{2 - u^2}$, pushing the branch points to $u = \pm\sqrt{2}$ (analytic on all of $[0, 1]$!) and yielding rigorous exact-`Fraction` remainder bounds:

| Enclosure on $Q = \sqrt{1 - x^2}$ | Domain | Exact Rigorous Error Bound | Gain over `SplineCells.Q` |
| --- | --- | ---: | ---: |
| Buckmaster `SplineCells.Q` (`bernstein.py:207`) | $x \in [1 - 10^{-4}, 1]$ | `7.070891e-3` | `1x` (baseline) |
| *Tupu* $x = 1 - u^2$, degree-3 polynomial | $u \in [0, 10^{-2}]$ (same cell) | **`4.420e-12`** | **`1.600e9x`** |
| *Tupu* $x = 1 - u^2$, degree-7 polynomial | $u \in [0, 10^{-2}]$ (same cell) | **`3.453e-21`** | **`2.048e18x`** |
| *Tupu* $x = 1 - u^2$, degree-11 (quarter cell) | $x \in [15/16, 1]$ ($u \in [0, 1/4]$) | **`6.970e-12`** | no `_away_from_pole` cutoff |
| *Tupu* $x = 1 - u^2$, degree-11 / 21 (global!) | Full $[0, 1]$ (0 subdivisions) | `9.063e-4` / `1.106e-5` | global analytic cover |

**Exact Angular-Laplacian & Honest Trade-Off (`SOP-27`):**
- Under $x = 1 - u^2$, the Legendre angular Laplacian becomes the exact regular cylindrical operator
  $$\partial_x\!\left((1 - x^2)\partial_x f\right) = \frac{2 - u^2}{4}\!\left(\partial_u^2 f + \frac{1}{u}\partial_u f\right) - \frac{u}{2}\partial_u f,$$
  verified identically in exact `Fraction` arithmetic on $f_k(x) = (1-x)^k = u^{2k}$ for $k = 0..8$ and Legendre $P_2(x)$ (exact eigenvalue `-6`), with ZERO pole singularity on smooth axisymmetric fields.
- **Why there is ZERO CFL penalty here (complementing Swarm AV `sdiff-caustic-flow`):** Whereas explicit time-steppers pay a normal-metric CFL penalty under quadratic clustering near a moving caustic, Buckmaster's `tail.py` and `CellLayer` checks are **static spatial enclosures** (no time-step CFL). Thus *Tupu* $x = 1 - u^2$ + Markov-MVT Legendre directly eliminates the `_away_from_pole` $O(h^{1/2})$ bottleneck in `bounds/bernstein.py` with zero time-stepping stiffness!

---

## 4. Verification Receipt

- Script: `scratch/sprint_dec24/buckmaster_u3_pde_generalization/u3_pde_generalization_engine.py`
- R4 3-mode parity (`python3 -I -B`, `-I -O -B`, `-I -B -W error`): **3/3 PASS**, empty stderr, `0` bare `assert`s, `stdout_sha256 = 585d75006f6e`, `body_sha256 = 65348e044662aeec`, `U3_PDE_GENERALIZATION_PASS`.
