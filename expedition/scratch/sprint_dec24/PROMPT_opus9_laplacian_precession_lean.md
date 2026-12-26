# Pure Mathematics Lean 4 Formalization Brief: $D_4$ 9-Point Isotropic Laplacian, $S^2$ Symplectic Precession vs Meridian Trapping, and Discrete Carrier Demodulation

You are working strictly in pure mathematics (discrete PDEs / finite-difference Fourier symbols, $D_4$ stencil equivariance, differential/symplectic geometry on $S^2 \subset \mathbb{R}^3$, and unitary complex phase gauge transforms) in Lean 4 (`v4.36.0` + Mathlib `v4.36.0`) with an independent zero-shared-code exact rational/algebraic Python verification oracle.

## Target Package Layout
Create a self-contained Lean 4 package inside the current working directory (`$HOME/Projects/expedition/scratch/sprint_dec24/opus56_laplacian_precession_lean/`), laid out cleanly for `Foundation-0/math0/studies/d4-isotropic-laplacian-and-spherical-precession/`. Do NOT commit or push to any git repo; leave all existing git repos clean.

Match the exact engineering & verification rigor of `opus56_d4_schureig_lean` and `opus56_cauchy_binet_faddeev_lean`:
- Clean `lakefile.toml` / `lean-toolchain` (`v4.36.0` + Mathlib `v4.36.0`), warnings treated as errors.
- ZERO `sorry`, ZERO `admit`, ZERO `native_decide`, ZERO custom `axiom`.
- `#print axioms` audit on every headline theorem (`propext`, `Classical.choice`, `Quot.sound` only).
- `leanchecker` kernel replay one module per process (`rc=0`) + deliberately false negative-control theorem rejected.
- Zero-float exact rational Python oracle (`fractions.Fraction`, `int`, zero bare `assert`s, passing `-I -B`, `-I -O -B`, `-I -B -W error`, seeds 1, 2, 3 + single-edit mutant checks on a temporary script not shipped) + `sha256sum -c SHA256SUMS` OK + zero `__pycache__`.

## Mathematical Theorems to Formalize & Prove in Lean 4

### Part 1: $D_4$-Equivariant `3×3` Stencils & Unique `4:1` Isotropic 9-Point Laplacian
Consider linear `3×3` nearest-plus-diagonal lattice stencils on `Fin 3 × Fin 3` (indexed by offsets $\{-1, 0, 1\}^2$) acting on fields $u : \mathbb{Z}^2 \to \mathbb{R}$ (or periodic $(\mathbb{Z}/N\mathbb{Z})^2 \to \mathbb{R}$):
1. **Exact Dimension-3 Classification (`d4_stencil_classification`):**
   Prove that a `3×3` stencil weight table $W : \{-1, 0, 1\}^2 \to \mathbb{R}$ is invariant under the dihedral group $D_4$ (rotations by $90^\circ$ and axis reflections) if and only if $W$ is determined by exactly three parameters $(c, w_o, w_d)$:
   - $W(0, 0) = c$,
   - $W(\pm 1, 0) = W(0, \pm 1) = w_o$,
   - $W(\pm 1, \pm 1) = w_d$.
2. **Constant-Annihilation 1-Parameter Family (`d4_zero_sum_stencil`):**
   Prove that a $D_4$-invariant stencil annihilates constant fields iff $c + 4 w_o + 4 w_d = 0$, leaving a 2-parameter linear space (1-parameter projective family up to overall scale $g_0$).
3. **Exact Fourier Symbol & Unique $O(h^4)$ $SO(2)$ Isotropy of the `4:1` 9-Point Mehrstellen Laplacian (`nine_point_unique_fourth_order_isotropy`):**
   For a $D_4$-invariant zero-sum stencil $(w_o, w_d)$ with $c = -4 w_o - 4 w_d$, compute its exact Fourier symbol acting on plane waves $e^{i(\xi_x x + \xi_y y)}$:
   $$\hat{L}_{w_o, w_d}(\xi_x, \xi_y) = 2 w_o (\cos \xi_x + \cos \xi_y - 2) + 4 w_d (\cos \xi_x \cos \xi_y - 1).$$
   Using exact degree-2 and degree-4 Taylor polynomials of $\cos \xi = 1 - \frac{\xi^2}{2} + \frac{\xi^4}{24} + O(\xi^6)$ (formalized cleanly via exact multivariate polynomials in $\mathbb{R}[\xi_x, \xi_y]$ or `Real.cos` remainder bounds):
   - Prove the degree-2 term is $-(w_o + 2 w_d)(\xi_x^2 + \xi_y^2)$ (always $SO(2)$-isotropic; normalized to $-(\xi_x^2 + \xi_y^2)$ iff $w_o + 2 w_d = 1$).
   - Prove the degree-4 homogeneous polynomial is:
     $$P_4(\xi_x, \xi_y) = \frac{w_o + 2 w_d}{12}(\xi_x^4 + \xi_y^4) + w_d\, \xi_x^2 \xi_y^2.$$
   - Prove the **Unique `4:1` Isotropy Theorem**: $P_4(\xi_x, \xi_y)$ is proportional to the exact rotationally invariant polynomial $(\xi_x^2 + \xi_y^2)^2 = \xi_x^4 + 2\xi_x^2\xi_y^2 + \xi_y^4$ (i.e. $P_4$ is invariant under ALL $SO(2)$ planar rotations, not merely $D_4$!) **if and only if**
     $$w_d = \frac{w_o + 2 w_d}{6} \iff w_o = 4 w_d!$$
   - With normalization $w_o + 2 w_d = 1$, prove this yields the UNIQUE rational weights $w_o = 2/3, w_d = 1/6, c = -10/3$ (i.e., the classical `(4, 1, -20)/6` 9-point Laplacian!), and explicitly prove that the 5-point stencil ($w_d = 0, w_o = 1$) fails $SO(2)$ isotropy at degree 4 (with explicit $45^\circ$-rotated counterexample witness!).
4. **Negative-Semidefiniteness / Energy Dissipation (`nine_point_negative_semidefinite`):**
   Prove that whenever $w_o \ge 0$ and $w_d \ge 0$ (in particular for `w_o = 2/3, w_d = 1/6`), $\hat{L}_{w_o, w_d}(\xi_x, \xi_y) \le 0$ for all $(\xi_x, \xi_y) \in \mathbb{R}^2$, with equality on $[-\pi, \pi]^2$ iff $(\xi_x, \xi_y) = (0, 0)$ (when $w_o > 0$).

### Part 2: Spherical Symplectic Precession ($\gamma \neq 0$) vs Meridian-Plane Trapping ($\gamma = 0$) on $S^2$
Work on $\mathbb{R}^3$ (`EuclideanSpace ℝ (Fin 3)` or `Fin 3 → ℝ`) with the standard cross product $a \times b$ and dot product $a \cdot b$. Define the Landau-Lifshitz-Gilbert vector field for parameters $\gamma, \alpha \in \mathbb{R}$ and field $H \in \mathbb{R}^3$:
$$V_{\gamma, \alpha}(s, H) = -\gamma\,(s \times H) - \alpha\,(s \times (s \times H)).$$
1. **Exact Norm Tangency & Energy Monotonicity (`llg_field_orthogonal_to_s`, `llg_energy_derivative`):**
   - Prove $s \cdot V_{\gamma, \alpha}(s, H) = 0$ for ALL $s, H, \gamma, \alpha$ (exact sphere tangency: any $C^1$ trajectory preserves $\|s(t)\|_2^2$!).
   - Prove $H \cdot V_{\gamma, \alpha}(s, H) = \alpha \|s \times H\|_2^2$ (exact alignment rate depends ONLY on damping $\alpha$ and is strictly independent of precession $\gamma$!).
2. **Exact Meridian-Plane Trapping Obstruction for $\gamma = 0$ (`zero_precession_meridian_trap`):**
   For any fixed $H \in \mathbb{R}^3$ and initial vector $s_0 \in \mathbb{R}^3$, let $n = s_0 \times H$ be the normal to the meridian plane $\Pi = \operatorname{span}(s_0, H)$.
   - Prove that at $\gamma = 0$, the vector field $V_{0, \alpha}(s, H) = -\alpha\, s \times (s \times H) = \alpha\bigl(\|s\|^2 H - (s \cdot H) s\bigr)$ lies in $\operatorname{span}(s, H)$ everywhere!
   - Deduce **Exact Meridian-Plane Invariance**: if $s : \mathbb{R} \to \mathbb{R}^3$ solves $\dot{s}(t) = V_{0, \alpha}(s(t), H)$ (or even any discrete Euler/midpoint/renormalized iteration $s_{k+1} = c_k s_k + d_k V_{0,\alpha}(s_k, H)$!) with $n \cdot s(0) = 0$, prove $n \cdot s(t) = 0$ for ALL $t$ (in discrete iteration, by direct induction on $k$; in continuous ODE, via Grönwall / linear ODE $\frac{d}{dt}(n \cdot s) = -\alpha(s \cdot H)(n \cdot s)$!). Thus $\gamma = 0$ is **provably trapped in a 1D great-circle arc** and cannot generate azimuthal motion transverse to $\operatorname{span}(s_0, H)$!
3. **Symplectic Azimuthal Coupling & Area-Form Preservation for $\gamma \neq 0$ (`precession_breaks_meridian_trap`, `precession_preserves_symplectic_area`):**
   - Prove that at ANY non-collinear state ($s \times H \neq 0$) with $\gamma \neq 0$, the transverse velocity out of the meridian plane $\operatorname{span}(s, H)$ is exact:
     $$(s \times H) \cdot V_{\gamma, \alpha}(s, H) = -\gamma \|s \times H\|_2^2 \neq 0!$$
   - Prove that the pure precession flow ($\alpha = 0$) preserves the $S^2$ spherical symplectic 2-form $\omega_s(u, v) = s \cdot (u \times v)$ infinitesimally (i.e., for any tangent vectors $u, v \perp s$ transported by the linearized precession $w \mapsto -\gamma (w \times H)$, prove $\frac{d}{dt}\bigl(s \cdot (u \times v)\bigr) = 0$ via the exact triple-product derivation identity!), and prove the exact Rodrigues closed-form rotation formula for $\dot{s} = -\gamma (s \times H)$ preserves $\|s\|$, $s \cdot H$, and rotates the azimuthal angle around $H$ at constant angular rate $\gamma \|H\|$.

### Part 3: Discrete Complex Carrier Demodulation & Exact Envelope Recurrence
For any fixed carrier frequency $\omega_0 \in \mathbb{R}$ and discrete complex field $\psi : \mathbb{Z} \to \mathbb{C}$, define the demodulated envelope $\Psi(t) = e^{i \omega_0 t} \psi(t)$ (so $\psi(t) = e^{-i \omega_0 t} \Psi(t)$):
1. **Unitary Invertibility & Norm Preservation (`carrier_demod_bijection`, `carrier_demod_norm`):**
   Prove the map $\psi \mapsto \Psi$ is a bijection with explicit inverse $\psi(t) = e^{-i\omega_0 t}\Psi(t)$ and preserves pointwise modulus $|\Psi(t)| = |\psi(t)|$ identically.
2. **Exact Discrete Difference Gauge Law (`carrier_demod_diff`):**
   Prove the exact identity for the forward difference $\Delta \psi(t) = \psi(t+1) - \psi(t)$:
   $$e^{i\omega_0(t+1)} \Delta \psi(t) = \Delta \Psi(t) + (1 - e^{i\omega_0}) \Psi(t),$$
   and prove the exact second-difference dispersion shift identity on $\mathbb{Z}$ (linking discrete carrier oscillations to slow envelope curvature!).

## Verification & Receipt
Write a crisp, mathematically honest receipt (Qualifications, full `#print axioms` table, `leanchecker` replay table, exact Python oracle & mutant kill counts, `SHA256SUMS`) to `$HOME/Projects/expedition/scratch/sprint_dec24/OPUS56_LAPLACIAN_PRECESSION_RECEIPT.md`.
