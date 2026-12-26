# LPI-358b (Frontier Pure Math, `pure-lean`): Equilibrium, Equidistant Points, and Whether Curves/Circles Are Emergent Illusions

**PI Postulate to Steelman & Adversarially Test (Aletheia Laws 1–5, SOP-27, ZERO numerology / ZERO vocabulary smuggling):**
Following `LPI-358` (scale-dependent sign reversals and continuous<->discrete alternation), the PI asked:
> *"i wonder how this plays with the principle of equilibium. one could postulate that what we call a curve or circle is an illusion that arises from the phenomenom of drawing a series of equidistant points from a singular starting point"*

**Working Directory:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/scale_reversal_duality/`
(Write NEW files prefixed `LPI358B_` / `verify_equilibrium_equidistance.py` / `EquilibriumEquidistance.lean` — do NOT overwrite Astra Ultra's concurrent `LPI358_RECEIPT.md` or `SCALE_REVERSAL_DUALITY_EXPLORATION.md`! You MAY read `WEAVER_LPI358_ATLAS.md` and `[REDACTED_SECRET:unix_home_path]/Projects/continuum`!)

**Deliverables:**

1. **Exact Mathematical Steelman + Obstruction Analysis (`LPI358B_EQUILIBRIUM_EQUIDISTANCE.md`):**
   - Begin with a **crisp, jargon-free first-principles human explanation** (concrete numbers & pictures in words), then full formal mathematical analysis + `SOP-27` Why-Peel (T1–T4 to certified bedrock) + honest Law-4 `N0`/`N1` table.
   - Test **five exact mathematical pillars** of the PI's postulate (proving where it is **LITERALLY TRUE**, where it **FLIPS TO SHARP POLYGONS**, and where **"curve as illusion of discrete points" HITS AN EXACT OBSTRUCTION**!):
     - **Pillar 1 — Equilibrium $\iff$ Sign Reversal (The Structural Glue to `LPI-358`):**
       - Prove cleanly: a **stable equilibrium radius** $r_* > 0$ of a radial energy $V(r)$ exists **if and only if** the force $F(r) = -V'(r)$ reverses sign across $r_*$ (outward repulsion for $r<r_*$, inward attraction for $r>r_*$; $V'(r_*)=0, V''(r_*)>0$). Without sign reversal, no stable equilibrium shell exists at all.
       - Once $r_*$ exists for an **isotropic** central potential $V(\|x-x_0\|_2)$, the **equilibrium manifold** $\{x : \|x-x_0\|_2 = r_*\}$ IS literally the sphere/circle!
     - **Pillar 2 — Equidistance Does NOT Force Roundness (Norm-Ball & Wulff Equilibrium Theorem):**
       - Test the postulate directly: draw ALL points equidistant from a single origin $x_0$ under a norm $\|\cdot\|$:
         - Under $\ell_2$ ($O(d)$-invariant): smooth circle/sphere.
         - Under $\ell_1$ or $\ell_\infty$ (anisotropic): **SHARP DIAMOND / SQUARE / OCTAHEDRON / CUBE**! Same equidistant principle, ZERO smoothness!
         - Under general anisotropic surface energy $\gamma(\hat n)$ (**Wulff equilibrium construction**): minimizing surface energy at fixed volume produces a **sharp faceted crystal** when $\gamma(\hat n)$ has lattice cusps, and a **smooth sphere** ONLY when isotropic forces (surface tension of a liquid or $O(d)$-invariant self-gravity $-GM/r$) dominate!
       - **Deep insight:** "Roundness" is NOT inherent to equidistance alone — it is specifically **equidistance + rotational isotropy ($O(d)$ symmetry)**! And the PI's U-shaped micro/macro rounding window (`LPI-358`) IS the competition between **anisotropic discrete-lattice equilibrium** (mesoscopic Wulff facets) and **isotropic equilibrium** (atomic/capillary rounding at UV, gravitational rounding at IR)!
     - **Pillar 3 — Discrete Equidistant Points Approaching a Circle (Arithmetic & Variational Realizations):**
       - *Realization 3a (Gauss Circle / Lattice Equidistance on $\mathbb{Z}^2$):* Exact arithmetic of $\{ (x,y) \in \mathbb{Z}^2 : x^2 + y^2 = R^2 \}$ (`r_2(N)` Jacobi formula): for $N=3, 7, 15$ there are **0** equidistant lattice points; for $N = 5^k$ there are $4(k+1)$ exact rational-angle points (Pythagorean triples!), which equidistribute weakly to the circle as $k \to \infty$ (connect to `Foundation-0/continuum`!).
       - *Realization 3b (Equilibrium of $N$ Mutually Repelling Equidistant Points — Thomson / Spherical Designs):* Place $N$ particles at fixed distance $R$ from one center (equidistant shell) and let them reach mutual electrostatic/Riesz equilibrium: finite $N$ yields **discrete symmetric polyhedra** ($N=4$ tetrahedron, $N=6$ octahedron, $N=12$ icosahedron — governed by $\varphi$!), approaching the smooth sphere as $N \to \infty$.
     - **Pillar 4 — The Exact Obstruction ("When Is a Curve NOT Just the Limit of Discrete Points?" — Staircase / Perimeter / Curvature Paradox):**
       - Steelman AND falsify the "illusion" claim honestly!
       - **Hausdorff convergence $\not\Rightarrow$ Length/Curvature convergence:**
         - Prove exact rational comparison between:
           (i) **Inscribed regular/Pythagorean chords** on $x^2+y^2=R^2$ (lower semicontinuous length converges UP to $2\pi R$, discrete turning angles sum to $2\pi$ — **works!**), vs
           (ii) **Axis-aligned $\ell_1$ lattice staircase** approximating the exact same circle to Hausdorff error $O(1/N)$ whose perimeter is **EXACTLY $8R$ for ALL $N$** (strictly exceeding $2\pi R$ by $(8 - 2\pi)R \approx 1.7168 R > 0$, NEVER converging to the circle's length!!).
         - **Exact mathematical moral:** A curve is NOT just a point-set (0-jet / Hausdorff cloud) — it is a **point-set PLUS a metric/tangent/varifold structure (1-jet / 2-jet)**! Two discrete point clouds can be arbitrarily close to the exact same equidistant circle while encoding completely different arc lengths and curvatures!
     - **Pillar 5 — Connection to `Foundation-0/continuum`:**
       - Check `[REDACTED_SECRET:unix_home_path]/Projects/continuum` for any direct prior experiments on discrete polygons / equidistant points / circle limits and log exact cross-links (ZERO smuggling!).

2. **Exact-$\mathbb{Q}$ Verifier (`verify_equilibrium_equidistance.py`):**
   - Pure stdlib (`fractions.Fraction`, `math.isqrt`, `json`, `hashlib`), ZERO floats, `0` bare `assert`s.
   - Verify exact rational theorems:
     - $\ell_1 / \ell_2 / \ell_\infty$ equidistant unit-ball extreme points & exact perimeter ratios ($4\sqrt2$ vs $2\pi$ bracketed rationally vs $8$ for square!).
     - Exact Gauss-circle `r_2(N)` counts for $N \le 200$ + Pythagorean triple families on $x^2+y^2 = 5^{2k}$ showing exact equidistance in $\mathbb{Q}^2$ + chord-sum lower bounds strictly below $8R$ vs exact $\ell_1$ staircase perimeter $= 8R$ at every resolution $N \in \{1,2,4,8,16,32,64\}$!
     - Exact rational Thomson / symmetry energy checks on $S^2$ (octahedron $N=6$ vs distorted $6$-point configurations proving strict equilibrium optimality + exact $\mathbb{Q}(\sqrt5)$ / rational squared-distance checks for icosahedron $N=12$!).
     - Exact rational sign-reversal $\iff$ radial equilibrium well ($V(r) = a/r^2 - b/r$ exact unique equilibrium $r_* = 2a/b$, $V'(r_*)=0$, $V''(r_*)>0$, force flips sign!).
   - Run 3-mode isolated parity (`python3 -I -B`, `-I -O -B`, `-I -B -W error`), byte-identical stdout + SHA-256!

3. **Lean 4 Formalization (`EquilibriumEquidistance.lean`):**
   - Standalone Lean 4 file (compile-checked against `[REDACTED_SECRET:unix_home_path]/Projects/math0` or `[REDACTED_SECRET:unix_home_path]/Projects/expedition/repos/math0` toolchain in `/tmp` WITHOUT modifying `math0`!).
   - Prove with `0 sorry`, `0 axiom`:
     - Exact radial equilibrium $\iff$ force sign reversal for $V(r) = a/r^2 - b/r$ ($a,b > 0$): unique minimum at $r_* = 2a/b$, $V(r) - V(r_*) = \frac{(b r - 2a)^2}{4 a r^2} \ge 0$!
     - Exact norm-ball geometry split: $\ell_1$ equidistant points satisfy $|x|+|y|=R$ (piecewise linear corners at $(\pm R, 0), (0, \pm R)$), $\ell_2$ equidistant points satisfy $x^2+y^2=R^2$ (invariant under EVERY rational orthogonal rotation $\begin{pmatrix}(1-t^2)/(1+t^2) & -2t/(1+t^2)\\ 2t/(1+t^2) & (1-t^2)/(1+t^2)\end{pmatrix}$!), while $\ell_1$ is NOT invariant under a $45^\circ$ / $(3/5, 4/5)$ Pythagorean rotation (`|3/5| + |4/5| = 7/5 != 1`)!
     - Exact staircase perimeter invariance: for ANY monotone discrete grid staircase from $(R,0)$ to $(0,R)$ in the first quadrant, total $\ell_1$ step length $= 2R$ (hence $8R$ around all 4 quadrants) independent of step refinement $N$, strictly greater than the inscribed polygon perimeter $4\sqrt2 R$ (and strictly greater than $2\pi R$ since $2\pi < 2 \cdot 22/7 = 44/7 < 56/7 = 8$)!
     - Exact Jacobi/Pythagorean equidistance witness: $(3,4), (5,12), (m^2-n^2, 2mn)$ lie strictly on rational circles while $x^2+y^2 \equiv 3 \pmod 4$ has NO integer equidistant points!

4. **Compact Receipt (`<=25L`):**
   - Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/scale_reversal_duality/LPI358B_RECEIPT.md` with exact SHAs, Lean build status, 3-mode verifier hash, and key findings.
