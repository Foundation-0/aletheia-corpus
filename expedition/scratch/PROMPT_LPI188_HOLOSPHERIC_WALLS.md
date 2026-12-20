# Exact-Z/Q Adversarial Falsification Probe — `LPI-188` Holospheric Uniqueness vs Failure Walls

Build and run a fast, self-contained, zero-float, zero-bare-assert exact-$\mathbb{Z}/\mathbb{Q}$ Python verification script `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/verify_lpi188_holospheric_walls.py` verifying BOTH the mathematical uniqueness claims AND the exact failure walls of smooth holospheric geometry from `scratch/SOP27_WHY_HOLOSPHERIC_GEOMETRIES.md`:

1. **Test 1 (Degree-2 SOS Uniqueness vs Quartic Failure — Motzkin Polynomial):**
   - Verify exact AM-GM nonnegativity of the Motzkin polynomial $M(x,y) = x^4 y^2 + x^2 y^4 + 1 - 3x^2 y^2 \ge 0$ on a rational grid ($x,y \in [-3,3]$ step $1/2$) AND prove algebraically via exact coefficient elimination that NO polynomial SOS $M(x,y) = \sum_k P_k(x,y)^2$ exists (zero diagonal entries in the Newton-polytope Gram matrix force the $x^2 y^2$ coefficient $\ge 0 > -3$!), contrasting with exact degree-2 square completion.
2. **Test 2 (Jordan–von Neumann Parallelogram Exact Failure for $L^p$, $p \in \{1, 4, \infty\}$ vs Exact Identity for $L^2$):**
   - Compute exact rational parallelogram defects $\|x+y\|_p^2 + \|x-y\|_p^2 - 2(\|x\|_p^2 + \|y\|_p^2)$ on orthogonal basis pairs $(e_1, e_2)$ and diagonal pairs, verifying exact $0$ ONLY for $L^2$ and exact nonzero defect for $L^1, L^4, L^\infty$.
3. **Test 3 (Wall 2 — $L^\infty$ Cube Distortion & CRT Break vs $L^2$ Sphere):**
   - Verify exact Fritz John inscribed/circumscribed sphere distortion $\sqrt{d}$ (squared ratio $= d$) between $[-1,1]^d$ and $B_2^d$ for $d = 1..20$, AND verify exact $L^2$ vs $L^\infty$ separation on the CRT ring split $\mathbb{Z}/222 \cong \mathbb{Z}/6 \times \mathbb{Z}/37$ (`c = (1,6,36)`).
4. **Test 4 (Adelic CAT(0) Unification — Bruhat–Tits Ultrametric Tree Satisfies Exact CAT(0) 4-Point Inequality!):**
   - On the $p$-adic tree ($p = 2, 3, 5$) for exact rational points in $\mathbb{Q}_p$, verify the exact tree metric satisfies the **strong 4-point condition** $d(x,y)+d(z,w) \le \max(d(x,z)+d(y,w), d(x,w)+d(y,z))$ AND the exact **CAT(0) midpoint inequality** $d(m,z)^2 \le \frac12 d(x,z)^2 + \frac12 d(y,z)^2 - \frac14 d(x,y)^2$ (with strict negative curvature excess!), proving why non-Archimedean primes STILL glue into a CAT(0) complex!
5. **Test 5 (Wall 3 — Lorentzian Signature $(1, \rho-1)$ Indefiniteness vs Hodge-Primitive $H^\perp$ Positivity):**
   - Verify on $\mathrm{NS}(E \times E)$ Gram matrix $G = [[0,1,1],[1,0,1],[1,1,0]]$ that $Q(v) = v^\top G v$ takes BOTH signs globally (e.g. $Q(1,1,1)=6 > 0$, $Q(1,-1,0)=-2 < 0$), violating positive-definite spherical geometry, while on $H^\perp$ ($H = (1,1,0)$ or $(1,1,1)$) $-Q|_{H^\perp}$ is strictly positive-definite!

Run under `3x R4` (`-I -B`, `-I -O -B`, `-I -B -W error`, confirm byte-identical stdout SHA-256 and empty stderr) and write a concise `<= 20`-line receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/RECEIPT_LPI188_HOLOSPHERIC_WALLS.md`.
