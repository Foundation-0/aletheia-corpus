# Outreach Email Draft (`apros`) — Sean Moran & Francesco Cordella

- **To:** Sean Moran (`sean.j.moran@gmail.com`), Francesco Cordella (`francesco.cordella@enea.it`)
- **Subject:** Exact resolutions & tightenings on arXiv:2612.22234 (Open Q1/Q3/Q5, Lemma 6.1, flat tetrahedra)

---

Sean, Francesco,

We read your joint preprint on positive Riesz charges (`arXiv:2612.22234`) alongside Francesco's earlier Zenodo note (`doi:10.5281/zenodo.25067638`), where you cited our earlier `fdn0.org/research/maxwell-charges/` page on three-charge injectivity. That page was preliminary numerical evidence; seeing your simplex formulation pushed us to work out the algebraic side properly, and we ended up settling or tightening several items tied directly to your §6 and §10 open questions:

1. **Open Question 1 and a sharper Lemma 6.1.** Proof 1 implies both Lemma 6.1 and Theorem 1.2 directly via an exact positive sum-of-squares decomposition. In the process, Lemma 6.1 tightens from $\min(1+r, 2-r)\mathbb{E}[y^2]$ to $(\log(-M''))'' > (1+r)\mathbb{E}[y^2]$ across the entire interval $r \in (0,1)$, strictly improving the bound for every $r > 1/2$ (up to a factor of $2$ as $r \to 1^-$), with a sharp two-point witness $P=(p,1-p)$, $y=(-p,1-p)$ attaining the constant $1+r$ in the limit.

2. **Open Question 3 (planar non-uniqueness for all $\alpha > 0$ and the fiber quotient).** Dropping affine independence breaks planar uniqueness for every $\alpha > 0$, not just near extreme geometries: on a rhombus or square $(\pm 1,0), (0,\pm h)$ with $d = 1+\alpha > 1$, weights $w = (1+y^2)^d$ and $q = 2y/[(h-y)^{1-2d} - (h+y)^{1-2d}]$ give two strict minima at $(0,\pm y)$ for every $d > 1$ and $h > 0$ by strict convexity of $t^{-2d}$ (for Coulomb on the square at $h=1, y=5/12$: $w = 2197/1728$, $q = 14161/41472$). On each fiber $\pi^{-1}(p)$, $H = G^{1/r}$ is strictly concave while $J$ is affine, so $\sup_{\text{fiber}} F$ remains smooth and preserves the physical Hessian inertia (keeping both strict wells, whereas the full quotient has saddles, e.g. $-32/3$ on the square); $\inf_{\text{fiber}} F$ develops endpoint creases ($|t|^r$ for equal weights) and separate strict double wells at $(-1/3,0)$ and $(0,-1/3)$ for Coulomb weights $(1,4,1,4)$.

3. **Open Question 5 (incenter clearance and equilateral charge caustic).** At the incenter $I$ of any triangle, Heron's identity forces $S(I) = \frac{1}{2}I_2$, leaving a universal caustic clearance of $\frac{\alpha^2}{4(\alpha+1)^2} > 0$ independent of triangle shape (which also ties into our earlier incenter notes in `Foundation-0/point-charges`, along with the exact isosceles relation $y_h = (2d-1)y_*$). On the equilateral triangle, the physical critical curve is a single smooth oval with zero cusps, while the projective charge image has exactly three ordinary semicubical cusps at $s = (\sqrt{d^2+6d-3}-d-1)/2$, with a strictly positive cubic polynomial remainder $P\,d(3d-1)[3+d(1-z)]/H > 0$ excluding any additional cusps algebraically.

4. **Flat Coulomb tetrahedra ($N=4$ in $\mathbb{R}^3$).** Normalising positive $u \in \mathbb{R}^4_+$ with an orthonormal basis $B$ for $u^\perp$ and setting $X_i = u_i B_i / (1-u_i^2)$, $q_i = u_i^3 / \sqrt{1-u_i^2}$ forces a flat harmonic equilibrium ($S = \frac{1}{3}I_3$). Outward-rounded contraction boxes ($10^{-32}$ cubes on a $10^{-85}$ grid) certify three accompanying nondegenerate equilibria (`4` total across 111 of 121 sampled configurations), and all `693/693` pairs strictly satisfy your Eq. (5.13) margin.

The general non-equilateral triangle cusp count and a global upper bound on equilibria for flat tetrahedra remain open on our side.

Everything — proofs, exact-rational Python verifiers (zero external dependencies), certificates, and replay instructions — is public here:
- `https://github.com/Foundation-0/math0/pull/134` (`studies/riesz-simplex-open-questions`, commit `8f31f647`)
- `https://github.com/Foundation-0/math0/tree/studies/riesz-simplex-open-questions/studies/riesz-simplex-open-questions`
- `https://github.com/Foundation-0/point-charges`

If any of these tightenings, counterexamples, or exact checks are useful for a v2 revision of `arXiv:2612.22234`, feel free to use or cite them — and let us know if you would like to compare notes on the remaining open pieces.

Best,
Ahraz Arifuddin
Foundation-0
