# Outreach Email Draft (`apros`) — Sean Moran & Francesco Cordella (Updated with Full Exact Generalisations)

- **To:** Sean Moran (`sean.j.moran@gmail.com`), Francesco Cordella (`francesco.cordella@enea.it`)
- **Subject:** Exact resolutions & generalisations on arXiv:2612.22234 (Open Q1/Q3/Q5, $(-1/3)$-convexity, $N=5\to 5$ minima, 4D 10-companion flat simplex)

---

Sean, Francesco,

We read your joint preprint on positive Riesz charges (`arXiv:2612.22234`) alongside Francesco's earlier Zenodo note (`doi:10.5281/zenodo.25067638`), where you cited our earlier `fdn0.org/research/maxwell-charges/` page on three-charge injectivity. That page was preliminary numerical evidence; seeing your simplex formulation pushed us to work out the algebraic structure properly, and we ended up settling or extending several pieces tied directly to your §6 and §10 open questions:

1. **Open Question 1, sharper Lemma 6.1, and universal $(-1/3)$-convexity on $r \in (-1, 3/2)$.** Proof 1 implies Lemma 6.1 and Theorem 1.2 directly via an exact positive sum-of-squares decomposition, tightening Lemma 6.1 from $\min(1+r, 2-r)\mathbb{E}[y^2]$ to $(\log(-M''))'' > (1+r)\mathbb{E}[y^2]$ for all $r \in (0,1)$ (up to $2\times$ sharper as $r \to 1^-$, with a sharp two-point witness). Pushing the identity further shows why the $r=1/2$ split was artificial: a single three-term exact SOS gives universal exponent $\beta^*(r) \equiv 1/3$ — exact $(-1/3)$-convexity of $|M_r''|$ across the whole range $r \in (-1, 3/2)$, covering attractive Riesz potentials ($-1 < r < 0$), the logarithmic mean ($r = 0$), repulsive Riesz ($0 < r < 1$), and convex $L_r$ norms ($1 < r < 3/2$) — while separating Proof 1 and Proof 2 in both directions.

2. **Open Question 3 (planar non-uniqueness for all $\alpha > 0$, fiber quotients, and $N=5$ beating $N-1$).** Dropping affine independence breaks planar uniqueness for every $\alpha > 0$: on a rhombus/square $(\pm 1,0),(0,\pm h)$ with $d=1+\alpha>1$, exact weights $w=(1+y^2)^d$ and $q=2y/[(h-y)^{1-2d}-(h+y)^{1-2d}]$ yield two strict minima at $(0,\pm y)$ for every $\alpha>0, h>0$ (e.g. Coulomb square at $h=1, y=5/12$: $w=2197/1728, q=14161/41472$). On fibers $\pi^{-1}(p)$, $\sup_{\text{fiber}} F$ stays smooth and preserves physical Hessian inertia (retaining both strict wells, while full $F$ has saddles such as $-32/3$ on the square), whereas $\inf_{\text{fiber}} F$ develops Carathéodory creases and its own double wells. Going one step further via isotropic cubic-jet splitting, pure exact-rational Krawczyk certification proves that **$N = 5$ planar Coulomb charges ($\alpha = 1$) admit $5$ strict minima** ($M_2(5) \ge 5 > N-1$, refuting any $N-1$ planar minimum bound; triangle+centre gives $3$ minima for all $\alpha>0$, tetrahedron+centre gives $4$ in 3D, and $N=7$ reaches $9$).

3. **Open Question 5 (Anti-Conformal Incenter Theorem, universal $\alpha \to 0^+$ deltoid, equilateral 3-cusp proof, and a distinct 3D isotropic centre).** At any triangle's incenter $I$, Heron's identity forces $S(I) = \frac{1}{2}I_2$, leaving universal caustic clearance $\frac{\alpha^2}{4(\alpha+1)^2} > 0$. More strongly, the contact-normal identity forces $\partial_p S_{\mathrm{aniso}}(I) = 0$, $\partial_{\bar p} S_{\mathrm{aniso}}(I) = -\Omega/r_{\mathrm{in}}$, and $\det DS_I = -1/r_{\mathrm{in}}^2$ for every triangle, proving the exact 3-cusped deltoid caustic for every triangle in the $\alpha \to 0^+$ limit; on the equilateral triangle, a strictly positive cubic polynomial remainder $P\,d(3d-1)[3+d(1-z)]/H > 0$ proves 0 physical cusps and exactly 3 ordinary charge-image cusps for all $\alpha > 0$. In $D \ge 3$, isotropy has codimension $(D-2)(D+1)/2$, forcing a super-harmonic no-minimum gap $\alpha_{\mathrm{crit}} > (D-2)/2$ on generic simplices and yielding a distinct 3D isotropic centre that does not coincide with the incenter ($\lambda_0 = (\sqrt{13}-3)/2$ vs $\sqrt{3}/(3+\sqrt{3})$).

4. **Flat Coulomb tetrahedra ($D=3$) and the 4D 10-companion regular 4-simplex.** Our orthonormal-basis construction ($X_i = u_i B_i/(1-u_i^2)$, $q_i = u_i^3/\sqrt{1-u_i^2}$) forces a flat harmonic equilibrium ($S = \frac{1}{3}I_3$); resolving the $D_{2d}$ cubic-jet wall at 50 digits shows all 120 non-regular sampled flat tetrahedra carry 3 accompanying nondegenerate equilibria (`4` total, `693/693` pairs strictly satisfying Eq. (5.13)). Extending to $D=4$ ($N=5, \alpha=1$), the regular 4-simplex jumps from 3 to **10 exact edge-midpoint companions** ($9t^3-6t^2+13t-3=0$, index $-1$), forcing flat origin index $+6$ ($+6 - 10 = -4$).

Open on our side: the all-$\alpha$ cusp count for general non-equilateral triangles, convex-quadrilateral planar minimum upper bound ($\le 2$), and a global flat-tetrahedron equilibrium ceiling.

All proofs, standalone exact-rational Python verifiers, certificates, and replay commands are public here:
- `https://github.com/Foundation-0/math0/pull/134` (`studies/riesz-simplex-open-questions`)
- `https://github.com/Foundation-0/math0/tree/studies/riesz-simplex-open-questions/studies/riesz-simplex-open-questions`
- `https://github.com/Foundation-0/point-charges`

If any of these sharpenings, counterexamples, or exact checks are helpful for a v2 revision of `arXiv:2612.22234`, feel free to use or cite them — and let us know if you'd like to compare notes on the remaining open questions.

Best,
Ahraz Arifuddin
Foundation-0
