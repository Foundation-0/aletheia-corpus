# Cluster 3 receipt

**Pilot #3.** The simple-caustic lemma holds for three tangent reversals and strictly monotone line angles on each arc with total unsigned variation $\pi$ excluding reversals.
For every nondegenerate triangle, $M$ is a strictly convex disk. Its charge boundary has three ordinary cusps, no regular inflections and no self-intersections. The sharp equilibrium maximum is four.
Isosceles boxes isolate all three contacts at 259 rational heights and $\sqrt3$. The pitch height is $2y_*$. Both tails are certified uniformly for $0\le l\le10^{-13}$.
The reflected pair tends in $(u^2,v)$ to $(49/1536,5/12)$ for $l=h^2\to0$ and $(13/153,\sqrt{98/153})$ for $l=1/h\to0$.

**Bridge #3.** For $(E,F)=(e_2,e_3)$, $\det(3S-I)=27F-9E+2$. The singular segment has $F=(9E-2)/27$ and $2/9\le E\le1/3$.
For $0\le E\le1/3$ and $r=\sqrt{1-3E}$, the sharp bounds are $\max(0,1-3r^2-2r^3)\le27F\le1-3r^2+2r^3$.
Regular tetrahedron $(1,1,1,q)$ gives **5 / 1 / 3** for $0<q<1$, $q=1$, $q>1$. The sole transition has zero Hessian at one quarter of the altitude.
Five-charge mirror covers prove **24 / 24 / 18** for ABK and $q=541/131072$ at $h=1/\sqrt{32}$, then equal strengths at $h=28/25$. All exceed 16. No global maximum follows.

**T4.** The three-site moment identity forces strict curvature, negative reduced quartic at contact and strict turning. Degree fixes the cusp count. In space the Gram identities fix the spectrum and branch monotonicity fixes the tetrahedral count.
**Next PRs.** `Foundation-0/point-charges` for proofs and interval certificates, `Foundation-0/continuum` for the trace-one Gram determinant and discriminant in Lean.

R4 passed in all three modes with identical bytes, zero bare assertions and eight negative controls rejected per run.
- `SOP27_WHY_PEEL_MAXWELL_CONTINUUM.md` SHA-256 `37345b93d41dd78f6bc36ea48b273bbd5c8b8b1614e1c81d5c13c02e77994a83`
- `verify_cluster3_maxwell_continuum.py` SHA-256 `9d126ed7513c45672ecd9d916ae03dc5848e7b140b4cf467b1aad1f6022c774d`
- R4 stdout, all three modes SHA-256 `eca17849a63c4c3fd4ed405bbbc4dc9128a21d9dd1d5c6c8d8e3e2a598c38f2d`
