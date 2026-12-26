# Independent review

This internal review was done by a separate Claude agent on 28 November 2026. There is no external referee. The shared Lean package does not cover this result. The external Lean proofs listed on the [result page](README.md) are recorded separately.

**Source.** [Bull. Aust. Math. Soc. 100 (2019), Question 1.3](https://doi.org/10.1017/S0004972718001636) was checked in the journal PDF; arXiv:1805.02601v3 leaves the question unnumbered. The question asks: "Does such a principle exist on more general compact manifolds? Are there examples of other geometries where such a bound can be established?" Hyperbolic surfaces and groups are named as candidates. The first sentence is answered negatively on every closed orientable hyperbolic surface. Qualitative attainment holds on flat manifolds, bi-invariant Lie groups, and symmetric/Besse products. Length bounds are established only on flat tori. This is not a classification.

**Checked.**
- **Hyperbolic surfaces.** h vanishes exactly on a lamination support of area zero, and no closed geodesic lies inside it. So every closed average lies in (−a, a). Sigmund's density result, and Thurston's density result in the simple version, give averages tending to a. Only finitely many closed geodesics lie below any length, so the supremum a is not attained.
- **Fourier lemma, flat covers, maximal-torus reduction and products.** Correct.
- **Torus length results.** Correct.
- **Negative-curvature closing argument.** Sound in outline. The Hölder regularity of the roof integral is sketched.

HYPERBOLIC.md line 25 should cite Bonahon's correspondence between currents and invariant measures.

**Prior work.** A bounded search found no earlier answer. It covered arXiv, the three citing works, hexagonmath, DataCite, GitHub and the web. The mechanism is standard ergodic optimization (Morris, Jenkinson, and Bressaud–Quas for rates) and should be cited.

**Not checked.** The cited theorems were not re-derived. The real-analytic hyperbolic case remains open.

**Verdict.** Pass, with minor citation and wording fixes.
