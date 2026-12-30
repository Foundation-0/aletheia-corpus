# Law-4 Prior-Art Receipt: Bianconi GfE Vacuum Linear Stability

Date: 2026-12-29. Scope: read-only public literature check (arXiv API, InspireHEP, Semantic Scholar, arXiv HTML/abstract pages, web queries). No CAPTCHA bypass. No GPU, no Lean tooling.

## Verdict summary

| Claim | Law-4 status | Basis |
|---|---|---|
| Quadratic action `R + a R^2 + b Ric^2` has massless graviton plus massive spin-2 and massive scalar poles, given by Barnes-Rivers projectors; the massive spin-2 has opposite residue to the graviton | N0 (classical, 1964-1978) | Barnes 1965, Rivers 1964, Stelle 1977 and 1978 |
| Bianconi's unweighted three-block GfE vacuum action `(1,1,1)` about flat space yields `m_0^2 = 3/(5 beta)`, `m_2^2 = -6/(5 beta) = -2 m_0^2`, hence a tachyonic opposite-residue spin-2 pole for `beta > 0` and a tachyonic scalar for `beta < 0` | N2 (already published, independent of our work) | Pereira arXiv:2607.18518 (20 Jul 2026; Phys. Rev. D 114 (2026) 10, 104029, 6 Nov 2026), main text and Appendix E; confirmed by Gohar arXiv:2610.19106 (13 Oct 2026) |
| Nonnegative block weights force opposite signs of the scalar and spin-2 squared masses, so no nonnegative weighting of the GfE vacuum sectors removes the growing mode | N2 (already published in a different parametrization) | Pereira arXiv:2607.18518 Appendix E, Eqs. (E12), (E14), (E15), (E17): for `a_0, a_1 >= 0` and `beta > 0`, `m_0^2 > 0` and `m_2^2 < 0` for all internal weights; our external weights `(x,y,u)` give the same sign theorem with `a = x-u`, `b = y+4u`, `m_0^2 = c/(beta(3x+y+u))`, `m_2^2 = -2c/(beta(y+4u))` |
| Zero-shared-code exact-rational (`Fraction`) Fourier Hessian on the ten covariant metric components with gauge-invariant Barnes-Rivers `P_0, P_2` projectors, checked at four momenta and 100 basis pairs each | N1 (independent computational verification, no novelty claim on the physics) | Our `verify_flat_space_instability.py`, cross-checking Pereira's published coefficients |
| Bianconi 2408.14391 itself contains the flat-space linearized quadratic stability computation or spin-2 tachyon diagnosis | N2 (not in the paper) | Paper explicitly leaves the question open |
| Specific linkage in one study of the auxiliary-action Legendre repair `HX` vs `(H-I)X`, exact `Ric = lambda g` vacuum branch `Lambda(lambda)`, Kerr vacuum counterexample with `kappa_- != 0` and odd-order inner-root theorem, and the flat-space Barnes-Rivers instability | N1 (combinatorial presentation of established results plus our own derivations; no priority claim on the instability) | Cross-repo draft studies; each component individually is either classical or already reported |

Conservative Law-4 framing: the core theorem requested for a novelty check is **N2**. No public text from the three draft PRs may claim priority for the Bianconi three-block vacuum instability or the nonnegative-weight sign obstruction. Every public document must credit Stelle (1977, 1978) for the quadratic pole structure and Pereira (2026) for the GfE application, and present our verifier as an independent exact-rational confirmation.

## 1. Bianconi, Gravity from entropy (arXiv:2408.14391)

- URL: https://arxiv.org/abs/2408.14391 ; HTML v7: https://arxiv.org/html/2408.14391v7 ; journal: Phys. Rev. D 111, 066001 (published 3 March 2025; corrected 14 July 2025 and 19 March 2026); DOI https://doi.org/10.1103/PhysRevD.111.066001 ; submitted 26 August 2024.
- InspireHEP record: https://inspirehep.net/literature/2821787 .
- Check: the paper contains the entropic action, the G-field auxiliary formulation, the low-coupling Einstein-Hilbert limit `3 beta R`, and a discussion of the Ostrogradsky question. It does not compute the flat-space linearized quadratic Hessian, does not report spin-2 tachyon masses, and does not analyze Stelle poles. Its text states that the auxiliary-field theory "might be prone to Ostrogradsky instability" and that "A definitive answer to the stability question would follow from further analysis (for example a Hamiltonian analysis)".
- Status: N2 for the claim that the instability is already in Bianconi's paper. The paper leaves it open.

## 2. Subsequent literature citing 2408.14391

### 2.1 David S. Pereira, Vacuum Gravity from Entropy: Stability, Spectra, and Exact Waves

- URL: https://arxiv.org/abs/2607.18518 ; full text: https://ar5iv.labs.arxiv.org/html/2607.18518 ; submitted 20 July 2026; InspireHEP record https://inspirehep.net/literature/3182235 ; published Phys. Rev. D 114 (2026) 10, 104029, 6 November 2026; DOI https://doi.org/10.1103/lxlj-ppwh .
- Results already present: complete Minkowski Hessian of the GfE vacuum action equals that of `A R + B R_{mu nu} R^{mu nu}` with `A = 3 beta / ell_P^4`, `B = 5 beta^2 / (2 ell_P^4)`; spectrum `m_0^2 = 3/(5 beta)` and `m_2^2 = -6/(5 beta) = -2 m_0^2`; opposite-residue spin-2 branch giving a tachyonic spin-2 instability for `beta > 0`; linearized G-field check; Ricci-flat metrics solve local bulk equations through quadratic order; square-zero Ricci-flat pp-waves solve the exact analytic metric-only branch.
- Appendix E covers general scalar and one-form weights `a_0, a_1 >= 0`: `m_0^2 = (a_0+a_1+1)/(beta(3a_0^2+a_1^2+1))`, `m_2^2 = -2(a_0+a_1+1)/(beta(a_1^2+4))`, ratio `m_2^2/m_0^2 = -2(3a_0^2+a_1^2+1)/(a_1^2+4) < 0`, so the tachyonic spin-2 sign is not specific to equal weights. This is the same physical obstruction as our external-weight formula `a = x-u`, `b = y+4u`, `m_0^2 = c/(beta(3x+y+u))`, `m_2^2 = -2c/(beta(y+4u))`, obtained from a different parametrization (external weights outside the logarithms versus internal weights inside the logarithms, which square in the quadratic terms).
- Status: **N2**. This is direct prior art for the Bianconi three-block instability and its nonnegative-weight generalization.

### 2.2 Hussain Gohar, Gravity from generalized entropy

- URL: https://arxiv.org/abs/2610.19106 ; HTML: https://arxiv.org/html/2610.19106v1 ; submitted 13 October 2026; arXiv:2610.19106 [gr-qc].
- Confirms the linearized GfE spectrum contains a healthy scalar and a Planck-scale tachyonic spin-2 ghost, attributes the first finding to Pereira, and identifies conditions that remove the ghost (curvature entering only through its scalar trace, or entropy generator flat to quadratic order at the identity).
- Status: N2 (independent confirmation of Pereira).

### 2.3 Ginestra Bianconi, Lambda-Gravity from Entropy (arXiv:2610.34496)

- URL: https://arxiv.org/abs/2610.34496 ; submitted 25 October 2026; Phys. Lett. B 882, 141014 (2026); DOI https://doi.org/10.1016/j.physletb.2026.141014 .
- Check: generalizes GfE with a local volume constraint and a dynamical cosmological constant; states that in the weak-field linear approximation `Lambda_G` vanishes. No flat-space spin-2 tachyon or linearized pole analysis.
- Status: N2 (does not contain the result; relevant as a 2026 follow-up checked and excluded as prior art for the instability).

### 2.4 Other follow-ups checked

- Thattarampilly, Zheng and Kakkat, Spherically symmetric black holes in gravity from entropy and spontaneous emission, arXiv:2602.13694, Phys. Rev. D 113 (2026) 10, 104002; spherical backgrounds, not flat-space stability.
- Bianconi, Thermodynamics of the gravity from entropy theory, arXiv:2510.22545, Phys. Rev. D 114 (2026) 2, 024042; thermodynamics, not the Minkowski Hessian.
- Bianconi, Emergent gravity from entropy, arXiv:2611.40067 (29 November 2026); high-energy completion via geometry-field, not the flat-space quadratic Hessian.
- Semantic Scholar citation API for arXiv:2408.14391 (https://api.semanticscholar.org/graph/v1/paper/arXiv:2408.14391/citations?limit=50) returned 2026 follow-ups including 2611.40067, 2610.34496 and 2610.19106; InspireHEP and arXiv abstract pages supplied the Pereira record.

## 3. Classical quadratic-gravity baseline

- K. S. Stelle, Renormalization of Higher Derivative Quantum Gravity, Phys. Rev. D 16 (1977) 953-969, DOI https://doi.org/10.1103/PhysRevD.16.953 .
- K. S. Stelle, Classical Gravity with Higher Derivatives, Gen. Rel. Grav. 9 (1978) 353-371, DOI https://doi.org/10.1007/BF00760427 .
- K. J. Barnes, Lagrangian Theory for the Second-Rank Tensor Field, J. Math. Phys. 6 (1965) 788, DOI https://doi.org/10.1063/1.1704335 ; R. J. Rivers, Lagrangian theory for neutral massive spin-2 fields, Nuovo Cim. 34 (1964) 386-403, DOI https://doi.org/10.1007/BF02734585 .
- Salvio, Quadratic Gravity, Front. in Phys. 6 (2018) 77, arXiv:1804.09944, DOI https://doi.org/10.3389/fphy.2018.00077 (modern review of the same pole structure).
- Status: N0. The `P_0, P_2` spin decomposition and the opposite-residue massive spin-2 pole in `R + a R^2 + b Ric^2` are classical. The GfE-specific contribution is the coefficient locking produced by the nonnegative-weight trace-log expansion, which is already published by Pereira.

## 4. Exact statement of what is new and what is not

Not new (N2): the three-block Bianconi flat-space instability with `m_0^2 = 3/(5 beta)` and `m_2^2 = -6/(5 beta)`, the nonnegative-weight sign obstruction, and the classical quadratic pole structure (N0).

Independent but not a priority claim (N1): a standalone exact-rational Python verifier built with zero shared code from the internal analysis, using all ten covariant metric components, exact `Fraction` arithmetic, gauge-invariant Barnes-Rivers projectors at four momenta, and direct harmonic-gauge amplitude extraction. Its role is to confirm published coefficients and to supply a reusable check for the companion obstructions (auxiliary-action repair, exact vacuum branch, Kerr counterexample, odd-order inner root, finite-resolution identities).

## 5. Consequences for the three draft PRs

All public READMEs, reports and PR bodies must state plainly that the Bianconi three-block vacuum instability was first derived by Pereira (2026) and that the quadratic pole analysis is classical Stelle (1977, 1978), with Gohar (2026) as a further confirmation. The draft PRs are collaborative expositions and independent exact-arithmetic verifications, not priority claims. The repaired auxiliary action, exact vacuum branch, Kerr counterexample, odd-order inner-root theorem and finite-resolution peels are presented as results within this study, without claiming literature priority for the instability.
