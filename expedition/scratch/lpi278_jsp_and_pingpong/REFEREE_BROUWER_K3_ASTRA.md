**VERDICT: `FAIL`**

The standalone package has a false asymptotic claim, an incomplete proof of Theorem 10, and a missing mandatory verification artifact. The main sharp-hub inequality itself is sound.

### Sharp Hub Lemma & `l = 2` Limit Rigor Check

- **Theorem 12 passes.** The residual norm, compression comparison, fractional Ky Fan bound and scalar optimization are correct for \(D\ge1,\ 1\le k\le n-1,\ a>\nu_k\).
- **Corollary 12a passes.** Both error terms are justified for \(e(R)\le m,\ D\ge m+2\). For \(D\le m+1\), the simplified denominator is unusable. The verifier respects this guard.
- **Bounded boundary alone does not imply \(O(D^{-2})\).** The missing condition is uniform spectral separation, or a sufficient substitute such as fixed \(m\).
- **Counterexample.** Take adjacent \(u,v\), sharing \(D-2\) independent neighbours, each with one private pendant, and add a disjoint \(K_{D+1}\).
- At \(u\), \(\kappa=1,\ Q=2,\ \nu_k=D+1\) for \(k=1,2,3\) and \(D\ge3\). Hence \(a-\nu_k=1/[D(D+1)]\), and the second error term equals **2**.
- Moreover, the antisymmetric mode satisfies \(\lambda=D+1+1/(\lambda-1)\). Consequently \(\Phi_{k-1}-\mathrm{gap}_k\ge\lambda-D-1=\Theta(D^{-1})\). The stronger rate genuinely fails.
- **Theorem 10 remains unproved within this package.** The referenced `PINGPONG_R1_PEER1.md` is absent. The multi-hub peeling inequality and its application to all excluded parameter ranges are missing.
- The exact surviving boxes reproduce **14 triples, minimum \(47/64\)** and **165 degree triples, 3,230 tuples, minimum \(29/32\)**. These establish the surviving cases only.
- Corollary 10a's support reduction is valid because complete-hub splitness depends only on which vertices have \(\Delta=0\). Its split-\(H\) branch inherits Theorem 10's proof gap. The same applies to dependent claims in 10b and 12b.

### Exact Lean Scope

- Independently compiled successfully under Lean **4.36.0 and 4.37.1**. All 41 axiom reports use subsets of `propext`, `Classical.choice`, `Quot.sound`.
- No `sorry`, custom axioms, `native_decide`, or inherently contradictory hypotheses found.
- **R1:** five gap bookkeeping identities, eleven cubic/determinant/sign identities and inequalities, abstract `Profile` induction, integer-gap and sharpness arithmetic, two star identities.
- **P1:** SOS identity, denominator-cleared \(t=2/3\) inequalities, square nonnegativity, peeling quadratic, regular identity and three integer comparisons, pentagon identity, three limit-polynomial evaluations.
- **R2:** `sharp_hub_shift`, `sharp_hub_error`, `hub_scalar`, `star_rayleigh`, `descent_step`.
- No graph representation, spectral theorem, root-existence proof, finite enumeration certificate, compactness argument, or actual hub/deletion spectral inequality is formalized. `gap_is_least_root` assumes an integer sum identity and establishes no root ordering.

### Concrete Issues / Tightening Required

**P0 — Publication blockers**
1. Correct the bounded-boundary rate claim using the counterexample above.
2. Supply the complete Theorem 10 reduction. In particular, cover \(b=0,c=1\), alternative diagonal supports, and the zero-leaf cases. The strict \(\lambda_1<a+c+2\) assertion fails at \(a=b=0,c=2,\Delta=e_v\), where \(\lambda_1=4\).
3. All three advertised Python commands **exit 1** at line 267 because `work/cert_k3_exact.txt` is missing. Running every other section independently produced **315,512** successful checks. The advertised 315,638-check receipt is unreproducible.

**P1 — Proof and certification scope**
4. Section 8's \(n\le10\) certificate cannot be audited here. Python independently exhausts \(n\le6\), plus exact descent at \(N=7,k=2,3\). Even with the log, `sec_cert` ignores `checked_pairs`, permits overwritten records and incompletely checks index coverage.
5. Theorem 13's averaging argument passes. Explicitly restrict \(k\le n-1\), or zero-pad spectra during descent as Python does. The \(N=11\ldots16\) runs remain floating-point evidence.
6. Theorem 11b omits the spider calculation. The conclusion follows immediately from [HMT's stronger tree bound](https://www.sciencedirect.com/science/article/pii/S0024379509001712), giving \(\mathrm{gap}_k\ge(k-1)(k-2)/2\) for \(k\ge3\). HMT also supplies the required general \(k=2\) inequality.

**P2 — Precision**
7. Sections 1–7, the SOS floor, fourth-degree cutoff \(<39\), and regular bound survive review, including disconnected graphs and isolates. No unjustified compactness limit interchange found. Replace potentially nonexistent finite minima in Sections 7 and 10 with an attainment dichotomy.
8. Python contains no silent floats or bare assertions. The 579 hub tests compare lower-left against upper-right enclosures, establishing nonviolation only. The witness interval-overlap and slightly relaxed rate tests likewise do not independently prove exact equality or the stated rate.

**Bottom line:** \(c_3\le2-\sqrt2\) survives. Neither \(c_3>0\) nor equality is established by this package.
