# Prior art for the triangle caustic, and Cordella's Lonely Runner repository

**Date:** 2026-12-16. Read-only inspection. Nothing was written to any external repository. Every temporary download was deleted after reading.

## 1. Verdict

At Coulomb (α = 1) our triangle result is already proved, twice. Kintali's preprint of 1 August 2026 proves it analytically, and Besevic's v2 of 10 December 2026 proves it with computer assistance. Both must be cited in math0#134 and in the Moran–Cordella email before anything else goes out.

What stays ours:
* the extension to every exponent α > 0;
* a closed-form orientation identity that replaces Kintali's degree-11 polynomial;
* the incentre as the unique zero of Z;
* the convex four-site counterexample (T1);
* the regular simplex in every dimension (T3).

## 2. What each source proves

| Source | Exponent | Charges and sites | Proved | Method |
|---|---|---|---|---|
| [Kintali, *A Sharp Maxwell Bound for Three Point Charges*](https://shivakintali.github.io/papers/Maxwell3.pdf), dated 1 August 2026 (PDF built 9 August) | α = 1 only, in R³ | any nonzero real charges, three sites | at most 4 critical points whenever the set is finite; at most 2 if collinear; at most 3 if Σqᵢ = 0. The shape function Ξ = Σ λᵢ e^{2iαᵢ} is **our Z**, and the minimum region is {\|Ξ\| < 1/3}, which is four elliptic discs. Jac Ξ < 0 via an exact identity (3.3), winding −1 on each fold circle, a fourth-order fold/cusp classification, **exactly three ordinary cusps** on each fold circle by a projective-degree count, and Jordan caustics via anti-periodic support envelopes | analytic, with resultant and positivity certificates for some polynomial steps |
| [Besevic v2, hexagon:2612.01132v2](https://hexagonmath.org/pdf/2612.01132v2), 10 December 2026, with the companion repository [ivan-fr/maxwell-three-charges-proof](https://github.com/ivan-fr/maxwell-three-charges-proof) | α = 1 only, in R³ | three positive charges | at most 4 equilibria; strata counts 2, 3, 2, 4; the fold set is one smooth closed curve; the log-charge caustic is an embedded concave deltoid with three A₃ cusps; det H₂D < 0 in vertex-exterior sectors for mixed signs | Lean proves only polynomial identities and integer arithmetic. The topology rests on C99 and Arb interval certification over 31.5 million boxes of blown-up triangle moduli. Kintali is credited as the earlier analytic proof |

The repository has one branch (`main` at `cfc01e4`), no pull requests, no issues and no `sorry`. It never mentions Riesz exponents, the incentre, convex quadrilaterals or simplices. It does not cite Moran–Cordella.

**Two exact coincidences with our formulas**

* **Besevic Theorem 3.1** is our Hessian determinant at d = 3/2. Our formula is det H/(ακ)² = 4d² A² μ₁μ₂μ₃ J/(R₁R₂R₃) − (2d − 1). Their J (the H_circ of their identity (6)) is our J = Σ μᵢRᵢ, the power of the point with respect to the circumcircle. Their criterion Σ λⱼλₖ sin²αᵢ > 2/9 rewrites as 9A²μ₁μ₂μ₃J/(R₁R₂R₃) > 2, which is ours with 4d² = 9 and 2d − 1 = 2. So the Coulomb case of our determinant identity is N0.
* **Kintali's fold equation** |Ξ| = 1/3 is our |Z| = r at r = α/(α+2) = 1/3. His Jac Ξ < 0 is the statement we derive from |b| < |c|.

## 3. Line-by-line status of our results

| Our claim (math0#134 and the open strike) | Status | Reason |
|---|---|---|
| T2 at α = 1: one smooth oval, zero physical cusps, three ordinary image cusps, embedded image | **N0** | Kintali (analytic) and Besevic (computer-assisted) |
| T2 for every α > 0 | **N1, modest** | Regularity of every level \|Z\| = r follows at once from Jac Z ≠ 0, so given Kintali's identity it is close to a corollary. The cusp count for general r needs the sign M⁽⁴⁾ < 0 of the power mean for every r ∈ (0, 1), and neither paper has it. |
| Orientation identity [e₁, e₂, e₃] = −4[v₁,v₂][v₂,v₃][v₃,v₁]/(R₁R₂R₃), giving \|b\| < \|c\| | **N1, proof simplification** | Same conclusion as Kintali's (3.3), in one line instead of a degree-11 polynomial V |
| Determinant formula for general d | **N0 at d = 3/2**, N1 extension otherwise | Besevic Theorem 3.1 |
| Unique zero of Z is the incentre (contact-normal identity); levels are nested ovals around it | **N1** | Neither paper mentions it. Kintali's localisation lemma uses the circumcentre, not the incentre. |
| Uniqueness of the PSD equilibrium | **N0** | Moran–Cordella Theorem 1.1, already cited; Besevic Theorem 1.1(i) at Coulomb |
| T1: four convex sites with three strict minima, M₂^convex(4) ≥ 3 | **N1, untouched** | Kintali and Arathoon–Ball–Kvalheim give counterexamples to Maxwell's total count in R³ (11 > 9 for four charges, 24 > 16 for five). That is a different question from strict minima of the planar Riesz energy, but the email should say so. |
| T3: regular simplex, centre a minimum iff α > D − 2, every face ray classified | **N1, untouched** | Not in either source |

One caveat. A web search lists 2612.22234 under the title "A sharp four-equilibrium bound for three positive Riesz charges and uniqueness of the minimum on a simplex". That suggests Moran and Cordella already have the four-equilibrium bound for all Riesz exponents. Our T2 should therefore be framed as the caustic geometry at every exponent, not as a counting result.

## 4. What to change before anything is sent

* **math0#134 (T2 section and the classification table).** Cite Kintali (1 August 2026) and Besevic v2 (hexagon:2612.01132v2, Zenodo 10.5281/zenodo.25069237). Change the T2 tag from "N1 for every triangle and positive exponent" to "N0 at α = 1 (Kintali; Besevic); N1 for α ≠ 1 and for the incentre". Add one sentence saying our Z is Kintali's Ξ and our determinant identity at d = 3/2 is Besevic's Theorem 3.1.
* **The Moran–Cordella email.** The current bold sentence says the result holds "for every nondegenerate triangle and every α > 0" without credit. A version in the draft's voice:

  > **For every nondegenerate triangle the physical critical curve is one smooth oval, and its projective charge image has exactly three ordinary cusps.** At Coulomb this is already in Kintali's August preprint, by hand, and in Besevic's interval-certified proof from last week; our Z is Kintali's Ξ. What carries over to every α is the part I found most interesting: the anti-conformality at the incentre extends to a one-line orientation identity across the interior, and the fourth derivative of the power mean in your chord argument gives every contact the same sign, so the winding count goes through for all exponents.

Neither change has been made. Both need your approval, because one edits an open public PR and the other is your email.

## 5. Cordella's `lonelyrunner-spectrum`

**The org.** `FrankTheRopeOrg` has three public repositories:
* `Astrolinguistic-Experimental`, a lexicon-reconstruction protocol, not mathematics;
* `rizzo-pii`, a fork of a PII anonymisation tool;
* `lonelyrunner-spectrum`.

The commits, `CITATION.cff` and `.zenodo.json` identify Francesco Cordella (ENEA Frascati, ORCID 0000-0003-0731-5622). GitHub shows no link to Moran. The connection is only through 2612.22234.

**The repository.** One branch, `main` at `59521b1`, dated 5 September 2026. It has no pull requests or issues, three releases (v1.0.0 to v1.0.2) and Zenodo DOI 10.5281/zenodo.22252166. The contents are Python, a C/OpenMP kernel, a README and an output log. There is no Lean or LaTeX. It is the code for arXiv:2609.03444, *Odd denominators in the Lonely Runner spectrum for six speeds*.

**The operator.** For n distinct positive integer speeds v, ML(v) = max_t min_i ‖t vᵢ‖, where ‖·‖ is distance to ℤ. The spectrum is {ML(v)} ∩ (0, 1/n).

**The main claim.** For n = 6, all but finitely many tuples with ML < 1/6 have ML = (P−1)/(6P) with P ≡ ±1 (mod 6), so the denominator is odd. The argument:
* exactly three critical two-dimensional subtori with defect 1/3, built on the tight quintuples (1,2,3,4,5) and (1,3,4,5,9);
* an exact one-fast-runner analysis up to c = 30,000;
* a Jain–Kravitz analysis of the third subtorus;
* exhaustive searches for n = 4..8.

The paper's one open question is Question 6.6, whose value was corrected in v2.

**Independent exact checks** (my own rational arithmetic; none of the repository's code was run):
* ML(1,2,3,4,5) = ML(1,3,4,5,9) = 1/6, and ML(1,2,3,4) = ML(1,3,4,7) = 1/5. PASS.
* Within the third subtorus, all 948 tuples with ML < 1/6 in the tested window have the claimed form: 849 with k = 1 and 99 with k = 3. PASS.
* The pre-jump family b·V ∪ {c} with b = 2..4 and c ≤ 60 has no value below 1/6. PASS.
* One small mismatch. ML(1,3,4,5,6,9) = 2/13, not the family value 1/7. That still satisfies the main theorem (k = 1, P = 13 ≡ 1 mod 6), but the fast-runner kernel counts it under a label that reads "k ≠ 1". This is a mislabelled counter, not a mathematical error. It could be mentioned gently if we ever write to him about this repository.

**Interposition.** The portfolio ingest hit 1 of 7 pillars, and only through the word "covering". It returned no ready operator, so the Turn-0 guard stands.

**Bridges.** I looked for a real exact-operator bridge to our tools and found one formal identity, but no transfer:
* ML(v) = lim_{α→∞} (min_t U_α(t))^{−1/α}, where U_α(t) = Σᵢ Σ_{k∈ℤ} (vᵢ |t − k/vᵢ|)^{−α} is a weighted periodic Riesz chain on the circle.
* So the Lonely Runner gap is the tropical limit of a minimum-energy problem. It is the one-dimensional, periodic version of the multiplicatively weighted nearest-site limit that produced our three-minimum family in T1 §1.3.
* The optimality condition in that limit, zero in the convex hull of the active gradients, becomes "the active runners at an optimal time include both slope signs". For (1,2,3,4,5) at t = 1/6 these are runners 1 and 5. That condition is classical, so the bridge is N0. It gives no new bound.
* The quotient-LP machinery needs a distance-distribution or orbit-quotient structure that this max–min problem lacks. The incentre-lattice tools address Chebyshev centres of simplices, whereas ML is the Chebyshev radius of a one-dimensional arrangement, where everything is already a finite rational candidate check.

I would not pursue a strike here. The honest point of contact with Cordella is the Riesz work.

## Limits

* I read Kintali's abstract, Theorem 1, the notation table, §3.3 and the headings of §§4–8, not every proof.
* I read Besevic v2 in full.
* I did not open 2612.22234 again for this check.
* The Lonely Runner checks cover only the stated finite windows.
