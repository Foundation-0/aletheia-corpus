# Tusi / Karaji / Samaw'al / Khayyam — Phase-1 operator portal

Phase-1 only. No Lean, no PR text. Certificates are `int` / `fractions.Fraction` in `probes/tusi_discriminant_shift.py` (`python3 -I -B`, `TUSI_KARAJI_PROBE_PASS`).

RAG already has the treatises (`heritage:03_mathematics/sharaf_al_din_al_tusi_d609h/al_muadilat_al_jabr_wa_al_handasa`, `abu_bakr_al_karaji_d410h/al_fakhri_fi_al_jabr_wa_al_muqabala`, `ghiyath_al_din_omar_khayyam_439_515h/al_jabr_wa_al_muqabala`) and the lumped node `tradition:T1_islamicate_golden_age`. Standalone retellings of those texts are `N0`. What follows is the identity, the collision, and the refusal.

Sharaf al-Din al-Tusi (d. 1213) is not Nasir al-Din al-Tusi. The couple on \(S^2\) belongs to the other portal.

## 1. Sharaf al-Din al-Tusi — shift table and cubic maximum

Text: *al-Muʿādalāt* (Rashed, *Œuvres mathématiques*, 1986). Five cubic species are brought to a positive \(c\) equal to a cubic whose leading term is \(-x^3\). The normalized model used here is

\[
a x^2 - x^3 = c, \qquad a>0,\ c>0,
\]

equivalently \(x^3 + c = a x^2\).

Hogendijk (*Historia Mathematica* 16 (1989) 69–85) reads the maximum proof as a comparison of volumes from Euclid, *Elements* II, and reads the numerical procedure as a geometric argument for approximating the smallest positive root of that one equation. Rashed reads the same pages as a derivative and as a Ruffini–Horner table. The probe certifies the polynomial identity both readings share. It does not award the derivative.

**Jadwal.** Coefficients of \(f(x_0+h)\), low degree in \(h\) first, by repeated synthetic division. The slot of \(h^1\) equals the power-rule polynomial evaluated at \(x_0\) (checked on a degree-5 sample at four rational points). Setting that slot to zero is an algebraic equation.

**Identity.** At \(x_0 = 2a/3\),

\[
a(x_0+u)^2 - (x_0+u)^3 = \frac{4a^3}{27} - a\, u^2 - u^3.
\]

Checked for \(a \in \{3,\ 6,\ 1/2,\ 5/7\}\): value \(4a^3/27\), linear slot \(0\), quadratic slot \(-a \neq 0\), cubic slot \(-1\). After \(X=x/a\) the inequality \(c \le 4a^3/27\) is \(c/a^3 \le 4/27\).

**Root count** at \(a=3\) (Sturm chain on the monic \(x^3-3x^2+c\), distinct roots):

| \(c\) | distinct positive roots |
| --- | --- |
| \(1\) | \(2\) |
| \(4\) | \(1\) (gcd with the linear slot is \(x-2\); factorization \((x-2)^2(x+1)\)) |
| \(5\) | \(0\) |

**Digit table.** Radix 10. On \(x^2-2\) over \((1,2)\), eight digits give

\[
\frac{35355339}{25000000} < \sqrt{2} < \frac{141421357}{100000000},
\]

width \(10^{-8}\), Horner remainder \(-4195079/625000000000000\), and both endpoint squares sit on opposite sides of \(2\). The two positive roots of \(x^3-3x^2+1\) lie in \((0,1)\) and \((2,3)\); each refines to width \(10^{-6}\) with opposite endpoint signs and Sturm count \(1\).

The general sexagesimal a-priori error budget is al-Kashi, *al-Muḥīṭiyya* (1427), not this text. The table above is the shift recurrence on al-Tusi's cubic and on one quadratic. It is not a claim that *al-Muʿādalāt* states Horner's method for arbitrary degree.

### Collision A — real chamber, Lee–Yang, Bernstein hull, \(\mathrm{Pal}_n^G\)

**Hermite minors answer the field-blind resultant.** For monic \(x^3+c_2 x^2+c_1 x+c_0\), Newton sums give the Hermite matrix \(H_{ij}=s_{i+j}\). Leading minors:

- \((x-1)(x-2)(x-3)\): \((3,\ 6,\ 4)\), Jacobi signature \(+3\).
- \((x-1)(x^2-2x+2)\), roots \(1,\ 1\pm i\): \((3,\ -6,\ -4)\), signature \(+1\).

A vanishing discriminant is the boundary polynomial. It is the same element over \(\mathbb{R}\) and over \(\mathbb{C}\). The sign of these minors is the real chamber. al-Tusi's \(c \le 4a^3/27\) is that sign, written as a comparison of \(c\) with the shifted value. At equality the first jadwal slot is \(0\) and the second is \(-a\neq 0\), and the positive root is double. That pair (first increment slot zero, second slot nonzero) is the algebraic shape of a fold of a map \(\mathbb{R}\to\mathbb{R}\). It is the same pair as \(D'=0,\ D''\neq 0\) on a different map. It is not a statement of singularity theory in *al-Muʿādalāt*.

**\(K_4\) Lee–Yang at \(u=e^{-2J}=1/2\), counted.** Configurations give

\[
P(z)=1+\tfrac12 z+\tfrac38 z^2+\tfrac12 z^3+z^4.
\]

The substitution \(z=(1+w)/(1-w)\) clears to

\[
Q(w)=\frac{27}{8}+\frac{45}{4}w^2+\frac{11}{8}w^4,\qquad \Delta=108.
\]

Odd slots vanish. Both roots of the quadratic in \(w^2\) are negative, so all four \(w\) are pure imaginary and all four \(z\) lie on the unit circle. This is the same rational certificate already recorded on the LPI-498 Möbius shift. Dedup. The fractional linear substitution is not in *al-Muʿādalāt*; the sign test on the resulting real polynomial is the part that matches the cubic chamber.

**Bernstein hull versus the jadwal ball.** Buckmaster's `nsorbit/bounds/bernstein.py` builds exact rational Bernstein weights (`blossom`) and certifies by their signs. All Bernstein coefficients positive implies the polynomial is positive on \((0,1)\). The converse fails.

- \(p=(2x-1)^2+1/10=4x^2-4x+11/10\), minimum \(1/10\) at \(x=1/2\). In the degree-3 Bernstein basis: \([11/10,\ -7/30,\ -7/30,\ 11/10]\).
- Cubic \((1/5)x^3+4x^2-4x+11/10\): Bernstein \([11/10,\ -7/30,\ -7/30,\ 13/10]\), Sturm count \(0\) on \((0,1)\), jadwal remainder ball certifies positivity on \([0,1]\).
- \(x^3-x+1/10\) is negative at \(x=1/2\). The same ball refuses it.

This is a synthetic cell of that hull operator. No live Navier–Stokes mesh was opened. Transplant onto the certificate stays `HOLD_NO_PR` until a real cell shows a positive piece with a negative Bernstein weight.

**\(\mathrm{Pal}_n^G\) does not become a Tusi theorem.**

- \(\mathrm{Pal}_1^{K_4}=[4,4,4]\). The middle tie \(4^2=4\cdot 4\) kills strict log-concavity at \(n=1\) on a vertex-transitive graph.
- Star \(K_{1,4}\): \([5,1,1,1]\), ordinary log-concavity fails, coefficients stay positive.
- Ferromagnetic triangle weights \((1,1,5)\): moment transform matches the closed form at \(n=1\), namely \([3,3,2,2,2,2]\), and coefficients through \(n=4\) stay positive. A finite check, not a proof for \(n\ge 3\).
- Lattice polynomials from \(G_1=-y^3\), \(G_2=7y^6-6y^5\), \(G_3=-45y^7+108y^8-64y^9\), divided by \((1-y)^n\) with remainder \(0\): \(\mathrm{Pal}_1=1+y+y^2\), \(\mathrm{Pal}_2=3+6y+9y^2+8y^3+7y^4\), \(\mathrm{Pal}_3=10+30y+60y^2+85y^3+105y^4+84y^5+64y^6\). Sturm count of positive roots is \(0\). Coefficient sign is the stronger fact.
- Witness \(1-x+x^2\): no positive root, one negative coefficient. Root isolation does not certify \(\mathrm{Pal}_n^G\in\mathbb{Z}_{\ge 0}[x]\).
- Antiferromagnetic triangle weights \((1,-1,-1)\), degrees \(0,0,-2\): \(\mathrm{Pal}_1=-x^{-2}-x^{-1}\). The form leaves \(\mathbb{Z}[x]\). One negative edge on an otherwise positive triangle is not enough, in this transform, to force a negative slot at low \(n\); a negative degree is.

Verdict on LPI-493 U-1: `HOLD_NO_PR` from this operator.

## 2. al-Karaji and al-Samaw'al — tables, one-step product, series remainder

al-Karaji (*al-Fakhrī*, *al-Badīʿ*, c. 1000) organizes polynomials as finite coefficient tables and builds the binomial table by the adjacent-sum rule. al-Samaw'al, *al-Bāhir* (1172), copies that table through the twelfth row and extends the arithmetic to negative powers (two-sided tables). Bajri, Hannah, and Montelle (*AHES* 69 (2015) 537–576) translate the passage and warn that the diagrammatic step \(n\mapsto n+1\) is not Pascal's induction schema. The probe checks only the step that is on the page:

- rows \(0\) through \(12\) equal \(\binom{n}{k}\), row sums \(2^n\), and \((1+x)\cdot(\text{row }n)=\text{row }n+1\);
- row 12 sums to \(4096\);
- series division: \(1-(1-x)\sum_{k=0}^{7}x^k=x^8\).

**High-\(T\) composition.** From `b_nk_n1_to_34.csv` through \(n=16\), with \(y=((1-v)/(1+v))^2\) and \(\xi=(1-y)/4\),

\[
f(v)=3\,\mathrm{atanh}\,v-\sum_{n\ge 1}\frac{1}{n}\mathrm{Pal}_n(y)\,\xi^n-3\log\cosh K
\]

reproduces the simple-cubic free-energy series. Through \(v^{12}\): \(0,0,0,3,0,22,0,375/2,0,1980,0,24044\). The same run gives \(v^{14}=319170\) and \(v^{16}=18059031/4\), which are Table 2 of Bhanot, Creutz, Horvath, Lacki, and Weckel, hep-lat/9312048. Odd orders through \(v^{16}\) are \(0\).

**Padé remainder, a negative result.** On \(h(u)=3+22u+(375/2)u^2+1980u^3+24044u^4+\cdots\) (\(u=v^2\), series starting at \(v^4\)), the \([2/1]\) fit through \(u^3\) is

\[
N=3-\frac{242}{25}u-\frac{2241}{50}u^2,\qquad D=1-\frac{264}{25}u.
\]

Exact quotient remainder: \(15676/5\) at the \(v^{12}\) slot, \(12296634/125\) at the \(v^{14}\) slot. The first gap of \(D\cdot h-N\) is the same \(15676/5\). A low rational fit does not carry this series. That is the same refusal already given to the hand-picked \(\alpha\) in 2612.31314, now with the remainder written as a fraction.

## 3. Omar Khayyam — one conic elimination, then refusals

*Risāla fī l-barāhīn ʿalā masāʾil al-jabr wa-l-muqābala* (1070), in the Rashed–Vahabzadeh reading (*Encyclopaedia Iranica*, “Khayyam as mathematician”): after discarding species that reduce, fourteen cubics remain, each constructed by two conics. Asghari, arXiv:2605.13876, lists thirteen positive-term species when the pure cube root is set aside. The count depends on that convention. One elimination was checked, not a census.

Species \(x^3+b^2 x=b^2 l\): parabola \(x^2=by\), circle \(y^2=x(l-x)\). The resultant in \(y\) equals \(x(x^3+b^2 x-b^2 l)\). At \(b=2\), \(l=5\) the quotient is \(x^3+4x-20\). The extraneous factor \(x\) is the shared origin of the two conics.

*Sharḥ mā ashkala min muṣādarāt Kitāb Uqlīdis* (1077) studies the isosceles birectangular quadrilateral and the three summit hypotheses, and argues against the acute and the obtuse. It does not produce a distance, a curvature, or an embedding.

**REFUSED — `elliotglazer` cubic surfaces.** A Khayyam cubic is one positive magnitude, recovered as a factor of the resultant of two plane conics. A smooth cubic surface is a homogeneous degree-3 form in four coordinates. Nothing in the resultant computes a Brauer pairing, an adelic obstruction, or a rational point on that surface.

**REFUSED — hyperbolic embeddings.** `HeritageExactOperators.khayyam_klein_acute_angle_defect` proves a true Beltrami–Klein inequality: for \(D=5\), \(a=h=2\), one has \(16<441\). The caption that places this inequality in 1077 is false. Poincaré-disk embeddings in the LPI-493 tests are a different formula (`tanh` of depth). No operator runs from the 1077 trichotomy to that embedding.

**Narrow fact, still not a bridge.** \(x^3-3x-1\) at \(\pm 1\) equals \(-3\) and \(+1\), so the rational-root theorem excludes a rational root. The double-root factorization \((x-r)^2(x+2r)=x^3-3r^2 x+2r^3\) checks out (sample \(r=3\)). That factorization is the discriminant boundary, the same fold as \(c=4a^3/27\). It is not the conic construction, and it does not touch a cubic surface.

## 4. Verdicts

| Item | Tag | Verdict |
| --- | --- | --- |
| Cubic identity \(c\le 4a^3/27\) and the jadwal on that cubic | `N0` text, re-verified | Keep as the sign chamber. Do not call it a derivative. |
| Hermite minors \((3,6,4)\) vs \((3,-6,-4)\) | `N1` ledger confirming neon | The sign, not \(\Delta=0\), separates the real chambers. |
| \(K_4\) Möbius polynomial, \(\Delta=108\) | `N0` dedup of LPI-498 | Reconfirmed by an independent count of configurations. |
| Bernstein sign vs jadwal ball on a cubic hull | `N1` on a synthetic cell | `HOLD_NO_PR` for the Navier–Stokes certificate until a live cell abstains. |
| \(\mathrm{Pal}_n^G\) coefficient positivity | — | `HOLD_NO_PR`. Root isolation is silent on coefficient sign. |
| High-\(T\) series through \(v^{16}\) | `N0` recomputation | Matches hep-lat/9312048 Table 2. |
| Padé \([2/1]\) remainders \(15676/5\), \(12296634/125\) | `N1` negative | Exact error ledger. Does not estimate \(\alpha\). |
| Khayyam conic resultant, one species | `N0` | Checked. |
| Khayyam \(\leftrightarrow\) cubic surfaces, and Khayyam \(\leftrightarrow\) hyperbolic embeddings | — | `REFUSED`. |
| Klein-disk theorem captioned as Khayyam 1077 | — | Inequality true, attribution `REFUSED`. |

Probe: `probes/tusi_discriminant_shift.py`.
