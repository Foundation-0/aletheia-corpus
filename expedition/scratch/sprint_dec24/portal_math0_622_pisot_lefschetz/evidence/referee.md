# Independent referee notes

Source lines refer to the pinned manuscript. These are mathematical arguments and executable checks. Kernel coverage is described separately.

## A negative answer to §9 Question 3

The question asks whether the unsigned surplus of the plastic clock at the least saturated modulus always equals the absolute age defect. Its first untested age already gives a counterexample. This preserves all twelve observations on line 269.

Let \(b^3=b+1\), with \(b>1\). Use triples for coefficients in the integral power basis \((1,b,b^2)\). Multiplication by \(b\) sends \((a,c,d)\) to \((d,a+d,c)\). Reduction gives the following identities, where \(v_n w_n=q\) in the order and \(v_n=b^n-1\).

| Age | \(v_n\) | \(w_n\) | \(q\) | \(a_n\) | Absolute norm | \(E(n)\) |
|---:|---|---|---:|---:|---:|---:|
| 11 | (3,7,5) | (−20,4,9) | 23 | 23 | 23 | 0 |
| 22 | (85,151,114) | (−18,7,5) | 23 | 485 | 529 | −44 |
| 12 | (4,9,7) | (−23,13,4) | 35 | 31 | 35 | −4 |
| 24 | (150,265,200) | (−29,10,9) | 35 | 855 | 875 | −20 |

For each row the coefficients of \(w_n\) and \(q\) have gcd one. Thus \(t/v_n=t w_n/q\) is integral in the order precisely for multiples of \(q\), proving minimality. The last three columns are in the spectral section. They can also be obtained directly from \(B=z/(1-z^5)\) and the determinant of the multiplication matrix of \(v_n\). Specifically the fixed counts satisfy \(a_n=a_{n-1}+a_{n-5}+5[5\mid n-1]\) for \(n>5\) with first five values one. Multiplying \(zB'/(1-B)\) by \(1-z-z^5\) proves this recurrence.

Theorem 4 at age 22 gives \(\Delta(23)\ge44>0=|E(11)|\). The same argument at age 24 gives \(\Delta(35)\ge20>4=|E(12)|\). This proof needs no new orbit census. The compression from age to least modulus forgets which subgroup is fixed and how each fixed fibre permutes. In general,
\[
\Delta(q)\ge\max_{n:\ e_n\mid q}|E(n)|
\]
when the indexing set is nonempty. For equality in the original bound at a particular age, all classes outside the fixed subgroup must have size one. In the positive case every fixed fibre must be pointwise fixed. In the negative case every surplus fibre in that subgroup must be a transposed pair. For the zero case equality requires no surplus anywhere. These conditions follow by summing the individual triangle inequalities of Theorem 4.

## Direct proof of the quadratic inputs

This argument makes the implications on lines 198 and 200 independent of the cited quadratic studies. The existence proof of Theorem 4 applies to both signs. Suppose two distinct periodic representatives belong to one class. Their orbits are jointly periodic and never meet. The nonzero gaps \(g_t=a_t+b_t\beta\) lie in \((-1,1)\) with integral coefficients, so \(b_t\ne0\). For \(\beta^2=m\beta\pm1\), multiplication and subtraction of the digit difference give
\[
 b_{t+1}=a_t+m b_t,\qquad g_t=b_{t+1}\pm b_t/\beta .
\]
Integrality and the strict gap bound imply \(|b_{t+1}|\le |b_t|\). Joint periodicity makes that magnitude a constant \(k\ge1\).

* For the plus sign the coefficients alternate in sign. Thus \(g_{t+1}=-g_t\), \(|g_t|=k(1-1/\beta)\), and the digit difference has magnitude \((\beta+1)|g_t|=km\le m\). Hence \(k=1\). The two digit sequences alternate the extreme digits 0 and \(m\). At some phase one sequence represents \(m\beta/(\beta^2-1)=1\), outside the state interval. This contradiction proves uniqueness, including the golden endpoint.
* For the minus sign the coefficients retain their sign. Here \(\beta>2\), so \(k(1-1/\beta)<1\) forces \(k=1\). At every step the smaller point is below \(1/\beta\). Its digits are all zero, and the larger point is \(1-1/\beta\). Both points are fixed and belong to the zero class. These are the only duplicates, giving \(\Delta(q)=1\) and \(F_q(n)=K(q,n)+1\) for every positive \(q,n\).

## Proof and prose audit

* **PASS** for Theorem 1 and Appendix A. The strict greedy interval and quasi-greedy endpoint are essential. The synchronization argument only requires eventual periodicity of the cut positions, since the extension from the periodic tail is unique. An integer base has \(b^n-1\) fixed points. Counting all periodic words of the full shift would include the forbidden endpoint.
* **PASS** for Theorem 2. Real small conjugates contribute positive factors in \(\det(I-M^n)\), as do complex conjugate pairs. The dominant root gives the single negative factor. The toral map in line 285 is an endomorphism for nonunits. Its fixed classes still have cardinality \(|N(\beta^n-1)|\) by the principal ideal argument. The statement that all classes contain periodic representatives needs invertibility on the finite quotient. For instance at integer base 2 and modulus 2 the class of \(1/2\) never returns.
* **PASS** for Theorem 3, including a nonminimal period. Replacing \(p\) by \(kp\) multiplies \(G_1\) by \((1-z^{kp})/(1-z^p)\), canceled by the numerator. At the top modulus outside the unit circle no negative term survives. Even the vanishing obstruction is finite. Group equal frequencies, isolate a nonzero leading frequency \(x\), then apply the shifts \(S-y\) for each other frequency \(y\) to extract \(c_x x\prod_{y\ne x}(x-y)\) at age one. For \(r\) distinct nonzero terms this requires only the first \(r\) samples.
* **TIGHTENING** for the growth prose in the PR, README and line 5. Use the displayed limsup. For Tribonacci the normalized value equals \(2\cos(n\phi)+o(1)\) from the inverse nonreal pair. The ratio of those conjugates cannot be a root of unity. A field automorphism of the splitting field sending one root to \(\beta\) and the other to a small root would produce a conjugate of modulus greater than one. Thus \(\phi/\pi\) is irrational and normalized absolute values approach zero on a subsequence. A uniform positive lower multiple is false. Line 12 also needs integers in the bounded case. In line 174 the phrase “or \(|N|\ge2\)” is within the standing restriction \(d\ge2\).
* **PASS** for Theorems 4 and 5. A periodic state has a unique periodic predecessor. For periodic representatives the contracting-coordinate bounds follow by iterating through arbitrarily many whole periods. Every class has a representative in the interval by subtraction of an integer. At saturation the source of the signed sum is the fixed subgroup. The entire unsigned surplus additionally counts all other classes. This distinction matters in line 303. In lines 97 and 295 take \(\log0=-\infty\), restrict to positive values or use \(\log(1+\Delta)\) for the limsup. In line 200 choose \(0<\varepsilon<\Theta-1\).
* **PASS** for the numeric tables. The supplementary `check_table.py` checks lines 219–231 and 255–267 against the certificate and certifies both rounded growth columns by disjoint root disks with integer Rouché inequalities and exact power comparisons. The thirteen saturated rows have eleven equalities. The signed pair-cycle identity on line 249 follows by subtracting \(3[3\mid n]-1\) from the saturated error for even moduli. The correction is recorded in `scratch/sprint_dec24/pure_math_physics/AUDIT_QWEN130_CLOCK_WHYPEEL_VERDICT.md` line 33.
* **PASS** for the seven counterexamples in §7 with scope clarifications. In item 2 the bounded +1 example concerns quadratic norm +1. In item 4 the subgroup test concerns the image of returning states. The fixed classes themselves always form a subgroup. The plastic class in item 3 has period exactly four because \(b^4-1\) annihilates it and \(b^2-1\) is a unit. The stated Tribonacci class has representative \((\beta^2-3)/2\) in the interval.
* **TIGHTENING** for §9 Question 2. Infinitely many zeros alone allow eventual quasi-polynomials, for instance zero on even integers and \(q\) on odds. The stronger reported non-eventual periodicity of the zero set suffices. For the proposed small-subsequence test require infinitely many visits to every residue class. Questions 1 and 2 remain open in this audit. No priority or independent bibliography claim is inferred from §8.

## Reproducibility boundaries

The primary script computes 696 spectral age rows. Direct word replay covers 311, with 108 subgroup flags explicitly null above the size cap. The independent oracle's cycle counts give 4,008 class-state age comparisons, of which 327 are saturated. Every scheduled divisor set is complete. The primary code checks the age-24 golden product. Individual Smith factors require a separate gcd check. The oracle computes a superset of candidate gaps using integer shifts and then filters through the actual map. Its loose gap range test alone does not certify digit realizability. The oracle reads spectral data for its comparisons, so agreement of the two programs has a defined dependency.

Both use outward integer enclosures with ambiguity rejection. Their certificate equality tests use Python equality after JSON decoding, which tolerates some numeric type aliases and duplicate keys. The upstream checksums fix the pinned bytes. There is no floating sample argument in those bytes. A generalized interface should reject a zero constant coefficient in claimed degree greater than one and enforce a strictly typed schema. These hardenings leave the shipped finite calculations unchanged.

## Extending the quadratic stress families

Take the minimal polynomial \(X^2-aX+b\). If \(b\ge1\), the Pisot condition is \(a\ge b+2\). Indeed \(f(1)<0\) is necessary and sufficient for one positive root on either side of one. The tail \(t=1-b/\beta\) satisfies \(\beta t=(a-b-1)+t\), so
\[
d^*=(a-1)(a-b-1)^\omega,\quad G_1=1,\quad E(n)=b^n.
\]
If \(b=-c\le-1\), then \(1\le c\le a\) by \(f(-1)>0\), and conversely these inequalities give one root in \((-1,0)\) and one above one. Here \(\beta=a+c/\beta\) yields
\[
d^*=(a, c-1)^\omega,\quad G_1=1,\quad E(n)=(-c)^n-(-1)^n.
\]
The sign in this expression uses \(1-2[2\mid n]=-(-1)^n\). In either case irrationality follows because the small conjugate is a nonzero algebraic integer of degree at most two with absolute value below one, hence cannot be rational. At \(b=0\) the polynomial is reducible and the positive base has minimal degree one when \(a>1\). Neither quadratic formula applies. Equality at \(a=b+1\) for positive \(b\), or \(c=a+1\) for negative \(b\), places a putative conjugate on the unit circle and also yields a reducible polynomial.
