# Exact greedy clocks and what the signed trace forgets

**Referee assessment of [zero-aska's study](https://github.com/Foundation-0/math0/pull/622)** at [3c49bfff89c52237e9fba8eefb2a5ef9846eed41](https://github.com/Foundation-0/math0/tree/3c49bfff89c52237e9fba8eefb2a5ef9846eed41/studies/pisot_clock_lefschetz_defect_and_metallic_rigidity). All line references to the [manuscript](t0_pr622/studies/pisot_clock_lefschetz_defect_and_metallic_rigidity/MANUSCRIPT.md) and [certificate](t0_pr622/studies/pisot_clock_lefschetz_defect_and_metallic_rigidity/CERTIFICATES.json) use the pinned copies.

## Decision

**The classification survives. The plastic equality in Question 3 fails.** For the plastic constant the least saturated level at age 11 is 23. The state and class counts agree at age 11, yet there are exactly 44 surplus periodic points at that level. At age 22 the same level is still saturated and the signed discrepancy is −44. This is a counterexample to an open proposal, leaving the twelve observations and the five theorems intact.

| Claim | Verdict | Scope of evidence |
|---|---|---|
| Theorem 1, Lemmas 2.1 and 2.2, Appendix A | PASS | Strict greedy coding, marked periodic cuts, formal series proof. Integer endpoint checked separately. |
| Theorem 2, parts 1 to 3 | PASS | Sign, integral division and exterior powers checked. Lean proves the split coefficient identity. All finite spectral rows reproduced. |
| Theorem 3 | PASS | The maximal pair term cannot cancel. The stated rate is a limsup. |
| Summary of boundedness and growth | TIGHTENING | Include degree one and avoid a uniform two-sided exponential estimate. |
| Theorem 4 | PASS | Unit hypothesis for full class coverage. Saturation suffices for identifying both counts. |
| Theorem 5 | PASS | All implications withstand review. The logarithm at a vanishing surplus needs a convention. |
| Section 6 tables and Section 7 witnesses | PASS | Exact checks include the rounded entries, both signs of the discrepancy and all seven attempted extensions. |
| Section 8 source history and priority | PARTIAL | The pinned study records literature access limitations. No independent priority claim or full bibliographic review here. |
| Section 9 | FALSIFIED for Question 3 | Questions 1 and 2 remain open in this review. The suggested zero-set test needs stronger wording. |
| Section 10 and both programs | PASS for pinned arithmetic, TIGHTENING for scope | The files support finite exact computations. The JSON contains computed invariants and histograms. |
| Formal coverage | PARTIAL for the complete real-dynamical theorem | The standalone proofs include arbitrary-degree split rigidity, the five-way implication chain under explicit realization hypotheses, integer matrix and gap results, and two exact modulus collisions. |

### Definitions that matter

All ages and moduli are positive. The greedy interval is $[0,1)$, the left-continuous endpoint interval is $(0,1]$, and $d^*$ denotes the latter expansion of one. The symbol $a_n$ counts **all** fixed points of $T^n$, including shorter orbits. $F_q(n)$ counts those in $q^{-1}R$. The class count $K(q,n)$ is the size of the full fixed kernel, even when some fixed classes have no returning representative. Write $D_n=|N(\beta^n-1)|$, $E(n)=a_n-D_n$, and $\Delta(q)=P(q)-q^d$. The last two sequences use different parameters. In Theorem 4 the sum over classes runs over $q^{-1}R/R$. The order is always $R=\mathbb Z[\beta]$. An arbitrary larger order can change the fibres.

The signed Lefschetz number on the torus is $\det(I-M^n)=-D_n$. The alternative $\det(M^n-I)=(-1)^{d+1}D_n$ changes sign with degree. Using either signed quantity as an unsigned count without correcting the sign corrupts the residual. In degree one at base 2 and age 1, the actual count is one and the former determinant is −1.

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

### Independent census beyond the pinned range

| Plastic level | $P(q)$ | $q^3$ | $\Delta$ | Singleton fibres | Double fibres | Positive primitive contributions |
|---|---:|---:|---:|---:|---:|---|
| 23 | 12211 | 12167 | 44 | 12123 | 44 | 44 at order 23 |
| 35 | 43095 | 42875 | 220 | 42655 | 220 | 4 at order 5 and 216 at order 35 |

At level 23 there are one fixed class, two class cycles of length 11, 23 of length 22 and 23 of length 506. The periodic states have one fixed point, two cycles of length 11, 21 of length 22, two of length 44 and 23 of length 506. Consequently $F_{23}(11)=K(23,11)=23$ and $F_{23}(22)=485$ while $K(23,22)=529$. The second collision is more extreme. Neither of the two ages explains all 220 extra states at level 35. The lower bounds already settle the question without needing the new large enumerations.

### Algebraic checks and failure modes

1. The quasi-greedy expansion is obtained from the left endpoint rule $\lceil\beta x\rceil-1$. When the ordinary expansion of one terminates, decrease the last positive digit and repeat. Thus at integer base $b$ use $(b-1)^\omega$. At the plastic number the ordinary expansion is $10001$ and the quasi-greedy word is $(10000)^\omega$. The cofactor $1-z+z^2$ contributes a real periodic correction. Dropping it changes even the first coefficient. For the non-simple cubic $x^3=3x^2-1$ the word is $22(1)^\omega$ and the norm is −1. At age one the two fixed states $0$ and $\beta^2-2\beta-2$ lie over one class.
2. A bounded Minkowski box meets the embedded order in a finite set. This proves eventual periodicity for the endpoint and finite forward orbits for states with a fixed denominator. The period may have a genuine preperiod. A root at $1/\beta$ implies divisibility by the primitive reversed minimal polynomial. Inverting the digit denominator gives $(1-z^p)/(f^*G_1)$. The first exterior degree cancels its corresponding contribution from $D_n$. After cancellation
   $$
   E(n)=1-p[p\mid n]+s_n(G_1)+\sum_{k=2}^d(-1)^k\operatorname{tr}(\wedge^k M^n),\qquad
   Z(z)=\frac{1+\cdots+z^{p-1}}{G_1(z)}\prod_{k=2}^d\Lambda_k(z)^{(-1)^{k+1}}.
   $$
   Reciprocal roots carry multiplicity. For a cubic unit the pair products are $N/\lambda_i$, giving $N^n\operatorname{Tr}(\beta^{-n})+1-N^n+s_n(G_1)-p[p\mid n]$. The Tribonacci specialization is $\operatorname{Tr}(\beta^{-n})-3[3\mid n]$.
3. The leading pair has modulus $\beta r$ with $r=\max_{j>1}|\lambda_j|$. Since $r^{d-1}\ge |N|/\beta$, this is at least $|N|^{1/(d-1)}\beta^{(d-2)/(d-1)}$. For $d\ge3$ or a nonunit quadratic this exceeds one. Products missing $\beta$ have modulus at most one. Higher products involving it are at most $\beta r^2$. The cofactor can add positive multiplicity at a top pole. It cannot subtract there. Distinct simple poles of the ordinary generating function survive after grouping equal frequencies. Its convergence radius gives precisely the stated exponential limsup.
4. At saturation $q/(\beta^n-1)\in R$, the word identity puts every fixed state on the grid. The full fixed subgroup is $(\beta^n-1)^{-1}R/R$. Multiplication identifies it with $R/(\beta^n-1)R$. The determinant is always a permissible choice of modulus up to sign, by the adjugate. The minimal choice is the exponent. Surplus decomposes by exact additive order with nonnegative primitive contributions, hence is monotone under divisibility. Along $q_n=D_n\to\infty$, $q_n\le2^{d-1}\beta^n$. Applying the saturation bound on a subsequence approaching the exponential limsup proves the stated logarithmic lower bound, unboundedness and infinitely many positive primitive orders. Uniform boundedness of each fibre follows by bounding the integral differences in every embedding, yielding the elementary upper exponent $d$.
5. The seven proposed extensions fail for distinct reasons. The cubic norm −1 example rules out norm alone. Unbounded saturated errors exclude bounded corrections. Plastic level 5 doubles period 4 to 8. Eleven represented classes among sixteen at Tribonacci level 4 cannot form a subgroup. Primitive surplus 13 at plastic order 3 is coprime in its order to both 23 and 1. Prime level 11 already gives Tribonacci surplus 10. The last three examples give surpluses 170, 58 and 155 at levels 13, 9 and 4 respectively.

### Independence and coverage

The benchmark here consists of the exact same 29 bases, 24 ages, 311 feasible word histograms, 167 unit levels and 327 saturated comparisons. The peer primary computes integer enclosures at scale $2^{512}$, a contracting power, digit convolution, exact division, compound matrices, Bareiss determinants and replay of all words within budget. Its oracle uses scale $10^{170}$, a geometric tail and stable images of candidate fibres. Its output stores distributions and cycle counts. It does not serialize every periodic state. Section 10's word budget should use $\lceil\beta\rceil^n$ as in the code, since integer bases have one fewer digit than the printed formula suggests. The normal, optimized and warnings-as-errors runs agree independently for each script.

The [third implementation](verify_pisot_lefschetz_audit.py) constructs a prefix graph with a tight edge at each state and one loose reset per smaller digit. It subtracts the all-tight cycle trace. It uses Newton identities on ordinary powers for every exterior characteristic polynomial and multiplies the reconstructed defect series by its predicted denominator. It solves $(M^n-I)u=e_0$ over the rationals, compares maximal necklaces with the endpoint and checks all class histograms. The subgroup computation grows a subgroup by cosets. The null flags in the source remain null in the comparison.

For the census, the nonconstant columns of the stable action at power $j$ are obtained directly by subtracting $\beta^k$ times the zeroth column from column $k$ of $M^j$ and deleting the constant row. A block norm below $1/4$ bounds the uncomputed tail by $4/3$ times the next block of vector norms. This gives one-sided coefficient intervals for periodic states. Enumerate the entire resulting box, then retain precisely the cycles of the greedy graph. This avoids the peer's choice of a base lift and its subsequent gap search. The positive gap graph is checked separately in a smaller safe box. Exact slack in the original bounds is pinned by digest. The mathematical fields are tested before the digest. Strict JSON parsing rejects type aliases and repeated keys. The [supplementary table check](evidence/check_table.py) tests the actual manuscript entries including the rounded rates, with integer disk bounds.

The extra 126 cases consist of 19 integer bases, 96 quadratics of both norm signs and 11 nonunit cubics including non-simple examples. They overlap the reference list. The 20 negative controls include invalid bases, the unit-circle boundary, lost endpoint terms, replacing a signed defect by its magnitude, a corrupted cofactor, a wrong subgroup flag and a wrong census total. Each is rejected. The contraction search has a finite cap, so failure to obtain a witness in this program alone would be inconclusive for a new input.

## Law 5. Exact transfers and obstructions

The comparisons below are mathematical derivations from local sources. They do not import earlier Lean modules. Source paths in this section start at `scratch/sprint_dec24/` under the expedition root unless specified otherwise.

### Stage A. Remove the labels

Keep three distinct inputs.

1. An integral linear map $M$ and the homomorphism $M^n-I$ on a free module give a content, a cokernel order and a cokernel exponent.
2. For $A,B\in\mathbb Z[z]$ with $A(0)=B(0)=1$, the quotient $Z=A/B$ gives a signed sequence by $zZ'/Z=\sum_{n\ge1} E(n)z^n$.
3. A surjection $\pi:S\to C$ of finite sets intertwines permutations $U,V$. Its fibres need not have equal sizes. The difference between two permutation traces can have either sign.

The links between these inputs require proofs. In #622 the first two meet through Theorems 1 and 2. For a unit and a fixed modulus, the third uses the periodic states, all residue classes and Theorem 4.1. To identify its trace difference with the second input at age $n$, Theorem 4.3 supplies the sufficient condition $q\in(\beta^n-1)R$.

### Stage B. Recover the operators

#### EIM-1. Content, exponent and a change of generator

Sources are `cartography/crystals/coordinator_crystal.md` at the expedition root, lines 2-6, `retro_eim1/clock.part.md` lines 3-12 and 75-99, and `retro_eim1/queue.part.md` lines 13-23 and 39. The archived Stage 1B oracle output has SHA-256 prefix `61ac08089101`, matching its receipt.

**PASS for Q2.** For $M=\left(\begin{smallmatrix}0&1\\1&m\end{smallmatrix}\right)$, $m\ge1$, let $U_0=0,U_1=1,U_{n+2}=mU_{n+1}+U_n$. Multiplication gives
$$
 M^n-I=\begin{pmatrix} U_{n-1}-1&U_n\\ U_n&U_{n+1}-1\end{pmatrix},\qquad n\ge1.
$$
Its first Smith factor is $g_n=\gcd(U_n,|U_{n-1}-1|)$. At $n=1$ the signed entry is $-1$. A reduced rational class $p/q$ returns precisely when $q\mid g_n$, by the first column. The Q2 conjugate argument supplies the separate assertion that this rational representative itself returns, giving spacing $1/g_n$. The least saturated modulus is the **last** Smith factor $e_n=|\det(M^n-I)|/g_n$, since an integer annihilates the cokernel precisely when it is divisible by the exponent. For $m=1,n=24$, the entries are $28656,46368,46368,75024$, hence $g_n=144, e_n=720$ and the order is $103680$. The Smith count at $q=144$ is $144^2$, strictly below the full count.

**TIGHTENING for Q1.** The Tribonacci threshold for return to a letter boundary satisfies
$$
 96159173517946807642/10^{20}<\gamma_3<
 96159173517946807643/10^{20}<26/27 .
$$
The first failing denominator is 27. The recorded $x=26/27$ has modular order 117 and $T^{117}x-x=\beta^2-\beta-2\in R\setminus\{0\}$. An independent replay used the update $(a,b,c)\mapsto(c-qd,a+c,b+c)$ on numerator coordinates, with $d=[c+(a+c)\beta+(b+c)\beta^2\ge q]$. Bisection of $X^3-X^2-X-1$ on $[1,2]$ for 640 steps and rational interval bounds resolved every comparison. From $(26,0,0)$ the vector at 117 is $(-28,-27,27)$ and the first repeated vector occurs at age 125, matching age 8. Each smaller reduced denominator returned to its initial vector. The letter boundary and the bound on $\gamma_3$ use the archived argument. This exhibits loss of information under projection for a particular initial point. A transient point contributes nothing to $m_c$. Conversely #622 already finds $\Delta(2)=2$ when every reduced rational of denominator 2 passes the Q1 test.

**PASS for the matrix identity, obstruction for transferring exactness.** At capacity 2 the queue growth matrix is $I+2M=M^2$ for $m=2$, giving $R_2=\log_2(3+2\sqrt2)$. Set $b=1+\sqrt2$ and $u=b^2$. The generator $u$ solves $u^2-6u+1=0$ and $\mathbb Z[u]$ has index 2 in $\mathbb Z[b]$ since $u=1+2b$. Since $u^n=b^{2n}$, the traces of the powers and the absolute norms after subtracting 1 agree, yet #622 gives $a_n(u)=a_{2n}(b)+1$. Changing the greedy generator changes the boundary contribution.

#### definition#75 and definition#76. A signed walk and a recurrence

See `lpi476_stepanov_shtuka_skolem_motives/StepanovShtukaSkolemMotivesBridge.lean`, lines 19-27, 209-224, 494-545, 704-741 and 1043-1064, and `buckmaster_nye_strike5_carbon_unification/DilationDefectCoercivityUnification.lean`, lines 288-317 and 918-946.

**PASS for the closed walk.** For a state fixed by the $n$th iterate let $v_i$ be the coefficient vector of $qT^i x$, so $v_{i+1}=Mv_i-qd_{i+1}e_0$. Each coordinate $c_i$ of $v_i-v_0$ has $c_0=c_n=0$. The operator in `legDegreeSum_telescope` gives
$$
 (M-I)\sum_{i=0}^{n-1}v_i=q\left(\sum_{i=1}^{n}d_i\right)e_0 .
$$
Each scalar difference admits a `JetGrid` realization. Translate the finite list of $c_i$ by one common constant so that its entries $h_i$ are nonnegative. Choose a depth larger than their maximum. At each leg take $d(a,b)=[a\le h_i][b\le h_{i+1}]$. The rectangle inequality follows from multiplying the two nonnegative differences of indicators. The two degrees are $h_i,h_{i+1}$ and the shift is their difference. Thus `DegreeWalk.cancellation` applies whenever a positive shift occurs. A nonzero return error such as Tribonacci $E(1)=-1$ cannot itself be the sum of these closed differences. A quadratic trapping claim from #76 would also require a supplied nonlinear estimate and discriminant bound. Neither follows from this identity.

**PASS for recurrence transfer, PARTIAL for zero search.** With $H=AB$ the identity $H\sum E(n)z^n=z(A'B-AB')$ supplies an integral companion recurrence for coefficients beyond $\deg H$. For Tribonacci the characteristic polynomial
$$
 (X^3-1)(X^3+X^2+X-1)=X^6+X^5+X^4-2X^3-X^2-X+1
$$
gives the `LinearRecurrence` initial vector `[-1,-1,2,-5,-1,8]` and oldest-first coefficients `[-1,1,1,2,-1,-1]` for $j\mapsto E(j+1)$. Its next value is $-15$. On a nonempty list of signed exponential terms, `primitive_subsum_of_zero` extracts a minimal cancellation at a given zero. Neither the recurrence nor a finite window supplies the effective cutoff required by `skolem_decidable_of_effective_bound` or all residue certificates for `periodic_tail`. The variable here is age. The modulus sequence $\Delta(q)$ has a different index.

#### math0#624. A finite test for vanishing at every age

See `wave3_stepanov_over_weil_astra/StepanovOverWeilEngine.lean`, `RatPoly.forceConst` at line 491, `Linear.spectralUnion` and `Linear.coerciveTrap` at lines 820 and 882, and `RatPoly.Jets.ceiling`, `coupledCriterion` and `separation` at lines 1115, 1190 and 1212.

**PASS.** Once Theorem 2 has furnished the exact $A,B$, put $D=\max(\deg A,\deg B)$. Then
$$
 E\equiv0\quad\Longleftrightarrow\quad E(1)=\cdots=E(D)=0 .
$$
Indeed, if $A-B$ first differs from zero at degree $k$, the logarithmic derivative gives $E(k)=k(A_k-B_k)\ne0$ in characteristic zero. Thus the proposed zeros force $A-B$ to vanish to multiplicity $D+1$ at 0. Apply `ceiling` to the singleton site 0. No nonzero polynomial of degree at most $D$ satisfies those conditions. This bound is sharp for general normalized quotients, as $A=1+z^D,B=1,D\ge1$ shows. The plastic example has $A=1-z^5,B=1+z^4-z^5$, so the first discrepancy is $-4$ at age 4. After coprime reduction one can also apply `forceConst` in both directions to the vanishing Wronskian.

**Obstruction.** The multiplicity test couples all coefficients of one polynomial. The diagonal spectral test needs a common positive lower bound on local eigenvalues in its ordered field. Signed differences of complex power sums need not satisfy such a bound. The nonnegative comparison that actually transfers is on the finite fibres below.

#### math0#619, definition#73 and math0#624. Exactly what the quotient forgets

See `vibe_swarm_ultra_headliner_ns_motives_bridge/MotivicCoercivityRealizationBridge.lean` lines 13-77, `p1_p2_p4_master_engine_neon_swarm/P124MasterEngine.lean` lines 247-360 and #624 lines 850-893.

**PASS for the quotient, obstruction for recovery.** On $S=\mathrm{Per}_q$ take $\mathrm{obs}_j(x)=\pi(T^jx)$ for all $j\ge0$. Agreement is exactly equality of initial classes, since $\pi T=M\pi$ and $j=0$ is observed. The family is closed under the successor shift, so `transition_descent` applies. By `factor_iff` the identity on $S$ factors through this observation if and only if every fibre is a singleton. For $\beta^3=3\beta^2-1$ at $q=1$, both $0$ and $y=(\beta-1)^{-1}=\beta^2-2\beta-2$ are fixed. Indeed $\beta>2$, $0<y<1$ and $\beta y=1+y$. All observations agree while the first digits differ. This instantiates `comparison_defect` even for a single-digit readout.

**PASS for the finite coercivity estimate.** For each class let $h_c$ indicate whether $V^n c=c$ and $f_c$ count the states in that fibre fixed by $U^n$. A singleton fibre has $f_c=h_c$. Otherwise $0\le f_c\le m_c$ and $f_c=0$ if $h_c=0$. Thus
$$
 |F_q(n)-K(q,n)|\le\sum_c|f_c-h_c|\le\sum_c(m_c-1)=P_\beta(q)-q^d .
$$
These are the rows of `Linear.sumFloor` and `defectBudget` with mass $|f_c-h_c|$, defect $m_c-1$, constant 1, degree $P_\beta(q)$ and yield $q^d$. When $P_\beta(q)\le q^d$, any positive total mass contradicts `coerciveTrap`. For #73, inside one fibre take distance $[x\ne y]$, observation $m_c-1$, budget $\Delta(q)$ and $(\omega,\gamma,\varepsilon)=(1,1,0)$ at every scale. P1 detects every distinct pair, P2 holds because such a pair forces $m_c\ge2$, and P4's upper estimate follows by summing nonnegative surpluses. The strict budget $\Delta(q)<1$ gives `finite_scale_quantum_collapse` with quantum 1. Replacing that budget by a single $|F-K|$ can fail. The plastic counterexample in this audit at $q=23$ has zero trace difference at age 11 while a nontrivial fibre exists.

**A stronger identity at fixed modulus.** Linearize $\pi$ by $e_x\mapsto e_{\pi x}$ over $\mathbb Q$. Its kernel $W$ is the direct sum of the zero-sum subspaces of the fibres. It is $U$-invariant and has dimension $\Delta(q)$. Trace additivity on this exact sequence gives
$$
 F_q(n)-K(q,n)=\operatorname{tr}(U^n|_W),\qquad
 \Delta(q)=\max_{n\ge1}|F_q(n)-K(q,n)|.
$$
Take $L$ equal to the order of the finite permutation $U$. Surjectivity implies $V^L=I$, so $F_q(L)=P_\beta(q)$ and $K(q,L)=q^d$. Attainment of the bound directly proves the equivalence of conditions 2 and 3 of Theorem 5 at each $q$ without using the quadratic input. In fact $U|_W$ has finite order and is diagonalizable over $\mathbb C$ with eigenvalues on the unit circle. For $\Delta(q)>0$, the absolute trace equals the dimension exactly when $U^n|_W=I$ or $-I$. On each nonsingleton fibre the vectors $e_x-e_y$ show exactly what this means. The positive case fixes every such state. The negative case fixes each such class and swaps the two elements of each such fibre. A triple cannot satisfy that requirement for every pair. At saturation this is a criterion for $\Delta(q)=|E(n)|$. Taking the permutation order for a fixed $q$ need not give a saturated pair.

#### Herbert, Zenodo 25838980 and math0#623. What survives the determinant comparison

See `herbert_bsd_zenodo_25838980/HerbertBSDBenchmarkE5.lean` lines 807-832, 2386-2447 and 2456-2503, with its `CONVERGENCE_WHYPEEL_RECEIPT.md` lines 32-34.

**PASS for local algebra.** In `Herbert.Spectral.trace_roots` set the two variables to the quadratic conjugates. Its trace recurrence has parameters $(a,p)=(m,N)$, initial values $2,m$ and update $t_{n+2}=m t_{n+1}-N t_n$. The symbol $p$ here is a ring element. This permits $N=-1$. The identity `even_factor` sends the trace and determinant parameters to $(m^2-2N,N^2)$ for the squared operator, recovering $(6,1)$ above. For any finite matrix $X$ the formal identity $-\log\det(I-zX)=\sum_{n\ge1}\operatorname{tr}(X^n)z^n/n$ applies block by block. A quotient of such determinants accounts for signed trace differences.

**Obstruction at the infinite direct sum.** For the specified normal good-prime blocks with Frobenius eigenvalues of modulus $\sqrt p$ scaled by $p^{-s}$, the Schatten sum is $2\sum_p p^{-r(\operatorname{Re}s-1/2)}$. At $s=1$ it diverges for $r=1,2$ and converges for $r=3$. The operator norm is at most $1/\sqrt2$. Hence there is no fixed vector, an ordinary trace-class determinant is unavailable and the third regularized determinant is nonzero. In the cited Lean file `schatten_iff`, `no_fixed_vector` and `det_three_nonzero` take the analytic inputs from `PrimeBlocks`. The elimination in `fredholmCriterion` also assumes its trace-class factorization. A finite formal logarithm provides none of these analytic inputs. This obstruction applies to the specified blocks. BSD and globally coupled operators remain outside its scope.

## SOP-19 disposition

The [unaltered interposition result](SOP19_MATH0_622.json) records seven pillars screened and eight archive hits. Two keyword families scored. Recurrence and contraction transfer to a linear state update only after supplying the actual companion and its stable complement. They do not identify hardware cost, approximation error or an optimization method. The lattice here gives a quotient and a finite group index. A metric, distortion functional and covering bound are absent, blocking a packing or quantization conclusion. No proof or priority inference comes from the retrieval scores. The local sources above were checked separately, including the pure mathematics sources that the stripped query did not score.

## SOP-27 retrodictive why-peel

### T1. Which part is the prototype?

For a metallic prototype the endpoints force the repeated word $(m,0)$ and the two-state graph. The integer case is exact too. Norm −1 is insufficient in degree three. A +1 quadratic unit has a constant surplus, and the plastic clock has three initial vanishing discrepancies. These tests separate full exactness from bounded error, a particular sign, and a short matching prefix. They also separate one periodic representative per class from periodicity of a chosen initial point. Dropping the strict endpoint already breaks the integer test.

### T2. What survives a basis change?

Replace the marked-word count by the prefix graph trace minus the tight cycle trace. Replace the torus count by the negative alternating trace. Pass to the normalized quotient of characteristic factors. A basis permutation preserves the trace, and common cyclotomic factors from redundant periods disappear. The resulting invariant is the **signed multiplicity at each distinct nonzero reciprocal root**. A vanishing trace at one age can involve cancellation across distinct roots. Vanishing at all positive ages forces all signed multiplicities to be zero by the shift isolation argument. In degree two the remaining exterior root is the norm. Only the negative unit matches the residual endpoint factor. The separate degree-one case has no such exterior root.

### T3. Does the dual or inverse picture remove the discrepancy?

For a cubic, the second exterior power is the dual multiplied by the determinant. Hence inverse traces account for the pair terms, with the determinant sign retained. On a finite level the permutation acts on functions by pullback and on point masses by pushforward. The two matrices are transposes and their traces agree. Restricting to the kernel of the projection on point masses isolates precisely the surplus dimension. This is a finite permutation argument. No trace-class statement about a transfer operator on an infinite space follows.

Inverting the Artin-Mazur product gives a second check. If $c_j$ is the difference in counts of primitive cycles of length $j$ for the two systems, then $E(n)=\sum_{j\mid n}j c_j$ and $n c_n=\sum_{j\mid n}\mu(n/j) E(j)$. All earlier proper-divisor differences vanish at plastic age 11. At 22 they still vanish, giving $c_{22}=-2$. On the finite level, two missing 22-cycles reappear as two 44-cycles of states. This accounts for 44 surplus states when all periods close. The Artin-Mazur inversion for the full systems and this finite observation agree at ages 11 and 22 by saturation. No inference of saturation at age 44 is required.

### T4. What is proved, and where does it end?

There are two precise invariants. The global one is the reduced signed spectrum. A maximal pair outside the unit circle has positive multiplicity and survives every opposite term. The local one is the kernel of the map from periodic states to classes after linearization. Its dimension is recovered by a maximum over ages. The trace at one saturated age need not recover that dimension, even at the smallest allowed modulus. The two plastic collisions disprove that identification. A useful replacement question is to classify ages where the action on that kernel is scalar with sign $+1$ or $-1$. The true growth exponent of the unsigned surplus and the general eventual quasi-polynomial question remain unresolved here.

## What the standalone proof checks

[The Lean development](PisotClockLefschetzRigidity.lean) uses only Init. The [receipt](MATH0_622_RECEIPT.md) identifies all 58 declarations checked with the axiom printer.

* **Split algebra.** `higher` enumerates exterior products by parity, `alternating_trace` proves the determinant identity and `newton` proves the reversed characteristic coefficient recurrence for arbitrary lists. `logZ` uses the logarithmic derivative representation. `SplitData.closed_form` cancels the common trace. `parry_zeta` records the input representation by definition. There is no hidden evaluation of an analytic exponential.
* **Rigidity.** `finite_separation` kills competing frequencies and counts repeated poles in characteristic zero. `SplitData.obstruction` finds a nonzero discrepancy within a bounded distance of any starting age in the expanding cases. `SplitData.rigidity` proves exactness iff the small-root list is empty or the degree-two metallic equation and norm condition hold. The input `SplitData.Pisot` requires the nonzero roots, a maximal small conjugate first, height inequalities, unit-circle bounds and normalized endpoint data in the exceptional cases. For actual roots take $h(x)=\lfloor C\log|x|\rfloor$ off zero, $h(0)=0$, choosing $C$ large enough for a whole unit of drop for each small root and a positive height for every nonunit norm under consideration. The degree-one interpretation as an integer uses algebraic integrality.
* **Dynamics and classes.** `periodic_word`, `full_class` and `full_state` prove the order-membership argument. `metallic_no_gap` excludes a nonzero integral coefficient sequence obeying the derived strip and digit laws. `coercive_bound`, `budget_trap`, `saturated_return` and `maximal_return` give the finite inequalities and their attainment under a common return. `Realization.classification` proves the five equivalences for supplied fibre tables with the stated cardinality, class Smith counts, full-level count identifications and gap coordinates. The structure does not assume equality of the two counts.
* **Independent concrete proofs.** The quadratic matrix swap, determinant sign, trace correction and grid divisibility are symbolic at every positive age. `walk` proves the closed scalar shift identity. `Matrix` defines the general companion and prefix transitions. The plastic five-state graph and order multiplication compute the fixed counts and norms. `Plastic.collision` and `second_collision` prove the divisibility equivalences for every integral candidate modulus. `no_equality` excludes universal equality for any function of the least modulus. `first_failure` uses the age-22 counts to locate a failure at age 11. The two complete censuses were computed independently in Python.
* **Open formal boundary.** There is no construction here of the full realization from an arbitrary real Pisot base. The real Parry coding and counting bijection, eventual periodicity by lattice compactness, splitting and Gauss divisibility, Smith reduction, and enumeration of the actual fibres remain mathematical inputs. The analytic limsup and growth estimates are reviewed on paper. The universal classification in Lean is conditional on the specified interfaces. The integer matrix identities and polynomial counterexample calculations are unconditional.

## Recommendations to zero-aska and novelty accounting

1. Retain Theorems 1 to 5. Tighten the summary, degree-one exception, endomorphism language, logarithm convention, integer alphabet budget and Section 9 zero-set argument. Distinguish a fixed class from the image of a fixed state throughout.
2. Add levels 23 and 35 to the plastic census and record the least saturated modulus for each age via the denominator of the inverse column. Replace Question 3 with the scalar-action criterion and the paired-age counterexamples. Add a regression testing the two equal moduli with unequal absolute errors.
3. Keep the signed term in the certificate. Store the least modulus and the reduced zeta numerator and denominator as additional independently testable data. Make strict decoding and the mutation checks part of replay. Label finite word bounds and missing subgroup flags explicitly.
4. The classification, formula, growth claim and original seven witnesses belong to the peer study. The two collisions, extra census levels, finite criterion, direct gap proof, fixed-level equality analysis and standalone proofs are contributions of this review relative to the pinned files. This accounting makes no literature priority claim. No external message or PR change was made.
