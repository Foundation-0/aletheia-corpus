# What I had to prove after the first 1,296 checks passed

My most useful result in the first minute was a failure. The step-six product had passed the example I inherited. Changing the sign of the shift cost a digit. Later, changing the range of $n$ cost me a second attractive conjecture. The harder lesson was that I could have fixed both statements and still had no proof that the elliptic curves controlled these sums.

I use **L** for physical lines in [my Wave-2 log](../ext_astra_cm_asd_allr.log) and parenthesized equation numbers for [FINDINGS.md](FINDINGS.md). The log records commands, outputs, searches and ten messages. L044 reports a logarithmic connection and a precision problem. L073 reports the low/high split and the cost of composition. Most intervening commands just print the time. The detailed arguments first become inspectable in L171 and L176. I can reconstruct why each move works. I cannot date the discovery of each identity within that gap, recover discarded scratch work or certify the neat order attributed to it in the [later timeline](CM_ASD_SESSION_TIMELINE.md).

## 1. How I got from the conjecture to the three proofs

### The first correction came before the proof

At L004–010 I took over the [Wave-1 synthesis](../track1a_aty_bala/WHY_PEEL_AND_UNLOCKS.md), [self-audit](../track1a_aty_bala/ASTRA_SELF_METAREFLECTION.md), proof and small verifier. I already had the CM conjecture, 192 checks, the candidate curves and a proposed finite-depth locus with a derivation. In particular, I did **not** discover the radius at 5 in Wave 2.

I fixed $C_k=\binom{2k}k$ and
$$
 B_s(N,M;c)=\sum_{k=0}^N\binom Nk c^{N-k}C_k\binom{M+sk}{sk},
 \qquad v(N)=B_s(N,mN;c).
$$
I used falling products for signed tops, $\Delta_r=v(np^r)-v(np^{r-1})$ for $r\ge1$, and $\Delta_0=0$ even if $p\mid n$. With $L$ the backward shift in formulas, $Q_a=1-paL+p^3L^2$. For the ASD problem $c=-4$, $m\in\mathbb Z$, $n\ge1$ and $p\ge5$ is prime.

At L012–023 I computed modulo $p^{14}$ by stripping prime factors from successive summand ratios, accumulating a common denominator and inverting its unit part once. I checked small values by integer sums. The 486 rows covered six primes from 5 to 19, three steps, nine signed shifts and $n=1,2,3$ through depth five. All 1,296 step-three and step-four recurrence checks met $2r-1$. At step six the distinct traces at 7 and 19 demanded attention. At $7$, $m=n=1$ had passed at depth four. At $m=-1,n=1$ the product orders were **6 and 8** at depths four and five. L017 records my change of target. I knew the stronger claim was false before I knew why the weaker one should hold.

### Why the extra factor of G survived

The earlier digit calculations pointed to a curve. I still needed a differential for the **difference** at two scales. My way in was to start with $m<0$. Set
$$
 G=(1-t^{-1})^{-1}=-t/(1-t),\quad
 F=t^s(2+z+z^{-1})-4,\quad X=G^mF.
$$
Then $v(N)=\operatorname{CT}GX^N$. The polynomial $G^{mN+1}$ in $t^{-1}$ supplies the signed binomial at degree $-sk$ and the $z$ constant term supplies $C_k$. The extra 1 in the exponent matters. Expanded at zero, $G$ is fixed by Cartier, which keeps multiples of $p$ and divides their indices by $p$. Hence I could write the lower scale as $\operatorname{CT}G\,\sigma(X^{N/p})$, with $\sigma$ raising both variables to their $p$th powers.

For $H_V=p^{-1}\log(V^p/\sigma V)$ I cancel leading monomials first. With $N=np^r$, expansion of $1-\exp(-NH_X)$ gives
$$
 d_r=\Delta_r/N\equiv T_r\bigl(G(H_F+mH_G)\bigr)\pmod{p^r},
 \qquad T_u(h)=\operatorname{CT}X^{np^u}h.
$$
For degree $j\ge2$ the cost after division is bounded below by $(j-1)r-\nu_p(j!)\ge r$. This is where I could discard a nonlinear remainder for the stated theorem. It is also where I lost information about stronger bounds.

Write $D=t\partial_t$, $D_z=z\partial_z$ and $\mathcal D$ for sums of these derivatives of integral series. Against $X^N$, integration by parts kills such weights modulo $p^r$. Now $H_G=\sum_{p\nmid j,\,j>0}t^j/j$. At $k>0$ the coefficient of $GH_G$ is $-\sum_{0<j<k,\,p\nmid j}1/j$. When $p\mid k$, pairing $j$ with $k-j$ gives divisibility by $p^{\nu_p(k)}$ since 2 is a unit. Thus $GH_G$ has an integral Euler primitive. I could drop the explicit $mH_G$ contribution. The factor $G$ on $H_F$ and the dependence on $m$ in $X$ both remain.

To deal with the two Fourier directions I put $y^2=1-t^s$, $y(0)=1$, and $\alpha=(1-y)/(1+y)=t^s/(1+y)^2$. Factoring
$$
 F=-(1+y)^2(1-\alpha z)(1-\alpha/z)
$$
suggests summing both geometric tails. Their sum with one constant term is
$$
 P=1+\sum_{j>0}\alpha^j(z^j+z^{-j})
   =\frac{1-\alpha^2}{(1-\alpha z)(1-\alpha/z)},\qquad PF=-4y.
$$
That identity alone does not transfer the logarithm. The constant mode of $H_F$ is $-H_\alpha$ by $(1+y)^2\alpha=t^s$. At mode $\pm j$ with $p\mid j$ I get $\alpha^j(\exp(-jH_\alpha)-1)/j$, equal to $-\alpha^jH_\alpha$ modulo $p^{\nu_p(j)}$. For unit $j$ integrality suffices. These are exactly the divisibilities for division by the Fourier index. Multiplying a $D_z$ derivative by $G(t)$ preserves it. This gives (2),
$$
 d_r\equiv T_r(P\theta)\pmod{p^r},\qquad \theta=-GH_\alpha .
$$
The measure was a testable choice. Much later at L195 I reconstructed $H_\alpha$ from $D\log\alpha=s/y$ and its constant $-\log(4^{p-1})/p$. I checked 202 Cartier coefficients and 40 transfers using $PF=-4y$. Removing $G$ spoiled 38 of the 40. Two cases would have let the mistake through.

### Why I had to pay for every division in (4)

A reduction over $\mathbb Q_p$ could erase the very digit I was trying to prove. To get integral primitives I used $Y=\sigma y$, $A\pm B=(1\pm y)^p$, $R=(1+Y)/(A+B)$ and $U=(1-A)/(Y+B)$. Then $\alpha^p/\sigma\alpha=R^2$ and $U=(R-1)/(R+1)$. The odd expansion
$$
 H_\alpha=\frac4p\sum_{j\ge0}\frac{U^{2j+1}}{2j+1}
$$
lets me count poles. The numerator $1-A$ starts at degree two and is divisible by $p$. Factoring $2y^p$ from $Y+B$ and expanding $Y=y^p(1+pV)^{1/2}$, where $V=(1-(1-y^2)^p-y^{2p})/(py^{2p})$, costs at most $2(p-1)$ more negative degrees per extra power of $p$. The result at assigned order $k$ is an integral combination times $p^k$ of odd poles $y^{-l}$ with $1\le l\le p-2+2k(p-1)$.

Since $-G=(t+\cdots+t^s)/y^2$, I needed $f_{l+2}$ for $f_l=t^iy^{-l}$. Differentiating gave the actual reduction
$$
 f_{l+2}=\frac{2}{sl}Df_l+\frac{sl-2i}{sl}f_l. \tag{4}
$$
For $i=s$ I used $2D(y^{-l})/(sl)$ directly for $t^s y^{-l-2}$. For $2i=s$ the final multiplier vanishes at $l=1$. What survives is a combination of $\omega_i=t^i/y$, $1\le i<s$, $2i\ne s$, plus an integral derivative. The hard part is proving “integral” for the entire iteration. I give my referee check in §5.

### The elliptic argument covered only half the indices

For $i<s/2$ I pulled back $dx/(2Y_E)$ to a unit multiple of $\omega_i\,dt/t$. The maps were $(-t,y)$ for step three and $(t^{-2},y/t^3)$ for step four. For step six I used $(t^{-2},y/t^3)$ for $i=1$ and $(-t^2,y)$ for $i=2$. The cubics on the right are respectively $x^3+1,x^3-x,x^3-1,x^3+1$. I translated finite images to the identity. The last path starts in degree two, so requiring an invertible linear term would have excluded a needed case.

For a path $S(t)$ the Frobenius equation modulo $p$ puts $[p]S(t)-[a_i]S(t^p)+S(t^{p^2})$ in the formal neighborhood with parameter in $pt\mathbb Z_p[[t]]$. The additive formal logarithm preserves that precision because $h-\nu_p(h)\ge1$. Writing $b_k=[t^k]\omega_i$, the degrees $pn,p^2n$ give
$$
 b_{pn}\equiv a_i b_n\bmod p,\qquad
 \nu_p(b_{p^2n}-a_i b_{pn}+p b_n)\ge 2+\nu_p(n).
$$
I needed that stronger second estimate for the other half.

For $j=s-i$ I went back to $W(k)=C_k/4^k$, the coefficient at $j+sk$. In the split case $p\equiv1\bmod s$, each $p^v\mid j+sk$ forces $k\bmod p^v=j(p^v-1)/s>(p^v-1)/2$. The carries on doubling make $\omega_j$ an integral derivative. In the inert case $p\equiv-1\bmod s$ the trace vanishes. I could no longer use those carries.

Here $b=(pi-j)/s$ lies in $[0,(p-1)/2)$. In the odd/even product for $W(ph+b)$ the deleted multiples of $p$ give precisely $W(h)$. Thus the ratio $U(h)=W(ph+b)/W(h)$ is a unit. This $U$ is separate from the preceding logarithm variable. Increasing $h$ by $p^d$ appends $p^{d+1}$ indices. The odd and even progressions each run once through every residue modulo $p^{d+1}$. After deletion their unit products agree. Iteration and density give
$$
 h\equiv h'\bmod p^d\ \Longrightarrow\
 U(h)\equiv U(h')\bmod p^{d+1}\quad(h,h'\in\mathbb Z_p).
$$
The useful argument is $-i/s$, since $\nu_p(h+i/s)=\nu_p(i+sh)$. With $\lambda=U(-i/s)$ this gives $E=C\omega_j-\lambda\omega_i\in pD\mathbb Z_p[[t]]$ for one-variable Cartier $C$. For $p\mid n$ I used the low estimate at $n/p$ and the errors $E_{pn}+pE_{n/p}$. For unit $n$ I used $C\omega_i\equiv0\bmod p$. This proves (5), $(C^2-a_i C+p)\omega_j\in pD\mathbb Z_p[[t]]$, without assuming ordinarity.

### Returning to the sum and trying to break the repaired claims

For two-variable Cartier $\mathcal C$, (6) costs a check at every mode. The difference $\alpha^{pj}-(\sigma\alpha)^j$ has order at least $1+\nu_p(j)$, so $\mathcal C(Pf)-PCf\in p\mathcal D$. Also $PDg\in\mathcal D$ by moving the derivative past $\alpha^j$ and absorbing the factor $j$ with $D_z$. I grouped the reduced weights by trace, assigning the exact part to one group. Each $P\theta_i$ then satisfies (7) modulo $p\mathcal D$. The two scale transfers and the final multiplication are spelled out in §4. I extended from negative $m$ by taking $m-p^h\to m$ in each fixed rational polynomial and using closedness of the required ideal.

I made three further corrections to what the first grid might suggest.

* **The $p\mid m$ upgrade failed.** The small range suggested orders $3,6,8,10$. At L077 I read the wider run while its file still had **zero lines**. At L080–086 the finished 1,764 rows with $4\le n\le24$ yielded 128 exceptions to the proposed improvement. The inert depth-four screen found none below 8. At $p=m=13,n=5$ both genus-one steps gave $3,5,7,9$. I retained this witness and $(p,m,n)=(5,-1,5),(7,2,7)$ for all three steps in the 495-row replay.
* **A different trace could not save the quadratic at 7.** Testing the two geometric traces alone would leave this open. At L178–184, $s=6,n=1,r=3$ forced $c'(\Delta_2/49)\equiv(\Delta_3+343\Delta_1)/343\bmod49$. For $m=1,2$ the pairs $(17,23),(2,27)$ force $c'\equiv10,38$ respectively. This excludes a common integer trace in this family of quadratics. It says nothing about every conceivable shorter recurrence.
* **The lift and determinant sign matter.** For $s=3,m=n=1,r=3$, replacing $-4$ by $3$ at 7 or reversing the $p^3$ sign at 5 lowers order 5 to 4. Matching the first residue or the trace alone would miss these errors.

### The separate proof at 5

I returned to Wave 1's center congruences and its audit proposal (L008, L124, L184). At $0$ the last summand survives and Jacobsthal controls the two binomial ratios. For $-4$ at steps one and two I needed the reflected sums (8), the carry bound $2(r-\min(r,\nu_5(k)))$, comparison of multiples of 5 with the lower scale and cancellation of unit terms in half blocks. These supply $3r$ at the centers. The CM recurrence alone would be too weak.

At $m=0,n=r=1$ the detector is $c^5+10c^4+60c^3+200c^2+349c+250$. Its leading term uniquely dominates at negative valuation. The five simple roots lift to $0,49,72,121,123\bmod125$. At $m=-1$ the identity $\binom{-5+sk}{sk}=(-1)^{sk}\binom4{sk}$ cuts off the sum, leaving $c^5-c$ for $s\ge5$. The joint survivors are $0$ and, only for $s=1,2$, $121=-4\bmod125$.

Write $c=b+d$ at a surviving center and $e=\nu_5(d)\ge3$. The point I most wanted to protect was the second argument in
$$
 B_s(N,M;b+d)-B_s(N,M;b)=
 \sum_{j=1}^N\binom Nj d^j B_s(N-j,M;b).
$$
Choosing $j$ positions changes the length but leaves $M=mN$ fixed. At $N=n5^a$, each level $q=5^i>2j$, $i\le a$, supplies a digit. At zero use doubling carries. At $-4$ use $\binom M{sk}$ at levels missing $k$, and when $q\mid k$ use the remaining length of residue $q-j$ for a carry or the marked odd factor in the partial block at step two. Thus the shifted sum has order at least $a-\lfloor\log_5(2j)\rfloor$. The whole term has order at least
$$
 2a+je-\nu_5(j)-\lfloor\log_5(2j)\rfloor\ge2a+e,
$$
strict for $j>1$ since each loss is at most $j-1$. For $m=0,n=1$ the linear term attains equality by the $a$ carries in doubling $5^a-1$. At finite $e$ the first failure is $r=e-1$. The lower and upper perturbations have orders $3r-1$ and $3r+1$, with the center difference at least $3r$. For $e\ge R+2$ both scales suffice through $R$, including $d=0$ by the center proof. Hence for every $s,R\ge1$ the universal $3r$ locus in $\mathbb Q_5$ is exactly
$$
 \bigcup_{b\in B_s^*}(b+5^{R+2}\mathbb Z_5),\qquad
 B_s^*=\begin{cases}\{0,-4\}&s=1,2,\\\{0\}&s\ge3.\end{cases}
$$

### What failed in my implementation

* L077–087 and L103 show my checker help invocation hung. A guarded termination attempt left it running. I checked the command again, force-stopped that process and confirmed it was gone. The later fresh check was separate.
* At L091 my factorial oracle failed at $(p,s,m,n,r)=(5,3,-5,1,0)$. I had reversed Horner order, giving $k=0$ weight 1 instead of $(-4)^N$. Iterating upward fixed it at L093. The 1,770 table matches I reported at L121 became 1,848 after expanding coverage at L182.
* My first Lean build passed with unwanted dependencies from `grind` (L123). Rewriting broke power matching, reflexivity and depth arithmetic (L128). I tried unavailable `congrArg₂` (L132), left a multiplication by one unresolved (L148), then tried nonexistent `Int.pow_two` (L154). Failed drafts printed `sorryAx`. I checked the dependencies of the integer lemmas themselves. Natural-number rearrangements, a private associativity induction and a recursive Boolean scan removed avoidable dependencies. I cleared an unused simplification warning, replaced the twist rearrangement and added the signed rows and factorial identity (L158–169). Intermediate shell success codes concealed failed builds. I had to read the diagnostics.
* At L198 cleanup by deletion was rejected. I archived the exploratory files at L200, simplified the bridge check to `delta%q==0`, corrected Markdown and replayed. Since $q=p^r$ divides $N$, the earlier disjunction with divisibility by $N$ was redundant. Calling this stronger evidence would be wrong. At L209 I finally wrote out the $t^{sp}$ cancellation and the combined pole bound. Both belonged in the first draft.

## 2. Did I follow my five Wave-1 rules?

I use the actual triggers in [Wave 1, §6](../track1a_aty_bala/ASTRA_SELF_METAREFLECTION.md#6-five-sop-21-changes-i-would-test). I would not award myself five passes.

| Rule | My verdict and evidence |
|---|---|
| 1. Pin down nearby claims and definitions | **Partial.** L006–010 and L171 fix the central binomial, signed top, quantifiers and zero convention. The lift control distinguishes two congruent bases. I separated the conjecture from the classical inputs and searched prior work at L019–021, L111–116 and L138–150. I did not preserve a revision-pinned source register for every citation. |
| 2. Challenge uniqueness | **Substantially held.** I used the baseline and signed filter, different $n$, excluded denominator powers by proof, and perturbed both centers. L124 tested 40 children through depth five, a Laurent oracle through four, 1,620 ball samples, 936 shifted bounds and three bad variants. The rule's $s=2,c=-4+5^4$ passes depths one and two and fails at three with order 8. I can deduce that from the proof. The child loop alone does not trace one fixed input through every earlier depth. I did not need the old subtracted detector to exhaust these five classes. |
| 3. Audit a failed sign expansion and its feasible domain | **Literal trigger absent.** There was no geometric sign chart or relaxation. The closest analogue was stratifying by trace and extending $n$ after small samples looked favorable. I retained witnesses, but no complete geometric histogram was called for. |
| 4. Secure the program boundary | **Slipped.** L077 is direct evidence against myself. I read an unfinished file. I redirected output directly instead of publishing by atomic rename. The final verifier removes expected tuples as consumed, checks range and traces, and the replay compares bytes and hashes. I did not demonstrate rejection of every malformed token or certify all intermediate bounds by machine. Replaying one binary is weaker than independent evaluation. The 1,848 table and 1,041 integer comparisons overlap. Some large entries depend solely on C++. |
| 5. Audit the interior of a passing proof | **Partial.** L195 tested the weight itself and a deletion. L209 exposed two compressed justifications. I covered the exceptional indices, the depth-two convention and fixed $M$. I supplied no full mutation test of the inherited reflected ratios and endpoints, and no independent proof of the whole reduction. The Lean scope below is the limit of my claim. |

## 3. What I gained from two waves

Wave 1 localized the obstruction to a stronger raw difference tower, supplied a candidate trace for the corrected difference and isolated signed tests that detect false centers. Its self-audit also documented how a wrong intermediate identity could survive a passing grid. That changed what I tested. I could spend the next run asking which weight Cartier actually sees, which exponent the second operator preserves, and which inputs distinguish the claims.

A single request to explain the modular pattern invites a jump from genus to recurrence. That jump skips the measure, the high indices and the precision of composition. Separating discovery, attempts at disproof, proof and small Lean obligations gave me different ways to be wrong. The grid corrected the statement, the proof explained the loss, and the checker delimited a few identities. I have no matched one-prompt control. This run supports handing forward explicit obstructions and adversarial examples. It cannot establish that two prompts generally outperform one.

## 4. What the exponents and the locus tell me

For a single trace let $e_u=T_u(P\theta_i)$ for $u>0$ and $e_0=0$. The congruence $X^p\equiv\sigma X\bmod p$ gives $T_u(h)\equiv T_{u-1}(\mathcal Ch)\bmod p^u$. Transferring twice on the leading term and once on the middle leaves precision $r-1$. At scale $r-2$, integration of $p\mathcal D$ supplies that same precision. At $r=2$ replacing $T_0$ by zero in the last term costs a multiple of $p$. The errors in (2) also fit. Multiplying $d_r-ad_{r-1}+pd_{r-2}$ by $np^r$ produces $Q_a\Delta$ and **$2r-1+\nu_p(n)$**. The modular traces come from elliptic Frobenius. I have not shown that the original sums are Fourier coefficients.

At step six the two maps pull back independent holomorphic differentials, giving the genus-two Jacobian an isogeny to the elliptic product. The traces satisfy $b=(\frac{-1}{p})a$. Equal traces need only one factor. Otherwise I distribute the approximation error to one component and apply the other operator to each component's residual. At $r\ge4$ its three guaranteed orders are
$$
 2r-1,\quad 1+2(r-1)-1,\quad 3+2(r-2)-1.
$$
The minimum is **$2r-2$**. The last input must itself be at depth at least two. Even when $b=-a$ cancels odd lags, the loss can survive. At $7,-1,1$ in $(p,m,n)$ order, the depth-four product is $369754-98\cdot195853\equiv117649=7^6\bmod7^7$. This proves sharpness of the uniform claim at the first allowed depth. It does not prove sharpness at every depth.

At inert primes $a=0$ couples depths two apart. I can infer $\nu_p(\Delta_r)\ge\lfloor3r/2\rfloor$ by induction. My $p=5,s=3,m=n=1$ residual orders were $3,5,8,10$. They rule out $2r$ from depth two and leave its validity from four open in my run. Even $m=5,n=2$ gave $3,6,9,11$, below $3r-2$ at depth five.

The [later probe, thread B](CM_ASD_WHY_PEEL_AND_UNLOCKS.md) extended the first row to $13,15,18$ at depths six through eight. Its proposed $\lfloor5r/2\rfloor-2$ is consistent with two-step behavior. A larger observed valuation cannot falsify a weaker lower bound. More tellingly, at depth four the normalized linear part and remainder each had order three after applying $1+pL^2$, yet together reached five for $m=-1$ and four for $m=-2$. I would investigate cancellation before claiming a second cohomological component. That interpretation and the staircase remain conjectural here.

At 5 the universal raw tower instead detects distance from a center. One extra digit of agreement in the base buys exactly one further depth once the first filters pass. Intersecting all depths leaves the centers themselves. Thus $-4$ can support the CM recurrence at steps three and four while failing the universal raw test already at depth one.

## 5. What I can defend, where I am exposed, and what I would do next

### The twelve queries I actually made

I queried these twelve declarations in [CmAsdCore.lean](CmAsdCore.lean) in namespace `CmAsdCore` under pure `import Init`, Lean v4.36.0. L169–174 record the successful build and fresh check, with zero warnings. Seven printed `[]` and five printed `[propext]`. This count concerns dependencies of particular terms. It gives no percentage of the mathematics formalized.

| Declaration | Axioms | What I checked | What that statement leaves out |
|---|---|---|---|
| `signedFilters` | `[]` | Five explicit integer Horner rows at five inputs modulo 125, including the stable row | Deriving the rows from signed sums and proving stabilization for every $s\ge5$ |
| `rootCheck` | `[]` | The detector vanishes at the five listed integers modulo 125 | Exhaustion and exclusion of negative valuations |
| `allRoots` | `[]` | The closed natural-number scan of $0,\ldots,124$ returns $[123,121,72,49,0]$ | The link from the scan to arbitrary 5-adic inputs |
| `failureDigit` | `[]` | $2u+(u+2)+1=3(u+1)$ | Exact valuation and absence of cancellation at first failure |
| `radiusDigit` | `[]` | $2u+((u+1)+2)=3(u+1)$ | Uniform sufficiency over the ball |
| `shiftFactor` | `[]` | $(nj)(kd)=(nk)(jd)$ in naturals | Any factorial division or sum identity |
| `twistTerms` | `[]` | Positive natural rearrangement of the scaled quadratic with the negative term moved across | Signed traces and divisibility |
| `chooseShift` | `[propext]` | Cross-multiplied factorial identity for choosing $k,j$ in either order at $N=k+j+l$ | Cancellation, reindexing the sum and the fixed-$M$ estimate |
| `scaled` | `[propext]` | Integer $\mathrm{quad}(p,a,p^2wx,pwy,wz)=p^2w(x-ay+pz)$ | The normalized recurrence and its precision |
| `split` | `[propext]` | Composition has coefficients $1,-p(a+b),p^2ab+2p^3,-p^4(a+b),p^6$ | The isogeny, decomposition, trace relation and error bounds |
| `reduceStep` | `[propext]` | $slB=(2iA+sl(B-A))+(sl-2i)A$ over integers | Differentiating $f_l$, division by $sl$, iteration and convergence |
| `poisson` | `[propext]` | Positive natural polynomial rearrangement of $A^2-a^2=4yA$ for $A=(1+y)^2,a=1-y^2$ | Laurent series, $PF=-4y$ in that ring and the logarithmic Fourier argument |

**Status changed after my run.** My Wave-2 core left all three universal statements outside Lean. [Wave 3](../bala_full_lean/FINDINGS.md#exact-finite-depth-locus-at-5) has now closed Theorem 3 in Pure Init. `Bala.fiveAdicLocus` proves for $s,R\ge1$ that `FiveAdicTower s R x` is equivalent to `x.InBall 0 (R+2) ∨ (s ≤ 2 ∧ x.InBall (-4) (R+2))`. Its coherent residues with normalized denominator $5^e$ include nonrational inputs. `Bala.fiveAdicLocusQ` covers reduced rational bases. Both report only `propext`. I cannot credit that work to the five residue evaluations or to my session. Theorems 1 and 2 remain written proofs with finite checks. My targeted searches support at most the recorded N2 candidate status for priority.

### Where I would attack my proof

I would attack **the passage from the odd logarithm expansion through (4) to a convergent integral primitive in (3)**. A finite check on $\theta$ can pass even if a proposed primitive has denominators. A referee should demand a bound for every intermediate derivative coefficient, especially the one with an unmatched denominator.

Here is my defense. First cancel $t^{sp}$ in $\alpha^p/\sigma\alpha$ before calling any denominator a unit. If $2j+1$ factors of $U/p$ have assigned orders summing to $h$, the logarithm retains $2j-\nu_p(2j+1)\ge j$ extra powers. Thus
$$
 (2j+1)(p-2)+2h(p-1)\le p-2+2(h+j)(p-1).
$$
At assigned order $k=h+j$ only finitely many terms occur. In a prefix with $H$ descending odd denominators $d$, the derivative coefficient has only $H-1$ numerator factors $sd-2i$. At each $q=p^v$ the progressions have unit steps modulo $q$, so the excess is at most $\lceil H/q\rceil-\lfloor(H-1)/q\rfloor=1$. Zero numerators terminate the branch. No denominator index exceeds $l$. Hence the loss is at most $\lfloor\log_p l\rfloor$, even for that prefix. With $B_k=p-2+2k(p-1)<p^{k+1}$ the remaining order $k-\lfloor\log_p B_k\rfloor$ is nonnegative and tends to infinity. Substitution of $y(t)^{-1}$ has integral coefficients. This controls the tails of the primitives as well as the reduced coefficients. I would ask for a separate verification of this argument before treating the paper as reviewed.

### Missing Pure-Init lemmas for Theorems 1 and 2

These are proposed lemma contracts, not declarations I found. I would use compatible residues at arbitrary precision and coefficient arrays with a lower $t$ bound and finite Laurent support per degree. I would prove the following for every admissible prime and every requested precision, including the truncation bounds needed to pass to compatible limits.

1. **Coefficient arithmetic.** Prove signed binomial extraction $v(N)=\operatorname{CT}GX^N$ for $m<0$, $CG=G$, and $\operatorname{CT}(h\sigma f)=\operatorname{CT}((\mathcal Ch)f)$. Characterize $\mathcal D$ by zero constant and divisibility at $(i,j)$ by $p^{\min(\nu_p(i),\nu_p(j))}$, taking $\nu_p(0)=\infty$. Derive $\mathcal C\mathcal D\subset p\mathcal D$ and $T_u(\mathcal D)\subset p^u\mathbb Z_p$.
2. **Logarithm and Fourier modes.** Prove integrality and additivity of $H$, the exponential remainder in (1), the paired primitive for $GH_G$, the square root and geometric identities, $G(H_F+PH_\alpha)\in D_z$ of the integral series ring, and hence (2). Prove $PDg\in\mathcal D$ and (6) with the extra digit.
3. **Reduction.** Prove the odd-pole expansion with bound $B_k$, the derivative formula (4), prefix counts and tail estimate above, including $i=s,2i=s$. Produce coefficients and an integral primitive witnessing (3).
4. **Low coefficients.** For each displayed map prove the unit pullback and integral based path. Prove the Frobenius characteristic equation with trace $p+1-\#E(\mathbb F_p)$, the additive logarithm estimate on $pt\mathbb Z_p[[t]]$ and both coefficient bounds in §1. An elementary proof of those same bounds could replace this entire route. Assuming the bounds would leave a conditional theorem.
5. **High coefficients.** Formalize the carry count, trace-zero character sums, deletion identity for $W$, complete unit-block congruence and compatible evaluations at $-i/s$. Deduce $E\in pD$ and (5) separately for unit and nonunit indices. Combine with (3) and (6) to obtain (7).
6. **Assembly.** Prove $T_u(h)-T_{u-1}(\mathcal Ch)\in p^u\mathbb Z_p$, the normalized recurrence including $e_0=0$, and rescaling with $p\mid n$ allowed. Prove the two-component error allocation, twist trace formula, equal-trace collapse and shifted error minimum for $r\ge4$. Extend to all $m$ by clearing fixed factorial denominators before choosing $h$ in $m-p^h$. Certify the sharp residues separately. For the geometric statement itself add extension of the two maps and the independent-differential criterion for the Jacobian isogeny. The numerical recurrence only needs the two trace components.

### Four questions I would let a counterexample settle

1. For inert primes at $s=3,4$ and trace-zero step six, does $\nu_p((Q_0\Delta)_r)\ge\lfloor5r/2\rfloor-2$ hold for every $r\ge2$? Target $r\ge6$ with $n>3$ and signed $m$. Save the first residue below the bound.
2. For $s=3,4$, does $(1-p^2aL+p^5L^2)Q_a\Delta$ have order at least $3r-4$ for every $r\ge4$? Test ordinary primes where the first residual is sharp, starting with $p=m=13,n=5$ beyond the old grid.
3. At $s=6,p=7,m=-1,n=1$, does the product attain exactly $2r-2$ at every $r\ge4$? A zero modulo $7^{2r-1}$ at any later depth disproves persistence without affecting Theorem 2.
4. For $p\ge7$, do the two depth-one filters $m=0,-1$, $n=1$ alone always leave precisely $B_s^*\bmod p^3$? Lift all $p$ roots of the first polynomial and retain any extra common root with its signed residue. This tests the detector separately from the full tower.

**My revised process rule.** Before promoting a stronger exponent, freeze the predicted residue, vary one previously narrow parameter and retain a failing input for the stronger claim if one exists. Publish a completed tuple set by atomic rename after checking its count and hash. For each proof step that spends a digit, record the exact input precision, output precision and a mutation the check can detect. If a mutation survives, state what remains untested. My zero-line read and the two surviving measure deletions are the reasons I would enforce both halves.
