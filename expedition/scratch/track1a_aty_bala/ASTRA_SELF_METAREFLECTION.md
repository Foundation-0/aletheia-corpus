# LPI-86 | How two exact proofs survived their first audit

**Track 1A · 15 December 2026 · First-person reconstruction of the session labeled `gpt-6.3-astra`**

I reported an arithmetic transformation before the first recorded base scan. I had a passing arithmetic grid while two statements in my proof were false. In geometry I had 16 successful sign expansions before the seventeenth exposed a missing constraint. These three facts determine how much credit I give the experiments. They diagnosed where to look and sometimes ruled out an entire method. They could certify a theorem only after I had proved what their inputs covered.

[Discovery](#1-what-actually-happened) · [Workflow](#2-what-the-workflow-contributed) · [Transfer](#3-what-this-result-predicts-about-other-problems) · [Interpretation](#4-what-the-classifications-mean-and-what-w-overstates) · [Questions](#5-four-falsifiable-questions) · [SOP-21](#6-five-sop-21-changes-i-would-test) · [Replay](#replaying-the-new-checks)

## Evidence and scope

The first person refers to the recorded investigator’s actions and public claims. I can reconstruct a mathematical dependency, date a command, or compare two versions of an argument. I cannot date an unrecorded insight or recover an inner monologue. My judgments about risk below refer to identifiable gaps in a proof or failures of a test.

- **T** is the [session timeline](ASTRA_SESSION_TIMELINE.md). **L031**, for example, is physical line 31 of the [discovery log](../ext_astra_track1a_aty_bala.log), using T's numbering. I checked the underlying commands and outputs where the distinction matters. T places the run at approximately 09:15–09:41:07 UTC. Most items carry no clock reading. The explicit clocks include 09:24:50 at L088, 09:33:19 at L141, 09:34:16 at L150 and 09:39:29 at L198. A command's start and its returned output can be many lines apart.
- **F** refers to lines of the [audited findings](FINDINGS.md). **P** refers to the [original brief](../PROMPT_ASTRA_TRACK1A_ATY_BALA.md). **A036**, for example, refers to the [second run](../ext_astra_track1a_phase2.log), commissioned by the [follow-up brief](../PROMPT_ASTRA_TRACK1A_PHASE2_FINISH.md) after a 1,560-second timeout. T places the repairs around 09:45–09:46 UTC. A088 records 09:53:55. The second pass was a directed self-audit with access to the first draft. The record does not show a blinded independent review.
- **W** refers to [WHY_PEEL_AND_UNLOCKS.md](WHY_PEEL_AND_UNLOCKS.md), which appeared during this audit (SHA-256 prefix `d579d415ec25`). I examine its claims in §4. I checked the [Phase 2 hashes](verification/phase2.sha256) and all three factor hashes. I label calculations made for this reflection **new** and give replay code at the end. They do not establish what the earlier investigator knew.

| Result I can defend | Boundary of the evidence |
|---|---|
| **B**, F15–31, 160–203. For fixed $s\in\mathbb Z_{\ge1}$ and $c\in\mathbb Q$, the $p^{3r}$ congruence holds for **every** $m\in\mathbb Z$, prime $p\ge5$, and $n,r\ge1$ exactly for $c=0$ or $c=-4$ with $s=1,2$. | Written proof after two repairs. The endpoint uses $0^0=1$. The central factor is fixed. |
| **A**, F222–248, 259–365. For four distinct finite points of one totally geodesic hyperbolic plane, $D_4^2\ge\prod_i D_3(q_{\widehat i})\ge1$ and $D_4\ge1$. Both inequalities in the chain are strict off the all-collinear locus. | Exact computer-assisted proof. The noncoplanar four-point C3 question remains outside the certificate. The larger sizes and symplectic ranks in F391–399 are samples. |
| **Lean 4.36.0**, L205–207, A029–042, F401–407. The discovery run printed 13 arithmetic and 9 geometric dependency checks. Phase 2 added the query for `Bala.naturals`, making 14 and 9. | `#print axioms` reported the result in words. The later [collector log](verification/axioms.log) contains 40 literal `[]` lists, including private and generated declarations. Neither complete theorem is kernel-checked. Candidate priority remains unestablished for both (F384–389). |

## 1. What actually happened

### The problem changed before the computation started

P19–35 supplied a successful sibling, a suspected break at step three, and a request to test a rescue. The underlying portal reported $15/15,15/15,3/15,4/15,3/15$. P21 associated the arithmetic with 655. P25 floated a version in which two binomials change. At L004–012 I read the records. **655 concerns Tarłowski's determinants. 659 concerns Li's binomial family.** The portal counts are passes, with insufficient coordinates to reconstruct those 15 cases (F5, [portal records](../../cartography/frontier_portals.md#L5769)). Calling them failure counts or 15 specified primes would distort the evidence.

At L016–028 I checked the challenges and read Wentao Li's account of the $s=1$ proof. It already gave the reflected sum, the single-binomial difficulty and the reciprocal-square half blocks, crediting earlier work (L027, F7). The other Bala repository concerned A357508 (F9). By L031 I had committed to
$$
 C_k=\binom{2k}{k},\qquad
 B_s(N,M;c)=\sum_{k=0}^N c^{N-k}\binom Nk\binom{M+sk}{sk}C_k,\qquad
 v_{m,s}(N;c)=B_s(N,mN;c).
$$
I use falling binomials for signed tops and write $\Delta_r=v_{m,s}(np^r;c)-v_{m,s}(np^{r-1};c)$, suppressing the fixed inputs. The two interpretations agree at $s=2$ and disagree elsewhere. A successful sibling test alone could never have caught the substitution.

**The order of events matters.** L031 reports a transformation with successive ratio close to $(j-1)^2/j^2$. It does not display the square identity that T assigns to that line. L035 is the first recorded base scan. L040 already contains both `reflected` and `obstruction`, including `s*k//p`, when the main verifier is launched. L067 encodes the polynomial identity in Lean. L091–093 writes the full mathematical argument. I cannot credit the main grid with discovering either formula. It was already testing them.

Two priority corrections came later. At L064–065 I credited Svrtan's 2014 slides 7–8 with the three-point inequality and formula. At L075–089 I inspected the source of the step-two $m=2$ proof credited to DiscoCharlie, with summands $\binom nj\binom{2n}{n+j}\binom{2n+2j}{2j}$. L082 and F9 identify **PR [34346](https://github.com/lefttosolve2/open-math-agents/pull/34346)**, correcting T's `#343`. I did not rerun that project. These findings narrowed the claims of originality. Neither can explain an earlier L031 transformation.

### B. The tests distinguished three different questions

| Recorded experiment | What it established |
|---|---|
| L033–035. After a Jacobsthal search, set $n=r=1$ and scan $E_1(c)=\Delta_1(m=1)-\Delta_1(m=0)$ at representatives $0,\ldots,p-1$ for $p=5,7,11,13$. | For $s=1,2$ every representative passed modulo $p^2$. At $p=5$ only 0 and 1 passed modulo $p^3$. There were other local successes, e.g. $s=2,p=7$ gave $0,3,6$. T overstates the collapse modulo $p^2$. At $s=5,p=5$ both 0 and 3 passed, and at $s=4,p=7$ so did 0 and 3. |
| L039–044. At $p=5,m=n=r=1,c=-4$, steps 1 through 6 gave $0,2250,18460,81210,254880,646830$. | $2250=18\cdot125$ makes the uniform exponent sharp for step two. $18460=5\cdot3692$ breaks step three in the first possible digit. At $c=-27/4$ the fixed and moving versions give residues 15 and 30 modulo 125. Those are two distinct failures. |
| L040–044, F406, [parity record](verification/parity.log). Nine primes from 5 through 31, $m=-3,\ldots,5$, $(n,r)=(1,1),(1,2),(1,3),(2,1),(2,2)$ at $-4$. | Of 405 cases per step, the pass counts were **405, 405, 45, 49, 53, 46**. There were 1,296 direct matches, 558 reflection/splitting checks and 1,416 half blocks. All 45 successes at step three came from $m=0$, where the step disappears. |
| L042–043. At $p=5,n=r=1$ require all nine sampled $m$ and vary integer $c$ through $[-64,64]$. | The survivors were $-4,0$ at step two and $0$ at step three. This finite test cannot rule out a rational number arbitrarily close to zero. L043 appropriately describes a candidate argument. |

### B. Where the proof could have stopped

**First risk — a transformation with the wrong arithmetic.** P33 had suggested the square-root series. Li's example supplied a more discriminating target. A reflected term had to give two powers from divisibility and leave a reciprocal square on units. Keeping $M$ independent of $N$ makes that target visible. In the formal series for $M,N\ge0$, summing over $N$ supplies $z^k/S^{k+1}$ and summing over $M$ supplies $(1-y)^{-sk-1}$, where $S=1+4z$. Hence (L091, F33–56)
$$
 \sum B_s(N,M;-4)z^Ny^M
 =\frac1{S(1-y)}\left(1-\frac{4z}{S(1-y)^s}\right)^{-1/2}.
$$
For $s=2$ the inner radicand after clearing is $1-2Sy+Sy^2$. Matching its constant and linear coefficients forces the square $(1-Sy)^2$ with constant term 1. Its excess quadratic coefficient is $S^2-S=4zS$. Thus
$$
 S(1-y)^2-4z=(1-yS)^2-4zSy^2.
$$
This reconstructs the algebra without guessing how the first thought arose. Expansion in $4zSy^2/(1-yS)^2$ inserts $\binom M{2j}$ on extracting $y^M$. With $\ell=N-j$ the two summands are
$$
 U_j=(-1)^\ell\binom Mj C_j C_\ell,\qquad
 T_j=\binom M{2j} C_j\,4^\ell\binom{M-j-\tfrac12}{\ell}.
$$
Polynomiality in $M$ extends the identities. The half-integer factor is integral by convolution. The practical gain is the placement of the potential divisors of the successive ratio.

**Second risk — division by a vanishing summand.** For positive $M$, $\binom M{sj}$ can vanish inside the comparison. I used $M=-L$, $L>0$ and $p^r\mid L$, where $\binom{-L}{sj}=(-1)^{sj}\binom{L+sj-1}{sj}$ never vanishes. T's terminating identity concerns the *unreflected* $\binom{-L+sk}{sk}$. The useful feature on the reflected side is nonvanishing. For fixed $N$, the scale difference at $M=p^rb$ is a rational polynomial in $b$. Approximating $b$ by $b-p^d$ transfers the result by closedness of $p^{3r}\mathbb Z_p$. Clearing denominators gives the same argument finitely (F58–75, 164).

For $A_j=U_j$ or $T_j$, put $t=\min(r,\nu_p(j))$, $t=r$ at zero. Pulling $M/(sj)$ out of the first binomial gives $r-t$ powers for $j>0$. At each $q=p^a$ with $t<a\le r$, $j\bmod q$ is nonzero. The upper half carries on doubling in $C_j$. In the lower half the complementary carry comes from $C_\ell$ for $U$, or the extra marked residue $(q+1)/2$ in $\prod_{i=j+1}^N(2i-1+2L)$ for $T$ after division by $\ell!$. Thus
$$
 \nu_p(A_j)\ge2(r-t),\qquad W_j=j^2 A_j\in p^{2r}\mathbb Z_p .
$$

**Third risk — a correct congruence resting on a false equality.** For $j\ge2$, the corrected ratio at F79–91 and F166–176 is
$$
 \frac{W_j}{W_{j-1}}=
 \left(1+\frac{L}{s(j-1)}\right)\left(1-\frac{N}{j-1}\right)
 \begin{cases}
 (2j-1)/(2j-1-2N)&s=1,\\
 (2j-1+L)/(2j-1+2L)&s=2 .
 \end{cases}
$$
In L091 I dropped the $+L$ in the step-two numerator. The factor $L+2j-1$ from the two-step binomial survives division by the neighboring term. At $N=L=5,s=j=2$ my formula gave $-42/13$ in place of $-112/13$. **Both are 1 modulo 5.** The difference $70/13$ is invisible to the relevant block test. This is why even a test of the intended congruence could miss the false identity. A036 identified it and A046–049 tested the repair, including 762 exact ratios ([audit output](verification/verify_bala_audit.1.log)).

For adjacent indices in an open half of a block of length $q=p^a$, neither $j-1$ nor $2j-1$ is divisible by $q$. The weight is therefore constant modulo $p^{3r-a+1}$ along that half, even across intervening nonunits. There is no division by $W_0$. Doubling permutes all units modulo $q$, so their inverse-square sum $H$ satisfies $4H=H$. Negation identifies the two halves. As $p\ge5$, each half sum vanishes modulo $q$.

For $r>1$ a single level would leave the proof incomplete. Start at $a=r$, where a representative contributes precision $2r+r$. Passing from a parent at $a+1$ to its children changes the weight by a multiple of $p^{3r-a}$, multiplied by a half sum in $p^a$. At $a=1$ the pointwise error has precision $3r$. The nesting follows by integer division of $\lfloor2j/p^a\rfloor$ by $p$ (F91–97,178). This is the source of the full third $r$ on the units.

**Fourth risk — losing precision on multiples.** For $p\mid j$ I needed relative precision $r+2t$ since $2(r-t)+(r+2t)=3r$. Estimating $R(j)$ alone guarantees only $3t$. At $r=3,t=1$ that strategy accounts for seven of the nine required powers. Define $J(x,y)$ to be the ratio of $\binom{x+y}x$ to its $p$-scaled-down counterpart for nonnegative multiples of $p$, with zero arguments giving 1. Jacobsthal gives precision $\nu_p(xy(x+y))$. Put $R(x)=J(x,x)$. Comparing central factorials at both scales yields
$$
 R(x+y)=R(x)R(y)\frac{J(2x,2y)}{J(x,y)^2}.
$$
The large argument can be a **sum**. For $U$ take $(x,y)=(j,N-j)$. For $T$ take $(j,L)$ to reduce $R(j)R(N+L)/R(j+L)$ to $R(N+L)/R(L)$ at the required precision. The other factors $J(L,sj)$ and, for $T$, $J(N-j,j+L)$ already have it. Prefactors cancel exactly before estimating. L091 uses the ratio theorem. The self-contained paired-product proof came later at A055, F180–189.

I made a second error at $c=0$. The original draft **already included** this case. It applied the $L/(L+sN)$ reduction to the wrong upper index. At $M=-5,N=5,s=1$ the actual endpoint contains $\binom05=0$, whereas $\binom{-5}5=-126$. The repair begins at $M\ge0$ with $C_N\binom{M+sN}{sN}$ and scaling ratio $R(N)J(M,sN)$, then approaches signed $M$ from above (L091, A036, A053, F126,162). This is a failure of the uniform proof at an exceptional parameter, even though the claimed answer survived.

### B. Necessity required changing the observable twice

I first **subtracted the $m=0$ experiment**. At $n=r=1$ this removes a step-independent part. After the endpoint comparison, $\binom pk/p$ supplies $(-1)^{k-1}/k$ modulo $p$, $C_k$ removes the upper half, and the coefficient of $X^{sk}$ in $(1+X)^{mp+sk}$ gives the first surviving digit (L035, L040, L093, F128–141)
$$
 \frac{E_m(c)}p\equiv
 \sum_{k=1}^{(p-1)/2}\frac{(-1)^{k-1}}k c^{p-k}C_k
 \left[\binom{m+q_k}{q_k}-1\right]\pmod p,\qquad
 q_k=\lfloor sk/p\rfloor .
$$
This uses $c\in\mathbb Z_p$. For $s=1,2$ every floor is zero. For $s=3,4$ at 5 only $k=2$ contributes, giving $2c^3m$. In L093 the treatment of $s\ge5$ chooses $s/2<p\le s$, with 5 for $5\le s\le9$. Then $q_1<\cdots<q_{(p-1)/2}<p$. A unit $c$ gives a unique nonzero top coefficient and the polynomial cannot vanish for all $m$. This is a selected-prime argument. The prime need not work for every step.

Then I **restored $m=0$**. Subtraction had erased precisely the information needed near a nonunit. Write $A_N(c)=B_s(N,0;c)$. A denominator at the chosen prime is excluded by the unique least-valuation monic term in $A_p(c)-A_1(c)$. For $b=0,-4$,
$$
 A_N(b+d)=\sum_j\binom Nj d^j A_{N-j}(b),\qquad
 A_i(0)=C_i,\quad A_i(-4)=(-1)^i C_i .
$$
At $N=p^a$, $e=\nu_p(d)>0$ finite, the linear term has valuation $2a+e$. The higher terms lose at most $\nu_p(j)+\lfloor\log_p(2j)\rfloor<j-1$ relative to $2a+je$. At $r=e$ the lower scale therefore has valuation $3e-2$, the upper $3e$. This rules out a punctured neighborhood of 0. For $s=1,2$, $p=5$, the polynomials $E_1(c)/25$ reduce respectively to $2c^4+3c^3$ and $3c^4+3c^2+4c$. Their only unit root is $1=-4\bmod5$. Repeat the argument about $-4$ (F143–153,191–199). This step converts a residue condition into equality. A longer interval of integer trials cannot do that.

### A. The sign problem changed its domain three times

In a real lift of the ideal circle each edge denominator occurs twice in the deletion product. The sign question reduces to
$$
 F=N_{1234}^2-N_{123}N_{124}N_{134}N_{234}\ge0
$$
after division by $E_{1234}^2>0$. Here $N_I$ is the determinant of the coefficient rows of $\prod_{j\in I\setminus\{i\}}(a_{ij}+b_{ij}T)$, with a common lift for each oriented endpoint. Continuity from a collinear configuration fixes the positive sign of $D_4$ once nonvanishing holds (F230–248).

**From actual points to free gaps.** L095 found no `sympy`. L097–102 used integer polynomials. With two points on an axis the triple numerator exceeds its denominator by $id$ in F259. With exactly three collinear points the four-point gap has 176 positive terms. The convex calculation fixed one endpoint at infinity and the next at zero. It enumerated 16 orders consistent with the triple constraints. The 16 expansions had 36,937–56,307 terms and minimum 1. Coverage needs every actual order to be included. It does not require proving that each combinatorial order occurs. In Phase 2, A044 and F269–271 handled ties by specializing disjoint-edge gaps to zero, leaving 346680 or 838296. Positive coefficients alone would not settle strictness on that boundary.

**From free gaps back to incidence.** In the interior order `21 41 31 34 32 42 12 14 13 43 23 24`, 7,672 of 43,924 coefficients were negative, minimum $-1662$ (L104). Rotating the cut did not cure it. This refuted one sufficient sign test. L114–126 then tested coordinates that retained more geometry. There were 715 negative terms in one trial, 1,847 and 7,585 in two combinations, and 565–1,648 in the Bernstein trials. These are different polynomials, so their counts cannot measure distance to a proof. The point of the failures was to identify which relations the gap variables had forgotten.

**New control for that inference.** I evaluated the same free order at successive gaps $(1,3,3,3,1,1,1,3,1,1)$. Its endpoints are $(\infty,0,1,4,7,10,11,12,13,16,17,18)$. Direct row determinants and a separate evaluation of the sparse expansion agree on
$$
 F=155288^2-136\cdot102\cdot1752\cdot1002=-237988544.
$$
The line 12 forces $x_1=11$. In the $(x,t)$ coordinates of F241, line 13 would give $t_1=14\cdot11-13=141$ and line 14 gives $t_1=12\cdot11=132$. There is no such vertex. This proves that even the **value** inequality fails on the free order. No improvement in polynomial basis valid on that entire cone could have rescued it. The logged minimum $-1662$ alone did not establish this stronger fact.

**From incidence to one bounded variable.** In the final chart the 23 endpoints are $Y,-X$ with $X,Y>0$. The two determined vertices give $X-Y=D/W$ and $XY=Z/W$ with $W>0$ (F295–325). Since the gap has bidegree at most $(2,2)$, reduction using $WY^2=Z-DY$ leaves $W^2F=h_0+h_1Y$. The other root is $-X$. Multiplying by the negative of the conjugate gives
$$
 Q=h_1(Zh_1+Dh_0)-Wh_0^2=W(h_1Y+h_0)(h_1X-h_0).
$$
The choice of sign matters. The slope has 53,313 positive terms in the final generator. If $h_0<0$ the second factor is positive and $Q>0$ forces the first positive. If $h_0\ge0$, nonnegative slope and $Q>0$ suffice directly. Without branch control a norm cannot identify the desired root (F330–345).

| Log | What I learned and what still failed |
|---|---|
| L118, L137, L157 | In the smaller chart the slope had 7,828 positive terms. The norm had 32 negatives among 138,048 terms. Multipliers $(1+x_i)^j$, $1\le j\le7$, gave no success. The printed negative degrees in the first variable include **31**, so the range is 28–31. |
| L154–172 | The first `conv.cpp` run aborted on a length check with a 128-byte file. A full `poly1.dat` had 373,921 lines. The convolution then gave 2,036,114 terms, 16,295 negative. The prototype printed 14 examples. |
| L180 | The trial corresponding to $a\le2+3\lambda$ moved the deficit into higher $\lambda$ powers. It left **996** negatives, including $-328172100350828544$. |
| L186–189 | Removing the $\lambda$ contribution and transferring with 2 gave `after 2019607 negative 0`. L189 explicitly ties the bound to the largest angle. The full derivation appears at A072, F276–293. |
| L195–201, L217–221 | The checked production convolution reported 100,510 terms independent of $\lambda$. Two coordinate calculations gave $D_4=455211/406679$. This last test checks one chart translation. It cannot certify coverage. |

T calls `reduce.py` the $L=1$ slice. In [that prototype](reduce.py#L16-L21) the lifts put 24 at 1 and 43 at $1/A$. In F282–304 notation this is $B=1$, $L=1/A$, before imposing the final angle order. It tests the elimination method. It cannot directly check the final $\lambda=0$ face. This distinction matters because $\lambda=0$ is allowed.

The geometric step was a relabeling. Put $\gamma=\angle243\ge\alpha=\angle142\ge\beta=\angle143$ at the interior point. They sum to $2\pi$ and each is less than $\pi$. In the normalized chart
$$
 L=\frac{\tan(\alpha/2)}{\tan(\beta/2)}\ge1,\quad
 A=\tan(\alpha/2)\tan(\beta/2)>1 .
$$
The lower bound follows from $\alpha+\beta>\pi$. Since $2\alpha+\beta\le2\pi$ and $\beta\le2\pi/3$,
$$
 A\le\cot(\beta/4)\tan(\beta/2)=1+\sec(\beta/2)\le3.
$$
Thus $a=A-1\in(0,2]$. Merely knowing that some angle is at least $120^\circ$ would omit a necessary comparison. A sharper identity follows immediately here. Since $\tan^2(\beta/2)=A/L$, squaring $a\le\sqrt{1+A/L}$ gives $(a-1)(a+1)\le(a+1)/L$, hence $a\le1+1/L$. The constant 2 is attained for equal angles.

For each fixed exponent vector $\eta$ of $(h,u,v,\lambda)=(H-1,U-1,V-1,L-1)$ write the $a$ coefficients as $q_{k,\eta}$. Set $b_{26}=0$ and descend by
$$
 b_k=q_{k,\eta}+2\min(0,b_{k+1}).
$$
Keep $b_0$ and the positive parts at higher degrees. Each replacement uses $ca^k\ge2ca^{k-1}$ for $c<0$. This proves **$Q\ge Q_{\rm low}>0$**. The 2,019,607 positive terms belong to a lower polynomial. $Q$ still has every original negative coefficient. The 100,510 terms with $\lambda$ exponent zero establish strictness when $L=1$ because the other variables are positive (F347–365).

**New replay of the central causal claim.** I instrumented a temporary copy of [the checked convolution](interior_product.cpp) using `factors1.dat`. The unmodified output matched [product.log](verification/product.log) byte for byte. The entire negative support, grouped by degree in $a$, is

| $k$ | 19 | 20 | 21 | 22 | 23 | All others |
|---|---:|---:|---:|---:|---:|---:|
| Negative coefficients | 6 | 12 | 189 | 799 | 15,289 | 0 |

The display limit in [the prototype](conv.cpp) explains T's incorrect 21–23 range. I then changed only the constant in the scalar recurrence, retaining the original $Q$. At bounds $2,3,4,5$ there were zero negative final constants. At 6 there were eight. The first, at $\eta=(0,2,3,8)$, is $-131767242730510526447616$ by direct convolution of the relevant factor coefficients. This failure at 6 concerns a coefficient test outside the required interval.

**The distinction affects my causal attribution.** The recorded proof used the sharp bound 2. The calculation only needed a sufficiently small *constant* bound. The failed $\lambda$ transfer and the successful constant transfers distinguish these explanations. Concentration at high degree was a useful lead, never a theorem that a geometric bound exists. A polynomial such as $1-x^{23}$ has the same warning sign and is negative for $x>1$.

## 2. What the workflow contributed

I distinguish a dependency in the proof, a documented intervention in the investigation, and an unmeasured claim about productivity. T's causal table tends to merge them.

| Intervention | Assessment from this run |
|---|---|
| Human selection and two-point differencing (P19–35, L010–031) | The brief supplied the successful neighbor, suspected failure steps, central-series hint, all-$r$ ambition and deformation question. Li's method supplied an actual comparison proof. That is a substantial reduction in search space. Portal 659 carries the arithmetic comparison. Pairing it with the unrelated geometry in 655 supplies no implication between the theorems. |
| Checking the exact object and prior art (L016–031, L064–089, F5–11,386–389) | Necessary to know which claim I had tested and whose special cases to credit. The local “open” label at three points and registry silence on $m=2$ were unreliable. The moving factor would change the discriminant. A Galois explanation based on it addressed a different series. |
| Asking for a rescue and the first obstruction (P29–35, L035–043, L093) | Incentivized varying $c$, subtracting a baseline and asking about quantifiers. The brief would have accepted an $r=1$ milestone. It did not logically force a global iff. I expanded the target to include all rational bases, all steps and the trivial endpoint. |
| Exact arithmetic, controls and reruns (P6–9, L130–152, F391–407) | Exactness is essential to the conclusion. The thin spatial example has a certified squared gap above $2^{-71}$. At L130 a two-point interval straddled zero. L133–144 checked enclosure of the known $D_2=1$ instead of demanding separation at equality. The five-point C3 failure and 26-point real-part sign change calibrate distinct outputs. Repeating the same code three ways tests reproducibility and optimization sensitivity. It does not protect against identical mathematics in all three runs. |
| Pure-Init and a second audit (L069–076, L161–175, L205–207, A036–055) | The kernel makes the boundaries of the encoded lemmas inspectable. The audit found defects precisely outside them. The follow-up explicitly named the weight ratio, Jacobsthal precision and perturbations. That is stronger evidence for targeted review than for independence between investigators. |
| Cross-track comparison (L081–085, L211–221, F367–382) | Coefficient convolution and deletion tests transferred. General Klein endpoints need their actual skew product. For the charge Hessian, $\det\widetilde H=9\det G-2$ had 97 nonpositive and 8 positive cases. This rules out the proposed sign-preserving identification on that grid. No equilibrium count follows. |

My tools did different work. The arithmetic verifier compared direct, reflected, split and modular evaluations. Its original block tests could not distinguish the wrong ratio from the correct one. In geometry, sparse Python preserved the exponents, and C++ made the full product tractable. The production checks constrain degrees to radices $(26,16,20,20,26)$, bound each factor's coefficient norm by $2^{50}$, the two products together by $2^{101}$ and 25 transfer levels by $2^{126}$, strictly below signed 128-bit capacity (F365). These are proof obligations. A successful exit from the prototype would not discharge them.

Lean was interleaved with the experiments. [`Bala.generatingFunction`](BalaSupercongruence.lean) assumes the inverse-square and cancellation hypotheses. `blockCorrection` multiplies supplied divisibility witnesses. `secondTower` reduces one concrete case. [`transfer` and `quadraticBranch`](HypAtiyahSutcliffe.lean) check natural-number implications. The reflected identity for general inputs, valuation estimates, geometric parametrization, coverage and full convolution remain outside these statements. F205–220 lists the missing arithmetic nodes. Counting lemmas would have rewarded a decomposition that left both actual errors untouched.

The `sympy` import failed (L095), a partial file reached a consumer (L156), and some Lean rewrites failed (L069, L161–171). These are costs. T's predictions of out-of-memory failure with another package and a 30-fold speedup lack a matched timing comparison. L221 ended with a progress message. The follow-up brief and A068–079 show that even the geometric write-up still lay ahead. I cannot infer an end-to-end 26-minute verified result.

## 3. What this result predicts about other problems

The experiment is one selected prompt, two related-by-workflow successes, a timeout and a repair pass. There is no denominator of comparable attempts, budget-matched control or estimate of the effect of model identity. I can propose criteria for selecting the next problem. I cannot estimate the fraction of open problems this process will solve.

I would prioritize a problem if it has a neighboring proof, an exact way to produce a small disconfirming instance, a statistic that localizes failure, and an identifiable route from finitely many checks to all inputs. The last requirement can take the form of an induction like F91–126 or a finite covering with a checked inequality like F261–365.

| Candidate class | First experiment and route to proof | Where I would stop inferring |
|---|---|---|
| Arithmetic of factorial ratios, binomial transforms and constant terms | Subtract a parameter-independent slice. Track carries and the first surviving digit. Try a recurrence whose weight is locally constant at each prime-power scale. | A residue pattern at several primes leaves open hidden denominators, exceptional primes and higher digits. A recurrence guessed from the same data needs a separate derivation. |
| Determinantal inequalities, real algebraic incidence problems | Compare a relaxed order cone with actual incidence. Eliminate a low-degree variable, retain branch inequalities, then certify each chart including its faces. | If elimination grows too large, if a chart misses a boundary, or if the sign depends on an uncontrolled conjugate, the proof is incomplete. A real cyclic order is unavailable for general spatial endpoints (F228,241). |
| Mathematical physics, finite systems with rational interactions or lattice weights | For a finite cluster, derive a normalized Hessian or transfer-matrix minor. Test the exact sign on symmetry strata, then bound the remaining parameters. The two opposite Hessian signs in F382 are examples of a decisive early test. | A finite-volume certificate supplies no uniform thermodynamic limit, continuum estimate, or experimental validation. Missing a soft mode can invalidate a strict sign. |
| Engineering, polynomial stability or tolerance bounds for a specified rational model | Clear denominators with proved signs. For a bounded tolerance $x$, try $P=P_0+(M-x)R$ with nonnegative coefficients after normalizing the remaining variables. Check frequency endpoints, poles and every required minor for the proposed criterion. | A sign test on sampled frequencies, a single matrix entry or an incomplete tolerance box cannot certify a device. A model error survives exact arithmetic. |

The greatest risk of hallucination here is replacing a missing universal step by a label. “Genus one,” “positive on a grid,” and “axiom-free” describe different properties. None supplies the missing hypothesis of the next implication. The same workflow is weak on questions whose only feedback is an uncontrolled asymptotic extrapolation, a noisy measurement, or an exact calculation with no credible uniform reduction.

## 4. What the classifications mean, and what W overstates

### Which four conditions actually interact?

W223–231 calls $p\ge5$, $c=-4$, $s\le2$ and $C_k$ four independent symmetry locks. I can assign each a precise role. The claim of logical independence goes beyond the evidence.

| Condition | Mechanism | A discriminating test or limit |
|---|---|---|
| $p\ge5$ | Invert 2 and 3 in the half-sum argument and in relative Jacobsthal. | At $p=3$ the first half sum is 1. Already $m=0,n=r=1,c=-4$ gives $-20+2=-18$, of valuation 2. This refutes uniform extension to 3. It does not classify every exponent at 3. |
| $c=-4$ | With $S_c=1-cz$, $S_c-4z=1$ forces that base in this normalization. The baseline then reflects to $(-1)^NC_N$. | The actual uniqueness proof needs the residue filter and perturbation. At $c=0$ an entirely different mechanism survives every step. |
| $s=1,2$ | The floors vanish before the central carry cutoff. The two extractions produce complementary divisibility and comparable weights. | Vanishing of the first digit is too weak. At 5, $s=2,c=2$ gives $E_1/25\equiv3\bmod5$ (F196). The first lost digit for $s=3$ detects an actual obstruction. |
| $C_k$ | Its square-root series, carry threshold and reflected ratios fit one another. | Changing the kernel changes all three at once. Replacing $C_k$ at $s=3,c=-27/4$ changes the test residue from 15 to 30. This does not classify competing kernels. |

These conditions are coupled. The scale 4 and the threshold $1/2$ both come from the same kernel. Step and prime jointly define $q_k$. Theorem B varies just two parameters and fixes the other hypotheses. Its sufficiency argument has four distinguishable jobs — reflection, complementary valuations, half-block refinement and joint scaled matching. A job in this proof need not be necessary in every proof.

**There is a literal involution, with a narrower scope than W suggests.** For a sequence $f$, define $(\mathcal T_c f)_N=\sum_k\binom Nk c^{N-k}f_k$ and $(Jf)_N=(-1)^N f_N$. Binomial convolution gives $\mathcal T_c\mathcal T_d=\mathcal T_{c+d}$ and $J\mathcal T_cJ=\mathcal T_{-c}$. Hence $(J\mathcal T_c)^2=1$ for *every* $c$. The central sequence is fixed by $J\mathcal T_{-4}$ (F145–147). The degree-one condition $-(c+2)=2$ already forces $c=-4$ for this fixed-vector property. This explains the distinguished scale while leaving the arithmetic necessity proof intact. Completing a square in F46 by itself does not specify an involution.

**Cancellation survives the change of coordinates.** W238 claims termwise divisibility. At $N=L=p=5$, $U_1=-700$ has valuation 2. Even at $N=L=25$, $p=5$, the first small half $U_1+U_2$ is $9375\bmod15625$. The coarse half and the successive correction sums have the required precision. Individual summands and arbitrary fine halves need not. On multiples the divisible object is a difference between scales. The distinction is exactly what F91–97 and F189 establish.

In geometry, the order cone has genuinely negative values. Imposing incidence removes invalid inputs. Sorting angles then restricts a valid symmetry orbit. The final step is a nonnegative decomposition using a domain inequality. The decomposition makes the sign explicit on the restricted domain. There is no general theorem that quotienting by a group makes a polynomial coefficientwise positive. For example $(x-y)^2+xy$ is symmetric and strictly positive for $x,y>0$ with a negative mixed coefficient. Even on $x\ge y$ one must actually specify and check a representation.

### A closer audit of the companion analysis

**The arithmetic statement and generating series.** W26 excludes primes dividing the denominator. F25–31 quantifies over all primes at least 5 using valuation. Dropping primes modifies the claim and could remove the selected witness prime. W32 should sum $B_s(N,M;c)$, since $v_{M,s}$ puts $MN$ in the top. In W33 the second inverse root needs $S^2(1-y)^2$ outside the parentheses. At $y=0$ the correct result is $S^{-1/2}$, whereas the printed second expression gives 1. W37's constant-term representation for $m\ge0$ is useful. Expanding the $k$th term, the $u$ constant gives $C_k$ and the $w$ constant gives $\binom{mN+sk}{sk}$ by convolution.

**The spectral suggestion.** Put $u=1-y$ and $\rho=4z/S$. F39 gives $G^2=u^{s-2}/[S^2(u^s-\rho)]$. For odd $s$ the factor $u^{s-2}$ has odd order at zero and cannot just disappear as a rational square. Identifying the relevant curve, its twist and the extracted coefficients requires an argument. Even a genus computation for an auxiliary curve would not imply a particular congruence for every coefficient. The $m=0$ specialization satisfies the full tower for every $s$ (F198), which by itself contradicts a universal upper cap on individual valuations from genus alone (W100). W220's assertion about all positive-dimensional families also exceeds this classification. One can already vary an independent upper shift $M$ through multiples of $p^r$ in F31. No theorem about moduli spaces follows.

**The proposed three-term recurrence.** The [companion verifier](verify_genus1_asd_s34.py#L266) reproduces W's stdout hash `089cf71b40f7…`. Its change of trace from $-4$ to $+3$ at 7 is an informative negative control since it preserves the first residue while changing the next. W51's rectangular ranges describe 192 tests. Lines 287–297 omit $m=2$ above 13, $n=2$ above 7 and $r=4$ for $n=2$, giving 108. In this audit I filled the 84 omitted cases with its same modular evaluator. All 192 satisfy
$$
 \Delta_r-p\,a_p(E_s)\Delta_{r-1}+p^3\Delta_{r-2}
 \equiv0\pmod{p^{2r-1}},\qquad \Delta_0=0,
$$
for the two stated curves, the seven primes 5 through 23, $s=3,4$, $m=-1,1,2$, $n=1,2$, $r=2,3$, and $r=4$ at 5 and 7. This expands coverage without increasing implementation independence. W67–72 sketches a digit argument at $v(p^2)-v(p)$. The treatment of scaled indices, the Fermat-quotient identity and extension to arbitrary $n$ need proofs. W247's wording “ASD theorem” is premature.

**Two falsified generalizations.** W77–83's two mechanisms leave four of the 13 extra passing rows uncovered. In $(s,p,m,n,r)$ order the [CSV](verification/bala.1.csv) gives $(6,5,5,1,1)$, $(5,5,3,2,1)$, $(5,5,3,2,2)$ and $(5,5,4,2,2)$. None has $(s,p)=(4,7)$ or both $p\mid s$ and $p\mid m$. A mod-$p^3$ replacement alone cannot establish an all-$r$ collapse. W101's proposed necessary coefficient condition also fails in a cited example. For $\alpha=1/3,p=5,k=2$, $k\ge p/3$ yet $\binom62\binom42=90$ has valuation 1. The extra factor $\binom pk$ contributes a power. This invalidates the suggested explanation while leaving the sampled sums available for study.

**The geometric claim I retain.** W121–123 improves the bookkeeping. For every negative $b_{k,\eta}$ with $k\ge1$, retain the slack $(-b_{k,\eta})(2-a)a^{k-1}(h,u,v,\lambda)^\eta$. Summing gives the exact identity
$$
 Q=Q_{\rm low}+(2-a)R_2,\qquad
 R_2=\sum_{k\ge1,\eta}\max(0,-b_{k,\eta})a^{k-1}(h,u,v,\lambda)^\eta .
$$
I count 16,507 transfers, 212 more than the original negative count. “Degree one” here refers to the single explicit factor $2-a$. The multiplier has high degree. The identity follows by telescoping without needing a representation theorem on a compact polytope.

**New exact bracket.** W134 estimates the largest working transfer constant. The companion's `part6` checks a hard-coded row at 2, 5 and 6. I extracted *all* rows that fail at 6 from the factor file. For a variable bound $M\ge0$, each $b_k(M)=q_k+M\min(0,b_{k+1}(M))$ is nonincreasing by induction. Thus only those eight rows can fail earlier. They have $\eta=(0,2,3,j)$ for $j=8,\ldots,15$. Exact rational bisection puts the earliest threshold at $j=12$, with
$$
 536351384/10^8\ \le M^* < 536351385/10^8 .
$$
This confirms the reported approximation for **this recurrence**. The first row in storage order to fail at 6, $j=8$, is different. The threshold is neither the geometric maximum nor a value where $Q$ itself has been shown negative. Substituting $2+3\lambda$ couples different rows. Comparing its numerical size to $M^*$ cannot explain the mixed-coefficient failure without the L180 computation.

**The boundary explanation I reject.** W128 gives the right 19–23 range, in conflict with W201. The two positive quadratic identities in W130 are useful local groupings. W131's claimed vanishing on the separate coordinate walls is false for the production polynomial. Summing only the terms with the chosen exponent zero in each of the four factors, then adding the two products, gives
$$
 Q(1,1,0,1,1)=1024266311253910093824,\quad
 Q(1,1,1,0,1)=482069052658980864000.
$$
Even a vanishing boundary would remove a sufficient strict-positivity hypothesis. It would not prove that a given family of multipliers must fail.

There is a direct obstruction for the prototype. I extracted the terms of lowest total $(u,v)$ degree in $[a^{31}h^0]P$ from `reduce.py`. They are exactly
$$
 192u^2v^3-100u^3v^2+192u^4v .
$$
For any nonnegative exponents $d,e,f,g$, multiplication by $(1+a)^d(1+h)^e(1+u)^f(1+v)^g$ preserves the coefficient $-100$ at $a^{31+d}h^0u^3v^2$. The highest $a$ power forces the top term of the first multiplier, and the lowest remaining degrees force constants from the others. This proves failure for the entire tested multiplier family, including exponents beyond 7, even though the displayed binary form is positive for $u,v>0$.

W184's proposed spatial extension likewise needs a derivation. Rationalizing a rotation angle does not eliminate the square roots in F232–236. An asserted symmetry between $\theta$ and $\pi-\theta$ must preserve the actual configurations and the gap before it can halve the interval.

### New consequence of B — the exact finite-depth neighborhood at 5

I wanted to know how convincingly a false base could imitate a true one. The answer also gives a shorter necessity proof than the selected-prime argument. This is an additional derivation from F56, F68–75 and F143–150, written during this audit.

**Proposition.** Let $s\ge1$, $R\ge1$, $c\in\mathbb Q_5$, and let $B_s^*=\{0,-4\}$ for $s=1,2$ and $\{0\}$ otherwise. Then
$$
 \bigl[\nu_5(\Delta_r)\ge3r\ \text{for all }m,n,\ 1\le r\le R,\ p=5\bigr]
 \quad\Longleftrightarrow\quad
 c\in\bigcup_{b\in B_s^*}(b+5^{R+2}\mathbb Z_5),
$$
where $m\in\mathbb Z,n\ge1$. For the forward implication it suffices to use $n=1$, $m=0$ through depth $R$ and $m=-1$ at depth 1.

**First filter.** Negative valuation is excluded by the monic term as in F143. For integral $c$, $m=0,n=r=1$ gives exactly $0,49,72,121,123$ modulo 125. Indeed $A_5(c)-A_1(c)=c^5+10c^4+60c^3+200c^2+349c+250$. At $m=-1$ the small value is $c$, and the large value has the factor $\binom{-5+sk}{sk}=(-1)^{sk}\binom4{sk}$. Thus every $s\ge5$ has the *same* test $c^5-c$. Direct reduction gives

| $s$ | 0 | 49 | 72 | 121 | 123 |
|---|---:|---:|---:|---:|---:|
| 1 | 0 | 25 | 100 | 0 | 50 |
| 2 | 0 | 75 | 50 | 0 | 75 |
| 3 | 0 | 35 | 70 | 115 | 80 |
| 4 | 0 | 85 | 120 | 40 | 5 |
| $\ge5$ | 0 | 75 | 60 | 105 | 95 |

Thus $c=b+d$ with $b\in B_s^*$ and $e=\nu_5(d)\ge3$. If $d=0$, B's sufficiency gives the desired tower. For finite $e$, take $N=n5^a$ and $M=mN$. Expanding first in the chosen positions gives
$$
 B_s(N,M;b+d)-B_s(N,M;b)
 =\sum_{j=1}^N\binom Nj d^j B_s(N-j,M;b).
$$
It is essential that $M$ stay fixed when the first argument falls.

**Uniform estimate.** For every $j\ge1$ in that sum,
$$
 \nu_5 B_s(N-j,M;b)\ge a-\lfloor\log_5(2j)\rfloor .
$$
Count levels $q=5^i>2j$, $1\le i\le a$. At $b=0$, doubling $N-j$ carries at each such level. At $b=-4$, use F53–56 with reflected index $k$ and length $\ell=N-j-k$. For levels with $q\nmid k$, the factor $\binom M{sk}$ covers their number by extracting $M/(sk)$ when $k>0$. For $q\mid k$, $\ell\bmod q=q-j>q/2$. In $U$ this gives a carry in $C_\ell$. In $T$, up to a sign, the last factor is
$$
 \frac{2^\ell}{\ell!}\prod_{i=k+1}^{N-j}(2i-1-2M).
$$
Every complete block supplies its required factor, and at the specified levels the partial block contains $(q+1)/2$ because $q\mid M,k$. Other levels contribute nonnegatively. This also covers $k=0$, and zero summands need no estimate.

It follows from $\nu_5\binom Nj\ge a-\nu_5(j)$ that each shift term has valuation at least
$$
 2a+je-\nu_5(j)-\lfloor\log_5(2j)\rfloor\ \ge\ 2a+e .
$$
For $j>1$ the inequality is strict, since each loss is at most $j-1$ and $e\ge3$. If $e\ge R+2$, the lower scale already has $2(r-1)+e\ge3r$ and the upper has more. Sufficiency at $b$ finishes the proof in this direction.

**Exact failure depth.** For $m=0,n=1$ the $j=1$ term has valuation exactly $2a+e$ by the $a$ carries of $5^a-1$. If $e<R+2$, choose $r=e-1\le R$. The lower perturbation has valuation $3r-1$ and the upper at least $3r+1$. The unperturbed difference is in $5^{3r}\mathbb Z_5$. The perturbed one therefore fails by exactly one digit. This proves the proposition.

In particular, the apparent isolation emerges as the intersection of shrinking neighborhoods. For any fixed experimental depth there are infinitely many false positives even if we test **all** $m,n$ at 5. Conversely one prime and two signed parameter choices already suffice for necessity in the rational theorem. The floor obstruction remains more informative about *why* the first digit changes. The shorter detector is better for testing a claim of uniqueness.

## 5. Four falsifiable questions

These are proposed extensions beyond P and F. The pilot computations in this section are new. I make no priority claim for them.

### 1. Can four evaluations detect every allowed class at each prime?

For fixed $p\ge5$ and $s\ge1$, conjecture that the common roots $c\bmod p^3$ of $\Delta_1$ for
$$
 (m,n)=(0,1),\ (-1,1),\ (0,2),\ (1,1)
$$
are precisely the reductions of $B_s^*$. This would give a local classification prime by prime using the perturbation estimate, strengthening the global quantifier in B.

**Exact test.** At $m=0,n=1$, $f(c)=A_p(c)-A_1(c)$ is $c^p-c$ modulo $p$ and $f'\equiv-1$. Start with each residue and apply $x\mapsto x+f(x)$ twice modulo $p^3$. Test the other three equations on these lifts. At $p=7$, $s=1$, $c=253$ the first, second and fourth tests pass, but the third gives 196 modulo 343. At $s=4,c=339$ the last test alone rejects, giving 294. All 28 primes from 5 through 113 passed the proposed rule. For $s\ge p$ the first three tests alone suffice on this range since the $m=-1,n=1$ test stabilizes at $c^p-c$. Any extra common root disproves the conjecture. The next search should retain the offending root and all four residues.

### 2. Is there a stable next digit after division by $p^{3r}$?

For $s=1,2$, $c=-4$ put $D_r=\Delta_r/p^{3r}$ here only. Is $D_{r+1}\equiv D_r\bmod p^r$ for every admissible $m,n,p,r$? This would give a $p$-adic limit, with the scale-to-scale difference one order smaller at each step. The proof in F proves integrality and leaves that comparison open.

**Exact test.** Reject on a nonzero residue of $\Delta_{r+1}-p^3\Delta_r$ modulo $p^{4r+3}$. I recomputed at precision $p^{14}$ using the original modular evaluator. The 324 comparisons at $r=1$ and 162 at $r=2$ all passed. Of these, 254 and 129 respectively fail with one more power, so the proposed precision cannot be uniformly raised by one. A next test should vary $n$ beyond 1 and 2, include $p\mid n$, and check $r=3,4$ with at least $4r+4$ working digits and an independent summation method.

### 3. Does one point off a geodesic permit C3 at every size?

Let $k$ axis points have $u_1>\cdots>u_k>0$ and $0<v_1<\cdots<v_k$ as in F252–259. Add one off-axis point. For $I=(i_1<\cdots<i_d)$ write
$$
 P_I=\sum_{j=0}^d\left(\prod_{t=1}^j u_{i_t}\right)e_{d-j}(v_I).
$$
Each denominator occurs $k-1$ times on deletion and the axis-only face has determinant 1. Thus C3 for $k+1$ points reduces to
$$
 G_k=P_{[k]}^{k-1}-\prod_{i=1}^k P_{[k]\setminus\{i\}}\ge0 .
$$
Conjecture that $G_k$ has nonnegative coefficients for every $k\ge2$ in $u_i=\sum_{j=i}^k x_j,\ v_i=\sum_{j=1}^i y_j$. This stronger statement uses only ordering, even for endpoints that are geometrically coupled.

**Exact test.** I expanded the formula with integer coefficients in independent gaps. At $k=2,3,4$ the positive supports have sizes $1,176,28244$ with zero negatives. At $k=4$ the range on the support is $1$ to $221499$. Conditional on the axis formula in F, this gives strict C3 for **four collinear points plus one off-axis point**. The five-point control in F399 excludes the unrestricted version. A single negative coefficient at $k=5$ or higher kills the stronger conjecture. To disprove geometric C3 one would still need a realizable negative value. Use radix greater than $k(k-1)$ for each exponent, or sparse tuples.

### 4. Which incidence constraints are necessary for the interior order?

In the free order of L104, impose the three line-concurrence equations at vertices 1, 2 and 3, with intersections in the upper half-plane and the designated rays toward the interior. Leave the three rays toward 4 independent. Does $F\ge0$ already follow? A positive answer would remove the main incidence at the interior point from this sign problem. A negative answer would locate a genuine dependency more precisely than the free example in §1.

**Exact test.** Use rational $(x_i,t_i)$ with $t_i>x_i^2$ and rational endpoints for the triangle. For each $i=1,2,3$ choose a forward endpoint $z_i$ on the open arc giving the indicated inward ray. Set the opposite endpoint to $(t_i-z_ix_i)/(x_i-z_i)$ by F241, treating a vertical separately. Reject samples of the wrong cyclic order. Compute the three exact incidences, the determinant of the three homogeneous line equations for the rays to 4, and $F$. A negative $F$ with all three outer incidences satisfied and a nonzero final line determinant disproves sufficiency. Positive samples require a separate chart-covering proof. The new negative example in §1 fails an outer incidence and cannot answer this question.

## 6. Five SOP-21 changes I would test

I would add the following checks to the next [rolling-window review](../../cartography/KAIZEN_CHANGELOG.md), retaining the source line, original claim, intervention and measured result for each new case. These are proposed rules. I have not changed the framework.

| Trigger | Rule | Acceptance test |
|---|---|---|
| **1. A prompt cites a nearby theorem or portal.** P21–25, L031, L082. | Record the exact summand, which factors vary, quantifier order, denominators, source revision and one input distinguishing competing definitions. Keep known theorem, registry omission and conjecture in separate fields. | Swapping 655/659, replacing $C_k$ by $\binom{sk}k$, changing PR 34346 to 343 or silently omitting denominator primes must trigger a discrepancy. The $-27/4$ control must report both 15 and 30. |
| **2. A base or step appears unique.** L035–044, F143–153. | Run both baseline and subtracted tests. Include a signed top, a second $n$, a denominator prime and perturbations $b+p^e$. Require a proof or an explicit unresolved status for every surviving residue class. | Inject $c=-4+5^4$, $s=2$. Depths 1 and 2 must pass, then $m=0,n=1,r=3$ must give valuation 8. A detector calling the base exact at depth 2 fails. |
| **3. A sign expansion fails.** L104, L157, L172–186. | Save every negative degree count, the map from prototype variables to the final chart, a negative-value search on the relaxation and a feasibility check. Test a justified constant bound separately from a parameter-dependent one. | Reproduce the 19–23 histogram, flag the mislabeled slice, reject the free point by $141\ne132$, and reproduce zero failing rows at 5 and eight at 6. A first-page sample cannot serve as a histogram. |
| **4. An exact computational certificate crosses a program boundary.** L156, L198–201, F365, W51. | Publish finished inputs by atomic rename with hash, record count, degree and norm bounds. Compare the claimed tuple set with the emitted tuple set. Distinguish same-code parity, independent recomputation and exact negative controls. | A 128-byte prefix, trailing token, exponent carry, unsafe norm, or an advertised 192-case sweep with 108 results must be rejected. The production files must pass unchanged. |
| **5. A proof has passing end-to-end examples.** L076, A036–055, F403–406. | Give the reviewer the exact identities, domains, exceptional cases and machine-checked statements. Before releasing the proof, derive adjacent ratios by falling products, exercise endpoints separately, and map each theorem dependency to written proof, tested code or Lean declaration. | Reinsert the missing $L$ error and the wrong $c=0$ prefactor one at a time. Both must fail even when the 2,430 rows and Lean files remain green. A report calling either complete theorem kernel-checked must fail review. |

The most useful prospective comparison would keep the model, budget, prompt and test problems fixed, changing only whether reviewers receive a list of intermediate identities with their exceptional inputs. Score detection of planted proof defects, rejection of correct proofs and time per reviewed proof. If detection does not rise at a matched false-rejection rate, I would withdraw the claim that this extra review step improves reliability.

My main error was equating evidence for a consequence with evidence for its derivation. The missing $L$ survived because it had the right residue. My most useful geometric decision was to ask which configurations the polynomial still represented. In both legs the stricter question was the same. **What exactly could this test distinguish?**

## Replaying the new checks

These blocks are self-contained relative to the study directory. Run each there as Python 3 with `-I -B -W error`. They read the retained files. The final block compiles an instrumented copy in a temporary directory with a C++17 compiler supporting `__int128` and overflow builtins. The scripts use the existing arithmetic and polynomial implementations where indicated. These are exact replays and extensions, with no claim of independent software validation.

<details>
<summary>Base filters, normalized differences, free order and the axis family</summary>

```python
from collections import Counter
from itertools import combinations
from math import comb, isqrt
from runpy import run_path

def require(ok, evidence):
    if not ok:
        raise ArithmeticError(evidence)

def vector(n, m, s):
    def top(k):
        if m < 0:
            return (-1)**(s*k) * comb(-m*n-1, s*k)
        return comb(m*n+s*k, s*k)
    return [comb(n,k)*comb(2*k,k)*top(k) for k in range(n+1)]

def diff(p, m, n, s):
    a = vector(p*n, m, s)
    for i, v in enumerate(reversed(vector(n, m, s)), 1):
        a[-i] -= v
    return a

def val(f, x, mod):
    z = 0
    for c in f:
        z = (z*x+c) % mod
    return z

roots = [x for x in range(125) if not val(diff(5,0,1,1),x,125)]
print(roots)
for s in range(1,6):
    print(s, [val(diff(5,-1,1,s),x,125) for x in roots])
for R in (1,2,3):
    t = 5**(R+2)
    xs = [x for x in range(t) if x%125 in (0,121)]
    for r in range(1,R+1):
        f = diff(5,0,5**(r-1),1)
        xs = [x for x in xs if not val(f,x,5**(3*r))]
    require(xs == [0,t-4], (R,xs))
    print(R,xs)

for p in range(5,114):
    if any(p%i == 0 for i in range(2,isqrt(p)+1)):
        continue
    t = p**3
    f = diff(p,0,1,1)
    xs = list(range(p))
    for _ in range(2):
        xs = [(x+val(f,x,t))%t for x in xs]
    require(all(val(f,x,t)==0 for x in xs), p)
    for s in range(1,p+1):
        g = diff(p,-1,1,s)
        for x in xs:
            if not x or (s<=2 and x==t-4) or val(g,x,t):
                continue
            w = val(diff(p,0,2,s),x,t)
            z = val(diff(p,1,1,s),x,t) if s<p else 0
            require(w or z, (p,s,x))
            if p==7:
                print(p,s,x,w,z)

B = run_path('verify_bala_s_wall.py')
checks = Counter()
for n in (1,2):
    for p in B['PRIMES']:
        prev = B['batch'](n,p,14)
        for j in range(1,4 if n==1 else 3):
            now = B['batch'](n*p**j,p,14)
            new = {k: now[k]-prev[k] for k in now if k[1]<=2}
            if j>1:
                r = j-1
                for k,v in new.items():
                    err = v-p**3*old[k]
                    require(err % p**(4*r+3) == 0, (n,p,k,r))
                    checks[r, bool(err % p**(4*r+4))] += 1
            prev,old = now,new
print(checks)

G = run_path('verify_convex_c3.py')
F = G['calc'](next(G['orders'](True)))
w = sum(v*3**sum((x//16**i)%16 for i in (1,2,3,7)) for x,v in F.items())
require(w == 155288**2-136*102*1752*1002 == -237988544, w)
print(w)

def product(seq):
    h = {0:1}
    for f in seq:
        b = Counter()
        for x,a in h.items():
            for y,v in f.items():
                b[x+y] += a*v
        h = b
    return h

for k in (2,3,4):
    u = [{32**t:1 for t in range(i,k)} for i in range(k)]
    v = [{32**(k+t):1 for t in range(i+1)} for i in range(k)]
    def P(I):
        out = Counter()
        for j in range(len(I)+1):
            for S in combinations(I,len(I)-j):
                out.update(product([u[i] for i in I[:j]]+[v[i] for i in S]))
        return out
    I = list(range(k))
    gap = product([P(I)]*(k-1))
    gap.subtract(product(P(I[:i]+I[i+1:]) for i in I))
    print(k,len(+gap),len(-gap),min((+gap).values()),max(gap.values()))
    require(not (-gap) and len(+gap)=={2:1,3:176,4:28244}[k], k)
```

</details>

<details>
<summary>The 192-case recurrence test, unexplained rows and coordinate walls</summary>

```python
from runpy import run_path
from itertools import product
from collections import Counter
from csv import DictReader

def require(ok,w):
    if not ok:
        raise ValueError(w)

D = run_path('verify_genus1_asd_s34.py')
counts = Counter()
for s in (3,4):
    for p in (5,7,11,13,17,19,23):
        ap = D['ap_elliptic'](p,*((0,1) if s==3 else (-1,0)))
        top = 4 if p<=7 else 3
        for m,n in product((1,2,-1),(1,2)):
            v = [D['bala_v_mod'](n*p**r,m,s,p,2*top+2) for r in range(top+1)]
            d = [0]+[b-a for a,b in zip(v,v[1:])]
            for r in range(2,top+1):
                w = d[r]-p*ap*d[r-1]+p**3*d[r-2]
                require(w % p**(2*r-1)==0,(s,p,m,n,r,w))
                old = (m!=2 or p<=13) and (n==1 or (p<=7 and r<=3))
                counts[old] += 1
print(counts)
with open('verification/bala.1.csv') as f:
    rows = [tuple(int(x[t]) for t in ['s','p','m','n','r'])
            for x in DictReader(f) if int(x['s'])>=3 and int(x['m']) and int(x['delta_mod_p3r'])==0]
print(len(rows),[x for x in rows if x[:2]!=(4,7) and not (x[0]%x[1]==x[2]%x[1]==0)])
with open('factors1.dat') as f:
    fs = [[tuple(map(int,next(f).split())) for _ in range(int(next(f)))] for j in range(4)]
for i in (2,3):
    a,b,c,d = [sum(t[-1] for t in poly if t[i]==0) for poly in fs]
    print('Q, zero variable',i,a*b+c*d)
```

</details>

<details>
<summary>Small half blocks, a perturbation control and the prototype obstruction</summary>

```python
from pathlib import Path
from math import comb

for n in (5,25):
    U = [(-1)**n*comb(n+j-1,j)*comb(2*j,j)*comb(2*(n-j),n-j) for j in (1,2)]
    print(n,U[0],sum(U)%n**3)
for r in (1,2,3):
    c = -4+5**4
    def base(n):
        return sum(comb(n,k)*comb(2*k,k)*c**(n-k) for k in range(n+1))
    x = base(5**r)-base(5**(r-1))
    print('SOP perturbation',r,x%5**(3*r))

# Keep only the leading a-degree at h=0 in each factor of the prototype norm.
d = {}
exec(Path('reduce.py').read_text().split('U0=sub(')[0],d)
def lead(name, degree):
    p = d[name]
    if max(k%64 for k in p)!=degree:
        raise ValueError(name)
    return {k//64**2:v for k,v in p.items() if k%64**2==degree}
H,T,Z,D,W = [lead(k,m) for k,m in [('H0',14),('H1',14),('Z',3),('D',3),('W',3)]]
mul,add,sub = [d[k] for k in ('mul','add','sub')]
p = sub(mul(T,add(mul(Z,T),mul(D,H))),mul(H,mul(W,H)))
print(sorted((k%64,k//64,v) for k,v in p.items() if k%64+k//64<=5))
```

</details>

<details>
<summary>Complete negative histogram and rational transfer threshold</summary>

```python
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

src = Path('interior_product.cpp').read_text()
marker = '        // For x='
if src.count(marker)!=1:
    raise ValueError('unexpected source')
extra = r"""
        int hist[26]={}, moves=0;
        for(int i=0;i<cells;i++) if(ans[i]<0) ++hist[i%26];
        for(int k=0;k<26;k++) if(hist[k]) std::cerr<<k<<" "<<hist[k]<<"\n";
        for(int M=2;M<=6;M++) {
            int count=0, first=-1;
            for(int i=0;i<cells;i+=26) {
                Wide b=0;
                for(int k=25;k>=0;k--) {
                    if(M==2 && b<0) ++moves;
                    Wide tmp=0;
                    if ((b<0 && __builtin_mul_overflow(b,M,&tmp)) ||
                        __builtin_add_overflow(ans[i+k],tmp,&b))
                        throw std::runtime_error("overflow");
                }
                if(b<0) {
                    if(M==6) {
                        std::cerr<<"row "<<i;
                        for(int k=0;k<26;k++){
                            Wide x=ans[i+k];
                            if(x!=(long long)x) throw std::runtime_error("range");
                            std::cerr<<" "<<(long long)x;
                        }
                        std::cerr<<"\n";
                    }
                    if(first<0) first=i;
                    ++count;
                }
            }
            if(M==2) std::cerr<<"moves "<<moves<<"\n";
            std::cerr<<M<<" "<<count<<" "<<first<<"\n";
        }
"""
with TemporaryDirectory() as d:
    exe = str(Path(d)/'product')
    run(['c++','-std=c++17','-O3','-x','c++','-','-o',exe],
        input=src.replace(marker,extra+marker).encode(),check=True)
    with open('factors1.dat','rb') as f:
        out = run([exe],stdin=f,capture_output=True,check=True)
    if out.stdout != Path('verification/product.log').read_bytes():
        raise ValueError('product mismatch')
    print(out.stdout.decode())
    rows = {}
    for line in out.stderr.decode().splitlines():
        if not line.startswith('row '):
            print(line)
            continue
        i,*coef = map(int,line.split()[1:])
        rows[i] = coef
    def b0(q,x,y):
        b = 0
        for k in range(25,-1,-1):
            b = q[k]*y**(25-k)+x*min(0,b)
        return b
    for i,q in rows.items():
        j = i//26
        eta = (j%16,j//16%20,j//320%20,j//6400)
        y = 10**8
        l,h = 5*y,6*y
        while h-l>1:
            mid = (l+h)//2
            if b0(q,mid,y)<0:
                h = mid
            else:
                l = mid
        print(eta,b0(q,6,1),l,h,y)
```

</details>
