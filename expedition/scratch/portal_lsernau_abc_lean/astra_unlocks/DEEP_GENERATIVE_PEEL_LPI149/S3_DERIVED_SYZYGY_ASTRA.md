# Strike S3 · Where the radical loses a power

**SOP-27 v2 and SOP-25 · 18 December 2026**  
Read-only study of the local `repo` at `6b1a33c` and `abc_lean_pr_stage` at `d8e7713`. All paths below are relative to the workspace. Write A for `math0_fast_push/studies/abc-erdos-closures/lean`, T for `repo/src/Theorems` and P for `abc_lean_pr_stage/src`.

## Findings and scope

* The common calculation is a **strict surplus of log height over the cost of distinct primes**. There is an exact geometric criterion on a marked line with specified multiplicity budgets. A variety alone cannot detect a factorial restriction, a sieve restriction or which rational points are sampled.
* Two additional consequences proved below are $f(n)/\log n\to\infty$ for #393 and finiteness for $1+a!+b!=y^k$ uniformly for $k=7$ or $k\ge9$. The latter uses a four-term height estimate whose exceptional primes are all at most $b$. These are proposed additions to this archive. No priority claim is intended.
* The #977 obstruction disappears upon sorting primes by order. Even the exponent-two version of rational abc suffices for $P^+(2^n\pm1)>n^{2-\eta}$ eventually. #938 still encounters a genuine equality in the exponent calculation.
* The proposed second sharpening in §4 replaces the midpoint estimate by a first moment and a tail integral. It gives **$j=2532$, $r=4D$, $l=5t+7$**, and a rational log-height error at most $2^{2^{\lfloor21t/2\rfloor+76}}$, with **74** in place of 76 at $t=0$. This is a paper derivation from the staged interfaces.

“Unconditional” here means that substituting the local explicit theorem leaves no abc hypothesis. I inspected statements, proofs and the archived receipt. I did not independently replay the upstream kernel build. The receipt separates compilation from replay for Wave4 and does not list every later module. I elaborated the four new statement headers in §3 with Lean 4.36.0 and temporary proof placeholders via standard input. New proofs in this document are mathematical arguments, not compiled Lean proofs. The FC Fermat–Catalan file still has placeholders for separate declarations at lines 61 and 163. The conditional proof between them is the relevant one. A [December 14 preprint announcement](https://github.com/openai/math/blob/main/history.md) reports stronger results for Beal and consecutive powerful integers. Nothing here relies on those manuscripts or independently certifies their claims.

## 1 · The Belyi–syzygy / Mason–Stothers defect principle

### 1.1 What an exact quality can mean

Let $S$ be an arithmetic family on a variety, possibly a sequence or a proposed set of exceptions. Resolve the indeterminacy of a nonconstant rational function $\Phi=A/C$ and put $B=C-A$. A Belyi map on a complete curve maps **to the complete line**, ramified only above $0,1,\infty$. Remove their inverse images to get the punctured target. For each admissible rational point clear denominators, remove the common gcd and permute signs to obtain a positive primitive sum $a+b=c$. Put $h=\log c,\ \rho=\log\operatorname{rad}(abc)$. These are the absolute height and the truncated finite-place count on the target. For a raw integral triple of maximum $H$ and gcd $g$ they are $\log(H/g)$ and the log radical after division.

The actual point quality is $h/\rho$. For an unbounded image the exact uniform asymptotic quality is $\liminf_{h\to\infty}h/\rho$. It is undefined on a bounded image. Indeed abc implies $\limsup h/\rho\le1$ on every unbounded image, by first fixing the loss and then sending it to zero. Calling $4/3$ the measured asymptotic quality of an infinite family proved finite would be circular.

For a **specified certificate** with scale $L\to\infty$ write
\[
 h\ge dL-a_0-o(L),\qquad \rho\le wL+b_0+o(L),\qquad
 Q_{\rm syz}(\Phi;S\mid d,w)=d/w,\quad \Delta=d-w .
\]
Here $d>0$, $w\ge0$, and $d/0=+\infty$. We suppress the budget after specifying it. A second equivalent way to run a sufficient test uses $\log H$ and $\rho+\log g$ together, since $\log H\le E+(1+\epsilon)(\rho+\log g)$. Ratios for these two conventions need not coincide. All qualities below are exact for the stated estimates. Rational inputs give rational finite ratios. A zero leading cost is reported explicitly, with a rational positive allowance when useful. Neither arbitrary real growth rates nor actual log ratios need be rational.

**Master inequality.** Whenever $h\le \lambda\rho+E$,
\[
 \boxed{(d-\lambda w)L\le E+a_0+\lambda b_0+o(L).} \tag{1}
\]
Subtract the two displayed estimates. If the errors vanish and the coefficient is positive, divide to get an explicit cutoff. Otherwise absorb a fixed fraction of a positive surplus for large $L$. Properness of the scale, finite fibers or Northcott is needed to pass from bounded height to finiteness of the requested objects. For a family of slopes $\lambda_0+\epsilon$, some fixed loss works **iff** $d>\lambda_0 w$ for this test. At equality or below, $h=dL,\rho=wL$ satisfies the relaxed inequalities for arbitrarily large $L$ with nonnegative errors. This proves the precise limitation of that deduction. It cannot exclude another identity, extra arithmetic or a different theorem.

### 1.2 Why the geometry gives exactly one free degree on the affine line

Over characteristic zero take coprime homogeneous forms $A,C$ of degree $D$, $B=C-A$, and let $Z$ be the reduced union of the three fibers. On $\mathbf P^1$ let $R_{\rm out}$ be the total ramification away from them. Riemann–Hurwitz gives
\[
 3D-\#Z=2D-2-R_{\rm out},\qquad \#Z=D+2+R_{\rm out}.
\]
Equivalently the Wronskian accounts for every excess multiplicity in the three fibers. This is the homogeneous Mason–Stothers count. On a smooth curve of genus $g_X$ the right formula becomes $\#Z=D+2-2g_X+R_{\rm out}$. On integral inputs $n$ of the line charge infinity zero and each finite irreducible factor $F$ once at $\alpha_F\deg F$, given $\log\operatorname{rad}|F(n)|\le\alpha_F\deg F\log n+O(1)$, $0\le\alpha_F\le1$. The resultant bounds the evaluation gcd, and the largest evaluation has size $\asymp n^D$. The coefficients and bad reduction contribute only constants. In a repeated fiber the multiplicity of a factor in $ABC$ costs nothing extra.

Let $s$ be the total savings on marked factors **actually hit** in $Z$, including one for infinity if present. Then
\[
 w=D+2+R_{\rm out}-s,\quad
 Q_{\rm syz}>1\ \Longleftrightarrow\ s>2+R_{\rm out}. \tag{2}
\]
The same calculation allows a joint saving on a squarefree product. For a finite Galois-stable list with nonnegative savings, and all other factors charged in full, **there exists a rational map giving a strict certificate iff the total available saving exceeds two**. Necessity follows from (2). Sufficiency follows by taking a rational Belyi map carrying the entire marked set into the three fibers, as in [Granville, Lemmas 1–2](https://dms.umontreal.ca/~andrew/PDF/polysq3.pdf). This statement allows rational maps of unrestricted degree. Prescribed degree, polynomial-only maps or a target with extra constraints require an actual construction. For integral inputs with infinity marked this reduces to finite savings $>1$. For three marked points of orbifold orders $m,n,k$ on the projective line, the degree of the orbifold canonical divisor is $-2+\sum(1-1/m)=1-\sum 1/m$ with the sum taken over the three orders. A cusp has reciprocal zero. The cover degree multiplies both the height and much of the extra support, so higher degree alone can dilute a surplus.

More generally on a resolved $X$, a fixed geometric height estimate uses $L_\Phi=\Phi^*\mathcal O(1)$ and a weighted reduced pullback $W$ of the boundary. On any specified compact set of normalized height directions $\nu$ with positive $\nu(L_\Phi)$, a uniform strict margin is equivalent to $\min_\nu\nu(L_\Phi-W)>0$ by continuity, when those divisorial height bounds hold uniformly. This requires input about the directions and exceptional loci. Pure geometry of $X,\Phi$ cannot decide the arithmetic cost. For $\Phi(x)=x$ on the same affine line, $\log\operatorname{rad} x/\log x$ is one along primes and tends to zero along powers of two. The sequences are both Zariski dense. Likewise the same map $x\mapsto x^2$ gets different certificates under different multiplicity hypotheses. This explains the scope of the necessary and sufficient criterion.

### 1.3 The eight proofs and Hall

| Source and bad event | Identity and scale | $(d,w)$ and quality |
|---|---|---|
| A/`Erdos364FromAbc` | $X=n+1$, $(X-1)(X+1)+1=X^2$, $L=\log X$ | $(2,3/2)$, $4/3$. The adjacent pair gives $(1,1)$. |
| FC `FermatCatalanConjecture.lean` and A/`FermatCatalanBealFromAbc` | $a^m+b^n=c^k=H$, $L=\log H$ | $(1,41/42)$, $42/41$ |
| FC `BealOfABC.lean` | same, exponents at least three after removing $(3,3,3)$ | $(1,11/12)$, $12/11$ |
| A/`Erdos367FromAbc` | interval product of individual full parts $\ge n^t$, use $k+1$ factors and $D=2^{k-1}$ | $(D,D+1-t(1-1/r))$, ratio $D/(D+1-t(1-1/r))$ |
| A/`Erdos935FromAbc` | full part of the entire closed block $\ge n^{2+\eta}$ | $(D,D-\eta/2)$, $2D/(2D-\eta)$ |
| A/`Erdos936FromAbc` | $X=2^n$ or $n!$, $X\pm1$ powerful, $L=\log X$ | $(1,1/2)$, $2$ |
| A/`Erdos977FromAbc` | $P^+(n!+1)\le bn$, $L=\log n!$ | $(1,0)$, unbounded quality, e.g. allowance $1/4$ gives $4$ |
| A/`Erdos393FromAbc` | fixed width $m$, $a+m=c$, $L=\log c\ge\log(n!)/(m+1)$ | $(1,0)$, same allowance gives $4$ |
| T/`PerfectPowers.hall` | $0<|x^3-y^2|\le |x|^\beta$, $L=\log |x|$, $0\le\beta\le1/2$ | $(3,5/2+\beta)$, $6/(5+2\beta)$ |

Block rows use a positive remaining cost. If the assumed full part exceeds the whole product by a power, eliminate it directly. Here and below $B_r(v)=\prod_{v_p(v)\ge r}p^{v_p(v)}$ for $v>0$. Prime by prime
\[
 B_r(v)^{1-1/r}\le v/\operatorname{rad}v,\qquad
 \prod_i B_r(v_i)\mid B_r(\prod_i v_i).
\]
This direction matters at small shared primes. #367 uses `Ico n (n+k)` of length $k$, bounded in the archive by the larger `Icc n (n+k)`. #935 uses the latter directly. A single factor needs no abc. The #935 lower construction has a different logical form and is treated below.

For the reciprocal gap, order $m\le n\le k$. If $m\ge4$ the sum is at most $3/4$. For $m=3$ the maximum below one is at $(3,3,4)$, since $n\ge4$ gives at most $5/6$. For $m=2$, $n=2$ is impossible, and $n=3,4,\ge5$ give maxima $41/42,19/20,9/10$. This also explains the FC discretization by 420. Beal removes the sole Euclidean case by `fermatLastTheoremThree`. Its FC proof raises the radical to 12. The combined archive file instead calls the Fermat–Catalan bound after removal. Both count **powered triples**, since a base one can carry unbounded exponents.

For Hall the gcd of the powers divides the gap. Charging $g\operatorname{rad}(|x^3-y^2|/g)$ at most the gap and the other factors at most $|xy|$ gives the row since $|y|\asymp |x|^{3/2}$ in the dangerous range. The cusp leaves $1/6$ of the log height, hence $3/6=1/2$ in $x$. A fixed positive loss consumes the entire margin at equality. For $\beta=1/2-\eta$ choose $\epsilon<\eta/(3-\eta)$ and absorb the finite exceptions into a positive constant. Larger $\eta$ follow by weakening. This gives no exact Hall constant.

For #936, #977 and #393, `primorial_le_four_pow` and the support of $n!$ give $\operatorname{rad}(n!)\le4^n$. Legendre's full valuation formula is unnecessary. For #393 both endpoints divide the factorial even if interior terms are missing. Its $f$ is the minimum positive width of a **set of distinct factors**, unrelated to evaluating a polynomial at $n!$. The inspected #977 theorem and `FCBridge` explicitly give **plus** only. Minus follows by the same argument for $n!\ge3$. `Erdos936Unconditional` supplies all four signs and sequences. `FCBridge.fc_abc` recovers coprimality from the pair $a,c$ to handle the set-pairwise guard even if $a=b$.

## 2 · Constructing and testing identities

### 2.1 The block identity is already a Belyi map

For $k\ge1$ put $D=2^{k-1}$ and
\[
 A_k=\prod_{i\ {\rm even}}(X+i)^{\binom ki},\qquad
 C_k=\prod_{i\ {\rm odd}}(X+i)^{\binom ki},\qquad B_k=C_k-A_k,\quad 0\le i\le k .
\]
The even and odd sums of weights equal $D$. Partial fractions give
\[
 (\log(C_k/A_k))'=-k!/\prod_{i=0}^k(X+i).
\]
Integration from infinity gives $\log(C_k/A_k)\sim(k-1)!X^{-k}$. Thus $B_k$ has degree exactly $D-k$ and leading coefficient $(k-1)!$. There are no critical points of the ratio away from the marked roots, poles and infinity. The other roots over one are simple. The $k+1$ marked factors, $D-k$ residual roots and infinity give $D+2$. A/`Wave4Block.diff`, `small` and `witness` construct the same ratio by successive differences without naming the map. The exact degree replaces the archive's coarse bound $2(k+1)2^k$.

For example,
\[
 X(X+2)^3+(2X+3)=(X+1)^3(X+3),
\]
\[
 X(X+2)^6(X+4)+B_4=(X+1)^4(X+3)^4,\quad
 B_4=6(X+2)^4-4(X+2)^2+1.
\]
The residual is cheap precisely because the moments through order $k-1$ vanish. Four powerful values in the first identity give $Q=4/(2+1)=4/3$, five in the second give $8/(5/2+4)=16/13$. In general for $k+1$ $r$-full values in fixed nonzero step, replacing $i$ by $id$ gives
\[
 Q=D/(D-k+(k+1)/r).
\]
It wins iff $k(r-1)>1$. The step contributes only fixed constants. With a growing integral step $d\le X^\theta$ the residual costs at most $D-k+k\theta$ by homogeneity, even after paying the gcd through the difference. This yields $D/(D-k+k\theta+(k+1)/r)$, improved below at $k=2$.

**Unequal shifts.** For distinct fixed integers $s_0,\ldots,s_{h-1}$, $h\ge2$, take primitive integral weights proportional to $1/\prod_{j\ne i}(s_i-s_j)$. Interpolation of $1,z,\ldots,z^{h-1}$ at those nodes and extraction of the leading coefficient kills the first $h-1$ moments and preserves the last. Split weights by sign, let $D$ be the common degree and interchange sides to make the difference eventually positive. Expansion of $\log(X+s_i)$ gives residual degree exactly $D-h+1$. The same derivative argument gives a Belyi map. Thus $Q=D/(D+1-h(1-1/r))$ for $r$-full values, or $D/(D+1-u)$ if the product divided by its radical is at least $X^u$. The boundary for the full part is $t=r/(r-1)$, independently of the spacing. For shifts $0,1,3$ the weights $2,-3,1$ give
\[
 X^2(X+3)+(3X+1)=(X+1)^3,\qquad Q=3/(3/2+1)=6/5
\]
for powerful values. This includes any fixed list of distinct polynomial offsets $s_i=P(i)$.

**A quantitative strengthening of #393.** For every fixed $C>0$ only finitely many $n\ge2$ have $f(n)\le C\log n$. Suppose otherwise, and write $w=f(n)$, $c=a+w$, $s$ for the number of factors. Then $s\le w+1$ and $\log c\ge\log(n!)/(w+1)\ge n/(2C)$ eventually, using $\log n!\sim n\log n$. Hence $a/c\to1$. By the endpoint estimate in §4 with index zero, $\log c\le E_0+2n\log4+2\log w\le4n$ eventually. Consequently $s\ge\log(n!)/\log c\ge(\log n)/8$. Choose an integer $h\ge2$ with $(h-1)/(2C)>\log4$. Partition the interval into boxes of fixed integer length $J>16Ch$. For large $n$ some box contains $h$ factors, since $(h-1)(w/J+2)<(\log n)/8$. Pass to one fixed pattern of offsets in that box. At its least factor $X$, the product radical divides $\operatorname{rad}(n!)$, so its cost relative to $\log X$ is at most $2C\log4+o(1)$. The unequal-shift identity has
\[
 Q\ge D/(D-h+1+2C\log4)>1.
\]
For an explicitly rational certificate take an integer $C\ge1$ dominating the proposed constant and $h=3C+2$, charging the support at $3C$ since $2\log4<3$. This gives $Q=D/(D-1)$. The contradiction proves the limit. This proof uses a finite set of patterns for each $C$, avoiding any uniformity assumption on varying Belyi maps.

### 2.2 #208, checked against Granville

[Granville, Theorem 3 and §5](https://dms.umontreal.ca/~andrew/PDF/polysq3.pdf) takes $g(t)=\prod_{i=1}^h(t+i)$ with $h=\lfloor9/\epsilon\rfloor$ and finds at least a quarter of a block hit by large prime squares under the no-squarefree hypothesis. His Theorem 6 is the square-divisor estimate $q^2\mid g(t)\Rightarrow q\ll |t|^{1+\delta}$ for separable $g$ and nonzero values. The paper uses a general Belyi construction. There is no unique degree or unique numerical quality attached to that reduction. With the explicit block above, $D=2^{h-2}$, $q> X^2$ costs a saving of two since $q\operatorname{rad}(g)\le |g|$. Hence **$Q=D/(D-1)$** with this relaxation. Retaining $b$ large squares above $x^\epsilon$ gives $D/(D+1-b\epsilon)$ for $0<\epsilon<1$ and $X\asymp x$.

Here is an elementary alternative suited to A/`Wave4Block`. Choose rational $0<\sigma<\min(\epsilon/2,1/2)$, $H=\lfloor x^{2\sigma}\rfloor$, $z=x^\sigma$. The number of integers in $(x,x+H]$ hit by $p^2$ with $p\le z$ is at most
\[
 H\sum_{j\ge2}j^{-2}+z\le 3H/4+z
\]
by isolating $1/4$ and integrating from two. If none is squarefree, more than $H/5$ are hit by larger squares eventually. Take $b=\lceil2/\sigma\rceil$ and $h=6b$. Disjoint full boxes of length $h$ and a remainder force one box with at least $b$ hits. Large primes cannot repeat within that fixed box. Thus $q>x^{\sigma b}\ge x^2$, contradicting `block_bound` with loss $1/2$ since $X\sim x$. This proves FC #208(i) by starting at each squarefree and taking the next one. It gives neither the logarithmic variant nor (ii). For a polylogarithmic window this fixed-box savings estimate gives $u=0$ and $Q=D/(D+1)<1$.

### 2.3 The moving-step correction and #938

Let $X-d,X,X+d$ be $r$-full with $0<d<X$ and $t=\gcd(X,d)$. The identity
\[
 (X-d)(X+d)+d^2=X^2
\]
has gcd $t^2$. At each $p^e\Vert t$ the minimum of the three valuations is exactly $e$ by the gcd definition. Thus $e\ge r$ and the sum of valuations is at least $3e$. Thus in the product radical the saving relative to the $r$-th root of the product is at least $p^{3e/r-1}\ge p^{2e/r}$. In particular
\[
 t^2 R_{\rm primitive}
 \le t^2 X^{3/r}t^{-2/r}\operatorname{rad}(d/t)
 \le X^{3/r}d\,t^{1-2/r}.
\]
For $r=2$ this gives exactly $Q=2/(3/2+\theta)$ at $d\le X^\theta$, with no coprimality restriction. For $r\ge2$ the uniform version gives $2/(3/r+(2-2/r)\theta)$. For primitive triples it improves to $2/(3/r+\theta)$. In particular every sub-square-root power gap in the powerful case occurs only finitely often. The polynomial progression $X=n^3,\ d=n+1$ would give $12/11$ under the three powerful hypotheses. To avoid a trivial failure at the middle term one may also take $X=n^4,\ d=n+1$, giving $8/7$.

[FC #938](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/938.lean) imposes consecutiveness in the ordered powerful sequence. Squares give $d\ll\sqrt X$, precisely $Q=1$. Moreover [van Doorn](https://arxiv.org/abs/2605.06697) constructs infinitely many APs at this scale without proving consecutiveness. An explicit check is $N=(u-2)^2$, $d=2u-3$, so the next two entries are $(u-1)^2,u^2-2$. Set $u^2-2=7v^2$ starting at $(3,1)$ and multiply $u+v\sqrt7$ by $8+3\sqrt7$. To make the last term powerful require $7\mid v$. Modulo seven the update is $u'=u,\ v'=v+3u$, giving this every seventh iterate. Then $7v^2$ is powerful. The construction leaves the absence of other powerful entries to prove. The linear relation $(X-d)+(X+d)=2X$ alone has $Q=2/3$ with the naive primitive support budget. More terms or a subspace theorem would need an additional small quantity detecting consecutiveness.

### 2.4 Iteration, division polynomials and Pell witnesses

* **Chebyshev.** For $j\ge1$, $T_j^2=1+(X^2-1)U_{j-1}^2$, obtained by taking powers of $X+\sqrt{X^2-1}$. The finite support is $T_j U_{j-1}(X^2-1)$ of degree $2j+1$, with simple disjoint roots by the cosine parametrization. Exactly one of $T_j,U_{j-1}$ contains $X$ simply. For the powerful triple $X-1,X,X+1$ this gives $Q=2j/(2j-1/2)=4j/(4j-1)$. For only the two outer marks it gives $1$. At $j=2$, $(2X^2-1)^2=1+4X^2(X-1)(X+1)$ gives $8/7$. At $j=3$, $(4X^3-3X)^2=1+(X^2-1)(4X^2-1)^2$ gives $12/11$. Iteration multiplies indices, leaving the absolute saving unchanged.
* **Elliptic duplication.** On $y^2=x^3-x$, $\psi_2=2y$ and the tangent formula yields $x(2P)=(x^2+1)^2/(4x(x^2-1))$. Squaring the quotient makes the marked map Belyi. Clearing gives
\[
 (x^4-6x^2+1)^2+16x^2(x^2-1)^2=(x^2+1)^4.
\]
The three support polynomials have $4+3+2=9$ distinct finite roots (the quartic factors as $(x^2-2x-1)(x^2+2x-1)$). Thus $Q=8/(9-3/2)=16/15$ for the triple, $1$ for the two outer marks, and $8/(9-2)=8/7$ if just the quartic value is powerful. This last finiteness test applies to integers $x$ without requiring a rational $y$. Before squaring, the quotient has degree four and support $2+3+2=7$, hence $Q=8/11$ on the triple. The restored branch value is the reason squaring helps here.
* **Quadratic values.** For $F=aX^2+bX+c$ with $a\ne0$ and $\Delta=b^2-4ac\ne0$, $(2aX+b)^2=4aF+\Delta$. Rearrange signs and pay the bounded gcd. If $B_r(|F|)\ge X^t$ the ratio is $2/(3-t(1-1/r))$. At $r=2,t=2$ the boundary is real, since $X^2-1=8Y^2$ occurs along $(3+\sqrt8)^j$ and the entire value is powerful. At $r=3$ the upper boundary $3/2$ does not establish matching lower growth. For the pair $X^2\pm1$ both powerful, $1+(X^2-1)(X^2+1)=X^4$ gives $Q=4/3$ after charging $X$ once. If $\Delta=0$ the separability premise fails.
* **Why #935 needs a loss.** In A/`Erdos935FromAbc.lift` use $x^2-8y^2=1$ with $5^{2j}\mid x^2+1$. The unit $19601+6930\sqrt8$ starts at $v\equiv5\bmod25$. Its fifth power replaces $v$ by $5v+160v^3+1024v^5$, advancing one digit. Multiplication by a unit with $v\equiv5^k\bmod5^{k+1}$ and $u\equiv1\bmod5^{k+1}$ changes $x^2+1$ by $48\cdot5^k$ modulo $5^{k+1}$ on the branch $x\equiv3,y\equiv1\bmod5$. This is invertible after removing $5^k$. At $n=8y^2$, the first two entries are powerful and the third contains $5^{2j}$. The ratio of the product of full parts to $n^2$ is unbounded. Here $Q=1$ at exponent two. A logarithmically unbounded multiplier need not be a fixed positive power. This proves optimality of the exponent for length at least three and excludes a uniform constant there. For length two the product itself is $O(n^2)$ and the same Pell pair attains exponent two.

### 2.5 Other targets

**Factorial shifts and #1108.** For fixed nonzero signed $k$ and $n!+k=y^m>0$, $m\ge2$, the gcd divides $|k|$ and the cost is $o(\log n!)+(\log(n!+k))/m$. Thus $Q=m$ or uniformly $2$, also $2$ for powerful values. More generally for $0<|k_n|\le(n!)^\theta$ the raw gap budget gives $1/(\theta+1/m)$, uniformly $2/(1+2\theta)$. This proves #1108(ii) for sums with largest index $N$ and second index $\le\alpha N$, fixed rational $0<\alpha<1/2$, since the lower tail is at most $N\lfloor\alpha N\rfloor!$ with log ratio $\le\alpha+o(1)$. A single $N!$ fails powerfulness for large $N$ by a prime in $(N/2,N]$. For unrestricted tails this estimate allows $\theta=1$, hence $2/3$. With $s$ fixed factorials and one power, the many-term exponent is $\binom s2$ and the primitive height may shrink on division by the least factorial. With least index fixed the quality relative to that slope is $m/\binom s2$ for $s\ge2$. Section 3 removes significant restrictions on a three-factorial slice. [The full question](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/1108.lean) permits arbitrarily many summands.

**Pillai and Catalan.** $x^m-y^n=k\ne0$ gives $mn/(m+n)$, uniformly at least $6/5$ except $(2,2)$ where $Q=1$ and factorization finishes. T/`PerfectPowers.pillai` uses a dummy $1^7$ and covers positive fixed coefficients outside the square pair. Coefficients can leave an infinite Pell equation in that pair. Finiteness for $k=1$ does not identify the Catalan solution.

**Perfect cuboid.** Let the edges be $a,b,c$, face diagonals $u,v,w$ for $ab,ac,bc$ respectively, and space diagonal $z$. Primitive square equations give the budget $Q=2/3$ at common linear scale. The four squares $a^2+b^2+c^2=z^2$ give $2/(3\cdot4)=1/6$ under the many-term slope. Multiplication gives $u^2v^2=a^2z^2+b^2c^2$, with naive ratio $4/6=2/3$ on primitive evaluations. A growing gcd requires a further estimate. One sharper conditional test is $a^2+ w^2=z^2$ when $\gcd(a,w)=1$ and $a\le z^\theta$, giving $2/(2+\theta)\le1$ even for bounded $a$. None is a nonexistence proof. The tests reveal no saving on the new independent diagonal factors.

## 3 · Lifting the inequality

### 3.1 The exact arity penalty

Read T/`AbcManyTerms.lean` lines 27, 65, 82 with `repo/Statements.lean` lines 200–236. For $s=n+1$ signed nonzero terms with no zero nonempty proper subsum write $C_s=\binom{s-1}2$. Primitive integer vectors have max norm at most $K_\epsilon R^{C_s+\epsilon}$. The number-field version uses the normalized projective height and primes where valuations differ. The explicit theorem instead has
\[
 (1-1/g)h\le(C_s+1/g)\rho+
 g2^\kappa((1+\log d)^\kappa+\log\operatorname{rd}K),
 \quad g\ge(s+4)^{s+4},\quad
 \kappa\ge2^{2^{160}g^{19}} .
\]
Here $d=[K:\mathbf Q]$. Keep the left loss. For signed $k$-th powers of bases of maximum $M$, $h=k\log M,\ \rho\le s\log M$. The direct quality is $k/s$ and the quality divided by the limiting slope is **$k/(s C_s)$** for $s\ge3$. The exact strict threshold for this estimate is
\[
 k>s(s-1)(s-2)/2,\quad
 g>(k+s)/(k-sC_s)
\]
in the explicit version, together with the stated size condition. This gives $k\ge4,13,31,61$ at arities $3,4,5,6$. Fixing arity, $M\ge2$ bounds $k$ as well once one fixes a loss below the first positive gap. Equal numbers of $+1$ and $-1$ at $M=1$ violate nondegeneracy for $s\ge3$.

[Euler's original statement fails](https://mathworld.wolfram.com/EulersSumofPowersConjecture.html) by $27^5+84^5+110^5+133^5=144^5$. That example has $s=k$. The Lander–Parkin–Selfridge question requires excluding nontrivial solutions throughout $s<k$. Primitive finiteness for $k>sC_s$ leaves a large interval and a finite search. A vanishing subsum must first be split into minimal blocks, each with its own scaling. Global primitivity does not bound the independent scales. A direct rational abc grouping of four terms introduces a partial sum of size $M^k$ whose unrestricted radical alone consumes $k$ degrees. This explains the failure of that grouping. There is no proof here of a logical separation between rational abc and the lifted conclusions.

T/`FourTerm.lean` is stronger in a different direction. `fermat_surface_finite` and `fermat_surface_effective` cover $N=7$ or $N\ge9$ off pairwise cancellations, including twists. The source explicitly leaves out 8. With $C=\operatorname{ack}(7,11000)$ the general `four_term_height_le` gives
\[
 h(u)\le C\big(\rho(S)+(1+\log d)^C+\log\operatorname{rd}K\big)
\]
when every nonzero ratio has order divisible by $N$ outside finite $S$. Thus even huge exponents can be handled uniformly with a fixed support. T/`PolynomialMaps.injective_pow_add_three_mul_pow` already proves injectivity over $\mathbf Q$ for odd $N\ge2^{2^{2^{324}}}$. Its conclusion at $N=7$ cannot be obtained just by replacing “finite” with “empty.”

### 3.2 #977, a missing elementary refinement

The factorial proof in A charges all primes below a cap $bn$ at once. For $2^n-1$, $4^{bn}$ has relative cost $2b$ and yields $Q=1/(2b)$, failing for $b\ge1/2$. Even using the prime number theorem gives no contradiction for arbitrarily large fixed $b$. **The multiplicative order removes this obstruction.**

Let $V=2^n\pm1$, $m=n$ for minus and $m=2n$ for plus, and suppose $P^+(V)\le Y$, $Y\ge2$. Each odd prime occurs in exactly one class $d=\operatorname{ord}_p(2)\mid m$. Its class product divides $2^d-1$, and there are at most $Y/d$ possible integers $p=1+jd$. Thus
\[
 \log\operatorname{rad} V\le\sum_{d\mid m}\min(d\log2,Y\log Y/d)
 \le\tau(m)\sqrt{Y\log Y\log2}. \tag{3}
\]
For every $\delta>0$, $\tau(m)\le C_\delta m^\delta$ where $C_\delta=\prod_{p<2^{1/\delta}}(1-p^{-\delta})^{-2}$. For large primes use $e+1\le2^e$, for small primes use the sum of $(e+1)p^{-e\delta}$. Take $Y=n^{2-\eta}$, $0<\eta<2$, $\delta=\eta/4$. The bound is $o(n)$ against $n\log2$. This is zero leading cost, or $Q=4$ with the rational allowance $n\log2/4$ including the prime 2. Equation (1) at index zero finishes both signs. In fact (3) forces a large product of primes **above** the cap by subtracting the small-prime contribution from the abc lower bound.

This is consistent with the [Murty–Wong result summarized by Akbary and Yazdani](https://uwaterloo.ca/pure-mathematics/sites/default/files/uploads/documents/prime-factors-terms.pdf) and [Stewart's independent unconditional theorem](https://arxiv.org/abs/1008.1274). FC `977.lean` also links a formal proof. In $\mathbf Q(\zeta_m)$ the specific factor $2-\zeta_m$ has norm $\Phi_m(2)$, and the degree grows as $\varphi(m)$. The fixed-degree explicit error grows much faster than $n$, and the normalized height of $2-\zeta_m$ is bounded by $\log3$. Neither that invocation nor Roth with a moving algebraic target gives the needed inequality. The order classes already extract the relevant cyclotomic information over the rationals.

### 3.3 Fixed-field Fermat–Catalan, with the unit ambiguity removed

For nonzero $a,b,c\in\mathcal O_K$ with $(a,b)=1$, set $A=a^p,B=b^q,C=c^r=A+B$, $x=A/C$. These powers are pairwise ideal-coprime. Let $H=h(A:B:C)$ be the absolute log height. The finite contribution is zero in this integral primitive representation. At infinity the product of the local maxima bounds each absolute norm, hence
\[
 \log\operatorname{Rad}_K(x)\le
 \frac{\log|N(a)N(b)N(c)|}{d}\le \sigma H,\quad
 \sigma=1/p+1/q+1/r,\qquad h(x)\le H\le h(x)+\log2 .
\]
The last comparison uses $B=C-A$. The first log radical here denotes Lean's `logRadical`, already normalized. With $\lambda_t=1+1/(t+1)$ and $\delta_K=\log\operatorname{rd}K$, put
\[
 U_t(K)=\min\left\{\lambda_t\delta_K+2^{2^{((d+3)!)^{160}(t+2)^2}},
 \quad 2^{18t+40}\delta_K+
 2^{2^{12t+82}}(1+\log d)^{2^{6t+31}}\right\}.
\]
These are two separate statements in P/`Theorems/AbcNumberField` lines 60 and 84. The PR changes **`abc_numberField_all_degrees`**. The fixed-degree `abc_numberField_explicit` keeps the factorial. Then
\[
 H\le (U_t(K)+\log2)/(1-\lambda_t\sigma).
\]
Take $t=41$ for all hyperbolic signatures, $11$ for Beal signatures excluding the all-cubic case. Northcott gives finitely many ratios or projective powered triples. Raw integral triples can be scaled by units raised to a common multiple of the exponents. Even primitive triples retain this ambiguity. Rational FLT3 does not extend by coercion, e.g. $1^3+1^3=(\sqrt[3]2)^3$. In fact the smooth cubic has infinitely many points over some fixed number fields. For an elementary existence argument take infinitely many distinct rational $x$ and $y=\sqrt[3]{1-x^3}$ on the affine cubic with rational origin $(1,0)$. Degrees are at most three. Torsion points of bounded degree are finite by Northcott and bounded difference of canonical and naive heights, so one point is nontorsion and its multiples live in a single field. This last observation concerns projective points without the integral coprimality guard. The hyperbolic estimate alone says nothing about the cubic case.

### 3.4 What the other interfaces buy

* For an $S$-unit sum with no vanishing proper subsum, `abc_many_terms_numberField` bounds projective height by $(C_s+\epsilon)\rho(S)+O(1)$ and hence gives projective finiteness. Normalize one term to $-1$ for affine finiteness. For $\sum_{i=1}^h c_i b_i^{e_i}=c_0$ with fixed nonzero integer coefficients, fixed bases $|b_i|>1$, $e_i\ge0$ and the same guard including $-c_0$, take primes dividing the fixed data. Bounded ratios bound every exponent, and `abc_many_terms_explicit` is effective. Without the guard independent cancelling pairs can move freely. Two-variable unit finiteness is already in T/`AbcNumberField.unit_equation_finite`.
* T/`Subspace.schmidt_subspace_numberField` requires independent forms at each relevant place, a fixed finite set of places and a normalized product $\le H^{-(n+\epsilon)}$. For the normalized $S$-unit equation $\sum x_i=1$, at each place replace the form on one largest coordinate by the sum. The determinant is $\pm1$. The product formula cancels the other numerators, leaving $H^{-(n+1)}$ after normalization. There are finitely many choices. This gives a finite union of proper subspaces. Finishing by dimension descent requires treating degenerate subsums. The many-term route gives the height directly. `schmidt_subspace_effective` supplies quantitative subspace control. No such independent small forms have been supplied for #938.
* T/`Roth` gives exponent $2+\epsilon$ for a fixed irrational algebraic real and a fixed-place Ridout variant. Neither a shrinking variable set of primes nor closeness merely at quadratic order meets that premise. T/`SumProduct` controls the cardinalities of sumsets or product sets of finite sets, including iterates. A single sparse solution to a diagonal equation supplies no family with both cardinalities small. For instance an arithmetic progression of length $L$ has sumset of size $2L-1$, forcing product-set size $\gg_\epsilon L^{2-\epsilon}$ for $0<\epsilon<1$, without excluding even one triple.
* `repo/Statements.lean` 971–1014 and T/`Skolem.lean` already supply decidability, the first-zero bound and effective Skolem–Mahler–Lech for integer recurrences. For order $k$ and data bounded by $H$ the period is $(2k^4)!$ from $\operatorname{tower}_4(k+121)(H+1)^{2k(2k^4)!}$ onward. This uses `New.Corollaries.PowerSum.Recurrence.Zeros`. For an integer sum $\sum c_i b_i^n$ the recurrence follows from $\prod(T-b_i)$. Testing one period beyond the threshold and the initial segment decides zeros. A multi-index exponential equation does not automatically satisfy a single such recurrence.

### 3.5 Four Lean-ready lifting targets

The following headers use `import Mathlib`, with theorem imports for proofs as indicated below. Each stands on its own after the `open`. All four elaborated as statements.

```lean
open NumberField IsDedekindDomain

theorem four_uniform :
    {x : Fin 4 → ℕ | (∀ i, 0 < x i) ∧ Finset.univ.gcd x = 1 ∧
      ∃ k : ℕ, (k = 7 ∨ 9 ≤ k) ∧
        x 0 ^ k + x 1 ^ k + x 2 ^ k = x 3 ^ k}.Finite

theorem factorial_three_high :
    {z : ℕ × ℕ | 1 < z.1 ∧ z.1 < z.2 ∧
      ∃ y k : ℕ, 4 ≤ k ∧
        1 + z.1.factorial + z.2.factorial = y ^ k}.Finite

theorem many_uniform (n : ℕ) (hn : 2 ≤ n) :
    {x : Fin (n + 1) → ℤ | Finset.univ.gcd x = 1 ∧
      (∑ i, x i) = 0 ∧
      (∀ I : Finset (Fin (n + 1)), I.Nonempty → I ≠ Finset.univ →
        (∑ i ∈ I, x i) ≠ 0) ∧
      (∀ i, ∃ b k : ℕ, (n + 1) * n.choose 2 < k ∧
        (x i).natAbs = b ^ k)}.Finite

theorem nf_power_ratios (K : Type) [Field K] [NumberField K] :
    {x : K | ∃ a b c : 𝓞 K, ∃ p q r : ℕ,
      a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧ IsCoprime a b ∧
      0 < p ∧ 0 < q ∧ 0 < r ∧
      (1 / p + 1 / q + 1 / r : ℚ) < 1 ∧
      a ^ p + b ^ q = c ^ r ∧ x = (a : K) ^ p / (c : K) ^ r}.Finite
```

1. **`four_uniform`.** T/`FourTerm.fermat_surface_effective` with $c=(1,1,1,-1)$ over $\mathbf Q$. Opposite-sign cancellation would leave two positive terms summing to zero. Coefficient height, bad support and discriminant term vanish, so $k\log\max x_i\le C$. Use `Rat.logHeight_eq_max_abs_of_gcd_eq_one` after casting the gcd and a finite box. Even $k\le C/\log2$ since the maximum exceeds one.
2. **`factorial_three_high`.** T/`AbcManyTerms.abc_many_terms` at $n=3,\epsilon=1/2$ on $(1,a!,b!,-y^k)$. The unit fixes the gcd, signs exclude proper zero subsums, and $R\le4^b H^{1/4}$ for $H=y^k$. Thus $Q_{\rm syz}=4$, relative quality $4/3$, and $b!\le H\le K^8 4^{28b}$ bounds $b$ via `Wave4.exp_lt_fact`. For the wider assertion with $k=7$ or $k\ge9$, replace $y^k$ by any positive integer whose prime orders outside $p\le b$ are multiples of $k$. Use `four_term_height_le` with those small primes as $S$. Then $\log b!\le C(b\log4+1)$ uniformly, with relative support cost zero. The same argument accepts a least factorial $a_0!$ instead of 1 when $a_0\le\alpha b$ for fixed $\alpha<1$, since $\log(b!/a_0!)\gg_\alpha b\log b$.
3. **`many_uniform`.** Put $s=n+1$, $L=sC_s+1$. Use `abc_many_terms` with $\epsilon=1/(2s)$ and $R\le H^{s/L}$, $H=\max |x_i|$. The exponent remaining is $1/(2L)$, giving $H\le\max(1,|K|)^{2L}$. Singletons exclude zeros. Use `Int.natAbs`, radical of powers, and `Set.Finite.pi'` on integer intervals. Mixed exponents may vary independently.
4. **`nf_power_ratios`.** Use §3.3, `Definitions.NumberField.Radical`, P/`Theorems/AbcNumberField`, the ideal norm product formula and `NumberField.finite_setOfPred_logHeight₁_le` after multiplying the absolute bound by $d$. Work with ideal supports throughout, without assuming unique factorization of elements. The local proof obligation is to show a place counted by `logRadical` divides one of the three principal ideals.

These are concrete extensions or specializations. None requires asserting that all rational abc arguments are impossible.

## 4 · Inverting the additive-depth objection and computing effective bounds

### 4.1 What is fixed, and what can move?

The local `astra_unlocks/ADDITIVE_DEPTH_KILLGATE.md` correctly locates the exponential choice upstream of gluing. `WittVanishing/Gluing/Defs.Gluing` inherits a free length, `GluedSystem` preserves it, and P/`New/WittVanishing/Range` 105–111 requires $256n\le Y$ alongside a much larger height condition. The PR uses $3232+101\cdot2^{21}=211815584$ at lines 191–198. In P/`New/Vojta/Abc/WittVanishingOnLine` 78, 166, 172, 288–302 and 637 the exact parameters with $e=1$ are
\[
 X_0=64(r+m+D+j),\quad Y=X_0^{2m+7},\quad
 T=Y^{211815584\cdot4000r(m+1)}(1+\log d)^{2^{21}(m+1)},
\]
\[
 (D-j)h<D(\rho+\bar\delta+96h/r)
\]
above $T$ and with the modulus hypothesis there. In P/`New/Vojta/Abc/SlopeOne.RationalSlope`, $r=16D$, $D=512(l+3)$, $j=2868$, hence the excess coefficient is $2868+6=2874$. Achieving $\lambda_t$ needs **$D\ge2874(t+2)$**, not $r\ge2874(t+1)$. The proposed $l\sim0.36t$ in the older note would fail this exact test. The staged number-field branch still uses $D=r$, $j=2900$, and rounds $2997$ to $3000$.

Three other distinctions change the diagnosis.

1. In `repo/src/New/Vojta/AuxiliaryPolynomial/Gibbs.lean` 5–45 and 84–115, $U=\sum_{i=1}^m p^i\alpha_i$ is the **weight** and $S=\sum i p^i\alpha_i$ is the **level**. The density is proportional to $\exp(-\beta S)$. Omitting the $i$ destroys the harmonic calculation. `TangentVectors/Parameters` discusses the related short-tangent choice, separate from the rational proof.
2. On $\mathbf Q$, $(1+\log d)^{2^{21}(m+1)}=1$. It contributes no lower bound. The $Y$ term alone has log of order $r(m+1)(2m+7)\log X_0$. For $m,r$ linear in $t$ it would give a single exponential in a polynomial in $t$ for the **log-height error**. For $m=2^{\Theta(t)}$ and polynomial $r$ that error is double exponential. The multiplicative abc constant adds another outer exponential. No independent exponential improvement to slope decay is logically necessary if a different count can provide the same slope with linear depth, although that change by itself would not give $\exp(O(t))$ for $T$.
3. The length-two carry has degree $p$ as a polynomial before reducing its inputs. The set $W_m(\mathbf F_p)$ has $p^m$ points, yet $X_0^p-X_0$ vanishes on all of them. Below degree $p$ in each coordinate interpolation forces the zero polynomial, by induction in the variables. Neither fact proves a universal $p^{m\deg}$ denominator lower bound. No universal impossibility theorem follows from cardinality.

I also checked the interfaces in `ModP/CenteredPoint/Main` and `ModP/SpectralMeasure/Main` (orthogonal centered points and spectral measures for digits), `Lift/FullNorm/Main` (lifting full-norm digit filtrations), and `Period/Main` (large Galois orbits for Shimura applications). These do not themselves change the two-center cost inequality. A substitute must supply a polynomial satisfying `ImitatesDifferential` at every prime $p>r$ and retain the valuation and elimination bounds, or replace that interface with a proved alternative. A formal order-addition property of another jet functor alone supplies none of these estimates. No tower collapse is established here.

### 4.2 Exact duality and a lower bound for this count

Fix $p,m,\beta$ and write $E(z)=\mathbb E(z-U)_+$. With independent rate-one exponentials $Z_i$, couple
\[
 \alpha_i=\lfloor Z_i/(\beta i p^i)\rfloor,\qquad
 0\le\sum Z_i/i-\beta U<2\beta p^m .
\]
The geometric tails verify the required Gibbs law. The Laplace transform of $\sum Z_i/i$ is $\prod_{i=1}^m i/(i+s)$, also the transform of the maximum of $m$ independent rate-one exponentials by integrating its density $me^{-x}(1-e^{-x})^{m-1}$. In particular with $A=p^m$, harmonic number $H_m$ and mean $\mu$,
\[
 H_m/\beta-2A\le\mu=\sum_{i=1}^m\frac{p^i}{e^{\beta i p^i}-1}\le H_m/\beta,\quad
 (1-e^{-\beta z})^m\le\Pr(U\le z)\le(1-e^{-\beta(z+2A)})^m\quad(z\ge0).
\]
The continuous $q$-quantile is $-\log(1-q^{1/m})/\beta$, within $2A$ of the discrete one. Consequently at bounded $\beta A$, a fixed interior quantile at $l(\log2)/\beta+O(1/\beta)$ requires and is achieved up to bounded error by $m=2^{l+O(1)}$. Exact equality to $2^l$ is a parameter choice.

**Dual statement.** At integer $z$, $E(z+1)-E(z)=\Pr(U\le z)$. For $0<q<1$ the maximizers of $qz-E(z)$ are exactly the integer $q$-quantiles $\Pr(U<z)\le q\le\Pr(U\le z)$ by the change in sign of the first difference. Equivalently the dual value is the cost of taking the cheapest mass $q$ of the law,
\[
 \sup_z(qz-E(z))=\min_{0\le f\le1,\ \mathbb Ef=q}\mathbb E[Uf].
\]
Indeed $Uf\ge zf-(z-U)_+$ pointwise, and selecting $U<z$ plus the required fraction of $U=z$ attains equality. This is sharp including atoms. For a required cost $K$, the first integer $w$ satisfying $E(w)>K$ is exactly the first with $\sum_{j=0}^{w-1}\Pr(U\le j)>K$. This furnishes a test of the actual count before any convexity relaxation.

There is also a necessary obstruction for the **specific** two-center sufficient condition in `WittJet.exists_isAuxiliary` (`AuxiliaryPolynomial/Main.lean` 422–428). Let $B=(\log2)/\beta$, margin $iA\ge B/2$, $g=DA$, $z=g+iA+1$, $w=g+uA$, $\tau=m e^{-\beta g}$. Its test is
\[
 E(w)>2E(z)+8B\tau,\qquad j>u+i. \tag{4}
\]
Since $E$ is increasing and 1-Lipschitz, $w-z>E(z)+8B\tau\ge z-\mu+8B\tau$. Hence
\[
 jA>g+3iA+2-H_m/\beta+8B\tau .
\]
In particular for $B/A=512$, bounded $j$ and $D\to\infty$, $\log m\ge(\log2)D/512-O(1)$ using $H_m\le1+\log m$. The pole term also forces $\tau=O(1)$ from $w-z>8B\tau$, giving the reverse bound. Thus **$\log_2m=D/512+O(1)$ is necessary for (4)** in this regime, and the construction below attains it. This is optimal in leading order for this count. Failure of a sufficient dimension count is not nonexistence of auxiliary polynomials. The exact cancellation in A/`SeedCatalytic.tight_catalytic_iff` uses a positive spectral value and arbitrarily small slack, and `catalytic_square_obstruction` has a single separating functional for both routings. A/`PQ07TightMoves.finite_power_tight_moves` encodes equalities as moves in both directions. The analogy here is the explicit dual witness $f$ and the quantified slack. Neither tensor result asserts that the Gibbs law is extremal among all possible jet constructions.

### 4.3 A second sharpening by a different estimate of (4)

**Proposition, paper proof from the staged general lemmas.** Keep $m=2^l,\ l\ge7,\ A=p^m\ge512,\ B=512A,\ \beta=\log2/B,\ D=512(l+3),\ g=DA$, and take
\[
 i=256,\qquad u=2275,\qquad j=2532,\qquad r=4D.
\]
Then (4) holds. To see this put $z=g+B/2+1$, $w=g+2275A$. The identity
\[
 E(x)=x-\mu+T_x,\qquad T_x=\mathbb E(U-x)_+
\]
lets one keep a full copy of the mean. By the maximum coupling or the discrete tail lemma summed over integers,
\[
 T_z\le m e^{-\beta z}/\beta\le 2^{-7/2}/\beta <0.09/\beta .
\]
For the discrete proof use $\sum_{j\ge1}e^{-\beta j}=1/(e^\beta-1)\le1/\beta$. For $m\ge4$, trapezoidal integration of the convex $1/x$ from 4 to $m$ gives
\[
 H_m-\log m\ge H_4-\log4-1/8+1/(2m)>0.57.
\]
Here $H_4=25/12$, $\log2<0.694$ (also from the fourth-order exponential lower sum at $0.694$). Therefore $\mu\ge lB+0.57/\beta-2A$. Since $8B\tau=B$,
\[
 E(w)-2E(z)-8B\tau
 \ge2275A-5B-2A-2+0.39/\beta>0.
\]
The final check is the rational inequality
\[
 512(5-390/694)+2+2/512=202028891/88832<2275.
\]
No limiting distribution is used. The margin is exact, and $2275+256<2532$. Use `exists_isAuxiliary` with $N=1$, the two translations of degree one, $\theta=D$, $M=D+j$ and $c=D+u$. This replaces `count_strict` and the specialization `exists_isAuxiliary_two_pow_of_large`, preserving the sum over poles. In `RationalSlope.exists_imitatesDifferential` the only large-prime check is $512\le p^m$ from $p>r$. For all chart exponents $|k|\le r<p$ the pole condition follows unchanged, total weights use the new `FormBounds.bound`, $e=1\le r$, and $D>j$. There is no $l\ge9$ restriction on the common lemma. Its rational application now gives
\[
 D(h-\rho)<(2532+96/4)h=2556h .
\]

**Propagation.** Set $l=5t+7$, so $D=2560(t+2)$. Then $D\ge2556(t+2)$ and above threshold $h\le\lambda_t\rho$. Below threshold add $T$. For number fields choose the same order supplied by `HasSmallInterpolants.exists_order`. Once $h\ge r(m+1)^2\delta_K$ its average modulus is at most $h/r$, the differential contribution is at most that, and $\delta_K\le h/r$. Thus the common hypothesis holds and the coefficient is $\le2532+97/4<2560$. The same $l$ works.

For completeness the all-index bound follows directly from `FormBounds.threshold_le`. For $l\ge7$, $X_0=64(2560(l+3)+2^l+2532)\le2^{l+18}$, since $l+3\le2^l$ and $2532\le20\cdot2^l$. Use $m+4\le(33/32)2^l$. Then
\[
 2^{41}(l+18)r(m+4)^2
 \le 2^{66+10t}25(t+5)(t+2)(33/32)^2
 \le 2^{76+\lfloor21t/2\rfloor}.
\]
For the last step check $t=0,1,2,3$ directly then use $(t+7)(t+4)\le2(t+5)(t+2)$ for $t\ge2$. Also $2^{21}(m+1)\le2^{l+22}$ and $r(m+1)^2\le2^{3l+13}$ by $l+3\le2^l$. Consequently one can use
\[
 h\le\lambda_t\rho+2^{15t+34}\delta_K+
 2^{2^{76+\lfloor21t/2\rfloor}}(1+\log d)^{2^{5t+29}}. \tag{5}
\]
Over $\mathbf Q$ only the middle tower in the error survives. At $t=0$, $m=128,\ r=20480,\ X_0=1808640<2^{21}$ and
\[
 21\cdot211815584\cdot4000\cdot20480\cdot129\cdot263
 =12362679393134837760000<2^{74}.
\]
Using the exact definition of $T$ gives **$2^{2^{74}}$** in the rational logarithmic inequality. P/`Theorems/Bridge/FermatEquation` then gives **$N>2^{2^{74}}+6$** since for a primitive solution $z\ge3$, $z^N\le e^{E}z^6\le z^{E+6}$. Formula (5) and this threshold are proposed improvements, distinct from what is checked into PR #1. The step most worth formalizing first is the strict first-moment inequality (4).

### 4.4 Exact effective bounds using PR #1 as it stands

This subsection uses **only the staged constant**, not (5). Define
\[
 e_t=\lfloor23t/2\rfloor+84,\quad E_t=2^{2^{e_t}},\quad
 K_t=\exp(E_t),\quad \lambda_t=(t+2)/(t+1).
\]
P/`Theorems/Abc.abc_explicit` and P/`New/Vojta/Abc/Rational.log_le_of_add_eq` use $\epsilon=1/(t+1)$. The requested reciprocal $N=\lceil1/\epsilon\rceil$ is a **denominator**. The smallest compatible Lean index is $t=N-1$. Invoking at $N$ is valid but spends an extra level of the parameter. For real losses larger than one use $t=0$. For rational growth $R\le H^\sigma$ the first useful index must satisfy $t+1>\sigma/(1-\sigma)$, strictly.

| Family | Archived choice, denominator and actual index | Direct invocation |
|---|---|---|
| FC Beal | $1/12,\ N=12,\ t=11,\ e=210$ | $H\le\exp(144E_{11})$, first useful uniform index |
| Fermat–Catalan | $1/84,\ N=84,\ t=83,\ e=1038$ | $H\le\exp((3528/43)E_{83})$, improved to $\exp(1764E_{41})$ with $N=42,\ e=555$ |
| #364 | gap loss $\delta=1/8$, abc loss $1/24,\ N=24,\ t=23,\ e=348$ | $X=n+1\le64\exp(4E_{23})$ by the archive calculation, improved to $\exp(8E_3)$ with $N=4,\ e=118$ |
| #936 | $1/3,\ N=3,\ t=2,\ e=107$ | $X\le\exp(3E_2)\operatorname{rad}(X)^4$, or $\exp(4E_1)\operatorname{rad}(X)^6$ with $N=2,\ e=95$ |
| #977 factorial | $1,\ N=1,\ t=0,\ e=84$ | $n!\le\exp(E_0)4^{2(b+1)n}$ if the largest prime is at most $bn$ |
| #393 | $\delta=1/2$, abc loss $1/6,\ N=6,\ t=5,\ e=141$ | $c\le(K_5\,16^n m)^2$, improved to $K_0(4^n m)^2$ |
| #367 and #935 | loss depends on the block and requested precision | explicit formulas below, no fixed cutoff works for the entire $o(1)$ statement by this argument |

At the user's example indices $12,84$ the precise Beal and FC bounds would be $\exp(78E_{12})$ and $\exp((3570/44)E_{84})$ with $e=222,1050$. Indeed $1-\lambda_t(1-1/q)=(t+2-q)/(q(t+1))$ for $q=12,42$. This also proves the first two rows. For #364 the exact product $(X-1)X(X+1)<X^3$ yields $X^2\le K_t X^{3\lambda_t/2}$, critical at $t=2$. The archive's finite-exception `gap` proof need not be used to estimate its existential constant. A direct rerun divides by the gcd, bounds the reduced radical by $c^3$, and uses $3/(t+1)\le\delta$ to obtain
\[
 c\le K_t\operatorname{rad}(ac)b\,c^\delta\quad(a+b=c).
\]
This justifies the gap rows with $K_t$ even though an arbitrary bound on the exceptional triples is not supplied. For #936 use $H=\max(X,X\pm1)$ and $H\le K_t(\operatorname{rad}(X)\sqrt H)^{\lambda_t}$. At $t=0$ there is no gain.

**Turning factorial inequalities into index bounds.** For $A,B\ge1$ define
\[
 F(A,B)=\max(2,\lceil\log A/\log2\rceil,\lceil8B^2\rceil).
\]
If $n>F(A,B)$ then $n!\ge(n/2)^{n/2}>(2B)^n>AB^n$ by using the last half of the factors. Thus the following are explicit inclusive upper bounds for exceptional indices. They are intentionally simple integer cutoffs rather than numerical evaluations of towers.

* #936 powers of two have $n\le\lfloor4E_1/\log2+6\rfloor$ or the archived $\lfloor3E_2/\log2+4\rfloor$. Factorials have $n\le F(\exp(4E_1),4^6)$ or $F(\exp(3E_2),4^4)$. Small cases where a neighbor is zero are included.
* #977 for an integer $b\ge1$ has $n\le F(K_0,4^{2(b+1)})$ if $P^+(n!\pm1)\le bn$ and $n\ge3$. In fact for $n\ge3$,
\[
 P^+(n!\pm1)\ge(\log n!-E_0)/(2\log4)-n.
\]
Take $b$ the ceiling of a desired ratio, enlarged to at least one. For enormous varying $b$, minimizing $F(K_t,4^{\lambda_t(b+1)})$ over indices can trade the two terms. This is a finite optimization since the first term diverges.
* #977 powers, for completeness, also have an effective modulus. In (3) set $Y=bn$, $b\ge1$ integral, $L_b=2^{1/4}C_{1/4}\sqrt{(\log b+4)\log2}$. Since $\log n\le4n^{1/4}$, the right side is at most $\sqrt b L_b n^{7/8}$. Thus an exceptional $n\ge2$ satisfies
\[
 n\le\max\{2(E_0+2\log2)/\log2,\ (4\sqrt b L_b/\log2)^8\}.
\]
Otherwise $n\log2\le E_0+2\log2+2\sqrt b L_b n^{7/8}$ is impossible.
* #393 if $1\le m=f(n)\le M$ with $M\ge1$, divide $a+m=c$ by $g=\gcd(a,m)$. The endpoint support together lies among primes through $n$. The remaining contribution is $\le m/g$, so $c\le g K_0(4^n m/g)^2\le K_0(4^n m)^2$. Since the set has at most $M+1$ factors, exceptions satisfy
\[
 n\le F((K_0 M^2)^{M+1},16^{M+1}).
\]
The archived route gives $F((K_5 M)^{2(M+1)},16^{2(M+1)})$. These cutoffs include $n<2$ separately by the initial 2. The stronger limit in §2 uses more than this endpoint bound.

**#367 and #935, with all parameters.** For $P=\prod_{i=0}^k(n+i)$, $k\ge1$, target $B_r(P)<n^v$, set $\zeta=v(1-1/r)-1>0$. In A/`Erdos367.full_bound` this is the loss passed to `block_bound`. With $D_0=2(k+1)2^k$ that lemma uses $\delta=\zeta/(2D_0)$ and `gap` uses $\epsilon=\delta/3$. Hence
\[
 N_0=\lceil6D_0/\zeta\rceil,\quad t_0=N_0-1,\qquad
 n>\max\{k,2,(2^{k+1}K_{t_0}k!)^{2/\zeta}\}
\]
suffices by its final inequality. For $r=2,v=2+\eta$ this is $N_0=\lceil12D_0/\eta\rceil$.

A smaller invocation uses $D=2^{k-1}$ and the exact $A_k,B_k,C_k$ above. Put $R=\operatorname{rad}P$. For $n\ge k$, $C_k\le(2n)^D$ and $0<B_k\le(k-1)! C_k/n^k$ by the integral in §2.1 and $1-e^{-x}\le x$. The gcd divides $B_k$. Direct abc gives $C_k\le K_t(RB_k)^{\lambda_t}$, so
\[
 \frac{P}{R}\le L_t n^{1+D/(t+2)},\qquad
 L_t=2^{k+1+D/(t+2)}(k-1)!\exp(E_t/\lambda_t).
\]
Therefore the first index for **this** bound and a valid cutoff are
\[
 t_*=\max(0,\lfloor D/\zeta\rfloor-1),\quad N_*=t_*+1,\qquad
 n>\max\{k,2,L_{t_*}^{1/(\zeta-D/(t_*+2))}\}. \tag{6}
\]
Use $B_r(P)^{1-1/r}\le P/R$. For a nearly zero denominator compare also $t_*+1$ via the same formula. The earliest admissible index need not minimize the numerical cutoff for arbitrary real precision.

* For #935(i) take $k=\ell,r=2,\zeta=\eta/2$. For (iii) take the source's $\eta=1/2$ giving $t_*=4D-1$, and beyond (6) the normalized ratio is $<n^{-(\ell-3/2)}$. For tolerance $\xi>0$ add $n>\xi^{-1/(\ell-3/2)}$. The lower assertion (ii) is unbounded and has no abc cutoff.
* For #367(i) length $h\ge2$ take $k=h-1$ in (6), or $k=h$ to match the archive's larger block. The function $\max(0,\log(\prod B_2)/\log n-2)$ for $n\ge2$ has modulus given by (6) for tolerance $\eta$. For length one use $B_2(n)\le n$. For the two-term higher-full limit with denominator $n^{1+\epsilon}$ take $k=1$ and $v=(1+\epsilon+r/(r-1))/2$ and add $n>\xi^{-1/(1+\epsilon-v)}$ for tolerance $\xi$. The negated big-O result uses the Pell construction, with no upper cutoff.

The bounds are explicit sufficient bounds, not the largest actual exceptions. A smaller tower parameter very often dominates the outside powers in the table. None of these numerical bounds is a practical enumeration.

