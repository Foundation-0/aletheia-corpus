# Two exact investigations of binomial sums and determinants

## Source corrections

The December 15 snapshot of `cartography/palomar_portal_state.json`, `frontier_portals.md` (5730–5738, 5769–5776) and `CONVERGENCE_WEAVES.md` (697, 831, 837) distinguish the geometric portal 655 from the arithmetic portal 659. The latter varies **only the upper binomial step**. Its 15-case counts lack full test coordinates. The tables below have their own denominators.

[Bala's statement](https://oeis.org/A363985) and [Wentao Li's pinned challenge](https://github.com/VictorLiwentao/fc-palomar-proofs/blob/2329f9d4bebb30be1bb59e40476a89b44d6e034c/FCPalomar/OeisA363985/Challenge.lean) distinguish two families. [Li's account](https://github.com/VictorLiwentao/fc-palomar-proofs/blob/2329f9d4bebb30be1bb59e40476a89b44d6e034c/FCPalomar/OeisA363985/README.md) describes the reflected sum and half-block method for the first, crediting Coster and Osburn–Sahu–Straub. See also [Osburn–Sahu](https://arxiv.org/abs/1201.6195).

Absence from a registry does not establish priority. [A363986](https://oeis.org/A363986), the case m = 2, already has a [Lean solution credited to DiscoCharlie](https://lefttosolve.com/p/oeis-a363986) dated November 28, 2026. Its [proof](https://github.com/lefttosolve2/open-math-agents/pull/34346) uses a different sum with factors $\binom nj\binom{2n}{n+j}\binom{2n+2j}{2j}$. I inspected the source without rerunning that project. The other Bala repository in the snapshot concerns [A357508](https://github.com/Govindest/bala-supercongruence).

The geometric definitions are those of [Tarłowski's pinned challenge](https://github.com/tomasztarlowski/atiyah-sutcliffe-counterexamples/blob/6240556d8c00507a36dcc2083ce8a2d22ca21701/Challenge.lean). The local open-status designation at three points is misleading. [Svrtan, 2014, slides 7–8](https://www.mat.univie.ac.at/~slc/s/s73vortrag/svrtan.pdf#page=7) already states the hyperbolic inequality and factorization.

## B. Classification

Use $\binom{x}{k}=x(x-1)\cdots(x-k+1)/k!$ including at negative integers. Write $C_j=\binom{2j}{j}$. Separate the arguments before setting $M=mN$.

$$
 B_s(N,M;c)=\sum_{k=0}^{N}c^{N-k}\binom Nk\binom{M+sk}{sk}\binom{2k}{k},
 \qquad v_{m,s}(N;c)=B_s(N,mN;c).
$$

Thus $u_m(N)=\sum_k(-4)^{N-k}\binom Nk\binom{mN+k}{k}\binom{2k}{k}$ and
$v_m(N)=\sum_k(-4)^{N-k}\binom Nk\binom{mN+2k}{2k}\binom{2k}{k}$.

**Theorem B (written proof, exact, global).** For fixed integer $s\ge1$ and rational $c$, the following holds for all $m\in\mathbb Z$, primes $p\ge5$ and $n,r\ge1$ if and only if $c=0$ or $(c=-4\text{ and }s\in\{1,2\})$.

$$
 \Delta=v_{m,s}(np^r;c)-v_{m,s}(np^{r-1};c)\equiv0\pmod {p^{3r}}.
$$

Congruence means $\nu_p(\Delta)\ge3r$. Take $0^0=1$. At $s=2$ this includes [A363986](https://oeis.org/A363986), [A363988](https://oeis.org/A363988) and [A363990](https://oeis.org/A363990). Sufficiency actually holds for independent multiples $N>0,M$ of $p^r$ compared to $N/p,M/p$. The classification requires uniformity in all m, n, p and r.

### 1. Why the square root matters

Put $S=1+4z$. Summing first over $N\ge k$, then $M\ge0$, and using $\sum C_j t^j=(1-4t)^{-1/2}$ gives

$$
 \sum_{N,M\ge0} B_s(N,M;-4)z^Ny^M
 =\frac{1}{S(1-y)}\left(1-\frac{4z}{S(1-y)^s}\right)^{-1/2}.
$$

For $s=1$ this is $[S(1-y)(1-yS)]^{-1/2}$. For $s=2$ it is
$[S\{S(1-y)^2-4z\}]^{-1/2}$. The decisive identity is

$$
 S(1-y)^2-4z=(1-yS)^2-4zSy^2.
$$

Expand about $1-yS$ on the right. The jth term is $C_j S^{-1/2}(zS)^j y^{2j}(1-yS)^{-2j-1}$. Extracting $y^M$ gives $C_j\binom M{2j}z^j S^{M-j-1/2}$. Thus with $l=N-j$ the two reflected summands are

$$
 U_j=(-1)^l\binom Mj C_j C_l,\qquad
 T_j=\binom M{2j}C_j\,4^l\binom{M-j-1/2}{l}.
$$

Their sums over $0\le j\le N$ are respectively $B_1$ and $B_2$ at $-4$. For U sum the proposed expression over M using $\sum_{M\ge0}\binom Mj y^M=y^j/(1-y)^{j+1}$ to recover the generating function. Fixed-N polynomiality in M extends both identities to all integers. The half-integer factor including $4^l$ is integral by convolution of $S^{M-j}$ with $S^{-1/2}$. Equivalently one can apply Euler's transformation to the inner hypergeometric series with parameters $((M+1)/2,(M+2)/2;1)$ at $4z/S$.

### 2. Why a single binomial is enough

It suffices to take $M=-L$ with L a **positive** multiple of $p^r$. For fixed N, the difference at $M=p^r b$ is a rational polynomial in b. Approximate any integer b by negative integers $b-p^d$ as $d\to\infty$ and use continuity and closedness of $p^{3r}\mathbb Z_p$.

Let $A_j$ stand for U or T, $t=\min(r,\nu_p(j))$ with $\nu_p(0)=\infty$. Then

$$
 \nu_p(A_j)\ge 2(r-t),\qquad W_j=j^2 A_j\in p^{2r}\mathbb Z_p.
$$

The single $\binom M{sj}$ supplies $r-t$ by pulling out $M/(sj)$ for $j>0$. For each $q=p^a$, $t<a\le r$, the residue $b=j\bmod q$ is nonzero. $C_j$ supplies a carry if $b>q/2$. If $b<q/2$ the carry comes from $C_l$ in U. In T use

$$
 4^l\binom{-L-j-1/2}{l}
 =(-1)^l\frac{2^l}{l!}\prod_{i=j+1}^{N}(2i-1+2L).
$$

Each level q supplies at least $\lfloor l/q\rfloor$ factors. For $a\le r$ the marked residue is $(q+1)/2$ and the partial block of indices $b+1,\ldots,q$ supplies an extra factor precisely for $0<b<q/2$. This proves the bound.

### 3. Why the unit indices supply the third power

For $j\ge2$ direct division gives

$$
 \frac{W_j}{W_{j-1}}=
 \left(1+\frac{L/s}{j-1}\right)
 \left(1-\frac{N}{j-1}\right)
 \begin{cases}
 (2j-1)/(2j-1-2N)&s=1,\\
 (2j-1+L)/(2j-1+2L)&s=2.
 \end{cases}
$$

At level $1\le a\le r$ split each block modulo $q=p^a$ into open halves $(bq,bq+q/2)$ and $(bq+q/2,(b+1)q)$. For consecutive integers in one half, neither $j-1$ nor $2j-1$ is divisible by q. The ratio is $1\bmod p^{r-a+1}$, so $W_j$ is constant modulo $p^{3r-a+1}$ there. This comparison includes intervening nonunits.

On the units of each half the sum of $j^{-2}$ is zero modulo q. For all units multiply indices by 2, a permutation, and cancel 3. The two halves give equal sums by negation, and 2 is invertible. The partitions on unit indices nest because p is odd. Replace W by a representative value on each level-r half. Each coarse sum vanishes modulo $p^{2r+r}$. In refining from level $a+1$ to a, the change of representative lies in $p^{3r-a}$ and multiplies a sum in $p^a$. At level 1 the pointwise error already lies in $p^{3r}$. Therefore

$$
 \sum_{p\nmid j} A_j=\sum_{p\nmid j} W_j j^{-2}\equiv0\pmod{p^{3r}}.
$$

### 4. Why scaled terms match even at low valuation

Use the classical [Jacobsthal ratio congruence](https://mathoverflow.net/questions/26137/binomial-supercongruences-is-there-any-reason-for-them/26147) in its relative form. For nonnegative multiples a,b of p,

$$
 J(a,b)=\binom{a+b}a\big/\binom{(a+b)/p}{a/p}
 \equiv 1\pmod {p^{\nu_p(ab(a+b))}}.
$$

Take $J=1$ for a zero argument. Put $R(x)=J(x,x)$. For $p\mid j$ use the exact rearrangements

$$
 U_j=(-1)^N\frac{L}{L+j}\binom{L+j}j C_j C_{N-j},
$$
$$
 T_j=(-1)^{N-j}\frac{L}{L+2j}\binom{L+2j}{2j}
 \frac{C_j C_{N+L}}{C_{j+L}}\binom{N+L}{N-j}.
$$

The second follows by splitting the odd product into factorials. Signs and rational prefactors agree under division by p. In the ratio of large to small summands the noncentral binomials give $J(L,sj)$ and, for T, $J(N-j,j+L)$. Each has precision at least $r+2t$ because one of the three arguments including their sum is divisible by $p^r$ and all are divisible by $p^t$.

The central factors need **joint** cancellation. The factorial identity

$$
 R(x+y)=R(x)R(y)\frac{J(2x,2y)}{J(x,y)^2}
$$

makes $R(j)R(N-j)\equiv R(N)\equiv1$ for U and $R(j)R(N+L)/R(j+L)\equiv R(N+L)/R(L)\equiv1$ for T, all modulo $p^{r+2t}$. The lower bound $2(r-t)$ on the summand now gives the termwise difference in $p^{3r}$. Combining with the units proves the tower, including $j=0,N$. For $c=0$ only the endpoint survives. First use $M\ge0$, so that $B_s=C_N\binom{M+sN}{sN}$ has scaling ratio $R(N)J(M,sN)$ of precision at least $3r$ for **every** s. Extend to negative $M=p^r b$ by replacing b by $b+p^d$ and passing to the limit. This also proves the endpoint comparison used below for signed m.

### 5. Why no nontrivial rational deformation works

Take $n=r=1$ and subtract the $m=0$ difference, writing the result as $E_m(c)$. For $c\in\mathbb Z_p$ the exact first possible digit is

$$
 \frac{E_m(c)}p\equiv
 \sum_{k=1}^{h}\frac{(-1)^{k-1}}k c^{p-k} C_k
 \left[\binom{m+q_k}{q_k}-1\right]\pmod p,
 \qquad h=(p-1)/2,\quad q_k=\lfloor sk/p\rfloor .
$$

Indeed the endpoint $k=p$ cancels modulo $p^3$ by Jacobsthal, $\binom pk/p\equiv(-1)^{k-1}/k$, and $C_k$ kills the upper half. For the remaining binomial extract $X^{sk}$ from $(1+X)^{mp+sk}$ modulo p using $(1+X)^p=1+X^p$ in the residue ring. This covers negative m by formal expansion. At $c=-4$, $m=0$ gives $(-1)^N C_N$, so the same formula is the digit of $\Delta$ itself, with multiplier $4C_k/(k4^k)$.

For $s=1,2$ all floors vanish. At $p=5$, $s=3,4$ the digit is $2c^3m$, hence $2m$ at $-4$. It is linear and nonzero for a unit base, of least possible positive degree after subtraction. For $s\ge5$ choose a prime $s/2<p\le s$ by Bertrand (use 5 for $5\le s\le9$). The $q_k$ strictly increase and $q_h<p$. For a unit c the polynomial has nonzero leading coefficient $(-1)^{h-1} c^{p-h} C_h/(h\,q_h!)$ of degree $q_h$, so some m breaks the tower.

We still need to exclude nonunits. For $m=0$ put $A_N(c)=\sum_k\binom Nk C_k c^{N-k}$. If $\nu_p(c)<0$, the monic term in $A_p(c)-A_1(c)$ alone has least valuation. Around either $b=0$ or $b=-4$ we have

$$
 A_N(b+d)=\sum_{j=0}^N\binom Nj d^j A_{N-j}(b),\qquad A_i(b)=(\pm1)^i C_i.
$$

If $0<e=\nu_p(d)<\infty$ and $N=p^a$, the term $j=1$ has valuation $2a+e$ by the a carries in doubling $p^a-1$. For $j\ge2$ the valuation is at least
$2a+je-\nu_p(j)-\lfloor\log_p(2j)\rfloor$ by counting carries for $2j<p^i\le p^a$. This strictly exceeds $2a+e$ since $\nu_p(j)+\lfloor\log_p(2j)\rfloor<j-1$ (check $2,3,4$ directly, then $2\lfloor\log_5(2j)\rfloor<j-1$ for $j\ge5$). Thus at $r=e$ the difference of the two perturbations has valuation $2(r-1)+e<3r$, whereas the unperturbed difference vanishes modulo $p^{3r}$. Any nonzero admissible c is therefore a unit at the chosen prime.

Finally for $s=1,2$ take $p=5,m=1$. Direct expansion gives respectively
$E_1(c)/25\equiv 2c^4+3c^3$ and $3c^4+3c^2+4c\pmod5$. Both have only the unit root 1, i.e. $-4\bmod5$. Apply the perturbation argument at $b=-4$ to force exact equality. This proves the classification. In particular there is **no nonzero 5-adic rescue for step 3**. The proposed $-27/4$ gives $158102485/1024\equiv15\pmod{125}$ at $m=n=r=1$. Replacing $C_k$ by $\binom{3k}k$ gives $223801845/1024\equiv30$ there. The classification applies only to the fixed central factor.

### What the mismatch teaches

The first digit detects a change of base-p digit in the upper binomial before the central carry cutoff. The quadratic identity separately explains the extra two powers when that digit vanishes. No Galois or monodromy assertion is needed. A first-digit zero alone does not imply the tower. The grid contains cases of valuation 2 at r = 1. The exponent is sharp uniformly for the sibling since $\Delta=2250=18\cdot125$ at $p=5,m=n=r=1$.


### B.6. Adversarial audit and repairs (Law 3)

**Verdict.** The classification survives two corrections, incorporated above. The original step-2 weight ratio was false. At $N=L=5,\ s=j=2$ it gave $-42/13$ in place of $-112/13$. The old $c=0$ reference to $L/(L+sN)$ also used the wrong upper index. That prefactor applies to $\binom{-L}{sN}$, whereas the endpoint contains $\binom{-L+sN}{sN}$, which can even vanish. Section B.4 now proves this case on the nonnegative side first. The grid's aggregate pass count did not test either derivation.

**Reflection.** All series are formal over $\mathbb Q$, with inverse square roots of constant term 1. For fixed k the two sums contribute $z^k/S^{k+1}$ and $(1-y)^{-sk-1}$. Both sides of the quadratic identity expand to $1-2Sy+Sy^2$ since $S-4z=1$. Extracting the $j$th term gives $S^{j-1/2}S^{M-2j}=S^{M-j-1/2}$. For U the convolution instead gives $S^{-1/2}(1-y)^{-1}(1-4zy/(1-y))^{-1/2}$. These justify both extractions including $j=0,N$. A finite alternative to both continuity arguments is to clear the fixed polynomial's denominators by D. Changing b by $\pm p^d$ changes the cleared value by a multiple of $p^d$. Take $d\ge3r+\nu_p(D)$ large enough to reach the required sign.

**Weights.** For U the successive factors before multiplying by $j^2/(j-1)^2$ are
$$
 -\frac{L+j-1}{j},\quad \frac{2(2j-1)}j,\quad
 -\frac{N-j+1}{2(2N-2j+1)}.
$$
For T they are
$$
 \frac{(L+2j-2)(L+2j-1)}{2j(2j-1)},\quad
 \frac{2(2j-1)}j,\quad -\frac{N-j+1}{2(2j-1+2L)} .
$$
In particular the numerator $L+2j-1$ stays. No factor vanishes on the negative-M branch. When $j-1,j$ lie in one open half, a multiple of q at $2j-1$ would put their midpoint on a cut. Thus each perturbed denominator still has valuation at most $a-1$ and each correction is divisible by $p^{r-a+1}$. At $j=1$ no division by $W_0$ occurs. For the carry estimate the partial block has length $q-b$ when $b>0$, and no partial block occurs for $b=0$. Even above level r a complete block contains one marked residue since 2 is invertible. The case $j=0$ uses integrality and $W_0=0$.

**Half-block and relative precision.** In $\mathbb Z/q$ the full unit sum satisfies $4S_2=S_2$ by doubling. Negation identifies the halves, so $3S_2=0$ and $2S_{\rm half}=S_2$ suffice for every $p\ge5$. Full blocks fit since $q\mid N$. On units the half index is $\lfloor 2j/q\rfloor$, whose quotient by p is exactly the parent index. Hence the parent precision $3r-(a+1)+1$ used in refinement is sufficient even when $p\mid n$.

Here is a finite proof of the relative Jacobsthal estimate, so this dependency need not be postulated in Lean. For positive arguments interchange them so $d=\nu_p(b)\le\nu_p(a)$. Cancelling multiples of p and pairing $i,b-i$ gives
$$
 J(a,b)=\prod_{\substack{0<i<b\\p\nmid i}}(1+a/i)
 =\prod_{\substack{0<i<b/2\\p\nmid i}}
 \left(1+\frac{a(a+b)}{i(b-i)}\right).
$$
A midpoint, if integral, is a nonunit. Twice the sum of the paired reciprocal denominators equals the full sum, congruent to $-\sum_{p\nmid i,\ 0<i<b} i^{-2}=0\bmod p^d$ by complete blocks. If $f=\nu_p(a(a+b))$, the linear term has valuation at least $f+d$ and all higher terms at least $2f\ge f+d$. Zero arguments give ratio 1 directly.

For T the odd product equals $(-1)^l C_{N+L}\binom{N+L}l/C_{j+L}$ by $(2k-1)!!=(2k)!/(2^k k!)$. In the central identity use
$C_{x+y}/(C_x C_y)=\binom{2x+2y}{2x}/\binom{x+y}x^2$ at both scales. For U take $(x,y)=(j,N-j)$, for T take $(j,L)$. The high-valuation entry is respectively the sum or the second argument, unchanged by doubling. All remaining entries have valuation at least t. Thus both J corrections have precision $r+2t$, and $R(N),R(N+L),R(L)$ have precision $3r$. All ratios inverted are units. This matters because $R(j)$ alone can give only $3t$. For large term A and ratio J′, write the difference as $A(1-1/J')$. The prefactors cancel exactly even when individually nonunits. At $j=0,N$ use $t=r$ and the zero-argument convention.

**Necessity and rigidity.** The endpoint comparison uses $c^0=1$ and includes the small $k=1$ endpoint. The $k=0$ terms disappear after subtracting $m=0$. Writing $sk=pq_k+d_k$ with $0\le d_k<p$, the residue series is $(1+X^p)^{m+q_k}(1+X)^{d_k}$ and only the top residual coefficient contributes. At $p=5$ the two exact coefficient vectors of $E_1$ in descending powers $c^4,\ldots,1$ are
$$
 (50,1200,11000,43750,63250),\qquad
 (200,7500,92200,450100,756500).
$$
After division by 25 their values at $0,1,2,3,4$ modulo 5 are $(0,0,1,3,4)$ and $(0,0,3,2,2)$. For steps 3 and 4 only $k=2$ survives in the first digit, giving $-6/2\equiv2$. For $s\ge5$ use the **selected prime**, which need not be 5. Bertrand at $\lfloor s/2\rfloor$ suffices for $s\ge10$. Then $1\le q_1<\cdots<q_h<2h=p-1$ and $2h<p$ makes $C_h$ a unit. A nonzero polynomial of degree below p cannot vanish on all residues. No conclusion for each individual m or each fixed prime follows.

At $m=0$ the shift formula follows by expanding $(b+d)^{N-k}$ and choosing j positions first. The unperturbed values are $C_N$ and $(-1)^N C_N$ independently of s, so odd p and $R(N)$ suffice even for $s\ge3$. For $N=p^a$,
$\nu_p\binom Nj=a-\nu_p(j)$ since $\binom{N-1}{j-1}$ is a unit (each $(N-i)/i$ is a unit for $0<i<N$). For $p^i>2j,\ i\le a$, the residue $p^i-j$ of $N-j$ carries on doubling. At $j=1$ there are exactly a carries, including zero for $a=0$. For $j=2,3,4$ the two logarithmic losses together are at most $0,1,1$. For $j\ge5$ put $k=\lfloor\log_5(2j)\rfloor$. If $k=1$, $2<j-1$ and for $k\ge2$, $2k+1<5^k/2\le j$ by induction. This covers $j=N$ too. Consequently the higher perturbation has valuation $3e$ and the lower $3e-2$ at $r=e$, including $e=1$. Equality $d=0$ needs no perturbation. For negative valuation the unique monic leading term has valuation $p\nu_p(c)$. Thus the nonunit test is valid at every selected prime, and the unit test around $-4$ at 5 finishes steps 1 and 2.

### B.7. Lean dependency graph

A complete Lean 4.36.0 proof appears feasible. This is a proposed acyclic implementation with Mathlib v4.36.0. **The full theorem has not been formalized.** The inspected `math0` checkout at `65c2d75` pins its main `lean/` package to v4.33.1 for both Lean and Mathlib. Use a separate pinned package or port to that pin before integration. The current Pure-Init files require neither package. Mathlib feasibility does not imply an empty axiom list for a future proof.

| Proposed node | Direct predecessors and obligation |
|---|---|
| D | Rational falling binomial, integer values at signed tops, finite sums, $p$-integrality and congruence as zero or valuation at least k. Prove sum, product, inversion of units and denominator clearing. |
| F | D → factorial quotients, central carry count from floor sums, odd product count, binomial shift. |
| G | D, F → negative-binomial series, central series by coefficient recurrence, square-root uniqueness, `gauge`, U/T extraction, polynomial extension. |
| H | D → unit permutation, two half sums, nested partition and finite telescoping. |
| J | D, F, H → paired unit product, relative Jacobsthal, central identity, endpoint theorem for all s. |
| W | F, G → negative-M reflected valuation and both corrected recurrences. |
| U | H, W → unit-index cancellation by refinement. |
| T | J, W → scaled-index matching including both endpoints. |
| S | D, G, U, T, J → split the sum, reindex the multiples, transfer M by denominator clearing, specialize $M=mN$. |
| P | D, F, G, J → $m=0$ values, valuation of perturbation, nonunit exclusion and rigidity near $-4$. |
| O | D, F, J → first digit by Frobenius, explicit mod-125 polynomials, Bertrand and finite-field root bound. |
| Iff | S, P, O → classify rational bases with all stated quantifiers. |

A Pure-Init development would also need to build the finite-sum, valuation, polynomial and prime-existence infrastructure or replace it by equivalent elementary proofs. No external Jacobsthal axiom is required.

## A. Hyperbolic Atiyah–Sutcliffe at four coplanar points

**Theorem A (exact computer-assisted proof).** For four pairwise distinct **finite** points in a totally geodesic $\mathbb H^2\subset\mathbb H^3$, including every convex, strictly interior and collinear case, the normalized determinant is real and
$$
 D_4^2\ \ge\ \prod_{i=1}^4 D_3(q_{\widehat i})\ \ge\ 1,\qquad D_4\ge1 .
$$
Both inequalities in the chain are strict unless all four lie on one geodesic, when $D_4=1$. Thus C3, C2 and C1 hold on this whole domain. Every triple in $\mathbb H^3$ is planar and satisfies $D_3\ge1$ with equality precisely on one geodesic. The proof gives **no general C3 or C2 result for noncoplanar quadruples**. The polynomial computations are finite identities and sign checks valid for real coordinates. Their verification is external to Lean.

### A.1. Normalization and the gap

Use the [pinned definitions of Klein points, endpoints and conjectures](https://github.com/tomasztarlowski/atiyah-sutcliffe-counterexamples/blob/6240556d8c00507a36dcc2083ce8a2d22ca21701/Challenge.lean#L116-L164). For $a,b$ in the open unit ball, let $v=b-a,\ t=v\cdot v,\ h=a\cdot v$. The oriented endpoints are
$$
 a-\frac ht v\ \pm\ \frac{\sqrt{h^2+t(1-a\cdot a)}}{t}v
$$
with plus toward b. At $(x,y,z)$ use lift $(1+z,x+iy)$ or $(x-iy,1-z)$ in a nonsingular chart. Write $\psi_{ij}=(a_{ij},b_{ij})$ for the lift at the endpoint toward j from i. On an ordered subset S let
$$
 N_S=\det\left([T^k]\prod_{j\in S\setminus\{i\}}(a_{ij}+b_{ij}T)\right)_{i\in S,\,0\le k<|S|},
\quad E_S=\prod_{i<j\in S}\det(\psi_{ij},\psi_{ji}),\quad D_S=N_S/E_S .
$$
Opposite endpoints are distinct, so the denominator never vanishes. Rescaling one lift cancels. A common $g\in{\rm GL}_2$ multiplies both determinants by $(\det g)^{\binom{|S|}2}$, by the determinant of the symmetric power (check diagonal matrices and elementary shears). Reordering points changes both signs together. Thus one may straighten the ideal circle of any plane by a Möbius transformation and use real lifts $(1,u)$ or $(0,1)$ at infinity. Reflection conjugates the determinant, harmless here. In upper half-plane coordinates $(x,h_0)$ write $t=x^2+h_0^2$. The Klein chart $(2x/(t+1),0,(t-1)/(t+1))$ gives the reciprocal boundary slope, equivalent by swapping the two lift coordinates. A geodesic with endpoints $u,v$ has equation $t=(u+v)x-uv$.

C1 means nonzero determinant, equivalently row independence. C2 means $|D_n|\ge1$. C3 means $|D_n|^{n-2}\ge\prod_i|D_{n-1}(q_{\widehat i})|$. Here $D_2=1$. Each edge occurs in two of the four triples and the same lifts are used throughout. Once $D_3\ge1$ is established, C3 for a planar quadruple is exactly
$$
 F=N_{1234}^2-N_{123}N_{124}N_{134}N_{234}\ge0,
 \qquad D_4^2-\prod_i D_{\widehat i}=F/E_{1234}^2.
$$
The numerical verifier instead encloses $|D_n|^{2(n-2)}-\prod_i |D_{\widehat i}|^2$, with the same sign. Nonvanishing and continuity on the connected space of distinct ordered points in a plane fix $D_4$'s sign by a collinear example. One can move points individually along paths avoiding finitely many others, using temporary distinct positions.

### A.2. Axis reduction and equality

For k points on the vertical axis ordered by increasing height and a point on the right, let $u_i,-v_i$ be the ideal endpoints toward and away from the last point. Then $u_i v_i$ is the squared axis height and $u_i-v_i=(t_{\rm last}-u_iv_i)/x_{\rm last}$. As the height increases, $u_i$ decreases strictly and $v_i$ increases strictly (the positive root satisfies $u_i>x_{\rm last}$ and $u_i=x_{\rm last}+h_{\rm last}^2/(x_{\rm last}+v_i)$). The axis rows are $T^{k-i}(1+u_iT)$, the last row is $\prod_i(1-v_iT)$. Expansion along the last row gives
$$
 D_{k+1}=\frac{\sum_{j=0}^k (u_1\cdots u_j)e_{k-j}(v_1,\ldots,v_k)}
 {\prod_i(u_i+v_i)} .
$$
Indeed reversing the k rows gives a bidiagonal array. Deleting column $k-j$ leaves a triangular product of the first j upper endpoints, with cofactor and last-row signs combining to the common denominator sign after row reversal. Each numerator prefix dominates any same-size subset product appearing with the complementary v factors in the denominator. Thus C2 and C1 hold for this family for all k, strictly in C2 for $k\ge2$. With all points on the axis the rows are monomials in reverse order and $D=1$.

For $k=2$, $u_1=b+d,u_2=b,v_1=i,v_2=j$, the cleared gap is $id>0$. This proves the triple assertion. For $k=3$ put $u=(a+b+c,b+c,c)$ and $v=(d,d+e,d+e+f)$ with all six variables positive. Write $P_I$ for the numerator of the formula restricted to axis indices I. The axis-only face has determinant 1. Cancelling denominators leaves $P_{123}^2-P_{12}P_{13}P_{23}$. `verify_boundary.py` expands this degree-six polynomial to **176 terms, coefficients 1 through 36** (minimum and maximum respectively). This proves strictness with exactly three collinear points. The earlier exploratory file named `planar.py` was absent in this snapshot. The retained `verify_boundary.py` supplies this computation.

### A.3. Convex quadruples and a failed extension

Label a convex quadrilateral cyclically. For each positively oriented triple $i,j,k$ the cyclic order of its six oriented endpoints is
$$
 ji,\ ki,\ kj,\ ij,\ ik,\ jk .
$$
In the Klein disk these are extensions of the three straight sides. No two such endpoints can meet without collinearity, since their lines already intersect at a vertex. The order follows by checking an equilateral triangle and continuously deforming any oriented triangle to it (shrink first, translate to the center and use an orientation-preserving linear deformation at small scale). Choose the circle orientation consistently. For convex labels all four increasing triples have the same sign. For 4 inside 123, reverse only 134.

`verify_convex_c3.py` fixes 21 first and inserts unused symbols, retaining a prefix exactly when each restricted cyclic sublist has at most one descent in its prescribed cycle. This is necessary for every completion and sufficient at full length. The result is 16 convex orders and one interior order for distinct endpoints. Set 21 at infinity, the next endpoint at zero and each subsequent coordinate equal to the cumulative sum of successive gaps $g_1,\ldots,g_{10}$. Use the determinant above. The code stores exponent vector e at $\sum_i e_i16^{i-1}$. Each finite lift occurs at most twice in F, so the total degree is at most 22. **For the packing bound one needs a sharper argument**. Each determinant term has total T-degree $\binom n2$ across its columns, and the infinity lift consumes one degree in every nonzero term containing it. Thus F has gap degree 10, safely below 16. All intermediate products of selected columns obey the same degree limit (at most 12 before accounting for infinity).

The 16 gap supports range from 36,937 to 56,307, all minima 1, no negative coefficient. The full order-by-order results are in `verification/convex.1.log`. To include ideal ties, only disjoint edges can share an endpoint and only opposite sides can do so, since diagonals intersect. Each opposite pair shares at most one endpoint. Choose a cyclic relabeling with 21 untied (at most two ties among the four backward side endpoints, each with a forward endpoint). Break remaining ties arbitrarily. No triple constraint sees a tie. Specialize every finite gap between disjoint edges to zero and all others to one. `verify_boundary.py` gives **346680** for eight orders and **838296** for eight. Thus at least one positive monomial survives even this simultaneous specialization. It stays positive at the actual coordinates.

**Negative control.** For the free interior order
`21 41 31 34 32 42 12 14 13 43 23 24` the 43,924 coefficients include 7,672 negative ones, minimum **−1662**, maximum 11,830. This falsifies coefficientwise positivity in those free gaps. It gives neither a negative evaluation nor a geometric counterexample. The missing constraints are the incidences of the geodesics.

### A.4. Interior chart and exact angle bound

Let 4 lie strictly inside triangle 123. Its three consecutive angles are in $(0,\pi)$ and sum to $2\pi$, since the three tangent rays are in no closed half-plane. Relabel so
$$
 \gamma=\angle243\ \ge\ \alpha=\angle142\ \ge\ \beta=\angle143 .
$$
Straighten 41 upward to infinity, put 14 at zero, reflect if necessary so 2 is left of the axis, and scale to put 42 at $-1$. Write $(x_i,t_i)$ for the upper half-plane coordinates of A.1. Set $t_4=B$, $t_1=HB$ with $H>1$. The opposite endpoint 24 is B. Write $43=L>0$ and $34=-A$, so $B=AL$. Here and below a two-digit symbol denotes an oriented endpoint.

At height $\sqrt B$ the angle from the upward vertical to a ray ending at a finite nonzero u has half-angle tangent $\sqrt B/|u|$, by the disk map $z\mapsto(z-i\sqrt B)/(z+i\sqrt B)$. Hence
$$
 L=\frac{\tan(\alpha/2)}{\tan(\beta/2)}\ge1,\qquad
 A=\tan(\alpha/2)\tan(\beta/2)>1 .
$$
The last strict inequality follows from $\alpha+\beta>\pi$. Since $2\alpha+\beta\le2\pi$ and $\beta\le2\pi/3$,
$$
 A\le\cot(\beta/4)\tan(\beta/2)=1+\sec(\beta/2)\le3.
$$
Thus **$0<A-1\le2$**, sharply, with upper equality for three equal angles. The largest-angle labeling matters. The lower bound $\gamma\ge120^\circ$ alone would not justify both comparisons.

The complete endpoint table uses lift $(1,u)$ except as indicated.

| Pair $ij$ | $ij$ | $ji$ |
|---|---|---|
| 14 | $0$ | $\infty$ |
| 24 | $B$ | $-1$ |
| 34 | $-A$ | $L$ |
| 12 | $-1/V$ with lift $(V,-1)$ | $HBV$ |
| 13 | $L/U$ with lift $(U,L)$ | $-HAU$ |
| 23 | $Y$ | $-X$ |

To see that $U,V>1$, compare the two lines in the $(x,t)$ chart through 2 with intercepts $HB>B$. Since $x_2<0$, the slope of 12 is larger than that of 42. If $12=-v$, this says $HB/v-v>B-1$. More precisely the two lines intersect at an interior point, where both satisfy $t>x^2$. At $x=0$ the first line is above the second, and at $x=-1<x_2$ it is below $x^2=1$. Thus $-1<12<0$. On the right, $0<x_3<L$ similarly gives $0<13<L$. The line 23 crosses $x=0$ above the boundary, so $X,Y>0$. These arguments use no extra ordering of disjoint endpoints.

Define the following polynomials, with D here a slope numerator.
$$
\begin{aligned}
 P&=U(HBV^2-1-(B-1)V),&
 R&=V(HAU^2-L-(A-L)U),\\
 W&=P+R,& K&=(A-1)(L+1),\\
 D&=KP-(B-1)W,& Z&=B\{W-UV(H-1)K\}.
\end{aligned}
$$
For instance $P/U=BV(HV-1)+(V-1)$ and $R/V=AU(HU-1)+L(U-1)$, both positive. Intersect the two lines at each vertex using A.1. With $C=BUV(H-1)$ this gives
$$
 x_2=-C/P,\quad t_2=B+(B-1)x_2,\qquad
 x_3=C/R,\quad t_3=B+(L-A)x_3 .
$$
The line through these two points has slope $[(L-A)P+(B-1)R]/W$ and intercept $B-CK/W$. Comparing with $t=(Y-X)x+XY$ yields the exact concurrence relations
$$
 X-Y=D/W,\qquad XY=Z/W .
$$

As a rational cross-check take $A=H=2,\ U=V=L=3$. In $(x,t)$ coordinates the four points are
$(0,12),(-9/46,231/46),(1/2,13/2),(0,6)$, giving $X=3/2,\ Y=29/8$. Both the Klein calculation and the endpoint table give $D_4=455211/406679$. The squared C3 gap is $473438367782266001832/2104086721490944718437$.

### A.5. The 2,019,607-term lower bound

The following recurrence specifies **every coefficient** without a multi-million-line listing. Use variables $(a,h,u,v,\lambda)=(A-1,H-1,U-1,V-1,L-1)$ and the lifts in A.4. Form F by A.1, of bidegree at most $(2,2)$ in X,Y. In $W^2 F$ substitute $X=Y+D/W$ and reduce using $WY^2=Z-DY$. Equivalently the entries of this matrix are the replacements for $W^2X^iY^j$ in increasing row i and column j from 0 to 2.
$$
 \begin{pmatrix}
 W^2&W^2Y&WZ-WDY\\
 WD+W^2Y&WZ&WZY\\
 D^2+WZ+WDY&ZD+WZY&Z^2
 \end{pmatrix}.
$$
Collect $W^2 F=h_0+h_1Y$. `verify_interior_c3.py` reports 58,283 terms before reduction and 53,313 in $h_1$, minimum coefficient 1, multidegree $(10,6,8,8,10)$. It checks coefficient positivity on the supports of W and Z too. The polynomial used to decide the sign is
$$
 Q=h_1(Zh_1+Dh_0)-h_0(Wh_0)
   =W(h_1Y+h_0)(h_1X-h_0).
$$
This is a lower-bound calculation for Q, **not** coefficientwise positivity of F. If $h_0\ge0$ the slope suffices once $h_1>0$. If $h_0<0$, the second factor is positive and $Q>0$ forces the first factor positive. A nonnegative slope suffices in the latter case. In fact $h_1\ge0$ and $Q>0$ imply $h_1>0$, since at zero slope $Q=-Wh_0^2\le0$.

Write $Q=\sum_{k=0}^{25}\sum_\eta q_{k,\eta}a^k(h,u,v,\lambda)^\eta$. For each $\eta$ independently define
$$
 b_{26,\eta}=0,\qquad b_{k,\eta}=q_{k,\eta}+2\min(0,b_{k+1,\eta})\quad(k=25,\ldots,0).
$$
The exact lower polynomial is
$$
 Q_{\rm low}=\sum_\eta (h,u,v,\lambda)^\eta
 \left(b_{0,\eta}+\sum_{k=1}^{25}\max(0,b_{k,\eta})a^k\right).
$$
For $c<0$ and $0\le a\le2$, $ca^k\ge2ca^{k-1}$ for $k\ge1$. This proves $Q\ge Q_{\rm low}$ by descending induction. The verified counts in `verification/product.log` are

| Polynomial | Nonzero terms | Negative | Positive independent of $\lambda$ |
|---|---:|---:|---:|
| Q | 2,036,114 | 16,295 | uncounted |
| $Q_{\rm low}$ | **2,019,607** | **0** | **100,510** |

Since $a,h,u,v>0$ and $\lambda\ge0$, these last terms ensure strict positivity even when $L=1$. This proves $F>0$ for the entire interior case and completes Theorem A.

**Arithmetic integrity.** The Python generator uses unbounded integers and checks exponent sums below radix 64 before multiplication. The emitted factors are $h_1,Zh_1+Dh_0,-h_0,Wh_0$, in that order. `interior_product.cpp` verifies mixed-radix degree sums below $(26,16,20,20,26)$, input exhaustion and each factor's coefficient $\ell_1$ norm below $2^{50}$. Consequently the two products together have norm below $2^{101}$ even for partial accumulation. Each of 25 transfer levels at most doubles it, giving a bound below $2^{126}$ for signed 128-bit arithmetic. The final scan rejects any residual negative or missing $\lambda$-independent support. The checked sources are `verify_convex_c3.py`, `verify_interior_c3.py` and `interior_product.cpp`. The exploratory `conv.cpp`, `interior2.py` and `reduce.py` are unnecessary for replay.

### A.6. Point-charges comparison (Law 5)

There is a direct implementation bridge to [the Euclidean determinant verifier in Foundation-0/point-charges](https://github.com/Foundation-0/point-charges/blob/53f31fd5/studies/exact-formal-conjectures-krawczyk/atiyah.py). Its row factor $uT-v$ amounts to the fixed determinant-one change $(u,v)\mapsto(-v,u)$. Its choice of complex coordinate is conjugate to the lift in A.1 up to scale, preserving absolute values. For Euclidean directions an antipodal reverse lift $(-\bar v,\bar u)$ gives skew denominator 1 for unit lifts. A general Klein chord has **non-antipodal** endpoints. Reuse the coefficient convolution, exact complex determinant and deletion test, but compute both endpoints and divide by the actual skew product. A Euclidean unit-denominator shortcut would change the problem.

The **three-charge Hessian** has a different sign test. For positive charges on a nondegenerate triangle take $d_i=a_i-x,\ r_i=|d_i|,\ w_i=(q_i/r_i^3)/\sum_j q_j/r_j^3$. Balance is $x=\sum_i w_i a_i$. Conversely any strictly positive barycentric weights summing to one give balance with $q_i=w_i r_i^3$. For the in-plane Hessian of $\sum q_i/r_i$ divided by $\sum q_i/r_i^3$,
$$
 G=\sum_i w_i d_i d_i^\top/r_i^2,\quad
 \widetilde H=3G-I,\quad {\rm tr}\,G=1,\quad
 \det\widetilde H=9\det G-2=\frac{2P_{\min}}{(r_1r_2r_3)^2}.
$$
With $\mathcal A$ the triangle area and k complementary to $i,j$, Cauchy–Binet and $|\det(d_i,d_j)|=2\mathcal A w_k$ give
$$
 P_{\min}=\frac92\sum_{i<j} w_iw_j\det(d_i,d_j)^2r_k^2-\prod_i r_i^2
 =18\mathcal A^2 w_1w_2w_3\sum_i w_i r_i^2-\prod_i r_i^2 .
$$
For entries $a,b,b,c$ the determinant is $a(c-b^2/a)$ when $a\ne0$, and $-b^2$ when $a=0$. Both arguments clear a known denominator and control the sign of a remaining factor. But the Hessian has the subtractive trace term $-2$, and its sign varies. For sites $(0,0),(4,0),(1,3)$ the normalized determinants at weights $(1,1,14)/16$ and $(5,5,6)/16$ are $-114946/70325$ and $5014/27625$. The verifier checks all 105 positive sixteenth-grid weights, with 97 nonpositive and 8 positive. There is no sign-preserving identification with the nonnegative planar C3 gap on this domain, and no new equilibrium count follows.

### A.7. Prior art, scope and novelty (Law 4)

* **N0, known results and controls.** [Svrtan 2014, slides 7–8](https://www.mat.univie.ac.at/~slc/s/s73vortrag/svrtan.pdf#page=7) states the hyperbolic triple inequality, equality condition and factorization. His [four-point discussion on slide 5](https://www.mat.univie.ac.at/~slc/s/s73vortrag/svrtan.pdf#page=5) distinguishes the Euclidean theorem from work on a planar hyperbolic determinant formula. [Svrtan–Urbiha, Section 1.2](https://crocodays.grad.hr/proc_ccd2/svrtan_final.pdf) covers hyperbolic almost-collinear C2. [Malkoun](https://arxiv.org/abs/1909.00571) gives convex coplanar C2. [Lyu–Ma–Tan–Zhang](https://zenodo.org/records/23189211) address four-point C1, including the spatial case, and discuss a problem in an earlier proof. None of these weaker claims is counted here as a new theorem.
* [Tarłowski's Challenge.lean](https://github.com/tomasztarlowski/atiyah-sutcliffe-counterexamples/blob/6240556d8c00507a36dcc2083ce8a2d22ca21701/Challenge.lean) supplies statement templates, including an **existential** $D_3>1$ witness, C3 violations at five points both planar and spatial, hyperbolic C1/C2 failures at 26 and a symplectic rank-18 witness. These statements concern different quantifiers or sizes. The challenge file uses proof placeholders. Its omission of a four-point C3 theorem does not establish priority or open status. The independent tests here do not recheck that project's Lean proofs.
* **N0 for arithmetic precedents** includes Li's step 1, the recorded step-2 $m=2$ special case and standard binomial congruences cited above. **N1, exact implementation and derivation** covers the reproducible coefficient and valuation checks, corrected ratio tests and Pure-Init lemmas. The higher-dimensional and larger-size tests are exact or rigorously enclosed **samples only**.
* **N2 candidates, priority unestablished.** The specific planar four-point C3 certificate with interior incidence and angle reduction, and the uniform step-2 proof plus rational-base iff in B, are candidates for independent review. The search covered hyperbolic determinants, almost-collinear inequalities, binomial supercongruences and the cited formal projects. It does not establish worldwide novelty. No N2 priority claim or full formal settlement is made.

### A.8. Exact samples and controls

`verify_hyp_atiyah_sutcliffe.py` uses Gaussian rationals for square discriminants and outward dyadic intervals at 384 bits otherwise. Integer square-root bounds and signed floor/ceiling divisions enclose the arithmetic. Interval division requires a positive lower bound for the divisor, including pivot norms. Printed endpoint bounds are in units of $2^{-40}$. Rational axis samples use off-axis point $(1,1)$ in the upper half-plane, $v_i=i/3$, $u_i=1+1/(1+v_i)$ and heights $\sqrt{u_i v_i}$. The script checks the closed formula for $3\le n\le25$, with C3 checked at 3 and 4. The regular tetrahedron uses the four sign vectors of product 1 divided by 3. With $\epsilon=2^{-35}$ the near-ideal test uses $(1-\epsilon)(-e_1,e_1,e_2,e_3)$ and the thin test uses $(-3/4,0,0),(-1/4,\epsilon,0),(1/4,0,\epsilon),(3/4,\epsilon,-\epsilon)$. Their four-point squared C3 gaps exceed $2^{-4},2^{-104},2^{-71}$ respectively.

Additional seeded tests (363986) cover 50 spatial draws at each of $n=3,4$ and one at each of $5,\ldots,25$ with C3 only through 4. Centrally symmetric Euclidean tests cover ranks 1–17 on a rational circle and with spatial draws. The known five-point control uses Klein coordinates $(x,0,z)/2^{50}$ with
$$
 (x,z)=(1198773,-320821),(212773,-58745),(-55,3),(-56,4),(-697578,117714).
$$
The squared C3 gap lies in $[-8033363,-8033362]2^{-40}$ while C2 passes. For the 26-point `BASE` array the script uses $(tx,ty,z)/2^{40}$ and verifies opposite real-part signs at $t=8,10$. An interval containing zero in the imaginary part alone cannot prove exact reality or a zero. All five four-point deletions pass C2/C3 and all 52 size-25 deletions pass C2. No general result on sizes 5–25 or symplectic ranks 1–17 is inferred.

## Verification record and integration

* `bash verify_lean.sh` selects `leanprover/lean4:v4.36.0` (commit `611c117b`) and runs `LAKE_SERIAL=1 flock /tmp/lean_build.lock lean <file>.lean` for each Pure-Init file. Both returned 0 with zero warnings, zero `sorry` and no added axioms. The 14 Bala and 9 geometry `#print axioms` queries all print `does not depend on any axioms`. The separate tooling module `verification/CheckAxioms.lean` imports Lean and the two compiled modules, enumerates their theorem declarations and rejects nonempty `Lean.collectAxioms` results. `verification/axioms.log` records **40 literal `[]`** including private and generated theorems.
* `BalaSupercongruence.lean` proves the radicand identity, conditional branch uniqueness, block arithmetic and concrete reductions. `HypAtiyahSutcliffe.lean` proves natural-number gap, cancellation, order, transfer and conditional factor lemmas. Neither file proves its full named theorem. The geometric chart, order coverage and full polynomial certificate are outside the kernel.
* Both requested Python scripts and the two new audit scripts ran under `python3 -I -B`, `python3 -I -O -B` and `python3 -I -B -W error` with byte-identical stdout per script. `verification/parity.log` records hashes and zero `ast.Assert` nodes across all six verifier sources. The fresh `verify_*.{1,2,3}.log` files supersede earlier partial geometry runs.
* B gives 558 reflection/splitting checks, 1,416 half blocks, 2,430 grid cases and 1,296 direct matches. For each of nine primes 5 through 31 and each integer m from −3 to 5, the grid uses $(n,r)=(1,1),(1,2),(1,3),(2,1),(2,2)$ at $c=-4$. The numbers satisfying the tower out of 405 per step are **405, 405, 45, 49, 53, 46**. The grid passes its checks while detecting failures beyond step 2. `verify_bala_audit.py` independently checks 762 ratios, 146 scaled comparisons, 162 half sums and 36 perturbations.
* Existing heavy results were retained. The three convex logs agree, as do the three interior generator logs and the three factor files (SHA-256 `d5562d574d5a23a179700b108192cbff4eb97ecc6c29ce72dbe760389e223231`). The final convolution has one saved `product.log`. For an independent replay, use the following commands from this directory.

```bash
python3 -I -B verify_convex_c3.py
python3 -I -B verify_boundary.py
python3 -I -B verify_interior_c3.py > verification/replay.dat
cmp verification/replay.dat factors1.dat
c++ -std=c++17 -O3 interior_product.cpp -o verification/replay_product
verification/replay_product < verification/replay.dat
```

**PR recommendations.** For `Foundation-0/math0` stage B as an isolated arithmetic study with the finite Jacobsthal proof, tests and lemma graph. For `Foundation-0/point-charges` stage A alongside the exact determinant study, with the hyperbolic normalization, boundary checks, polynomial generator and checked convolution. Keep the Hessian comparison separate from the C3 theorem. Regenerate large intermediates during replay. Any Palomar submission should state only the theorem actually kernel-checked at its pinned revision. Neither entire theorem is ready for that designation. No upstream write or submission was made.
