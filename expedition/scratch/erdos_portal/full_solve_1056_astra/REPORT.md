# Erdős #1056 · Equal factorials at positive indices

**PARTIAL_UNSOLVED · 18 December 2026**

For $p$ prime write
$$
 M(p)=\max_{r\ne0}\#\{1\le n<p:n!\equiv r\pmod p\}.
$$
I have neither proved that $M(p)$ is unbounded nor found a uniform bound. The results below are unconditional. I make no priority claim.

* For **each** $d\equiv6\bmod12,\ d>0$, a prime $p\equiv3\bmod4$ produces three equal factorials in arithmetic progression with difference $d$, centered at $(p-1)/2$. They extend to four or five equal factorials. A single integer sequence gives a sufficient gcd condition for arbitrarily many symmetric hits, with no extra size test on the prime. Four distances give an example with nine hits.
* Two distinct fixed finite offset sets already have a nonzero resultant obstruction. Counting the prime powers contributed by distinct common roots gives
$$
 \#\{X\le p\le 2X:M(p)\ge T\}\ll X^4/T^5\quad(8\le T\le 2X).
$$
In particular $M(p)\le p^{3/5+\varepsilon}$ outside a set of primes of relative density zero, for each fixed $\varepsilon>0$. This is an upper bound growing with $p$.
* For every fixed denominator $b\ge3$, with $o(X/\log X)$ exceptions, primes $p\equiv1\bmod b$ in $[X,2X]$ have at most three hits of any one residue in the **union** of growing neighborhoods of all $j(p-1)/b$. Section 5 gives the quantitative exception bound and proof by Jacobi sums. The gaps between these neighborhoods are allowed to be of order $p$.

## 1. What was checked

The [problem page](https://www.erdosproblems.com/1056) showed nine comments, zero proof claims and zero proof expositions. I read all nine comments in the [thread](https://www.erdosproblems.com/forum/thread/1056). They cover finite examples, the Noll–Simmons reduction and the [Agustín-Aquino and Hernández Santiago tetrads](https://github.com/octavioalberto/tetrads), including discussion of distinctness. None claims arbitrary $k$. The local [teorth data](https://github.com/teorth/erdosproblems) at `../problems.yaml` lines 20043–20059 has both statuses open and nine posts. The excerpt and HTML snapshots are in `evidence/`.

* [humanfia/math](https://github.com/humanfia/math/blob/c037b16badc8e16c837b85910d387ff23b7449fc/README.md) listed #197 and #352 under Erdős. Its [Erdős directory](https://api.github.com/repos/humanfia/math/contents/erdos) and indexed searches yielded no #1056 proof.
* The [1337isnot1337 screening](https://github.com/1337isnot1337/solved-conjectures/blob/42b8efab2a134e75102003eb9c42f37657f25cd2/research/erdos-open-problem-screening/verdicts.tsv#L228) treats arbitrary $k$ as open. The [later index](https://github.com/1337isnot1337/solved-conjectures/tree/efb850ac97d80e895b3fca0b049ac4c741463e55) yielded no solution.
* [0thernes's catalog](https://github.com/0thernes/unsolved-mathematics/blob/1f3669f35e1a3f1a99afff784d5196c59b3c6519/data/external/lefttosolve/items/erdos-problems.jsonl) marks both versions open. Its [archive](https://github.com/0thernes/0thernes-research-archive/blob/858d82db19fe60556b0f1f3e5678366b8719a351/README.md) and indexed account searches gave no resolution.
* [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/1056.lean) labels the research questions open. The [aiXiv listing](https://aixiv.online/problems/erdos-1056) and [December preprint, Section 5](https://hexagonmath.org/pdf/2612.01395v1#page=8) report partial three-interval progress.

These are dated searches of available sources. They cannot exclude unindexed work. I read `../../BRIEF_full_solve_1056_qwen.md`, `../../full_solve_1056_receipt.txt` and `../full_solve_1056/PROOF_AND_STATUS.md`. The prior report proves the three-block complex obstruction and records finite cases through $k=16$. Its five indices in the infinite family include $0$. Here that family supplies four positive indices and three blocks. I did not repeat its record search.

## 2. Inverting the question

For $1\le a<c<p$, cancellation of the nonzero $a!$ gives
$$
 \prod_{a<j\le c}j\equiv 1\quad\Longleftrightarrow\quad c!\equiv a!\pmod p.
$$
Thus the target for $k$ is exactly $M(p)\ge k+1$. Including $0!$ would change the maximum by at most one.

**The prime-size requirement can be removed from the existential gcd problem.** For given $k$, it suffices and is necessary to find positive cuts $a_1<\cdots<a_{k+1}$ with every gap at least two and
$$
 \gcd_{1\le i\le k}\left(\prod_{a_i<j\le a_{i+1}}j-1\right)>1.
$$
Necessity follows because a singleton factor in $[2,p-1]$ cannot equal 1 modulo $p$. For sufficiency take any prime divisor $p$ of the gcd. The whole contiguous union avoids multiples of $p$. Subtract $p\lfloor a_1/p\rfloor$ from every cut. Now the last cut is below $p$, and if the first becomes zero, replace it by 1. This removes a factor 1 and leaves the first block nonempty. For the **original unchanged** tuple the size requirement still applies.

### A sequence for centered collisions

For even $d\ge4$ put
$$
 A_d=(2d-1)!!-2^d=\prod_{i=1}^d(2i-1)-2^d .
$$
This positive odd number has no prime divisor at most $2d$, since every odd prime that small divides the odd product. Positivity follows already at $d=3$ and persists by induction. For any prime divisor $p$ set $m=(p-1)/2$. Then $m\ge d$, and in $\mathbb F_p$
$$
 \prod_{j=m-d+1}^{m} j=(-1)^d 2^{-d}(2d-1)!!=1,\qquad
 \prod_{j=m+1}^{m+d} j=2^{-d}(2d-1)!!=1.
$$
The left and right products give the same exact divisibility test for even $d$.

For clarity, Wilson's formula follows by pairing each nonzero element with its inverse, leaving $1,-1$. Splitting off the last $n$ factors gives
$$
 n!(p-1-n)!\equiv(-1)^{n+1},\qquad (m!)^2\equiv(-1)^{m+1}.
$$
Equality $m=d$ would give $m!=1$ by the first product and $(m!)^2=-1$ by even parity, a contradiction. Hence $p\ge2d+3$.

**Theorem 1.** If a finite nonempty set $E$ of even $d\ge4$ has $\gcd_{d\in E}A_d>1$, every prime divisor $p$ of that gcd gives $M(p)\ge 2|E|+1$. The cuts are $m$ and every $m\pm d$, all positive and below $p$ by the preceding calculation. Conversely, centered hits at these even distances force $p\mid A_d$ for every such $d$. This criterion is exact for that centered pattern.

**A guaranteed infinite family.** For every $d\equiv6\bmod12$ there are $d/2$ odd factors congruent to 3 modulo 4. Their number is odd, so $A_d\equiv3\bmod4$. At least one prime divisor $p$ is 3 modulo 4. Since $2d+3>3$ is divisible by 3, we have $p\ge2d+7$. Consequently
$$
 1<m-d<m<m+d<p-2<p-1<p.
$$
Now $m$ is odd and $m!=\pm1$ in the field. With sign $+1$, add $1,p-2$ to the three central cuts. With sign $-1$, add $p-1$. These extensions follow from Wilson. As $d$ grows so does the lower bound for $p$. Thus infinitely many primes support at least three blocks with **two adjacent equal lengths prescribed in advance**. Both signs occur, for example at $(d,p)=(6,10331)$ and $(54,1867)$ respectively. No infinitude of either particular sign is assumed.

**An inverse example.** Exact integer calculation gives
$$
 \gcd(A_{1014},A_{1718},A_{2564},A_{2584})=5171.
$$
This prime has $m=2585$. The nine cuts
$$
 1,\ 21,\ 867,\ 1571,\ 2585,\ 3599,\ 4303,\ 5149,\ 5169
$$
all have factorial 1 modulo 5171. This is a structured example, with no record claim.

### An exact gcd reformulation using odd products

Write $B_d=(2d-1)!!$ for every $d\ge1$, allowing both parities. The all-$k$ question is equivalent to the following assertion involving only integers.

One can find finite sets $E\subset\mathbb Z_{>0}$ of arbitrarily large cardinality for which, with $D=\max E$, some integer $0\le t<B_D$ satisfies
$$
 \gcd_{d\in E}\big|B_d-2^d(1+t(2D)!)\big|>1. \tag{*}
$$
There is no auxiliary lower bound on prime divisors in (*). To prove sufficiency, put $c=1+t(2D)!$. A common divisor prime $p$ is odd and exceeds $2D$, because any smaller odd prime divides $B_D$ and is coprime to $2c$. Put $m=(p-1)/2$. For every $d\in E$, the factorial at $m+d\le p-1$ equals $m!B_d2^{-d}=c\,m!\bmod p$. These are distinct indices.

Conversely, suppose $M(p)$ is unbounded. For an odd prime realizing many hits of one residue, discard the midpoint and partition the other hits into those above it, those below it with even index, and those below it with odd index. The largest part still has at least $(M(p)-1)/3$ hits. Reflect a lower part by Wilson if needed. This gives arbitrarily many equal factorials entirely above the midpoint, since reflection preserves equality on a fixed parity. Write their indices as $m+d$, $d\in E$, so $2D<p$ and the $B_d2^{-d}$ have one common residue. We can represent this residue by $1+t(2D)!$ with $0\le t<p$ by inversion. For $|E|\ge2$ and $e<D$ in $E$, we have
$$
 p\mid B_D/B_e-2^{D-e},\qquad 0<B_D/B_e-2^{D-e}<B_D,
$$
because the uncancelled odd factors are at least 3. Thus $t<B_D$, proving (*).

The parameter $t$ depends on the whole set. No step proves that it can be fixed at zero. That special case with even distances is the symmetric construction of Theorem 1.

### How often can the same prime work?

Let $\mathcal D_N=\{d\in[N/2,N]:d\equiv6\bmod12\}$ and $P_N$ be the set of all primes $p\equiv3\bmod4$ dividing at least one $A_d$ in this range. Write $t_p$ for the number of such distances. The construction proves
$$
 \sum_{p\in P_N}t_p\ge|\mathcal D_N|=N/24+O(1),\qquad M(p)\ge 2t_p+2 .
$$
Indeed all the central pairs coexist and at least one end cut is available. Thus if along any sequence one can cover these distances by $o(N)$ such primes, the answer is YES. Under a hypothetical uniform bound $M(p)\le B$, at most $(B-2)/2$ of the distances can use one prime. In particular, at most $(B-2)\pi(Y)/2$ distances can have **any** eligible divisor $\le Y$. Taking $Y=o(N\log N)$ shows that almost every distance in the progression then has all its $3\bmod4$ prime divisors larger than $Y$. Here one only needs $\pi(Y)=O(Y/\log Y)$, since primes in $(n,2n]$ divide $\binom{2n}n\le4^n$ and summing the dyadic estimates gives this bound.

Unconditionally $|P_N|\gg N^{1/3}$. For one prime, order its distances. At most $N/L$ gaps exceed $L$. For gap $h\le L$ following $d$, division of the odd products shows $\prod_{i=1}^h(2d+2i-1)=2^h\bmod p$. This is a nonzero polynomial equation of degree $h$ in $d$, with all eligible $d$ distinct modulo $p>N$. Thus $t_p\le1+N/L+L(L+1)/2$. Take $L=\lceil N^{1/3}\rceil$ and sum. This gap count is the same elementary idea as [Garaev, Luca and Shparlinski, Theorem 12](https://citeseerx.ist.psu.edu/document?doi=6185a4e93de195aebbcbc34fea96fb1886871652&repid=rep1&type=pdf#page=16). None of these estimates gives a sublinear cover.

## 3. A two-set obstruction, including overlapping blocks

For finite nonempty $S\subset\mathbb Z$, put $P_S(X)=\prod_{s\in S}(X+s)-1$.

**Theorem 2.** For distinct such sets $S,T$, write $a=|S|,\ b=|T|,\ D=\max(S\cup T)-\min(S\cup T)$. There is a nonzero integer $R=\operatorname{Res}(P_S,P_T)$ satisfying
$$
 1\le |R|\le\big((D+1)^b+1\big)^a.
$$
If there are $h$ distinct common roots in $\mathbb F_p$, then $p^h\mid R$. If the two products are both 1 modulo $p^r$ at a single integer, $p^r\mid R$ as well.

**Proof.** The elementary irreducibility argument is classical. A monic rational factorization can be taken monic integral by Gauss's lemma. Indeed after extracting rational scalars to make both polynomials primitive integral, their product is primitive by reduction modulo every prime. Comparing contents and leading coefficients proves the assertion. In a proper monic factorization $P_S=UV$, at each $-s$ the two integer values multiply to $-1$, so $U+V$ vanishes there. Its degree is less than $a$, and its leading coefficient is positive. This is impossible at $a$ distinct arguments. Since the zeros of $P_S+1$ determine $S$, distinct sets give distinct irreducibles. In particular they have no common complex root.

For a determinant description take the columns of the map
$$
 (u,v)\longmapsto uP_T+vP_S,\qquad \deg u<a,\quad\deg v<b
$$
in increasing monomial bases, with output degree below $a+b$. This determinant is $R$. Division of the output by the monic $P_S$ changes to remainder and quotient coordinates by a triangular transformation with diagonal 1. The determinant therefore equals that of multiplication by $P_T$ modulo $P_S$. Over $\mathbb C$, evaluation at the $a$ distinct roots of $P_S$ diagonalizes that multiplication. The roots are simple since an irreducible in characteristic zero is coprime to its derivative. Hence $R=\prod_{P_S(z)=0}P_T(z)\ne0$. For each $z$, some $|z+s|\le1$ since the product is 1. Then $|z+t|\le D+1$ for every $t\in T$, proving the estimate.

Evaluating the output at the $h$ common roots gives $h$ independent row functionals modulo $p$ by the Vandermonde determinant on their first $h$ columns. Complete them to an invertible matrix modulo $p$ by appending the last $a+b-h$ coordinate rows. Lifting to integers and multiplying the coefficient matrix on the left, the first $h$ rows are divisible by $p$. The new determinant is divisible by $p^h$ and the multiplier determinant is prime to $p$. The same argument for just one evaluation row with first entry 1 works modulo $p^r$. In fact for distinct residues with simultaneous lifts to precisions $r_i$ this gives $p^{\sum_i r_i}\mid R$. This proves the theorem. $\square$

In particular any fixed finite window of consecutive positive indices eventually contains at most **one unordered pair** of equal factorials, even allowing different residues for two pairs and allowing the window to move. Each pair corresponds to a distinct offset interval with product 1. In a window of span $H$, the bound $((H+1)^H+1)^H<p$ suffices. This strengthens the prior three-block exclusion and applies already to two bounded adjacent lengths. It rules out a common nonconstant factor over $\mathbb Q$ after substituting the same polynomial anchor into both $P_S,P_T$, since Bézout's identity over $\mathbb Q[X]$ survives substitution. Fixed patterns cannot yield simultaneous lifts to arbitrary $p$-adic precision either. Varying the lengths changes $R$.

The converse to divisibility can fail. For $S=\{1,2,3\}, T=\{4,5,6,7,8\}$, both polynomials modulo 17 are divisible by $X^2+9X+4$, as direct multiplication and reduction show. Its discriminant 14 modulo 17 is a nonsquare. The remaining factor of $P_S$ is $X-3$, and $P_T(3)=2\bmod17$. Thus the determinant vanishes modulo 17, but there is no common root in the base field.

## 4. Bounds on the maximum fibre over primes

For integer $H\ge2$ let $U_p(H)$ count all triples $1\le x<y<z<p$ with $x!=y!=z!\bmod p$ and $z-x\le H$. For each pair of gaps $a,b>0$, $a+b\le H$, take
$S=\{1,\ldots,a\}$ and $T=\{a+1,\ldots,a+b\}$.
Every such triple gives a common root $x$. For fixed $p,a,b$, these are distinct for distinct triples. The product over primes of $p$ raised to the number of such triples at those gaps divides $|R|$ by Theorem 2. Taking logs and summing over gaps gives, for $X\ge2$,
$$
 \sum_{X\le p\le 2X} U_p(H)
 \le \frac{\sum_{a+b\le H} a\log(H^b+1)}{\log X}
 \ll \frac{H^4\log(2H)}{\log X}. \tag{1}
$$
This use of **all** common roots avoids an extra factor from the degree of the congruence.

**Theorem 3.** Let $M_N(p)$ be the most occurrences of any one factorial residue in any interval of at most $N$ consecutive positive indices below $p$. For $8\le T\le N\le 2X$,
$$
 \#\{X\le p\le 2X:M_N(p)\ge T\}
 \ll \frac{N^4\log(2N/T)}{T^5\log X}. \tag{2}
$$
Indeed, order $t\ge T$ hits in a witnessing interval. The sum of spans of their $t-2$ successive triples is at most $2N$, by counting each gap at most twice. At most $T/4$ spans exceed $H=\lceil 8N/T\rceil$, leaving at least $T/2$ triples. Apply (1).

For integer $X$ take $N=2X$ to obtain the claimed $O(X^4/T^5)$ bound on the tail of $M$. Thus for every fixed $0<\varepsilon<1/5$, at most $O_\varepsilon(X^{1-5\varepsilon})$ primes of this dyadic interval have $M(p)>p^{3/5+\varepsilon}$. Summing dyadically gives relative density zero among primes, with larger $\varepsilon$ following by inclusion. The elementary estimate $\pi(x)\gg x/\log x$ suffices since $\binom{2n}n\ge4^n/(2n+1)$ and each prime power contribution to it is at most $2n$ by subtracting the factorial floor sums. Also by (1), outside a density-zero set of primes there are **no** triples of span $\le p^{1/4-\varepsilon}$. Both estimates are uniform in the residue and interval location.

### What simultaneous splitting can force

For each fixed $L\ge2$ there are infinitely many primes realizing exactly $h$ pairs $x!, (x+h)!$ of equal residues for every $2\le h\le L$, with $1\le x<x+h<p$. Here is an elementary version of the splitting argument.

Take a common splitting field of the finitely many $P_{\{1,\ldots,h\}}$. It is generated over $\mathbb Q$ by one algebraic integer $\theta$. To see this, rational embeddings into $\mathbb C$ are as numerous as the degree, by adjoining roots one at a time and using separability. Choose an integer linear combination of the finitely many integral roots separating the embeddings. The excluded choices lie in finitely many proper hyperplanes, avoided for instance by testing coefficients $1,t,t^2,\ldots$ away from finitely many integer $t$. The resulting element has at least the field degree many conjugates. Its monic minimal polynomial $f$ has integer coefficients by integrality.

Infinitely many primes divide nonzero values of $f$. Otherwise let $Q$ be the product of those primes and choose $u$ with $c=f(u)\ne0$. Then $f(u+cQt)/c$ is an integer congruent to 1 modulo $Q$ and has unbounded absolute value, a contradiction. Express all roots as rational polynomials in $\theta$, then reduce the splitting identities modulo any such prime by sending $\theta$ to the root of $f\bmod p$. Omit the finitely many primes dividing denominators, discriminants or any $h!-1$, and take $p>L$. All $h$ roots are distinct. Their representatives $x$ are nonzero, and $x+h\ge p$ would force a zero factor. This proves the pair count. For any fixed window span, Theorem 2 eventually separates these pairs so that two cannot lie wholly in one such window.

This argument can force many isolated coincidences. It supplies no equality between their separate factorial residues, which would be needed to combine them.

## 5. Widely separated indices near rational fractions

**Theorem 4.** Fix $b\ge3$, let $D=\varphi(b)$ and $1\le H\le X/(4b)$ be an integer. For primes $p=bm+1\in[X,2X]$, consider the indices
$$
 1\le n<p,\qquad n=jm+h,\qquad 0\le j\le b,\quad |h|\le H.
$$
With at most
$$
 O_b\left(X^{1-1/D}H^2\left(1+\frac{H\log(2H)}{\log X}\right)\right) \tag{3}
$$
exceptional primes, no two indices in one neighborhood have equal factorials, and collisions between neighborhoods require both labels to belong to
$\{0,b\}\cup\{b/2\text{ if }b\text{ even}\}$.
In particular each fibre in the union has size at most three, or two for odd $b$. For $H=\lfloor X^{1/(3D)-\varepsilon}\rfloor$, $0<\varepsilon<1/(3D)$, the exceptional count is $O_b(X^{1-3\varepsilon})$. This concerns primes splitting modulo the fixed denominator. It gives no assertion for other progressions.

### 5.1. Encoding the factorials

Write $F_j=(jm)!\bmod p$, let $U=(\mathbb Z/b\mathbb Z)^\times$ with representatives $1\le s<b$, and let $[t]$ be the residue in $[0,b-1]$. Put $\zeta=e^{2\pi i/b}$, $R=\mathbb Z[\zeta]$, $K=\mathbb Q(\zeta)$.

We recall the elementary facts used below. The product $\Phi_b$ of $X-\zeta^s$ over $s\in U$ is integral by induction using the monic factorization of $X^b-1$ over divisors of $b$. It is irreducible. In fact, for an irreducible monic factor $f$ with root $\alpha$, and prime $\ell\nmid b$, if $\alpha^\ell$ belonged to a different factor $g$, then $f\mid g(X^\ell)$. Reduction modulo $\ell$ forces a common factor of the reductions of $f,g$, since $g(X^\ell)\equiv g(X)^\ell$. This contradicts squarefreeness of $X^b-1\bmod\ell$ by its derivative. Iteration through prime factors of units gives all primitive roots in $f$. Thus $1,\zeta,\ldots,\zeta^{D-1}$ are an integral basis of the **ring $R$** as a free abelian group, and the automorphisms $\sigma_s$ send $\zeta$ to $\zeta^s$. The norm of an element of $R$ is the product of its conjugates, an integer because it equals the determinant of multiplication in this basis, diagonalized by evaluation. No assertion about ideal classes is needed.

Choose a generator $g$ of $\mathbb F_p^\times$. For completeness, in a finite multiplicative subgroup of a field the least common multiple of all orders is attained by multiplying elements of maximal prime-power orders for its different prime factors. The root bound applied to $X^{\mathrm{lcm}}-1$ makes this order the group size. Put $\rho_s(\zeta)=g^{sm}$ to define $D$ maps $R\to\mathbb F_p$, since the elements on the right have exact order $b$. If an element maps to zero under all these maps, it belongs to $pR$ by evaluating its degree $<D$ representative at $D$ distinct points.

Define $\chi(g^u)=\zeta^u$, extending multiplicative characters by 0 at 0, including when writing negative exponents. For $1\le i\le b-1$ put
$$
 C_i=-\sum_{t\in\mathbb F_p}\chi^{-i}(t)\chi^{-1}(1-t).
$$
Under $\rho_s$ the summands before the outer minus are $t^{(b-[si])m}(1-t)^{(b-s)m}$. The sum of each positive power of $t$ is zero in the field unless its exponent is a multiple of $p-1$, when the sum is $-1$, by the geometric series. Only exponent $p-1$ can contribute. Thus
$$
 \rho_s(C_i)=(-1)^{[si]m}\binom{(b-s)m}{[si]m},\qquad
 \rho_s(C_i)=0\ \Longleftrightarrow\ [si]+s>b .
$$
In particular $\rho_1(C_i)=\binom{(i+1)m}{im}$ by replacing $(b-1)m$ by $-1-m\bmod p$ in the descending product. Set $D_0=D_1=1,\ D_j=\prod_{i=1}^{j-1}C_i$ for $2\le j\le b$. Telescoping gives $\rho_1(D_j)=F_j/F_1^j$. Wilson gives
$$
 F_j^b=\rho_1(E_j),\qquad E_j=D_j^b(-D_b)^{-j}. \tag{4}
$$
Here and below fractions under $\rho_1$ have denominator nonzero there.

For $i<b-1$ every conjugate of $C_i$ has absolute value $\sqrt p$. To verify this, for a nontrivial character $\psi$ put $G(\psi)=\sum_t\psi(t)e^{2\pi it/p}$. In the squared modulus substitute $t=uy$ for the first variable and $y\ne0$ for the second. The inner exponential sum over $y\ne0$ is $p-1$ at $u=1$ and $-1$ elsewhere, giving $p$ since $\sum_u\psi(u)=0$. For $\psi,\eta,\psi\eta$ nontrivial, grouping $G(\psi)G(\eta)$ by $t+y$ gives $G(\psi\eta)\sum_u\psi(u)\eta(1-u)$. The zero sum group vanishes and every other group uses $u=t/(t+y)$. This proves the asserted modulus also after raising characters to unit powers. For $i=b-1$, the substitution $t/(1-t)$ ranges over the field except $-1$, giving $C_{b-1}=\chi(-1)=\pm1$.

### 5.2. A bounded collection of monomials

Choose a nonzero
$$
 \pi=\sum_{\nu=0}^{D-1}n_\nu\zeta^\nu,\qquad
 |n_\nu|\le\lfloor p^{1/D}\rfloor,\qquad \rho_1(\pi)=0.
$$
Two coefficient vectors from $\{0,\ldots,\lfloor p^{1/D}\rfloor\}^D$ have the same image by pigeonhole. Their difference works by linear independence. Put $L_s=\sigma_{s^{-1}}\pi$. Then $\rho_s(L_s)=0$, and
$$
 \prod_{s\in U}L_s=cp,\quad c\in\mathbb Z,\quad 1\le |c|\le D^D
$$
by the norm and the bound $D p^{1/D}$ on each conjugate.

For $i<b-1$, $S_i=\{s\in U:[si]+s>b\}$ has size $D/2$ by pairing $s,-s$, since equality would imply $i=b-1$. The element
$$
 K_i=\frac1p C_i\prod_{s\notin S_i}L_s
$$
belongs to $R$, since its numerator vanishes under every $\rho_s$. Every conjugate has size at most $D^{D/2}$. Hence $K_i$ lies in a fixed finite set depending only on $b$. Indeed the inverse of the fixed Vandermonde matrix of embeddings bounds its integer coordinates. It is nonzero by the complex modulus formula. We have exactly
$$
 C_i=(K_i/c)\prod_{s\in S_i}L_s .
$$
This also has the required form for $i=b-1$ using $S_{b-1}=\varnothing$ and the sign already computed.

For $1\le j<b$, the exponent of $L_s$ in $D_j$ is $\lfloor js/b\rfloor$, counting carries in adding $s$ to $[is]$ for $1\le i<j$. For $D_b$ the exponent is $s-1$, since the last addition reaches equality and does not count. Thus $E_j$ is a nonzero constant from a fixed finite subset of $K$ times a Laurent monomial in $L_s$, with exponents
$$
 e_s(j)=
 \begin{cases}
 j-[js], & 0<j<b,\\
 0, &j=0,b.
 \end{cases}
$$
All $e_1(j)=0$. For $s=-1\bmod b$ the interior exponents $2j-b$ distinguish the labels except that the midpoint has the same zero exponent as the endpoints. All factors used with negative exponents reduce to units under $\rho_1$ for sufficiently large $p$. For constants, exclude the prime divisors of their finitely many numerator and denominator norms. For $s\ne1$ we have $s\ge2$, so $L_s$ occurs in $D_b$ and $\rho_1(D_b)\ne0$.

### 5.3. Eliminating one coordinate

For an admissible offset $h$, $(jm+h)!\equiv F_j R_{j,h}$, where $R_{j,h}$ is the rational product of $u-j/b$ for $1\le u\le h$ if $h\ge0$, and the inverse product for $h+1\le u\le0$ otherwise. This uses $m\equiv-1/b$. Each rational is defined, nonzero, and has numerator and denominator of absolute value at most $(b(H+1))^H$. For large $X$ the index restrictions and bound on $H$ make all these factors units modulo $p$.

First take distinct labels $j,k$ with $e_{-1}(j)\ne e_{-1}(k)$. Fix their two offsets and one of the finitely many choices for the constants. By (4), a collision gives a congruence under $\rho_1$ equating two monomials in the $L_s$ for $s\ne1$, after clearing negative exponents and denominators. Explicitly the exponents on the two sides are the positive and negative parts of $\alpha_s=e_s(j)-e_s(k)$. The coefficients are nonzero in $R$, with conjugates bounded by $\exp(O_b(1+H\log(2H)))$, from the constants and the two rational offsets raised to the power $b$.

Regard the $L_s$ as linear forms in the $n_\nu$. Substitute
$$
 n_0=-\sum_{\nu=1}^{D-1}n_\nu\zeta^\nu
$$
in the difference of the monomials, obtaining $G\in R[n_1,\ldots,n_{D-1}]$. This preserves the congruence since $\rho_1(\pi)=0$. The original $D$ forms are independent over $K$ by Vandermonde, so the remaining $D-1$ forms on $L_1=0$ are independent. Thus $G$ is **nonzero** since the two monomials differ in at least one exponent. Its degree is bounded in terms of $b$ alone.

There are $O_b(X^{1-1/D})$ possible remaining integer vectors. At any such vector $w$ with $G(w)\ne0$, $p$ divides the nonzero integer norm of $G(w)$, of log absolute value $O_b(\log X+H\log(2H))$. This permits at most $O_b(1+H\log(2H)/\log X)$ primes $\ge X$, independently of $n_0$. When $G(w)=0$, there are only $O_b(X^{1-2/D})$ possible $w$. Indeed a nonzero polynomial of fixed degree in $r$ variables over a field has $O(\ell^{r-1})$ zeros in a box of side $\ell$, by induction using a nonzero leading coefficient in the last variable and applying the one-variable root bound off its zero set. Restoring $n_0$ costs $O_b(X^{1/D})$, and for each nonzero $\pi$ the norm has absolute value $O_b(X)$, hence only $O_b(1)$ possible prime divisors $\ge X$. Summing over the $O_b(H^2)$ choices proves (3) for these collisions.

Finally, at any one interior label the ratio for unequal offsets is a nonempty consecutive product of terms $u-j/b$ or its inverse. In lowest terms $j/b$ has denominator $v>1$, so the product has denominator $v^{\text{length}}$ in lowest terms. It cannot be 1 over $\mathbb Q$. At the first endpoint the factors are integers $\ge2$ by positive indexing. At the last endpoint the factors are negative integers, with only $-1$ of absolute value 1, so again no product equals 1. For each pair we can count prime divisors of the nonzero numerator of the difference from 1 using the same height bound. This costs $O_b(H^2(1+H\log(2H)/\log X))$ in total. Distinct labels left untreated by the exponent test are exactly the indicated endpoints and possible midpoint. The neighborhoods are disjoint for large $X$. This completes the proof. $\square$

## 6. Where the argument stops

* The fixed-set obstruction eliminates any common polynomial factor for two distinct translated fixed patterns. A factorial block of variable length is a different object. The central sequence $A_d$ evades this obstruction by varying the offsets with $d$.
* Each $A_d$ in the progression provides a prime. Nothing proved here forces one prime to recur for unboundedly many $d$. A positive answer need not use the center at all. Failure of this particular gcd strategy would not disprove #1056.
* Theorem 4 allows exceptional primes and omits indices outside its neighborhoods. It cannot rule out the exceptional sequences that suffice for an existential problem. Even a theorem true for a density-one set of primes would require care on this point.
* Theorem 3 permits growth. For a precise sufficient distributional input, fix each $u\ge2$ and put $N_p(r)=\#\{1\le n<p:n!=r\bmod p\}$. A positive lower limit, or just a positive upper limit, of
$$
 \frac{\sum_{p\le X}\sum_{r\ne0}\binom{N_p(r)}u}{\sum_{p\le X}(p-1)}
$$
for every fixed $u$ would suffice. No such all-order estimate is established. Merely counting residues hit or missed gives no such estimate. Nothing here reduces the problem to a theorem on primes represented by a fixed list of polynomials.

## 7. Verification and scope

**Lean 4.33.1.** The project in `lean/` uses Mathlib v4.33.1 pinned by its manifest. The local `.lake/packages` link reuses the installed formal-conjectures dependency cache. From `lean/` run `lake build` and `lake env leanchecker --fresh -v Astra`. See `build.log`, `checker.log` and `results.log`. The umbrella module imports the three proofs.

| File | Kernel-checked statements |
|---|---|
| `Center.lean` | `Center.central` and `Center.unbounded` prove prime existence, the strict endpoint inequalities, central factorial identities, and both sign extensions. |
| `Blocks.lean` | `Blocks.irreducible` and `Blocks.bound` prove the arbitrary finite-set irreducibility, nonzero resultant and single-root divisibility bound. |
| `Multiplicity.lean` | `Multiplicity.valuation` proves divisibility by $p^{|S|}$ for any marked rows of a full list of $a+b$ distinct residues with both polynomials vanishing on the marked rows. For triples $a+b<p$, such a list can always be completed from the common roots. |

The checked theorems use only `propext`, `Classical.choice` and `Quot.sound`. The general multi-distance corollary, complex height estimate, counting estimates, splitting argument, and Theorem 4 are written proofs. The formalization is partial in this sense. The fresh checker replays Lean declarations, and does not check the prose.

**Independent exact finite checks.** Run `./verify.sh` in this report directory. It uses `timeout -k 5` on each Python invocation, requires byte parity across `-I -B`, `-I -O -B` and `-I -B -W error`, compares each pair of oracles and scans their syntax trees and cache paths. The oracles import no code from one another. See `verification.log` and `verification/` for the per-mode outputs.

| Pair | Coverage and methods |
|---|---|
| `oracle_a.py` and `oracle_b.py` | All 1,953 unordered pairs of nonempty distinct subsets of $\{0,\dots,5\}$, all 25 primes through 97. The first uses the monic evaluation criterion and a fraction-free Sylvester determinant. The second tests possible factors by signed interpolation and computes a multiplication determinant by permutations. Both check the size inequality and divisibility by the prime to the number of common roots. There are 1,055 prime–pair combinations with common roots and 1,056 roots in total. Through prime 97 the two methods also count 18 positive-index triples of span at most 12, check the prime-power contributions by gap pair and test the variable-parameter gcd criterion on all 89 repeated right-half fibres. The signed resultant streams have identical SHA-256 hashes. |
| `oracle_c.py` and `oracle_d.py` | The exact gcd and nine cuts at 5171, plus all $d=6,18,\ldots,90$ and primes $p\le100000,\ p\equiv3\bmod4$ dividing $A_d$. The four cases include both signs. Also 164 pairs $5\le p\le251,\ 3\le b\le16,\ b\mid p-1$, totaling 5,478 $(p,b,i,s)$ character reductions. One uses binomial coefficients, whole integer products and factorials. The other uses direct finite-field sums, odd products and modular recurrences. Their signed central records and character reductions have identical SHA-256 hashes. |

Each of the four programs rejects 32 mutated records, for 128 rejection checks per mode. The three modes agree. The finite tests exercise the algebraic identities. They neither establish the asymptotic estimates nor settle the unrestricted problem.

