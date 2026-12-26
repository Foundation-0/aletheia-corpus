## Clock returns, two notions of first failure, and names that survive

### Q1 · The obstruction at 26/27

The denominator record is correct. The proposed value threshold is false. Write $\gamma_k$ for the supremum of $c\le1$ for which all rational $0\le x<c$ return to a **letter boundary** in the clock with durations $1,\ldots,k$. Here are strict rational bounds.

$$
\frac{96159173517946807642}{10^{20}} < \gamma_3 <
\frac{96159173517946807643}{10^{20}} < \frac{26}{27}.
$$

In fact $\gamma_3$ is irrational. Below, the exact specification uses a decreasing limit of finite algebraic interval calculations. A finite certificate gives the displayed precision. There is no assumption that every point above the first gap fails.

**All consecutive duration sets.** For $k\ge2$ choose the unique $\beta>1$ with $\sum_{i=1}^k\beta^{-i}=1$. Split $[0,1)$ from left to right into half-open intervals of these widths. Each branch rescales its interval increasingly onto $[0,1)$. The $i$th branch reads greedy digits $1^{i-1}0$ in base $\beta$, because the lower endpoint is $\sum_{h<i}\beta^{-h}$ and the branch has slope $\beta^i$. One greedy step is $T(x)=\beta x-\lfloor\beta x\rfloor$. The digits cannot contain $1^k$, which would contribute at least one to a suffix. For example at noon the primitive digit period is always $0\,1^{k-1}0$. Its value is $(1-\beta^{-1})/(1-\beta^{-k-1})=1/2$ by $\beta^k(2-\beta)=1$. The two complete letters give admissible inverse branches, and a single circular run of ones forces primitivity.

The polynomial $P_k(X)=X^k-\sum_{i=0}^{k-1}X^i$ is irreducible with all remaining roots strictly inside the unit disk. Indeed for $1<r<\beta$, $2r^k>r^{k+1}+1$ by the sign of $(r-1)P_k(r)$. Rouché's theorem gives $k$ roots of $(X-1)P_k$ inside that circle. Let $r$ decrease to one. On the unit circle $|2-X|=1$ forces $X=1$. A proper monic integral factor missing $\beta$ would have nonzero constant term of absolute value below one. The constant term also makes $\beta$ a unit.

Let $z$ range over all other roots, and $C_n\subset[0,1]$ be the union over binary words $e_0\ldots e_{n-1}$ starting with zero and avoiding $1^k$ of the sets defined **simultaneously** by

$$
\left|x+\sum_{j<n}e_j z^j\right|\le\frac{|z|^n}{1-|z|}\quad\text{for each }z.
$$

For every $k$ and $x\in\mathbb Q\cap[0,1)$ we have
$$
x\text{ returns}\iff x\in\bigcap_{n\ge1} C_n,\qquad
\gamma_k=\lim_{n\to\infty}\max\{t:[0,t]\subseteq C_n\}.
$$

*Proof.* A periodic orbit supplies a reversed infinite history $e$ with latest digit zero. Conjugating arbitrarily many whole periods gives $-x=\sum_{j\ge0}e_j z^j$ since $x$ is rational. Conversely the finite tests are hereditary by the triangle inequality, so an infinite branch exists by finite branching. Its tail bounds tend to zero. Read each reversed prefix back in chronological order. It ends in zero and parses into complete letters, so the inverse value
$y_n=\beta^{-n}(x+\sum_{j<n}e_j\beta^j)$ belongs to $[0,1)$. If $x=p/q$, then $y_n\in q^{-1}\mathbb Z[\beta]$. All conjugates are bounded by $1/(1-|z|)$. Inverting the Vandermonde matrix bounds the integer coordinates, so only finitely many values occur. Restrict to cuts immediately after an older zero, which exist arbitrarily far back. Two equal values there give a letter cycle leading to $x$, hence containing $x$. The $C_n$ are nested finite unions of closed algebraic intervals. Any failure of inclusion in a closed set leaves an open gap containing rationals. This proves the limit. Separately, direct forward iteration decides every given rational in finite time by the same lattice argument with bound $1+1/(1-|z|)$ on conjugates. This provides an all-$k$ characterization, without a uniform speed claim for the limit.

**Classical input (N0).** For $k=3$ the complex conjugate $z$ in the upper half-plane satisfies $|z|=\beta^{-1/2}<0.7374$. The last digit of any rational greedy period is automatically zero. Otherwise the real part of its reversed sum is at least
$$
1+\min(0,\Re z,\Re z^2)+\sum_{j=3}^{15}\min(0,\Re z^j)-4(0.7374)^{16}>1/8,
$$
because the next two digits cannot both be one. The rational interval certificate below checks this strict inequality. This contradicts the real part $-x\le0$. Thus the greedy and letter suprema coincide here. The cubic $X^3-X^2-X-1$ has a nonreal pair and satisfies the finiteness property by the classification with $a=b=1$ in [Adamczewski, Frougny, Siegel and Steiner, §1, Theorems 1.1–1.2](https://arxiv.org/pdf/0907.0206). Their theorem gives irrationality. This application requires the boundary argument above. The unequal-cost sum determines the scale $\beta$. The failure arises from the conjugate history, outside what the Kraft inequality alone decides.

**Local classification (N1 relative to the audit).** Let $x=p/q$ be reduced, $0\le x\le193/200$, and $N$ the order of $\beta$ in $(\mathbb Z[\beta]/q)^\times$ (take $N=1$ for $q=1$). Then
$$
T^Nx=x\quad\text{or}\quad T^Nx=x+\Delta,\qquad
\Delta=\beta^2-\beta-2.
$$
The first case gives first return at age $N$. In the second case the digit preperiod is **exactly eight** and the letter preperiod is **exactly four**. The eventual minimum age period is $N$. The two histories that merge are
$$
\begin{array}{c|c}
x&11010101\\
x+\Delta&01101000
\end{array}
$$
In that case the first three complete letters from $x$ have lengths $3,2,2$. The mismatch at year eight delays the first shared letter ending to year nine or ten.

*Certificate and proof.* At every positive multiple $mN$ the discrepancy $v=T^{mN}x-x$ lies in $\mathbb Z[\beta]$. Write $v=a+c\beta+d\beta^2$ and $v'=a+cz+dz^2$. For any discrepancy that recurs infinitely often, $|v|<1$, $|v'|<5$, and
$$
x+v' +\sum_{j\ge0}e_j z^j=0.
$$
Indeed the orbit is finite and a subsequence with fixed $v$ and successively stabilized last digits gives this equation. If $e_0=1$ then $x+v<\beta-1$. If $e_0=e_1=1$ then $x+v<\beta^2-\beta-1$, by the two last greedy steps from a state below one. Always $0\le x+v<1$. The traces of $\beta^jv$ for $j=0,1,2$ have absolute values below $11$ by the embedding bounds. Their coefficient matrix has rows $(3,1,3),(1,3,7),(3,7,11)$, determinant $-44$ and inverse with maximum absolute row sum $52/44$. Thus $|a|,|c|,|d|\le13$ suffice.

Here is the finite exclusion calculation in reproducible detail. Denote the lower, upper displayed rational bounds by $L,H$.

| Possible $x$ | Tested $v$ | No reversed prefix remains by length |
|---|---|---:|
| $[0,193/200]$ | All triples in the box except $0,\Delta$ | 15 |
| $[0,L]$ | $\Delta$ | 159 |
| $\{H\}$ | $0$ | 161 |

Enumerate prefixes recursively, imposing the real branch restrictions just given and excluding $111$. For length $j$ put $w=v'+\sum_{i<j}e_i z^i$. Discard when the remaining interval for $x$ cannot satisfy $|x+\Re w|\le4(0.7374)^j$ or $|\Im w/\Im z|\le8(0.7374)^j$. These are necessary since $\Im z>1/2$. The last row allows even a last digit one. It excludes a pure period at $H$, while the first two rows force recurring $v=0$ below or at $L$. Irrationality makes the resulting bounds strict.

For the exact rounding check, set $S=10^{170}$ and use $\lfloor S\beta\rfloor$ by integer bisection. Initial scaled real powers use $1,(1-\beta)/2,(3-\beta^2)/2$, and scaled imaginary ratios use $0,1,1-\beta$. Both obey the tribonacci recurrence. Initial errors are bounded by four scaled units, so the error at index $j$ is at most $4\cdot2^j$ by induction. The code enlarges each scaled radius by $1+1000\cdot2^j$, covering all prefix and translation errors. The real translation error is below $100$ units since $|c|,|d|\le13$ and the approximation to $S\beta^2$ costs at most five units. Branch caps receive $200$ units, with exact equality to $v$ tested by coefficients since $x\ge0$. The oracle raises on an unpruned branch at the depth limit. This is a proof by finite exclusion for entire intervals.

For $x\le L$, all sufficiently large multiples of $N$ now give the state $x$. Consecutive such multiples imply $T^Nx=x$. For $L\le x\le193/200$ the oracle checks the two eight-digit words at both endpoints. A fixed digit prefix specifies an interval by intersection of affine branch inequalities. The trajectories coincide at age eight and differ at seven throughout, as their difference at each fixed step is independent of $x$. Here $q\ge27$ since $25/26<L$, and $N\ge8$ since for $1\le n\le7$ the coefficient gcd of $\beta^n-1$ is below $27$. Thus $T^N$ has the same value on both possible recurring states and on $x$. A sufficiently late multiple and its successor show that this value belongs to the pair and is fixed by $T^N$. Any period $j$ of any iterate forces $q\mid\beta^j-1$ by reduction modulo the lattice and invertibility of $\beta$, so $N\mid j$. This proves the exact digit preperiod and period. In the failure case the two words first agree as states at year eight, with different final digits. The fourth letter ends at the first subsequent zero. Its future repeats every $N$ years, including that zero. The preceding letter ending at year seven cannot already be cyclic. This proves the letter claim.

Every smaller denominator is safe since $25/26<L$. An independent forward calculation, multiplying coefficient vectors by $\beta$ and subtracting $q$ from the constant coordinate exactly when needed, gives the following exhaustive exceptions. Here $N$ is also the eventual year period. The fourth-duration row is an additional finite result.

| $k$ | Denominators tested | Failure | $N$ | First letter boundary on the cycle (year) | Transient letters | Cycle letters |
|---:|---:|---:|---:|---:|---:|---:|
|3|$\le28$|$26/27$|117|9|4|73|
|3|$\le28$|$27/28$|48|10|4|28|
|4|$\le31$|$30/31$|61568|13|6|34991|

For all three rows $T^Nx-x=\beta^2-\beta-2$. The replay compares $T^{N+j}x$ and $T^jx$ up to the first common letter boundary and checks the first equal states at $j=8,8,12$ respectively. Every other tested rational returns on a zero at the modular order. No extrapolation of this particular discrepancy to untested $k$ is needed.

### Q2 in the audit · All quadratic units and all grid sizes

**Period (N0).** [Klaus Schmidt, 1980](https://doi.org/10.1112/blms/12.4.269) treats period lengths for $\beta^2=m\beta+1$. The [quadratic classification in Theorem HIS](https://arxiv.org/pdf/0907.0206) also identifies the role of the sign. Here is a direct argument including the letter boundary. Every real quadratic unit $\beta>1$ of norm $-1$ has this form for an integer $m\ge1$. Use single-digit letters $0,\ldots,m-1$ and the double digit $m0$, forced because after digit $m$ the state is below $1/\beta$. For any reduced $p/q\in[0,1)$ the first return age equals the order modulo $q$ in **the order $\mathbb Z[\beta]$**.

Indeed the conjugate state stays in $(-\beta,1)$ because digit $d$ acts by $u\mapsto-u/\beta-d$. At the modular order the actual state $y$ satisfies $y-x=a+b\beta$ with $a,b$ integral. Since $b=(y-y')/(\beta+1/\beta)$, it is zero or one. In the second case $a=-m$ or $-m-1$. The latter implies $y'=x-\beta-1<-\beta$. The former gives $y'<1-\beta$, forcing preceding digit $m$, yet $y=x+1/\beta\ge1/\beta$. Thus $b=0$, $y=x$, and the preceding digit cannot be $m$ since that gives $y'<1-m\le0$. Necessity of modular return follows by reducing the digit recurrence. For norm $+1$ the conjugate is $1/\beta\in(0,1)$, so a positive rational period would give $x=\beta^{-n}x-\sum d_j\beta^{-j}$ with nonnegative digits in reverse order, impossible (index the sum from zero). This removes the finite denominator restriction on the $\varphi^2$ control.

**Grid factorization.** Let $U_0=0,U_1=1,U_{n+2}=mU_{n+1}+U_n$, $V_r=U_{r-1}+U_{r+1}$. The rational points with period dividing $n$ have spacing $1/g_n$ where
$$
g_n=\gcd(U_n,U_{n-1}-1)=
\begin{cases}
V_r & n=2r,\ r\text{ odd},\\
\gcd(m,2)U_r & n=2r,\ r\text{ even},\\
2 & n\text{ odd},\ m\text{ odd},\ 3\mid n,\\
1 & \text{otherwise}.
\end{cases}
$$
The gcd is coefficient content, since $\beta^n=U_n\beta+U_{n-1}$. Multiplication by a unit preserves content. Strip $\beta^r$ from $\beta^{2r}-1$ to obtain $\beta^r-\beta^{-r}$, equal to $V_r$ for odd $r$ and $(2\beta-m)U_r$ for even $r$ by conjugation. For odd $n$, reduction of the norm identity forces $g_n\mid2$. Modulo two the order is three for odd $m$ and two for even $m$, by the quadratic relation in its free basis. This proves E04 for every $n$ and supplies the omitted odd cases. With $m=1$, $g_{24}=144$. The raw strings on lines 3605 and 2233 replay from $13/16$ and $137/144$, each with 16 letters per 24 years. The oracle rounds $86400\varphi^{-44}$ seconds to $55.0881$ microseconds by an integer sign test in $\mathbb Q(\sqrt5)$.

### Q6 · How many indestructible names?

RAW lines 2193–2209 describe a guarantee. They do not supply Hilbert's encoder. The following construction assumes exact endpoints and independent unknown integer translations. Issue each name a nonempty half-open interval of positive width at most one. The receiver may get any nonempty subinterval, even a point. Distinct names are recoverable exactly when their images modulo one are disjoint. A shared point permits indistinguishable singleton outputs, while any point of a surviving interval identifies its unique image. For only positive-width subintervals the same criterion applies to half-open arcs, whose nonempty overlaps have positive width.

Consequently widths $w_i$ are achievable iff $\sum_i w_i\le1$, by length and consecutive placement. At minimum width $w\in(0,1]$ the sharp number is $\lfloor1/w\rfloor$. Without a lower width bound countably many names fit by a summable sequence, and disjoint interiors containing distinct rationals forbid more. A public enumeration can assign successive half-open arcs of lengths $2^{-i}$ for $i\ge1$. If only clock cylinders of age at most $n$ are allowed, the sharp count is instead $F_{n+1}$. Distinct chosen words must be prefix-free. Padding each by early letters to exact age $n$ injects them into the compositions of $n$ into ones and twos, counted by that Fibonacci number by first part. All such words work.

More generally a subgroup of allowed translations containing the integers is either dense or $(1/h)\mathbb Z$ for a positive integer $h$. Arbitrarily small positive elements approximate every real by their multiples. Otherwise the infimum of positive elements is attained, since two sufficiently close unequal approximants would have smaller positive difference. Division with remainder gives the discrete description. In the dense case two positive-width intervals can always be translated to overlap, so only one name fits. In the discrete case project modulo $1/h$ and the same packing proof gives $\max(1,\lfloor1/(hw)\rfloor)$ for common minimum width. A single proper clock arc per name with its original membership decoder has exactly the integer translations as global symmetries, since a rotation preserving a proper oriented arc fixes its left endpoint. Resetting at the fractional year is essential.

**Why-peel.** T1 separates enumeration order from a value threshold. T2 checks interval enclosures independently against finite digit orbits. T3 changes the norm, the alphabet, and the translation group while preserving each decoding question. T4 is the exact remaining obstruction in each model, namely a bounded conjugate lattice history or an intersection of translated intervals. The oracle checks all small instances specified above and exhaustive finite quotient packings. No fitted statistical signal is used.


### Q1 matched control · Same scale, different return law

There is a particularly sharp control for the claim that the coding root explains the first failure. The increasing duration triple $\{1,3,4\}$ has **the very same** $\varphi$ as $\{1,2\}$. Split the golden late interval by its next letter. The resulting branches in order are $E,LE,LL$, with widths $\varphi^{-1},\varphi^{-3},\varphi^{-4}$. For rational $x\in[0,1)$ the failure set is exactly the union, restricted to rationals, of
$$
\bigcup_{\substack{\ell\ge1\\ \ell\ \mathrm{odd}}}
\big(1-\varphi^{1-2\ell},\,1-\varphi^{-1-2\ell}\big).
$$
Thus the safe threshold is $\varphi^{-2}$, the first failing denominator is two, and there are returning intervals above failed ones. Multiplying all three durations by the same positive integer $g$ leaves these intervals unchanged and replaces the scale by $\varphi^{1/g}$, since each width is unchanged.

*Proof.* The pure golden period of Q2 contains an $E$, since the all-$L$ word has fixed point one. An $E$ always ends a new letter, including in $LE$. Starting after the last $E$ the parser consumes $L$'s in pairs. At every positive multiple of the old minimum period the same trailing run length $\ell$ occurs. A return is therefore possible exactly for even $\ell$, as every new boundary is also an old boundary. To read $\ell$ from the value, put $r=1/\varphi$. At golden boundaries the conjugate state lies in $D=(-r,1)$. The maps $E(u)=-ru$ and $L(u)=r^2u+r$ send $D$ into itself with disjoint images. At the end of a period the conjugate is $x$ itself. Hence it lies in $L^\ell E(D)=(1-\varphi^{1-2\ell},1-\varphi^{-1-2\ell})$. These intervals are pairwise disjoint and their endpoints are irrational, proving the criterion. The oracle compares the actual parser's visits to the initial phase against inverse contraction counts through denominator 64. This isolates alignment of boundaries while the coding root stays fixed.

