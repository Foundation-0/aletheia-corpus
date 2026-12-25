# Astra Stage 1B — Beyond the Corpus

## Contents

- [Clock returns, quadratic units, and durable names (Q1, Q2, Q6)](#clock)
- [Queue observations, spectral rates, and wave bounds (Q5, Q8)](#queue)
- [Network histories, displacements, Marionettes, and bronze dials (Q3, Q4, Q9)](#plays)
- [Second-message detection, the vow, and the Lear cube (Q7)](#codes)
- [Daughter themes, stored tensors, and sampler state](#daughter)
- [Pair incidence, Darwin, game balance, raster controls, and synthesis](#signals)
- [math0 blog upgrade blueprint](#math0-upgrade)

## Oracle verification

The archived baseline and two isolated repeats confirm 3× isolated-run SHA-256 parity. The optimized and warnings-as-errors replays match byte for byte. The shared output reports 10 suites and 0 failures.

~~~text
33ba0b9f8336bff48f8845f09e5ad570c43cac2d59a864d6b1da577b46c6daf2  verify_eim1_astra_stage1b.py
61ac080891017e3d0af14fea37a323e6ed9cdad6836245de8bb04a2eed3db5a9  verify_eim1_astra_stage1b.out
61ac080891017e3d0af14fea37a323e6ed9cdad6836245de8bb04a2eed3db5a9  replay_2.out
61ac080891017e3d0af14fea37a323e6ed9cdad6836245de8bb04a2eed3db5a9  replay_3.out
61ac080891017e3d0af14fea37a323e6ed9cdad6836245de8bb04a2eed3db5a9  replay_opt.out
61ac080891017e3d0af14fea37a323e6ed9cdad6836245de8bb04a2eed3db5a9  replay_warn.out
~~~


<a id="clock"></a>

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



<a id="queue"></a>


## Queue observations and the two spectral units (mission Q2/Q5, audit Q5)

The primary definitions are PB §§2.1–2.3, SP §§6 and 9, DS *hist* and *hist_run*. These are mathematical models applied to the archive. The arrival stream before the observed raster is unavailable. Throughout, the empty initial queue has arrivals $0\le a\le B$, $d=q+a-1$, next queue $d^+$, dot $[d\ge0]$, magnitude $b=|d|$. A burst means **one positive arrival slot**, with total count $k$. Logs have known finite horizon, positions included. Initially impose final queue zero. For each log allow its own prefix code identifying the input. The sharp rate $R$ means lengths at most $\lceil Rk\rceil$ and impossibility of a uniform smaller slope even with $o(k)$ overhead. If $B=1$ every log below determines the input. Take $B\ge2$ hereafter.

| Retained observation | Sharp bits per burst |
|---|---|
| Dot stream (E30) | $R_B=\log_2\lambda_B$ |
| Only times of nonzero beats $[b>0]$, even with dots added | $R_B$ |
| Magnitude at each timestamp, as in DS | $\log_2((3+\sqrt5)/2)=2\log_2\varphi$ |
| Both dots and magnitudes | $0$ |

### A finite nonnegative matrix and a transfer counting paths

E30 already gave $\lambda_B=\min_{x>1}g(x)/(x-1)$ where $g(x)=x+\cdots+x^B$. Here is its algebraic form. Let $A$ be the $B$-square shift with ones on the superdiagonal and last row $(1,2,\ldots,2)/(B-1)$, other entries zero. Then
\[
\lambda_B=\rho(M),\qquad M=g'(A)=I+2A+\cdots+B A^{B-1}.
\]
Indeed the derivative numerator is
\[
H(x)=(x-1)g'(x)-g(x)=(B-1)x^B-2\sum_{i=1}^{B-1}x^i-1 .
\]
On $(1,\infty)$, $H(1)=-B$ and $H'=(x-1)g''>0$ with positive leading coefficient. Hence its unique root there, $x_*$, minimizes the quotient and $\lambda_B=g'(x_*)$. The vector $(1,x_*,\ldots,x_*^{B-1})$ is a positive eigenvector of $A$ and thus of $M$. Diagonal similarity using its entries makes every row sum of $M$ equal to $\lambda_B$. This bounds every eigenvalue in modulus by the same value. The matrix computes growth. It does not purport to encode a bounded backlog.

With $F=g(x)-z(x-1)$, a polynomial for $z=2^{R_B}$ is
\[
P_B(z)=(B-1)^{B-1}\det(zI-M)=-\operatorname{Res}_x(F,F').
\]
To see the sign, $H=(x-1)F'-F$ takes the values $-F$ at the $B-1$ roots of $F'$ with multiplicity. In the root-product definition of the resultant, swapping degrees $B,B-1$ has sign $+1$. Thus $\operatorname{Res}(H,F')=(-1)^{B-1}\operatorname{Res}(F,F')$. Taking the product instead over roots of $H$ gives $(B-1)^{B-1}\prod_\xi(g'(\xi)-z)$, as required by triangularizing $A$ whose characteristic polynomial is $H/(B-1)$. Take the largest real root. Irreducibility is unnecessary.

| $B$ | $P_B(z)$ |
|---|---|
| 2 | $z^2-6z+1$ |
| 3 | $4z^3-56z^2+24z-3$ |
| 4 | $27z^4-680z^3+540z^2-160z+16$ |
| 5 | $256z^5-10128z^4+12800z^3-6600z^2+1500z-125$ |
| 6 | $3125z^6-178542z^5+328125z^4-257040z^3+98280z^2-18144z+1296$ |

At $B=2$, $H=x^2-2x-1$ forces $A^2=2A+I=M$. Squaring $1+\sqrt2$ gives $3+2\sqrt2$ and norm $+1$ since $3^2-2\cdot2^2=1$. This accounts for the Pell unit directly.

For actual path counts let $K_{ij}=\#\{1\le a\le B:i+a-1\ge j\}$, $i,j\ge0$. A positive arrival followed by $i+a-1-j$ zero arrivals is exactly one transition inside a dot run. Consequently $(K^k)_{00}=\sum_L N_B(L,k)$ with E30's refined run count. The $k$th root of this count tends to $\lambda_B$. Here is a proof that simultaneously gives both timestamp-only claims in the table.

Set $y_*=1/\lambda_B$. The weights $p_a=y_*^{[a>0]}x_*^{a-1}$ sum to one because $1+y_*g(x_*)=x_*$. Under this product law a specified drained dot run of arrivals has probability $y_*^k$ by telescoping exponents. For fixed length the sum over such runs is at most one. Separate runs multiply, which gives the dot-log Kraft bound. Moreover the sum over **all** possible lengths for fixed $k$ is at most $Bk\,\lambda_B^k$ in count since $k\le L\le Bk$.

For a log of *nonzero timestamps only*, cut after every zero magnitude. In each resulting block there are idle slots followed by a single primitive busy period, allowing the singleton arrival $1$ as a primitive. A primitive has dots throughout, positive queue until its final slot, then queue zero. Each primitive of eligible length fixes the number of initial idle slots. Those slots cost no bursts. Primitive words over all lengths are prefix-free, so the sum of $y_*^k$ per block is at most one under the same product law. A final string of nonzero beats after the last reset must be idle by drainage. Thus the Kraft bound holds here too. For either bound, rounding up the negative log weights gives a prefix code by Kraft's inequality.

For sharpness, let $c_k=(K^k)_{00}$, $c_0=1$. Append a zero to a dot run. The resulting steps $a-1$ first reach $-1$ at the end and so encode an ordered tree in preorder, starting with one pending node and replacing each visited node by $a$ children. This bijection gives $T=\sum c_k y^k=1+y g(T)$ by splitting at the root. No $y>y_*$ admits a finite positive value of the series since then $y=(T-1)/g(T)\le y_*$. The count bound above gives the reverse radius inequality. Concatenation is injective for fixed burst counts since the first segment ends immediately before burst $k+1$, so $c_{k+\ell}\ge c_kc_\ell$. Taking repeated copies of a fixed block plus a bounded remainder proves the claimed root limit by the power-series root test. Some fixed length therefore has at least $c_k/(Bk)$ possibilities. **Wrap each by an initial 2 and a final 0.** The queue is raised by one throughout the old run. Every wrapped word now has the same dots and the same nonzero-beat timestamps, with $k+1$ bursts. Pigeonholing labels proves the converse even given both binary logs.

### The exact weighted refinement of hist_run

For a log $b$ define $P_b(y)=\sum_A y^{k(A)}$ over its fiber. Then $P_b(1)$ counts histories and $[y^k]P_b$ counts them at fixed burst count. A fixed-length side label needs exactly $\lceil\log_2 P_b(1)\rceil$ bits for any nonempty fiber. Start from queue zero and multiply the following factors.

* For $1^\ell 0$, take $F_\ell=y+\sum_{j=1}^{\ell}y^j$. Either all ones are idle and the final arrival is 1, or a 2 initiates a positive suffix of $j$ unit beats, continued by $j-1$ singleton arrivals and ended by arrival 0.
* For $1^\ell h$, $h\ge2$, take $y([h<B]+[h\le B]\sum_{j=1}^{\ell}y^j)$. The jump costs arrival $h+1$ from zero and $h$ from one. Until reset, every next magnitude $b'$ forces $a=1+b'-q$, multiplying by $y^{[a>0]}$ and setting $q=b'$. Reject out-of-range transitions or a positive final queue.
* A trailing $1^\ell$ from reset contributes 1 under drainage. With free final queue it contributes $1+\sum_{j=1}^{\ell}y^j$, exactly DS's $\ell+1$ at $y=1$. Also allow a forced positive final queue in the preceding case under that convention.

This exhausts all histories since a negative $d$ is possible only at $q=a=0$. If dots and magnitudes are available, the sign is known everywhere, recovering $a$ recursively.

Now $y_0=(3-\sqrt5)/2$ solves $y+y/(1-y)=1$. Each reset factor at $y_0$ is at most 1, since the jump factor is at most $y_0/(1-y_0)$ and deterministic factors are at most one. Kraft gives the claimed rate. At any $y\in(y_0,1)$ some finite $\ell$ has $F_\ell(y)>1$. Repeating that block $m$ times gives Kraft mass $F_\ell(y)^m$ with burst count between $m$ and $m\max(\ell,1)$. A uniform sublinear overhead cannot absorb exponential growth. This rules out every smaller nonnegative rate, by testing an intermediate rate if needed. A free terminal queue costs at most one extra bit since $1/(1-y_0)<2$ and only the final factor can exceed one. Some surcharge is necessary for an exact all-input bound with free termination because a zero-burst input can share its log with another input and cannot take the empty label.

### A sharper large-capacity law

A change of variables also removes the apparent order-$1/B$ correction in E31. Let $t_0$ be the unique strictly positive solution of $t=2(1-e^{-t})$ and $\kappa=(e^{t_0}-1)/t_0^2$. Then
\[
\frac{\lambda_B}{B^2}\ \nearrow\ \kappa,\qquad
\frac{\lambda_B}{B^2}=\kappa\left(1-\frac{t_0^2}{12B^2}+O(B^{-4})\right).
\]
Indeed $x=e^{t/B}$ changes the normalized objective to
\[
f(t)\left(\frac{t/(2B)}{\sinh(t/(2B))}\right)^2,\qquad f(t)=\frac{e^t-1}{t^2}.
\]
This follows by summing the geometric series. For $t>0$ the parenthesis increases strictly with $B$ by the positive power series for $\sinh(u)/u$. Evaluate at the larger cap's minimizer to obtain strict increase of the minima. The cap-2 objective diverges at both endpoints and bounds all others below, so minimizers lie in a common compact interval by comparing to $f(t_0)$. Differentiation gives $\operatorname{sgn} f'=\operatorname{sgn}(t-2+2e^{-t})$ with a simple positive crossing in $(1,2)$ by strict convexity. The objectives converge uniformly there on the compact interval, forcing minimizers to $t_0$. Taylor expansion of the squared parenthesis gives $1-t^2/(12B^2)+O(B^{-4})$ uniformly with its first derivative on that compact interval. Since $f''(t_0)>0$, stationarity and the mean value theorem give a displacement $O(B^{-2})$. Substitution proves the expansion. The oracle encloses the scaled remainder $B^4(\lambda_B/B^2-\kappa(1-t_0^2/(12B^2)))$ in $(-1/10,-7/100)$ **only** for $B=2,3,4,8,16,32,64$. For $1\le t\le2$ the exponential tail from degree 35 is smaller than twice its first term by geometric comparison.

## Audit Q8 • Three decisions about windows

Use exactly PB §§1,4,5.6. There are $T$ windows, $C$ channels, width $W$, integer channel loads in $[0,m]$. In each window the positive layer sizes $h$ count channels above successive levels. Every multiset of at most $m$ sizes in $[1,C]$ is realizable by sorting it decreasingly and using the first $h$ channels per layer. Write $R$ for the total number of layers, $E=\sum h$, $S=\sum h^2$, $n(h)=\lceil h/W\rceil$, $N=\sum n(h)$. Exclude the all-empty matrix. Use the E41 optima, denoting the global optimum by $D$ and the sum of window optima by $D_w$.

### Dyadic SW fails even below raw cost

Set $C=20$, $\gamma=1$, $\beta=0$, $p=6/25$. All channels agree at a tick and ticks are independent. Thus, with $\ell_m(w)=\lceil\log_2m\rceil+\lceil\log_2\binom mw\rceil$,
\[
J_{SW}(m)=\frac1m\left[\frac1{20}+1-(19/25)^m+
\sum_{w=1}^m \binom mw\frac{6^w19^{m-w}}{25^m}\ell_m(w)\right].
\]
This is simply the expected cost per slot, first the window and channel flags and then the payload conditional on weight. For $m=4,8,16,32$, the exact floors of $10^6J$ are $893718,982012,958426,891707$. The first increase would select 4. The optimum is 32. All four beat raw. This refutes the proposed unimodality for minimization without fitting anything to the portal instance.

### Sharp global ratio including all shallow caps

The global maximum $N/D$ is
\[
\boxed{
\begin{cases}
\min(T,C,W), &T\ge W\ \text{or}\ C<W+T,\\[2pt]
1+\displaystyle\max_{1\le d\le m}\frac{\lfloor Td(W-1)/W\rfloor}{d},
 &T<W,\ C\ge W+T .
\end{cases}}
\]
In the first case E43 simplifies to the displayed bound. Directly, $N\le E\le WD$ and $N\le CD$, and $C\le W$ implies at most $D$ layers per window. In the remaining first-case regime $T<W<C<W+T$, pick one tallest channel per nonempty window. If the number $k$ of distinct leaders is at most $C-W$, then $R\le kD$ and $N\le E/W+R(1-1/W)\le TD$ since $k<T$. Otherwise fewer than $W$ channels lie outside the leaders. As $C<2W$, each layer takes at most two waves, and a two-wave layer contains at least two leaders. Charge waves to distinct leader events, giving $N\le kD\le TD$. One event on each of $\min(T,C,W)$ distinct channels in separate windows attains the bound.

For the second case $R\le T\min(D,m)$, so rounding the same layer inequality gives $N\le D+\lfloor T\min(D,m)(W-1)/W\rfloor$. Going above $D=m$ cannot improve this ratio bound. For each candidate $d$, give every window its own leader of load $d$ and in the first window give $W$ further channels load $e=d-\lceil Td/W\rceil\ge0$. The total is $Td+We\le Wd$, the longest chain has length $d$, and $N=Td+e$. This proves equality. For $(T,C,W,m)=(2,11,9,8)$ the answer is $11/4$ versus the uncapped $25/9$.

### The sharp Gini curve, including interpolation

Write $g=S/E=C(1-G)$ for event-weighted Gini as in E44. Fix $C,W,m$, let the number of windows vary, and take rational $1\le g\le C$. The following is an exact finite formula at **every depth cap**. For each single nonempty window type listed by its layer multiset, form
\[
(X_i,Y_i,Z_i)=(E_i,S_i,N_i)/D_i,\qquad D_i=\max(R_i,\lceil E_i/W\rceil),\qquad u_i=Y_i-gX_i.
\]
Then the sharp ratio $N/D_w$ is the maximum of
\[
\{Z_i:u_i=0\}\ \cup\
\left\{\frac{u_jZ_i-u_iZ_j}{u_j-u_i}:u_i<0<u_j\right\}.
\]
Indeed averaging with weights proportional to $D_i$ imposes the single extra equality $\sum p_i u_i=0$ on the probability simplex. At a maximizing vertex at most two types have positive mass, since otherwise a nonzero perturbation in the kernel of the two equality rows is possible in both directions. Interpolation gives the formula. Rational weights are realized by counts proportional to $p_i/D_i$ after clearing denominators. Extremal sizes 1 and $C$ ensure feasibility. If $T$ is fixed too, the exact attainable values are given by the monomials $a^E b^S c^N d^{D_w}$ of $(1+\sum_i a^{E_i}b^{S_i}c^{N_i}d^{D_i})^T$ with $S=gE>0$, by independent window selection. Take the largest $N/D_w$ among them.

**Closed form when $m\ge C-1$, including $C=9,W=m=8$.** If $W=1$ or $C\le W$ the ratio is 1. Otherwise put
\[
H=W+1,\quad L=1+W\lfloor(C-1)/W\rfloor,\quad
a(v)=1+(W-1)v/W,\quad s=\max(1,\lfloor(g+1)/2\rfloor).
\]
Read the rows in order, taking the first applicable one. Set $U=s(g-s)$ in row one, $j=\lfloor W(H-g)\rfloor$ in row two.

| Range | Exact largest $N/D_w$ |
|---|---|
| $g\le H-s/W$ | $1+U/(H(H-g)+U)$ |
| $g\le a(H)$ | $1+[j(j+1)+W(g-2j-1)]/[(H-j)(H-j-1)]$ |
| $g\le a(L)$ | $2-1/W$ |
| $g\le a(C)$ | $2-1/W-[W(g-1)-(W-1)L]/[W(C-1)]$ |
| $g>a(C)$ | $W[1-(g-1)(C-\lceil C/W\rceil)/(C(C-1))]$ |

Here is a proof of all five pieces. In any sum we may bound $R\le D_w$, $E\le WD_w$. A useful window of mean layer size $W$ uses sizes $i<W<v$, in counts $v-W$ and $W-i$ respectively, with depth $v-i\le C-1$. Its $g$ equals $W+(W-i)(v-W)/W$ by direct substitution. In particular $(i,H)$ gives $H-i/W$ and $(1,v)$ gives $a(v)$. We write pairs here for these mean-$W$ windows. Mixing two windows interpolates $g$ with event weights and realizes any intermediate rational $g$.

1. Over integers $h\ge1$, $U=\max h(g-h)$ by completing the square. Hence
   \[
   n(h)-1\le \frac{h(h-g)+U}{H(H-g)+U}.
   \]
   Up to $W$ this follows from the maximum, and at $H$ there is equality. For each subsequent step of $W$ from $H$ the numerator increases by at least $W(2H+W-g)$, greater than the denominator because $U\le g^2/4$, $g<H$, and $W(2H+W-g)-H(H-g)-g^2/4=2W^2-1+g-g^2/4>0$. Between jumps the numerator is increasing. Summing cancels $S-gE$. Equality follows by mixing the singleton size $s$ with $(s,H)$ since $s\le g\le H-s/W$, $s<W$ on this branch.
2. Now $1\le j<s$ and $2j+1\le g$. For integer layers,
   \[
   n(h)-1\le\frac{(h-j)(h-j-1)}{(H-j)(H-j-1)}.
   \]
   The numerator is nonnegative for integers. At $H$ equality holds, and at $kW+1$ both factors are at least $k$ times their values at $H$ for $k\ge1$. Summing gives the second row, using $g-2j-1\ge0$. Mix $(j,H)$ and $(j+1,H)$ to attain it, using just $(j,H)$ at $g=H-j/W$. The endpoint with $j+1=W$ can only occur when no second window is needed.
3. $n(h)\le 1+(h-1)/W$ gives the third row. Mix $(1,H)$ and $(1,L)$, both using only sizes congruent to 1 modulo $W$.
4. Here $C>L$. Improve the preceding inequality to
   \[
   n(h)\le 1+(h-1)/W-(h-1)(h-L)/(W(C-1)).
   \]
   The change is nonnegative up to $L$. Above $L$ the subtracted amount is at most $(h-L)/W$ and the wave count is constant. On summing, the coefficients of $R$ and $E$ are $(W-1)/W-L/(W(C-1))$ and $(C+L-g)/(W(C-1))$, both nonnegative. This gives row four, sharp by mixing $(1,L)$ and $(1,C)$.
5. Set $b=(C-\lceil C/W\rceil)/(C(C-1))$. The layer bound $n(h)\le h[1-b(h-1)]$ holds through $L$ by the third-row bound and $b\le(W-1)/(WL)$. To verify the latter, multiply through by $WLC(C-1)$ and write $r=C-L$. The difference of the two sides is $r[(W-2)L+(W-1)(r-1)]\ge0$. On $[L,C]$ the parabola is concave, meeting the constant wave count at $C$ and dominating at $L$. Summing and using $E\le WD_w$ proves the final row. Mix $(1,C)$ with a window of $W$ layers all of size $C$, whose optimum is $C$.

For bytes this recovers $41/25$ at $g=8$ and gives $137/75$ at $g=43/5$. The oracle checks the closed curve independently by splitting the unconstrained normalized layer simplex at mean $W$. On each side the normalization $\max(R,E/W)$ is linear, so the normalized triples are convex combinations of single-height and crossing-pair vertices. These are precisely the simplex vertices and edge intersections with the cut. Scaling clears integer denominators and rounding, so the two-type formula on them supplies an independent unbounded-depth oracle.

**Why-peel and controls.** The observable matters first. An unconstrained terminal beat run gives $\ell+1$ alternatives, while the same drained run gives one. Reset factors explain the change. A binary timestamp loses magnitude and the wrapped excursions restore the entire dot-rate obstruction. The two quadratic units arise from distinct equations. In wave scheduling, choosing a different denominator changes the extremizers, a depth cap changes the admissible rational denominators, and integer layer sizes change the moment inequality between E44's points. The checks use exhaustive small arrival words, a second polynomial elimination, independent load matrices and vertex enumeration, plus 96 seeded row permutations keeping every window's load histogram fixed. The permutations are controls for a universal inequality, with no significance claim. These results concern the PB model and the DS observation convention. They do not identify hidden archive timestamps, a stochastic source, or a hardware speedup.



<a id="plays"></a>

## Q3 • How many histories can the same clock readings hide?

RAW 194–218 distinguishes a visible weight from its supporting string. SP §§2–3 and DS's bystander lemma cover a scalar relay and a two-input meeting. Three different questions arise even with known costs. A **binding parent** attains the maximum. A **policy** chooses one binding parent, including at ties. An **arrival history** gives the actual source times. Here is a separate test for each. The ingredients are standard graph and max-plus arguments (N0). The combinations and specializations below are additions to the checked audit, with no priority claim.

### All times recorded

Write each nonroot time as $t_v=\max_{e:u\to v}(t_u+c_e)$, splitting fixed release alternatives into root edges. Subtract known service times first if the log gives completion times. Reject a violated equation. Put $P_v=\{e:t_v=t_u+c_e\}$. The entire set of binding parents is observed exactly. If the mechanism silently picks one, a DAG admits

$$N=\prod_{v\ \mathrm{nonroot}}|P_v|$$

policies. Each choice is local and following chosen edges backwards must reach a root. Thus uniqueness requires precisely one binding input per nonroot. A predetermined public tie rule removes this ambiguity.

For a finite network with cycles, use the least schedule supported from given roots, and count policies whose parent chains reach roots. First check tight reachability of every vertex from some root. This is necessary and sufficient for a finite feasible fixed point to have a witnessing root path to every vertex, hence to be least when all nodes are reachable in the original network. Indeed path sums lower-bound every schedule, a tight path attains the bound, and a feasible schedule excludes positive cycles, so longest finite path values are attained on simple paths and give the least schedule.

Make a matrix $L$ indexed by nonroots, its row at $v$ equal to $\sum_{e\in P_v}(\mathbf e_v-\mathbf e_u)$ with root coordinates zero. Then **$N=\det L$**. By multilinearity each policy contributes a determinant. A selected cycle sums its rows to zero. Otherwise ordering by distance from the selected roots makes a triangular matrix with unit diagonal. This is the rooted matrix-tree argument. An incoming tight edge $u\to v$ is selectable iff a root can reach $u$ in the tight graph with $v$ deleted. Necessity follows from the selected path. For sufficiency append the edge to such a simple path and keep extending the reached vertices, starting also with all roots. Tight reachability ensures termination. Hence the count is one exactly when each nonroot has one selectable edge.

### Only some times or beats recorded

For each gate, branch over its **nonempty set of maximizers**. Put equality on selected edges and strict inequality on all others. For a policy alone, branch over one edge and allow weak inequality on all others, so a policy realizable under several tie patterns is counted once. For the cyclic version require root reachability of the chosen graph. Full comparisons among losing inputs, if wanted, are handled by branching over ordered tie classes of arrivals at the gate. Measured times are equalities to an origin. At a binary gate with observed beat $b$, both inputs tie if $b=0$. Otherwise the losing arrival is exactly $t_v-b$. Add both directions of each equality as lower bounds.

For these constraints over real times define a bad cycle as one of positive total weight or zero total weight containing a strict edge. The exact finite count of feasible discrete histories is

$$N=\sum_{\text{distinct candidate histories }H}
  [\,\text{the difference graph of }H\text{ has no bad cycle}\,].$$

For a policy alone with unsigned binary beats, a selected edge and the beat fix the other arrival even at a tie. For more general hidden annotations count a history once when **some** compatible completion passes. The test is necessary by summing inequalities. For sufficiency add a common positive $\epsilon$ to strict edges small enough to keep every negative simple cycle nonpositive. Finitely many simple cycles suffice by decomposition. From a new zero-cost source to all vertices take longest paths, then translate to fix the origin. These potentials satisfy all constraints. On integer data and integer times replace strict lower bounds by their successors instead. Thus this is an exact graph criterion even for incomplete logs, potentially exponential in the number of gates. It counts branch histories. A continuum of latent arrival times can realize the same branch.

For every finite nonempty fiber, with the observation available at the encoder and decoder, the minimum fixed-width supplementary record is $\lceil\log_2 N\rceil$ bits, by pigeonhole and indexing. If a single width must work across observations take the maximum. This makes no distributional assumption.

**A closed count with shared arrivals.** Suppose each binary meeting records its maximum $M$ and beat $b$ and shares raw parent times with other meetings, with known additive edge delays $c$. All gate outputs are logged here, so if an output feeds another gate its time is pinned. When $b>0$ the two possibilities for each parent time in this meeting are the increasing pair $(M-b-c,M-c)$, with opposite choices on the two sides. Give the meeting one bit, the index chosen on its first side. A tie pins both times. Equate all occurrences of each raw parent. Equal two-element lists give a parity equation between meeting bits, accounting for the side on which the parent occurs. Lists intersecting once pin the involved choices. Disjoint lists are impossible. Known times are singleton lists.

On the graph of parity equations, propagate from a reference bit in each component. Any inconsistent cycle or conflicting pins give zero histories. Otherwise there are exactly **$2^f$** orders for $f$ components without a pin, since each free component can be flipped independently. This proves the bystander's one-bit law for a single positive beat and explains why one bit per audible beat can overcount. Three undelayed pairs around a triangle all showing $(M,b)=(1,1)$ are impossible. A four-cycle has two orders and two disjoint pairs have four.

### Source times from a boundary log

On a DAG collapse paths to $A_{ji}$, the largest delay from source $i$ to observed vertex $j$, omitting unreachable pairs. Topological substitution gives $y_j=\max_i(A_{ji}+x_i)$. Fixed alternatives count as singleton sources. Assume every observed row has some input. For independent finite source alphabets $D_i$ set

$$z_i=\min_{j:A_{ji}\text{ present}}(y_j-A_{ji}),\qquad
S_i=\{j:A_{ji}+z_i=y_j\},\quad n_i=|D_i\cap(-\infty,z_i]|.$$

Take $z_i=+\infty,S_i=\varnothing$ for unused columns. Every source must satisfy its cap and every row must be covered by some column attaining its cap there. Inclusion-exclusion over uncovered rows therefore gives exactly

$$N_x(y)=\sum_{J\subseteq\mathrm{rows}}(-1)^{|J|}
\prod_i\left(n_i-[z_i\in D_i,\ S_i\cap J\ne\varnothing]\right).$$

This also gives an efficient uniqueness criterion. Reject an empty capped domain or failure of all available cap columns together to cover. Use all capped maxima. A source with two or more available values is forced iff it alone covers some row at that vector. Otherwise it may be lowered alone. The same reasoning works for compact interval boxes.

Global injectivity on a real box $[\ell_i,u_i]$ requires and suffices that every varying column $i$ have a row with

$$ A_{ji}+\ell_i\ \ge\ \max_{h\ne i}(A_{jh}+u_h),\qquad A_{ji}\text{ present}.$$

That row always reads the column. Conversely, fix the others at their upper endpoints. If every available row strictly masks the lower endpoint, a small increase leaves all observations unchanged. For finite ordered alphabets replace the left endpoint by the second smallest value and demand strict superiority. The row then distinguishes every value from the second onward and separates the smallest from all of them. If it fails, the first two values collide with other inputs maximal. On all of $\mathbb R^m$ each varying column thus needs a row with no competitor, by making competitors arbitrarily high. Tropical full rank alone fails. The matrix with diagonal $0$ and off-diagonal $-1$ has a unique maximizing permutation but sends both $(0,-2)$ and $(0,-3)$ to $(0,-1)$.

## Q4 • All displacements, including the next bell

For a feasible baseline $t$ put $s_{uv}=t_v-t_u-c_{uv}\ge0$. Freeze **any chosen subset** of the initially tight edges by adding their reverses with slack zero. Give the resulting directed graph edge lengths $s_{uv}$ and write $d_v$ for shortest distance from the thumb $r$, with unreachable distance infinite. Among schedules weakly above baseline with $r$ raised by $h\ge0$, the coordinatewise least displacement is

$$p_v=(h-d_v)_+.$$

Indeed $p_v\ge p_u-s_{uv}$ along every edge gives the path lower bound. The distance triangle inequality proves simultaneous attainment. Pinned coordinates permit the lift exactly while each pin has $d_v\ge h$. For a least baseline in SP Proposition 4 with unchanged lower bounds, increasing the thumb constraint already implies no coordinate can fall. For downward forcing **with movable releases**, take shortest distances on reversed edges and negate the formula to obtain the greatest schedule weakly below baseline. Any retained lower bounds have to hold at this greatest schedule. This downward convention is different from recomputing the free earliest schedule after changing a release.

The moved vertices are precisely $d_v<h$. A small lift sees just the forward tight cone, or the undirected tight component when all old ties are frozen. More generally freezing changes the result at a given vertex iff it strictly shortens the distance **and** the new distance is below $h$. Equality of the two distance profiles is necessary and sufficient for equality at all lifts.

The new slack is $s_{uv}+p_v-p_u$. A positive-slack edge becomes tight precisely if $d_v=d_u+s_{uv}<\infty$ and $h\ge d_v$. A zero-slack edge stays tight if $d_u=d_v$, otherwise it releases immediately after $h=d_v$ because $d_v<d_u$. These statements follow by splitting the positive parts at $d_u,d_v$. They distinguish arrival at equality from first visible motion. The trajectory visits active faces of the difference polyhedron, with no claim to traverse its whole face lattice. For instance two identical edges out of one thumb into two leaves at equal slack activate together even though lifting just one leaf separately allows only one of the two constraints to be tight.

## Q9 • What the two acts of Marionettes determine

**The two acts do not identify the table.** RAW 190–288 is a draft and explicitly questions the bell rule. Use the rest and score conventions of OI §1.5 and the study verifier's theatre function. Work with job **starts**, which shift just as their finishes do. A fixed job duration adds the same amount before and after. Normalize the first A release to zero, first A and B costs to one, B release to $2+h$ and invisible last C cost to one. The early tie at $h=-1$ gives the baseline B release of 2. At $h=1$ the B1 finish is 4, so the A2 tie forces its duration 3. Let

$$(x,y,z,u,v,w)=(d_{A3},d_{B2},d_{B3},d_{C1},d_{C2},C_0).$$

In the bounded experiment the durations are integers 1 through 4 and $w$ is 0 through 8. From the grid the A starts are $(0,1,4)$ and

$$
\begin{aligned}
 B_1&=\max(1,2+h), & C_1&=\max(w,B_1+1),\\
 B_2&=\max(4,B_1+1), & C_2&=\max(C_1+u,B_2+y),\\
 B_3&=\max(4+x,B_2+y), & C_3&=\max(B_3+z,C_2+v).
\end{aligned}
$$

**Elimination before enumeration.** The old test asks that only B1 rise at $+1$, B2 but still no C2 at $+2$, C2 by $+3$, and C3 first at $+5$. For arbitrary positive integral costs put $m=\max(u,y)$. Exactly the following conditions suffice and are necessary.

$$w+u=5+m,\qquad x+z=3+\max(y+z,m+v).$$

For $h\ge0$, C2 is $\max(w+u,4+y,3+m+h)$. Its switch at 2 forces $5+m$ as constant term, larger than $4+y$, giving the first equation and $w\ge5$. C3 now has constant candidates $4+x+z,4+y+z,5+m+v$ and moving term $3+\max(y+z,m+v)+h$. A switch at 4 requires the first constant to equal the moving term at 4, since both other constants are smaller. This gives the second equation. It implies $x\ge y+3$ so B3 cannot move early. Substitution verifies the remaining conditions. Switching at an integer is inferred here from integral times and unit positive slope. The equations give 306 solutions over costs 1 through 6 and $0\le w\le8$. For example $(5,2,1,1,1,6)$ makes B1's finish meet the C release at $+3$.

In the bounded experiment $x\ge y+3$ forces $x=4,y=1$. Then $m=u$ and the complete solution is

$$(4,1,z,u,v,5),\qquad 1\le u,\ 1\le v,\quad u+v\le1+z,\quad z\le4.$$

The four nonnegative gaps $u-1,v-1,1+z-u-v,4-z$ sum to 3 and recover the table. Hence $\binom63=20$ by stars and bars. For all twenty the free displacements in order B1, B2, B3, C1, C2, C3 are

$$\big(\max(-1,h),(h-1)_+,(h-4)_+,(h-2)_+,(h-2)_+,(h-4)_+\big).$$

Thus at $-1$ the first tile catches the thumb and at $-2$ further earliness is useless. At $+1,+2,+4$ the contacts occur. At $+5,+6$ all B and C jobs advance with the thumb and A stays still. At $+3$ no new string tightens, by the equalities below and the grid. A job's start moving and a specific string's becoming taut need separate tests.

**Glass.** Include one movable release hand for each station. Freeze every initial tight edge. Its components are the B hand with B1, the A hand with all A jobs plus B2, B3 and C3, and the C hand with C1 and C2. The directed intercomponent slacks from B to A and C are 1 and 2, from A to C via B2 are $u$, from C to A via C2 are $3+z-u-v\ge2$, and from A to B via A1 are 1. Consequently for $h\ge0$ the components move by $h,(h-1)_+,(h-2)_+$ respectively. At $+2$ A follows, at $+3$ all three hands are moving, and nothing else separates the tables through $+6$. On withdrawal to $-1,-2$ with the other hands free, reversed distances give B moving by $h$, A by $\min(0,h+1)$ and C stationary. The A1 string catches at $-1$, forcing A1 down on the next step. Pinning A instead makes $-2$ infeasible, and pinning it on raising blocks $+2$. A literal demand for A1 to drop already at equality would contradict this convention. The source's final question about lowering from a raised pose leaves any extra hysteresis unspecified.

**Which string actually touches?** At $+2$, B2's finish is 6 and C1's finish is $5+u$. The literal B2 to C2 contact requires $u=1$. At $+4$, B3's finish is $8+z$ and C2's finish is $7+u+v$. Requiring both paths to C3 to tie adds $u+v=1+z$. B3 already contacts the second tile at $+4$ without that extra assumption.

| Observations retained | Tables | Affine constraint rank in six unknowns | Remaining dimension |
|---|---:|---:|---:|
| Movement and the three hands’ responses as above | 20 | 3 | 3 |
| Also literal B2 to C2 contact | 10 | 4 | 2 |
| Also C2 to C3 contact | 4 | 5 | 1 |

The last two counts set one and then two simplex gaps to zero. Each remaining simplex has affinely independent corners given by putting all 3 in one remaining gap. In the strongest reading the null direction is $(0,0,1,0,1,0)$, with four tables $(4,1,z,1,z,5)$ for $z=1,2,3,4$. Both competing C3 arrivals shift by exactly the same amount when $z$ changes. All string contacts and relative motions therefore coincide, even between the indicated steps. A single absolute C3 start at rest, $8+z$, distinguishes them. The missing observation is an absolute level.

## Bronze dials • From the census to a minimal recognizer for every word

RAW 312–416 describes the five programs. SP Proposition 5 **already proves** the all-$n$ fastest formula. Let $b\ge1$, $n\ge1$ and let a beat be a nonempty consecutive block visiting each buffer at most once. For round robin the permitted lengths are $1,\dots,b$. If $z$ marks transfers and $t$ beats, arbitrary sequences of such blocks, including the empty word, give

$$D_b(z,t)=\frac1{1-t(z+\cdots+z^b)},\qquad
[z^nt^k]D_b=\sum_{j=0}^{\lfloor(n-k)/b\rfloor}(-1)^j
 \binom{k}{j}\binom{n-bj-1}{k-1}\quad(1\le k\le n).$$

Expand $z^k(1-z^b)^k/(1-z)^k$ to obtain the coefficient. For $k=\lceil n/b\rceil$ and $r=kb-n<b$, the deficits from $b$ are a weak composition of $r$ into $k$ parts, automatically below $b$. Their count $\binom{k+r-1}{r}$ is one iff $k=1$ or $r=0$. Summing over $k\ge1$ at each fixed deficit gives the fastest-count series

$$\sum_{r=0}^{b-1}\frac{z^{b-r}}{(1-z^b)^{r+1}}.$$

For a prefix of a round robin with each symbol doubled and $b\ge2$, exactly $a=\lfloor(n-1)/2\rfloor$ disjoint boundaries permit overlapping two transfers. Its beat polynomial is $t^{n-a}(1+t)^a$ by independent choices. The one-buffer case is $t^n$. Thus for prefixes of the five infinite programs the combined beat polynomial is

$$t^n+2t^{n-a}(1+t)^a+[z^n](D_2+D_4).$$

At $n=8,t=1$ this yields $1+8+8+34+108=159$. Applying the old page rule $1+2\sum_{i=1}^n w_i$ to the respective prefix counts gives $17,61,61,175,447$, hence $6+159+761=926$.

**Arbitrary buffer order.** Greedily take longest legal beats from the left, or from the right. Both are fastest. Every fastest cut vector lies coordinatewise between the two, so uniqueness holds iff the two vectors agree. Indeed the farthest legal end from a cut is nondecreasing in the cut, since suffixes of legal beats remain legal. By induction the left greedy frontier is at least as far as any other after each beat, stopping at the end. Reverse the word for the other bound.

**Exact automaton size.** Encode each transfer by $o$ and each beat boundary by $t$ with no terminal tick. For a fixed word $w$ of length $n$, its minimal partial DFA has

$$\boxed{\,2n+\sum_{\substack{i<j,\ w_i=w_j\\w_i,\ldots,w_{j-1}\ \mathrm{distinct}}}(j-i-1)\,}$$

states. Add one dead state for a total DFA. In particular, with $b$ distinct symbols used the sharp upper bound is $2n+(b-1)(n-b)$, attained exactly by repeating a permutation of those symbols up to truncation.

*Proof.* Count distinct nonempty continuation languages of valid prefixes. A recognizer must distinguish unequal languages, and using these languages as states works by taking the next-symbol quotient. Different numbers $p$ of completed transfers need different numbers of remaining $o$ symbols. There is one ready state at each $p=0,\ldots,n-1$ and one terminal state. For $1\le p<n$ an open beat can tick immediately, distinguishing it from ready. Its entire continuation language depends only on the maximum number of further consecutive transfers it can accept before a tick or end. Every smaller number followed by a legal tick resets the history. Different maxima are distinguished by the longer extension, finished with singleton beats if needed.

The possible open beats are the distinct-letter suffixes ending at $p$, starting with the singleton and extending to the left. This gives at least one open state per $p$, hence $2n$ states so far. The extension maximum can only decrease as a letter $w_i$, $i<p$, is prepended. It drops strictly exactly when the old suffix could extend through a later occurrence $j>p$ of $w_i$ and the new suffix is itself legal. Equivalently $w_i=w_j$ and $w_i,\ldots,w_{j-1}$ are distinct. That pair contributes once for each $i<p<j$. This proves the sum. There are $n-b$ consecutive repeat pairs and each contributes at most $b-1$. Attaining the bound requires every repeat to occur exactly $b$ steps after its predecessor. Thus the first $b$ letters are distinct and all subsequent letters repeat at distance $b$. The converse follows immediately.

The five sizes are $16,16,16,22,28$. As an exact matched control, permute the two nonconstant multisets uniformly. Among the 70 orders of four copies each of A and B, 8 yield eight rhythms and 2 yield 34. Among the 2,520 orders with two of each of four letters, 24 yield eight and 24 yield 108. These are sampling populations for a change of order, with no inference of hidden intent. The maximum rhythm count also characterizes round robin here, since every legal block has length at most $b$ and attaining the full composition count requires every block of length $b$ to be legal, by surrounding it with singletons. Adjacent length-$b$ windows then force periodicity.

### Why-peel and independent checks for these sections

| Problem | T1 • what could fail | T2 • representation | T3 • inverse or quotient | T4 • certificate |
|---|---|---|---|---|
| Who waited | Ties and hidden clocks encode different information | Tight edges or signed meetings | Delete a vertex, propagate parities or cap each source | Rooted determinant, cycle test, $2^f$, inclusion-exclusion and rank counterexample |
| Glass | A pinned release can make a pose impossible | Directed slack lengths | Reverse tight edges, then reverse all for withdrawal | Path lower bound attained at every vertex |
| Score | Motion can be mistaken for contact | Eliminate max branches | Quotient out a common final delay | Four indistinguishable tables even with both extra contacts |
| Dials | Eight transfers hide nonuniqueness at other lengths | Deficit series and cut vectors | Identify prefixes with equal continuation languages | Strict drops count repeated endpoints exactly |

The independent oracle uses parent maps on all 304 reachable four-vertex rooted graphs in its loop-free family, full source grids for 225 two-by-two maps, partially observed two-gate schedules and 672 shared-meeting cases. It minimizes over feasible signed shifts in 3,000 tests and recomputes the score by direct starts, contact traces, relaxation and rational affine ranks. It enumerates rhythms by cut masks, minimizes via actual continuation sets on all 1,092 nonempty ternary words through length six, checks beat layers through length 12, enumerates both permutation populations and replays 64 fixed-seed matched draws. These finite tests exercise the proofs and their boundary conditions.


<a id="codes"></a>

## Q7 · What the second message costs

### A graph answer for every single-error packing

Fix a binary length-$n$ primary code $C$ with minimum distance at least three. Each primary message $c$ has $M$ equiprobable tags, each choosing a distinct position $i$ to flip. Decode exactly when the received word is in the transmitted set. Measure detection for one further *uniform* bit flip and uniform primary messages, before using any semantic constraints. This is the natural one-line version of SP §5. Different noise models give different frontiers.

Form a graph on $(c,i)$, with an edge when $c+e_i$ and $c'+e_j$ differ in one place. All these words are distinct by sphere packing. There are no internal edges at one center. The cross edges occur exactly when the centers differ on a triple $D$, with $i,j$ two distinct members of $D$. Indeed the two chosen flips must remove two of at least three disagreements. For vertex sets $S$ selecting exactly $M$ tags per center put
$$
Z(\mathbf u,t)=\sum_{S\subseteq V}t^{|E(S)|}\prod_{(c,i)\in S}u_c,\qquad
D_{\max}(M)=1-\frac{2\operatorname{ord}_t[\prod_c u_c^M]Z}{n|C|M}.
$$
Here the order is the smallest exponent after coefficient extraction. Each edge counts two silent directed flips. The polynomial lists all designs with nonnegative multiplicities, so this finite, possibly exponential formula is an attainable exact tradeoff for $\log_2 M$ tag bits. For the worst transmitted word replace twice the edge count divided by $|C|M$ by the maximum induced degree, minimized over the same sets. For a **common** position menu $A$, the edge count simplifies to
$$
\sum_{\{c,c'\}:d(c,c')=3}2\binom{|A\cap\operatorname{supp}(c+c')|}{2}.
$$
Thus any code of distance at least four admits all $n$ tags with detection one. The distinction is contact of the radius-one balls, not unused volume alone. For example $\{0000,0111\}$ and $\{0000,1111\}$ have equal unused volume but six versus zero silent edges with all four tags. The oracle exhausts the per-center menus on these examples and a four-center length-five code.

For a **block** of $l$ independent primary words, one misread bit in the entire block can always be detected with $n^{l-1}$ tags. Choose position sequences whose sum is zero modulo $n$, solving for the final digit. Any admissible one-bit change of a transmitted word must change its position label by the triple rule. The check catches that change. The upper bound $n^l$ gives asymptotic capacity $\log_2 n$ per primary word at perfect single-flip detection. No reliability claim for a positive fraction of corrupted lines follows.

### The vow has a second, optional error detector

RAW 2340–2437 supplies the parity sets, alphabet, radix and poem. Under E57 let $H_i$ be the three incidence bits of column $i$ in the displayed order. They are the seven distinct nonzero elements of $\mathbb F_2^3$. The three check columns span and the kernel has 16 words, distinguished by their first four letters. Sending $c+e_i$ gives syndrome $H_i$. Another flip $j$ gives zero exactly if $j=i$. Otherwise $H_i+H_j=H_k$ for a unique $k\notin\{i,j\}$. As $j$ varies over the other six positions so does $k$. Correction now changes the primary by $e_i+e_j+e_k$. This proves both $112/784=1/7$ and the corruption of both messages in the other cases. Addition here is binary vector addition. The base-seven digits are a separate labeling. A common $M$-position menu gives $1-(M-1)/7$.

The extracted primary is `IDOOURSLEAR`, with spacing and punctuation supplied by the story. The one-based positions `24424675367` give zero-based `13313564256`, hence $422106915$ in decimal, or `YOURS.` in the posted alphabet. There are $N=28^6$ possible six-character words, with $7^{10}<N<7^{11}$. If six characters are required, reject numerical values at least $N$ as well. This extra test is a proposed decoder, not evidence of what the recipient used.

For place value $f=7^i$, write $N\bmod 7f=af+b$ with $0\le b<f$. Only the final incomplete block of length $7f$ can leak across the cutoff. Of its $f$ digit lines, $b$ contain $a+1$ accepted digits and $f-b$ contain $a$. Thus the number of extra rejected substitutions in this place is
$$
L_i=b(a+1)(6-a)+(f-b)a(7-a).
$$
Each alternative digit has exactly one physical flip. For a uniform word the fraction caught becomes
$$
\frac{11N+\sum_i L_i}{77N}=\frac{2185}{9856}.
$$
For the actual poem, changing the most significant digit rejects five more possibilities and changing the next rejects two more. All others stay in range. This gives **18/77**, verified by the 77 individual flips.

**Optimal remapping at the same payload.** Choose any common set of $M$ tag strings in $[q]^l$, with a channel having one immediate rejection and one flip to every other digit per place, as above for $q=7$. Write $M=tq^{l-1}+r$, $0\le r<q^{l-1}$. Each coordinate direction partitions the words into $q^{l-1}$ cliques. A line of size $s$ costs $\binom{s}{2}$ silent edges. Moving one point from size $a$ to size $b\le a-2$ decreases the sum. Therefore the minimum in each direction occurs at sizes $t,t+1$. Take $t$ entire classes of coordinate sum modulo $q$ and any $r$ points from the next class. Every line meets each class once, so all minima hold simultaneously. Hence
$$
D^*(M)=1-\frac{2\left(q^{l-1}\binom t2+rt\right)}{qM}.
$$
For $M=N,q=7,l=11$, this is **$12641/14336$**. Enumerating classes, then free digits in lexicographic order, supplies an encoder and its inverse. This improves the range check while retaining every six-character payload. It assumes the same tag set for every primary sequence. If the set can depend on primary contents, apply the induced-edge optimization to the product graph instead.

### Singing Lear · What is forced and what is modeled

RAW 2320–2332 says a **symbol** records the parities of L and I and the fourth symbol on each line is determined. Neither the complete lyrics nor a truth table survives in the capture. AS §E already identifies the single-parity tensor cube. The following is exact under **bitwise even line parity**, an assumption stronger than mere recoverability. Each plane of bits gives a binary $[64,27,8]$ code. The full pair model has 27 independent two-bit symbols, hence 54 information bits. Nothing here reconstructs a recording or proves which particular array appeared.

Let $U=\ker(\mathbf1^T:\mathbb F_2^4\to\mathbb F_2)$ and $C=U^{\otimes3}$. The 27 tensors of $e_i+e_3$ for $i<3$ in each factor restrict to a basis on the inner $3^3$ box. Every line sum vanishes. Conversely the inner box forces every symbol, in increasing number of coordinates equal to 3, so the parity kernel is exactly $C$. The dual is
$$
C^\perp=(\langle\mathbf1\rangle\otimes V\otimes V)
 +(V\otimes\langle\mathbf1\rangle\otimes V)
 +(V\otimes V\otimes\langle\mathbf1\rangle),\quad V=\mathbb F_2^4.
$$
These are precisely the line checks. Their rank is 37 by dimension, giving eleven dependencies among 48 rows. Slice along one axis. A nonzero word needs at least two nonzero slices, each a smaller parity product. Equality forces exactly two identical slices. Induction from distance two proves distance eight with exactly $\binom42^3=216$ minimum supports, the $2\times2\times2$ boxes. For two bits under symbol distance the same argument gives three possible constant nonzero corner labels per minimum support.

**Permutation group.** Two distinct sites differing in $h$ coordinates occur together in $3^{3-h}$ minimum supports, because each common coordinate has three partner choices. Thus every permutation automorphism preserves Hamming adjacency on $[4]^3$. The maximal cliques are axis lines, since neighbors differing from a point in different coordinates are not adjacent to one another. After the origin is sent to the origin, permute its three lines and the three nonorigin sites on each. This exhausts the stabilizer. Indeed distances to the origin give support size, and distances to each single-axis site distinguish a matching nonzero coordinate, a different nonzero coordinate and zero by changes $-1,0,+1$. The stated operations are realized by independent alphabet permutations and axis permutations. Hence the full coordinate group is $S_4^3\rtimes S_3$ of order 82,944, also the coordinate group of the dual.

**Full enumerator.** Write $W_C(x,y)=\sum_i A_i x^{64-i}y^i$. Here are all nonzero coefficients up to the middle. Reflect by $A_{64-i}=A_i$ because the all-ones array belongs to the code.

| $i$ | 0 | 8 | 12 | 14 | 16 | 18 | 20 | 22 | 24 | 26 | 28 | 30 | 32 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| $A_i$ | 1 | 216 | 1728 | 6912 | 24732 | 97536 | 395712 | 1128960 | 3706344 | 7755264 | 16818048 | 22468608 | 29409606 |

For a reproducible coefficient proof, let $P=U^{\otimes2}$, of size 512. Four slices must XOR to zero. Pair them by common sum $z$. Thus
$$
W_C(1,t)=\sum_{z\in P}\left(\sum_{a\in P}t^{|a|+|a+z|}\right)^2
=\frac1{512}\sum_{\chi\in\widehat P}\left(\sum_{a\in P}\chi(a)t^{|a|}\right)^4.
$$
The second identity averages the sign of the slice sum over characters, cancelling every nonzero sum by pairing characters. The oracle evaluates both expressions, using base $2^{28}$ for the second so no final coefficient can carry. Each coefficient is at most $2^{27}$. The same orthogonality over $C$ gives the classical [MacWilliams identity](https://encyclopediaofmath.org/wiki/MacWilliams_identities)
$$
W_{C^\perp}(x,y)=2^{-27}W_C(x+y,x-y).
$$
Indeed average $(-1)^{c\cdot v}$ over $c\in C$, then sum over $v$ coordinate by coordinate. The oracle prints the entire dual coefficient list and inverts the transform. The first terms are $1+48t^4+192t^6+2304t^8$, so the line checks are all minimum dual words.

**Exact syndrome decoding.** Label each site by its three incident lines, a weight-three column $H_i$ of the 48-row check matrix. XOR these labels for the error set. Reject unreachable syndromes. To decode all weights start $P_0(0)=1$ with all other entries zero, and update
$$
P_{i+1}(s)=P_i(s)+tP_i(s\oplus H_i).
$$
This splits on inclusion of site $i$. The first nonzero coefficient counts all minimum-weight explanations. Trace the two terms back to list them. This exact algorithm can be exponential, with $2^{37}$ reachable syndromes. Through weight three all $1+64+2016+41664=43745$ syndromes are distinct by distance.

For weight four a different explanation of equal or smaller weight must be disjoint, also weight four, and together the two sets form a minimum box. A four-set spanning all three coordinate pairs determines one box. In each box $70-6=64$ such sets remain after taking out the faces. Each complementary pair is a doubleton, giving $216\cdot64/2=6912$ syndromes. A face fixes two pairs and the remaining direction. The four parallel faces over the same pairs are alternatives, giving $3\cdot6^2=108$ syndromes of multiplicity four. All other $621120$ weight-four errors have unique minimum explanations. This classifies the **entire first ambiguous shell**.

**Bursts in lexicographic order $16i+4j+k$.** A known erasure set is correctable iff its columns are independent. Two potential unknown error supports are distinguishable for arbitrary bit values on them iff their union carries no nonzero word, since a word on the union can be split across the supports. The shortest nonzero span in a row is two. In a plane it is six, and in the cube 22. To see the induction, the first occupied slice must be copied site by site somewhere in later slices by parity. Its final occupied site therefore has a later copy at least one slice length away. Add the slice length to the smaller minimum span. Adjacent corner boxes attain each bound. Thus all bursts of span at most 21 are detected or correctable as known erasures.

Two unknown bursts of span at most five cannot cover a word. No plane can be covered by just one of them. Therefore both must meet every occupied plane, at least two planes. Each straddles the same plane boundary, touching at most the final row of one and first row of the other. A single row per plane is impossible. At span six two parallel faces already collide. **Unknown burst correction stops at five.** This depends on ordering. Among 32 deterministic uniform coordinate shuffles, 23 corrected every known span 22 and all 32 corrected every unknown span six, by direct rank enumeration. The null changes order only. It makes no claim about the film's physical ordering.

**Lear tag frontier.** Under one deliberate bit flip there are exactly 64 tags, six bits, and every additional one-bit error is noticed. If tags may be *any nonempty mask of weight at most three*, all 43,744 are uniquely decoded. The odd masks number $O=64+\binom{64}3=41728$. The maximum uniform detection fraction at menu size $M$ is
$$D(M)=1-\frac{2(M-O)_+}{M},\qquad 1\le M\le43744.$$
No two different primary balls have adjacent points since $8-3-3=2$. Inside each ball every even vertex has degree 64, every odd one at most 64. Selecting $a$ even vertices and omitting $b$ odd ones leaves at least $64(a-b)$ edges, also at least zero. Since $a-b=M-O$, the bound is attained by odd masks first, then arbitrary even masks. This explains why retaining many tags need not damage detection until the odd layer is exhausted. It is a binary Hamming statement, independent of a performance's choice of words.


<a id="daughter"></a>

## Daughter · The distribution, the tensor file and the running sampler

These are three different sources of information. RAW 1302–1326 gives aggregate themes from 1,689 passages in 1,275 posts and from $2^{20}$ conversations, begun with “hi” and observed for up to three turns. The recovered HTML contains four script slots, a model and example controls. The saved Node reference has three sampled continuations of lengths 32, 145 and 24. No per-passage theme sequence or complete rollout paths appear there. Treating the saved continuations as the rollout corpus would create spurious transition counts.

### Exactly how far apart are the two tables?

For aligned counts $a_i,b_i$ with totals $n=1689,m=1048576$, let $d_i=nb_i-ma_i$. The two extra rollout categories have training count zero. The oracle parses the **counts** in the raw lines, bypassing the rounded percentages.

| Theme | Passages | Conversations | $d_i$ |
|---|---:|---:|---:|
| Time and memory |419|300169|67632097|
| Nature and seasons |300|115076|−120209436|
| Song and sound |250|135613|−33093643|
| Speech and thought |179|94324|−28381868|
| Love and feelings |164|116558|24899998|
| Coming and going |154|93969|−2767063|
| Objects and appearance |94|36697|−36584911|
| You and me |32|21028|1961860|
| Dreams and sleep |27|5491|−19037253|
| Numbers and amounts |20|23551|18806119|
| Gifts and trade |20|6136|−10607816|
| Presence and staying |16|10563|1063691|
| Names and family |14|18311|16247215|
| Blank |0|63174|106700886|
| Function words and punctuation |0|7916|13370124|

The positive set is the unique maximizing oriented cut since no $d_i=0$. In a coupling on the common grid of $nm$ atoms, at most $\min(ma_i,nb_i)$ can stay on the diagonal at $i$. Put exactly those there and route the remaining mass greedily between deficits and surpluses. They have disjoint supports, so this attains the lower bound. Coprimality makes $nm$ the least common replication size of the two uniform lists. Thus
$$
\inf_{\rm couplings}\Pr(X\ne Y)=\frac{\sum d_i^+}{nm}
=\frac{250681990}{1689\cdot1048576}
=\frac{125340995}{885522432}\simeq0.1415.
$$
Condition on the 13 shared themes and renormalize the 977,486 retained conversations. TV becomes $62022209/550324618$. Removing the two categories also changes the denominator, so simply subtracting their mass would give the wrong answer.

**Matched finite-population comparison.** Randomly split the pooled labels into groups of these same sizes. For a fixed subset of themes, let $p$ be its pooled proportion, $\hat p$ its small-group proportion. For $u>0$, the moment of $\exp(u n\hat p)$ is the mean of products of $n$ distinct population values in $\{1,e^u\}$. It is bounded by $(1-p+pe^u)^n$. Indeed replacing any two nonnegative entries by their common average keeps the terms containing just one unchanged in sum and increases those containing both. Repeatedly averaging the extremes converges to the constant vector by the decrease in squared deviation. The centered log of the one-draw bound vanishes with its derivative at zero, and its second derivative is a Bernoulli variance $\le1/4$. Markov's inequality optimized at $u=4a$ bounds the one-sided deviation by $e^{-2na^2}$. A TV of at least $v$ forces some subset to have $\hat p-p\ge mv/(m+n)$, by taking complements if necessary. Therefore
$$
\Pr(\mathrm{TV}\ge v)\le 2^{15}\exp\{-2n(mv/(m+n))^2\}<2^{-80}
$$
at the observed $v$, since the exponent magnitude exceeds 67 and $(27/10)^{67}>2^{95}$ with $e>27/10$. All 32,768 cuts were allowed. None of 999 fixed-margin draws reached the observation. The largest simulated numerator was 107,912,080. This rejects **exchangeable labels** under that reference law. Repeated posts, different prompts, turn lengths and theme coding prevent a causal interpretation. Even an exact marginal $p$ leaves transitions undetermined. For example $P_{ij}=p_j$ and the identity kernel both preserve $p$ but make different predictions for collecting all themes. A coupon-collector time or conversation entropy rate is unidentified from these two tables.

### A primitive histogram and three exact descriptor collisions

The input manifest covers all 21 files under `daughter_forensics`. The oracle checks the capture's checksum list and compares the four raw HTML script bodies byte for byte to the extracted scripts. It decodes the actual packed bytes in `script_1.js`, checks all 638,976 entries for finite binary32 format, and parses `node_ref.json` as rationals. It never runs downloaded scripts. `mt/translator.js` segments on line/poem breaks and verifies the decompressed translation assets against `mt/assets.js`. Those are file-integrity checks in the translation path. The translation assets themselves are external to this snapshot. There is no basis here for inferring a covert checksum of the poems.

**What the bias uniquely determines.** For stored row $B$ require integer counts $c_w>0$ with $\sum c_w=N$ and $|B_w-\log(384c_w/N)|<10^{-6}$ for every token. All 128 rows are byte-identical. Under this explicit tolerance the **least** possible $N$ is 57,714, with exactly one vector at that size. This sharpens the interpretation of DF §1.2. The model alone cannot distinguish this histogram from a positive integer multiple. Its first six counts in UI order are 1690, 1865, 8730, 3568, 2696, 1559. In particular the count of the boundary token exceeds 1,689 by one. A boundary convention could explain it, but more than one arrangement has that count.

Here is the finite proof. Interpret each stored entry as an exact dyadic. For $0\le x\le6$ sum $e^x$ through degree 36. The omitted tail is at most the degree-36 term times $x/(37-x)$ by geometric domination. Invert positive endpoints for negative arguments. For $\epsilon=10^{-6}$ and certified enclosures $l_w\le e^{B_w}\le h_w$, necessary intervals for the counts are
$$
\left[Nl_w(1-\epsilon)/384,\ Nh_w/(384(1-\epsilon))\right].
$$
At $N=57714$ each contains just one integer. The oracle verifies the sum and the stronger sufficient inequalities $l_w(1+\epsilon)>384c_w/N$ and $h_w<(1+\epsilon)384c_w/N$. The smallest upper endpoint falls below one at $N-1$ and hence at every smaller positive size. The stored partition sum is strictly between 384.000002 and 384.000004. Exactly 384 belongs to the ideal logarithmic model, so the equality in E72 needs that qualifier.

**Rank and fibers.** Read the signs of the first 96 rows as an incidence matrix. Its binary rank is 96. Independently the full $128\times384$ stored descriptor matrix $D$ has rational rank 128. Multiply by $2^{149}$, then eliminate modulo 101. The 128 pivots certify a nonzero integer minor. Both are maximal by the row counts. To verify that signs are consistent with E74, the oracle bounds $2/\sqrt{k}$ between consecutive multiples of $10^{-14}$ using integer square root, centers each row, and checks absolute error below $8.381\cdot10^{-8}$ throughout. Only `＊` has no positive semantic tag.

Equality of the first and last row blocks partitions the vocabulary into 325 and 308 classes respectively. Their common refinement has 378 classes, 375 of them singletons. The only nonsingletons are

* the tilde, Chinese full stop, newline, Chinese question mark and Chinese exclamation mark,
* the Chinese comma and ordinary space,
* `裏` and `裡`.

There are $10+1+1=12$ equal unordered pairs. A matched permutation of the phonetic columns preserves each block's collision histogram. Ignoring the control tokens, the unconditional random mean is $101\cdot110/\binom{384}2$ by pair symmetry. There were 0 of 999 draws with 12 or more pairs. **Fixing the eight punctuation/control tokens** already forces eleven shared pairs and leaves disjoint ordinary blocks with 90 and 82 within-block pairs. The mean is then $11+90\cdot82/\binom{376}2$ and 108 of 999 draws reached twelve. This removes the case for calling the last collision a hidden signature.

Both stored direct word tables have 384 distinct columns. Inside a descriptor class the embedding difference is exactly the direct word difference in the real-arithmetic formula. Conversely, from a folded embedding $E=A+BD$, all parameterizations arise by
$$
(A,B)\longmapsto(A-UD,B+U),\quad U\in\mathbb R^{128\times128}.
$$
Subtract any two representations to see necessity, and substitute to see sufficiency. Thus each side has a 16,384-dimensional ambiguity, even though $D$ has full row rank. With $A$ fixed, full row rank instead forces $B$ uniquely. This is an equivalence of exact linear maps. Reassociating rounded arithmetic can change outputs.

### A 64-phase graph hidden in the context loop

Use `script_0.js` lines 36–63, 159–215 and `script_1.js` lines 100–108, 131–144. At a full context of $2h=128$ tokens the worker recomputes on the last $h=64$ and appends one. It appends the tilde normally even though the UI calls it a new poem. Only the unknown token is masked from sampling. The three saved output strings contain 2, 7 and 0 tildes. The browser's “Continue” action also keeps at most 256 prompt characters, may change the prefix flag, and starts a fresh worker request. Restoring text alone need not restore the generator state.

After $n>h$ token writes the sufficient text state is the suffix of length
$$
L(n)=h+1+((n-h-1)\bmod h).
$$
For $n\le h$ use the whole input. Induction follows from the reset rule. All derived keys and values are recomputed on each reset, so fixed weights and a deterministic evaluation order make this a sufficient state for logits. If the present length is $h+r$ with $1\le r\le h$, the next rebuild is in $h+1-r$ writes. It keeps at least one old token. The second rebuild in **$2h+1-r$** writes is the first guaranteed to remove all old tokens, with sharpness witnessed by two distinct constant histories and identical continuations. Two different phases never have equal suffix lengths after equally many new tokens. For example after more than 256 tokens truncation to 256 leaves phase unchanged exactly when the old token count is a multiple of 64, assuming the same tokenization and no reintroduced prefix. This is a memory statement, with no claim that every different memory gives different logits.

**Exact adjacency spectrum.** Model ideal real softmax with finite logits, positive temperature and independent draws. Once initial prompt tokens are gone there are $q=383$ possible next symbols. Vertices are every string of length $h+1,\ldots,2h$ on this alphabet, with $q$ append-and-possibly-rebuild edges each. For $S=\sum_{j=h+1}^{2h}q^j$ the unweighted adjacency matrix satisfies
$$
\det(xI-A)=x^{S-h}(x^h-q^h).
$$
The graph is strongly connected since one can choose a sufficiently long continuation with any specified phase and suffix. Every closed walk has length divisible by $h$. At length $k>0$ divisible by $h$, each starting phase and each length-$k$ word determines exactly one closed walk. Repeat that word backwards periodically to supply the initial suffix. It closes by construction and any other fixed point would agree after enough repeats to discard all initial tokens. Thus $\mathrm{tr}(A^k)=h q^k$ on multiples and zero otherwise. These are precisely the power sums for the displayed polynomial, which determine it by Newton identities. The graph has period $h$ since walks of length $h$ exist. The independent oracle checks return counts on smaller graphs and determinants by exact elimination and interpolation. This is **the support graph**, not the weighted spectrum of the trained model.

The implementation draws from a seeded 32-bit state whose increment `0x6D2B79F5` is odd, so the additive state traverses every residue before repeating. A fixed input, runtime and settings yield at most $2^{32}$ distinct continuations of any fixed length as seeds vary. The entropy of a continuation is at most 32 bits under that source of randomness alone, by grouping the seed masses. This does not bound the entropy of ideal independent draws by 32 bits. No identification of the portal's $2^{20}$ evaluation protocol with browser seeds is warranted.


<a id="signals"></a>

## Four further checks against the primary artifacts

### Ring and kiss incidence

RAW 1506–1526 warns that the records can be incomplete. The 136 pair records in `eim1_opus56_analysis/eim1_page_payload_extract.json` give 71 ring edges, 33 kiss edges and 26 shared edges. Multiplicity is discarded for this particular test. RAW 3471–3487 also records the lead's schedule. Its 21 of 44 encounters cover all 16 possible partners. Remove that entire star. Of 120 remaining pairs, 60 have rings, 17 have kisses and 15 have both.

Under uniformly placed kiss edges with the same number of edges, the upper tail for overlap $j$ on $N$ pairs with $K$ rings and $s$ kiss edges is
$$
\sum_{i=j}^s\binom Ki\binom{N-K}{s-i}\bigg/\binom Ns
$$
by choosing inside and outside edges. This gives $1063045933965141/2989262529030334370$ overall and $1036585/1901757117$ after removing the lead. Each had one exceedance or tie among 999 random placements.

**Stronger control.** Fix every labeled ring edge, remove the lead and preserve each remaining person's kiss degree exactly. For a residual ordered degree list $\mathbf d$, take the first vertex $v$, choose $d_v$ positive-degree later vertices $A$ and delete $v$. Subtract one from the chosen entries. Give this branch the weight $z^{u(v,A)}$, with $u$ counting chosen edges absent from the ring graph. Sum the weighted child polynomials, with empty list giving 1 and impossible choices giving zero. Every simple graph has exactly one branch sequence by exposing its first neighborhood, proving the recurrence. One isolated vertex can be omitted. The other degrees are one 4, five 3s, six 2s and three 1s.

At $z=1$ the count is 111,177,746,400. The sum through degree two is 30,624,465. Thus the exact one-sided tail is **$2041631/7411849760$**. Uniform unranking by subtree size yielded 0 of 99 additional draws, with the exact count taking precedence. This describes a recorded overlap under specified conditional nulls. It gives no independence model for the collection process and no evidence that the different Popper poem pairing test E70 should be revised.

### Darwin's two routes

The announced strings in RAW 2108 were specified after the grid in RAW 2100. Compare them with columns $p_i,7-p_i$ in each row $i=0,\dots,7$, where $p$ ranges over the 40,320 permutations. The identity is the sole maximizer at 15 of 16 glyphs. The first row lacks 穿, so a perfect score is impossible. This test allows an arbitrary column transversal and its reflection, which is an explicit route family.

For independently permuted rows, each target position pair has 56 ordered source choices. Multiply the eight polynomials
$$
\prod_{i=0}^7\ \sum_{j\ne k} z^{[s_{ij}=a_i]+[s_{ik}=b_i]} .
$$
Dividing coefficient 15 by $56^8$ gives $1/1727094849536$ for the fixed route. A union bound multiplies this by at most $8!$ if choosing the best such pair of routes. The fixed-route random control scored 15 in 0 of 999 draws. This is a reconstruction check with supplied targets, **not a discovery p-value for verse**. There is no preregistered lexicon of other verses here. E62's one-character difference remains.

### Game precision and balance

RAW 474 and the paragraph beginning “A rhythm game” report 44 uniform bits over eleven characters and a best benchmark of 34.5 bits. Under independent per-position uniform menus $m_i$ only $\prod m_i=2^{44}$ follows. For example $16^{11}=8\cdot32\cdot16^9$. Equal menus force 16, while the complete 384-token sampler vocabulary would give a different cost. Real menus and the checkpoint sequence are not supplied by this game description. The timetable integer in RAW 3479 has no declared time unit. Keep E66 conditional.

For E63's independent fair mask null the probability of the **whole** announced schedule in RAW 3524–3526 is
$$
\left[\binom{2s}{s}4^{-s}\right]^{93} 2^{-4s},\qquad N=2s\ge2 .
$$
Independence gives the product, and successive central factors have ratio $(2s+1)/(2s+2)<1$. The maximum $2^{-97}$ occurs for two voices. If the all-on and all-off ending is fixed by design, the two-voice probability becomes $2^{-93}$. Balance alone does not identify a generating algorithm.

### Exact raster controls for E20

Parse 129 rows of 20 Unicode Braille cells directly, finding 1,038 set bits. The integer code counts are 7,737 and 6,867. At fixed weight the space size is $\binom{20640}{1038}$, whose ceiling log is 5,931. Put $a(N,j,k)=1-\binom{N-j}k/\binom Nk$. Under a uniform weight-$k$ placement this is the probability that a fixed $j$-set is occupied, by counting choices avoiding it. Thus the two **population** means of the two-level length are
$$
129+2580a(20640,160,1038)+20640a(20640,8,1038),
\qquad
129+20\#\{t:k_t>0\}+160\sum_t a(160,8,k_t),
$$
where $k_t$ is the row total. This follows by summing activity indicators. In that order they lie in $[9689.81,9689.82)$ and $[8468.98,8468.99)$. E20 reports earlier sample means. The fresh 99 within-row shuffles gave minimum 8,257. Their purpose is to keep the row activity profile fixed. No null makes the gap itself evidence of a hidden message.

## Why these results transfer, and where they stop

The concrete synthesis is a calculation with **observation maps**. It makes a falsifiable prediction about what one extra observable will buy. For a finite hidden set, observation $o$ and refinement $r$, put edges between different histories with equal $o$. A second record is lossless precisely if it properly colors these cliques. More specifically each $o$-fiber splits into pieces indexed by $r$, and the exact maximum label count after refinement is the largest piece. The old count is the sum of the pieces inside that fiber. This is a direct partition identity. It explains the zero residual for joint dot and magnitude, the four survivors of the two additional contacts, and the multiplicities $1,2,4$ on Lear's first ambiguous shell. A different graph, with edges between **neighboring** received words, prices error detection in Q7. Conflating the two graphs would predict that decodability alone gives noise protection, contradicted by the vow.

There is also a literal shared counting operator. Replacing every composition part $j$ by the unary gap $0^{j-1}1$ identifies round-robin beat boundaries with a timeout language. Replacing that part by $1^{j-1}0$ gives the consecutive-duration clock letters. The same sequence series $1/(1-\sum_{j=1}^b z^j)$ counts them by cost. The inverse clock also has a **boundary phase**, which the series forgets. Splitting the late branch at fixed golden scale in the Q1 control is an explicit obstruction to inferring periodicity from coding capacity. Likewise $2\log_2\varphi$ in Q5 is forced by the reset polynomial. It gives no evidence for authors choosing a common signature.

| Object | T1 · separate implementation from capacity | T2 · change representation or null | T3 · invert the question | T4 · stopping certificate |
|---|---|---|---|---|
| Vow | Require six symbols only in the range-aware decoder | Recount digit-line crossings by actual physical flips | Reassign tag strings by modular sum | Convex line occupancy bound attained in every direction |
| Lear | Bitwise parity is an explicit model | Slice convolution, sign transform, permuted order | Use boxes to recover adjacency and syndromes to count alternatives | Distance, complementary faces and a colliding pair at span six |
| Daughter | Stored biases are rounded and the UI restarts | Dyadic enclosures, two separate tag nulls, small graph determinants | Infer least scale, then quotient folded embeddings and memory histories | Minimal integer interval, exact rank and trace identity. Path law remains unobserved |
| Pairs and poem | Separate recorded events from latent intention | Fix lead, degrees or row multisets | Count all completions with a score budget | Exact finite tails in the stated families only |
| Raster | A finite shuffle average has sampling error | Uniform positions versus within-row choices | Count complements of the occupied sets | Exact expectations, no causal conclusion |

The investigations start from the observable requested by the text, replace a failed assumption by an explicit control, and stop at a constructive decoder, a sharp witness or an identified missing measurement. The game menus, underlying mask, actual film grid and rollout paths remain unobserved. New data could decide those questions. Another decimal coincidence could not.


<a id="math0-upgrade"></a>

## math0 blog upgrade blueprint

### Stage 1A placements (E01–E78)

The original placement rows below are copied verbatim from `placements.txt`.

~~~text
85|The golden clock|E01|golden-clock|Drag the cut and show the two normalized widths. Restore the sum-one solution.
85|The golden clock|E02|golden-clock|Step digit years and letters separately. Stop on the first return of the modular pair.
95|Why Fibonacci appears|E03|conjugate-window|Move one lattice point in the physical and conjugate windows. Shade the excluded straddling case.
107|The ten-minute grid|E04|return-grid|Choose age n and highlight the gcd grid. Give 20 and 24 separate presets.
85|The golden clock|E05|letter-lens|Scrub both captured words and show the shrinking interval in seconds with exact endpoints.
85|The golden clock|E06|letter-lens|Expand each late glyph to 10. Count completed years and accumulated information.
107|The ten-minute grid|E07|return-grid|Switch alphabets, showing 27 and 28 beside the four-year irrational witness.
219|A wait and a backlog|E08|waiting-carry|Drag the arrivals. Draw the two waits end to end under the absolute gap.
229|Who knows what|E09|relay-map|Toggle max and addition on a two-by-two source grid and highlight collisions.
229|Who knows what|E10|relay-map|Compose two relays. Shade the erased half-line and its moving endpoint.
229|Who knows what|E11|relay-map|Advance a shared update for both singers and track the constant offset.
219|A wait and a backlog|E12|waiting-carry|Reveal one sign at a time and reconstruct backlog and vacancy from the split.
229|Who knows what|E13|waiting-carry|Hide the arrival labels, then reveal the sign. Collapse the pair at a tie.
219|A wait and a backlog|E14|waiting-carry|Scrub the truncation horizon over XOR and each directed difference.
268|How long may a silence last?|E15|modular-doors|Split at every one, then move the timeout across the longest gap.
268|How long may a silence last?|E16|modular-doors|Show all W+1 ages and distinguish two states by appending zeros. Display the four counts.
170|What an almost empty picture costs|E17|braille-raster|Change active rows while holding byte occupancy fixed. Mark the corrected crossover.
170|What an almost empty picture costs|E18|braille-raster|Select a nonempty byte, rank it among its weight class and update all bit counters.
170|What an almost empty picture costs|E19|raster-cost|Change total weight, comparing the exact integer ceiling with the entropy benchmark.
170|What an almost empty picture costs|E20|null-sieve|Switch the preserved margins and label sample minima separately from expectations.
170|What an almost empty picture costs|E21|modular-doors|Enforce the sliding heartbeat and gray out impossible empty blocks.
170|Block size and dependence|E22|block-cost|Slide persistence and cross-channel sharing independently. Trace q and f₀.
170|Block size and dependence|E23|block-cost|Plot V and both stationary roots. Enable the smaller-root optimum only if a gain exists.
170|Block size and dependence|E24|block-cost|Switch off f₀ explicitly, show both Lambert branches and mark disappearance at tangency.
170|Block size and dependence|E25|block-cost|Overlay the linearized dyadic switches and the exact sampled costs.
170|Block size and dependence|E26|block-cost|Toggle weight ceilings. Plot the run histogram and distinguish leading thresholds from exact costs.
219|How much a queue forgets|E27|waiting-carry|Trace a tagged item through a busy period and plot the ballot surplus.
219|How much a queue forgets|E28|queue-fiber|Click a run and enumerate legal paths, switching between Catalan and capped counts.
219|How much a queue forgets|E29|queue-fiber|Freeze arrivals at a cutoff. Compare boundary and drained counts and the ceiling in bits.
219|How much a queue forgets|E30|queue-price|Slide B, highlight the tangency and draw the exact polynomial beside the plotted root.
219|How much a queue forgets|E31|queue-price|Normalize by B² and switch to overflow-only counting. Exhibit the growing single-overflow family.
219|How much a queue forgets|E32|queue-fiber|Toggle free and drained ends, displaying histories consistent with a unit-beat run.
107|What a year can buy|E33|cost-tree|Increase k. Show the signed square and two rates at each setting.
107|What a year can buy|E34|cost-tree|Change the costs and fill the variance integral up to the KL gap.
107|What a year can buy|E35|cost-tree|Shade the analytic bounds and mark the uniform-cost limit separately.
107|What a year can buy|E36|tree-budget|Switch between a horizon and a leaf budget. Reconstruct the winning tree by backtracking.
107|What a year can buy|E37|tree-budget|Order the increments and activate the three-equal-cost counterexample.
107|What a year can buy|E38|tree-budget|Remove one leaf and display entropy, divergence and missing Kraft mass separately.
422|What did not survive|E39|tree-budget|Change the branch probability, compare chosen nodes and expose the two-node gain.
182|Waiting for a full line|E40|batch-waves|Move batch duration across all six columns and overlay the barrier schedule.
182|Waiting for a full line|E41|batch-waves|Toggle barriers, highlight the binding channel or total work limit.
182|Waiting for a full line|E42|batch-waves|Build d−1 wide layers and the singleton. Change depth until the ratio stops growing.
182|Waiting for a full line|E43|batch-waves|Reassign leaders and shade the global cap. Include the 2,4,3 example.
182|Waiting for a full line|E44|gini-curve|Switch from channel heights to layer widths. Plot skew and the Gini envelope on their valid ranges.
182|Waiting for a full line|E45|gini-curve|Group the 22 and three witness windows and sum both denominators live.
292|One hundred and fifty-nine rhythms|E46|modular-doors|Switch among all five buffer programs and show the census by beat count.
292|One hundred and fifty-nine rhythms|E47|dial-cuts|Vary n and b. Distribute the deficit across beats and count tied optima.
243|Thirteen letters in the log|E48|carry-word|Advance a rational accumulator from four and illuminate the five wraparounds.
243|Thirteen letters in the log|E49|carry-word|Superpose the two Beatty sequences and count distinct factors through the finite-length cutoff.
292|One hundred and fifty-nine rhythms|E50|dial-cuts|Fold duplicate continuation languages together while keeping the 926-page ledger separate.
362|What stays uncertain|E51|match-grid|Cross two candidate pairs. Partition incompatible matches by prompts and message bits.
219|What holds the dancer|E52|glass-stage|Lift B0 and display alternative arrivals, with equality and first motion marked separately.
219|What holds the dancer|E53|glass-stage|Toggle glass and pins. Color forward reachability and connected components at small lifts.
219|What holds the dancer|E54|glass-stage|Filter the original twenty tables by each observation. Never preselect a unique answer.
302|The vow|E55|vow-decoder|Walk the radius-one packing and count the seven outgoing flips for every used word.
302|The vow|E56|vow-decoder|Append even parity and compare membership in the two eight-bit codes.
302|The vow|E57|vow-decoder|Select any of eleven lines and show its parity checks, repaired initials and codebook entry.
302|The vow|E58|vow-decoder|Animate a reversible base conversion with leading zero padding and one-based error positions.
302|The vow|E59|vow-decoder|Change payload length, marking the first line count whose integer capacity fits.
302|What a fourth symbol gives away|E60|lear-cube|Toggle either bit layer and fill forced sites from the inner box. Label the bitwise assumption.
302|Other encodings|E61|letter-lens|Underline the seven available words and reveal the length parities. Leave the absent text blank.
302|Other encodings|E62|darwin-grid|Trace the diagonals, highlight the one mismatch and read the English initials independently.
302|Other encodings|E63|mask-balance|Choose even voice count and toggle whether the closing columns were prescribed.
314|The rhythm game|E64|game-menus|Switch equal and unequal uniform candidate sets with the same total information.
376|Which links are real|E65|pair-grid|Toggle recorded encounters versus simple edges and remove Voice while retaining margins.
376|Which links are real|E66|game-menus|Switch the hypothesized time unit, keeping the literal integer visible.
134|A thousand letters|E67|braille-raster|Drag the timestamp between its bracketing events. Distinguish forced and fitted seconds.
146|Joining the picture to the dated posts|E68|braille-raster|Switch fitted, held-out and shifted posts. Label the quote and synchrony nulls separately.
146|Joining the picture to the dated posts|E69|null-sieve|Reorder eight slots and show adjacency rank over 40,320 orders.
376|What chance explains|E70|null-sieve|Switch pointwise and searched-family tails and keep the failed readings visible.
314|The daughter adds up|E71|tensor-map|Select a tensor, highlight its block count, and partition fixed and trained entries.
314|The daughter adds up|E72|tensor-map|Pick a token and compare its logarithmic model count with the stored dyadic interval.
314|The daughter adds up|E73|lag-map|Toggle all three baselines. Display lag zero at lag two and mask future sites.
314|The daughter adds up|E74|tensor-map|Select a descriptor, undo centering and highlight semantic and phonetic equivalence classes.
314|The daughter adds up|E75|lag-map|Highlight the inherited half-key and merge duplicate pointer masses before changing temperature.
314|The daughter adds up|E76|lag-map|Switch unique and repeated predecessors and vary the separation margin under the vocabulary bound.
314|The daughter adds up|E77|lag-map|Permute the middle two symbols and test whether an order-blind summary can distinguish them.
314|The daughter adds up|E78|theme-flow|Align all categories, switch shared-only normalization and move only excess mass.
~~~

### Stage 1B placements (30 result groups)

Use the audited draft `content/blog/05-eim1-braille-rasters-pisano-clocks-and-waiting-duality.md` at commit `c511501`, SHA-256 `f5cf8723b3cde9a9a4d1be1ade1c02e2bf3dea949a3e7fcfc5bc63e9754a5adc`. Line references are to the frozen draft before any edits. Where several entries share a location, use the order below. Suggested figure names identify new panels or extensions to the Stage 1A panels. Transplant the full source blocks, including definitions, equations, tables, proofs, counterexamples, controls and scope. Place the inline interaction directly at the named result within each block.

One countable unit is one result group in this table, with multiple claims grouped by a shared proof, measurement or figure. The count refers to additions relative to the checked Stage 1A corpus. Carry forward the classical attributions and earlier facts alongside their Stage 1B extensions, including the norm −1 period law, the existing dot rate, the round-robin fastest formula, the Lear parity cube, the 57,714 bias fit and the earlier rounded theme TV. The Stage 1B advances include the extended grid law, exact observation rates, recognizer theorem, sharper code analysis, minimum-scale certificate and conditional theme comparison.

| Source and result | Insert into the draft | Inline interaction |
|---|---|---|
| clock · Q1, local classification and exception table | After line 103, “The law is fragile” | Extend return-grid (E07) immediately after the exception table. Sort by denominator or clock value and step through the eight-year merge. Include the fourth-duration preset and expose the cyclic letter counts. |
| clock · Q1, all consecutive duration sets | After line 103, following the local classification | Extend conjugate-window (E03) immediately after the nested-set return criterion and strict threshold bounds. Scrub finite certificate depth and show the physical gaps and all conjugate constraints. |
| clock · Q1 matched control | After line 103, following the nested-set criterion | Extend golden-clock (E01–E02) immediately below the alternating-band formula. Switch from E/L to E/LE/LL at fixed scale and show the trailing-L parity, including the common-duration rescaling. |
| clock · Q2, all quadratic units and grid sizes | After line 101, “Why 144?” | Extend return-grid (E04) immediately after the piecewise gcd formula. Vary the unit and age, display even and odd branches, and show the norm +1 obstruction. Keep the classical period attribution and letter-boundary proof. |
| clock · Q6, names modulo translations | Before line 107, “A thousand letters” | Add name-arcs immediately after the packing capacities. Drag the received narrowing, toggle integer, fractional-lattice and dense translations, and show prefix-free age caps. |
| queue · Perron matrix and return-path transfer | Before line 219, in the Stage 1A “How much a queue forgets” subsection | Extend queue-price (E30) immediately after the determinant and resultant. Link the positive eigenvector and tangency to finite burst path counts and the tree bijection. |
| queue · Timestamp versus magnitude observability and weighted fibers (Q5) | Before line 219, following the Perron matrix | Extend queue-fiber (E28–E32) directly below the reset factors. Switch dots, nonzero timestamps, magnitudes and joint logs, then toggle the terminal convention and show the wrapped converse witness. |
| queue · Large-capacity correction | Before line 219, following weighted fibers | Extend queue-price (E31) immediately after the asymptotic expansion. Plot the normalized rate, its increasing limit and the scaled residual with the tested capacities marked. |
| queue · Dyadic SW counterexample (Q8) | Before line 170, in the Stage 1A “Block size and dependence” subsection | Extend block-cost (E26) immediately after the four exact floors. Toggle first-increase scanning and raw cost on the fixed matched-channel example. |
| queue · Global finite-depth wave optimum (Q8) | After line 178, “We had reported” | Extend batch-waves (E42–E43) immediately after the piecewise optimum. Vary the depth and show the winning rational denominator and its realizable layer witness. |
| queue · Exact Gini interpolation and finite-window support (Q8) | After line 178, following the global optimum | Extend gini-curve (E44–E45) immediately after the closed-form table. Highlight the selected window types, mix them with integer multiplicities, and toggle finite window count or depth. |
| plays · Fully logged network policies (Q3) | After line 223, “If the two orders” | Extend relay-map (E09) immediately below the determinant. Toggle a DAG and a rooted cyclic graph, with ties and selectable parent edges visible. |
| plays · Partial logs, strict cycles, and shared beats (Q3) | After line 223, following the fully logged count | Extend relay-map (E10–E11) immediately below the parity component count. Hide finish times or reveal beats, highlight bad cycles and pins, and display the minimum supplementary bit count. |
| plays · Boundary inversion and injectivity (Q3) | After line 227, “Can both parties speak” | Extend relay-map immediately after the finite-domain inclusion-exclusion count. Show source caps, coverage, unique sources and a masked-coordinate collision. Switch finite alphabets and real boxes. |
| plays · All signed displacements and tight-edge events (Q4) | Before line 219, in the Stage 1A “What holds the dancer” subsection | Extend glass-stage (E52–E53) immediately after the least-displacement formula. Scrub the signed lift with freezes and pins. Display shortest slack distances and mark contact and motion separately. |
| plays · Marionettes identifiability (Q9) | Before line 219, following all signed displacements | Extend glass-stage (E54) immediately after the observation/rank table. Filter 20 to 10 to 4 and add the absolute C3 start toggle to distinguish the remaining tables. |
| plays · Bronze dial beat polynomial and two greedy frontiers | After line 290, “In general the fastest rhythm” | Extend dial-cuts (E46–E47) directly after the arbitrary-order greedy test. Overlay the extreme fastest cuts and switch beat-count layers across the five programs. |
| plays · Minimal recognizer and extremal words | After line 290, following the greedy frontiers | Extend dial-cuts (E50) immediately after the exact automaton size. Merge equal continuation languages and visualize repeat-pair contributions, with the page ledger kept visible separately. |
| codes · General one-flip rate–detection frontier (Q7) | After line 298, “Those 112 cases” | Extend vow-decoder (E55) immediately below the coefficient formula. Vary tags at each center, count directed silent flips, and switch to a block checksum. |
| codes · Range-aware vow and optimal tag reassignment (Q7) | After line 300, “An eighth letter” | Extend vow-decoder (E57–E59) directly below the optimum formula. Toggle local, posted, lexicographic and modular-sum tag assignments and display their detection fractions. |
| codes · Lear spectral, symmetry, syndrome and burst results (Q7) | Before line 302, in the Stage 1A “What a fourth symbol gives away” subsection | Extend lear-cube (E60) immediately after the burst thresholds. Switch coordinate order and known versus unknown bursts. Show minimum boxes, spectrum and ambiguous syndrome classes. |
| codes · Lear variable-mask tag frontier (Q7) | Before line 302, following the burst results | Extend lear-cube immediately after the mask frontier. Toggle one deliberate bit and masks of weight at most three, then vary the menu size and show the odd-mask threshold. |
| daughter · Theme coupling and conditional null | Before line 314, after the Stage 1A E78 theme table | Extend theme-flow immediately after the fixed-margin comparison. Toggle full or shared support, display surplus transport, and contrast the exact null bound with the 999 matched draws. |
| daughter · Unique least histogram scale and stored bias sum | After line 308, “Three of those nine” | Extend tensor-map (E72) immediately below the necessary integer intervals. Compare N with N−1 and show the stored partition enclosure alongside the ideal value. |
| daughter · Descriptor rank, collision controls and folding ambiguity | After line 308, following the bias certificate | Extend tensor-map (E74) immediately after the folding transformation. Toggle semantic, phonetic and joint classes, pin control tokens and move a folding parameter while preserving the exact map. |
| daughter · Sampler memory phases and support spectrum | Before line 314, after theme coupling | Add context-phase immediately after the characteristic polynomial. Step through the two rebuilds, compare suffix phases after truncation and display the support-graph return trace. Keep the saved-run seed bound with the sampler model. |
| signals · Ring/kiss incidence under exact conditional nulls | After line 370, “Pairs of names” | Extend pair-grid (E65) immediately after the fixed-degree tail. Switch all pairs, lead removed and degree-preserving counts. Keep the poem-pairing test separately labeled. |
| signals · Darwin route and row-matched control | Before line 302, in the Stage 1A “Other encodings” subsection after E62 | Extend darwin-grid immediately after the row polynomial. Switch fixed route and best transversal, and highlight the absent target glyph. |
| signals · Game menu ambiguity and exact mask balance | Before line 302, in “Other encodings” after E63, with a link from the Stage 1A rhythm-game panel | Extend mask-balance immediately after the schedule probability. Toggle whether ending columns are fixed, and link game-menus (E64, E66) to equal and unequal menus and the undeclared timetable unit. |
| signals · Exact raster means under two nulls | Before line 170, at the end of “What an almost empty picture costs” | Extend null-sieve (E20) immediately after the population means. Switch uniform pixels and fixed row totals. Label exact means, sampled minima and observed counts. |

After the clock and queue subsections, retain their closing proof checks with the results they certify. Place the “Why-peel and independent checks for these sections” block after the bronze dial additions. Insert “Why these results transfer, and where they stop” before line 376, “How the agents seem to have worked.” Place an observation-map switcher after its first paragraph, using the queue's joint log, the Marionettes contact filters and the Lear syndrome shells. Carry the transfer identity, control table and stopping conditions with that synthesis.

In the draft's “Open questions,” link the clock, network and vow questions to their Stage 1B answers. Link the period question to the all-denominator paper proof and retain the Lean formalization as open. Link “What has been checked” to the archived oracle and its replay hashes.
