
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

