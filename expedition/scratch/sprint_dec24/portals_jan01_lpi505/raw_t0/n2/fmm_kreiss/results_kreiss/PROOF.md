# The exact dimension exponent in the Hilbert space Kreiss matrix theorem

Research manuscript, 31 December 2026. All norms are Hilbert space operator norms unless specified. The proof below is mathematical. The accompanying computations are checks, and no numerical inference enters the theorem.

## 1. Statement

For a bounded operator $T$ on a complex Hilbert space put

```math
 K(T)=\sup_{|z|>1} (|z|-1)\|(zI-T)^{-1}\|,
 \qquad M(N,K)=\sup_{T\in\mathbb C^{N\times N},\ K(T)\le K}
                   \sup_{n\ge0}\|T^n\|.
```

A missing inverse gives $K(T)=\infty$. For $1<K<\infty$ set

```math
 d=\sqrt{1-K^{-2}},\qquad D=\sqrt{\frac{1+d}{1-d}}=K+\sqrt{K^2-1},
 \qquad b=1-D^{-2}=\frac{2d}{1+d}.
```

**Theorem.** For every $K>1$ and every $N\ge1$,

```math
 e^{-5K}(N/4)^b\ \le\ M(N,K)\ \le\ C_K N^b(1+\log N)^{3-b}.
 \tag{1}
```

The lower bound holds for a nonnegative nilpotent weighted shift at power $N-1$. More generally, if $K(T)\le K$, $m$ is the degree of its minimal polynomial (infinity for a nonalgebraic operator), and $L=\min(m,n+1)$, then

```math
 \|T^n\|\le C_K L^b(1+\log L)^{3-b}.
 \tag{2}
```

Consequently the limit $\beta(K)=\lim_{N\to\infty}\log M(N,K)/\log N$ exists and equals $b$. The same exponent holds for the supremum of $\Vert T^n\Vert$ over all Hilbert spaces as a function of $n+1$, by taking $N=n+1$ in the lower bound. In particular

```math
 \beta(1+h)\sim 2\sqrt{2h}\quad(h\downarrow0),\qquad
 1-\beta(K)=\frac{1}{(K+\sqrt{K^2-1})^2}\sim\frac1{4K^2}\quad(K\to\infty).
```

There is no jump, and no positive absolute $c$ can give $M(N,K)=O_K(N^{1-c/K})$ for all large $K$. At $K=1$ the exponent is zero, as shown below. We do not settle whether the logarithm in (1) can be removed.

**Argument.** Two independent calculations determine the exponent. In the upper bound, a reflected resolvent costs at most $D$. A balanced perturbation of an extremizer for a map from $\ell^p$ to Hilbert space recovers a factor $\sqrt{2-2/p}$. The threshold for their product is $2/p-1=b$. In the lower bound a positive sequence certifies a tridiagonal inequality for a shift with squared weights $1+b/j$. Joining it to its reflected adjoint doubles the power exponent of one end.

## 2. A balanced perturbation

Let $V:\ell^p_J\to H$ be complex linear, $1<p<2$, and write $\gamma=2/p-1$. Let $\Vert c\Vert_p=1$ and $\Vert Vc\Vert =\Vert V\Vert =M$. Put $\mu_j=|c_j|^p$, and use $E$ for expectation under this probability. Products of vectors of scalars are coordinatewise.

**Lemma 1.** If $|\lambda_j|=1$ and $E\lambda=0$, then

```math
 \|V(c\lambda)\|^2+\gamma^2\|V(c\bar\lambda)\|^2
       \le (1-\gamma) M^2. \tag{3}
```

For any complex vector $h$ with $Eh=0$, expand the norm inequality for $c(1+u h)$ in a real variable $u$ at zero, averaging the two signs of $u$. The coefficient of $u^2$ in $(E|1+uh|^p)^{2/p}$ is

```math
 (p-1)E[(\Re h)^2]+E[(\Im h)^2]. 
```

Indeed the inner expression has linear term $p E\Re h=0$ and quadratic term $p/2$ times the displayed coefficient. Equality holds at zero, so $\Vert V(ch)\Vert^2$ is at most $M^2$ times this coefficient. Take $h=v+\gamma\bar v$ for $v=\lambda,i\lambda$ and average. The cross terms cancel on the left. On the right the average coefficient is

```math
 \frac{(p-1)(1+\gamma)^2+(1-\gamma)^2}{2}=1-\gamma .
```

This proves (3). The conjugate perturbation matters for the exact threshold.

**Sharpness of the perturbation bound.** For $q=p/(p-1)=2m$ with integer $m\ge2$, take the uniform probability on the roots of $z^J=1$ with $J>m$ and let $\lambda$ be the coordinate function. With normalized $L^p$ norms, take $Vf=(Ef,m^{-1/2}E(\bar\lambda f))$. Its norm is one by duality, since

```math
 E|x+m^{-1/2}\lambda y|^{2m}
 =\sum_{k=0}^m \binom{m}{k}^2 m^{-k}|x|^{2(m-k)}|y|^{2k}
 \le (|x|^2+|y|^2)^m .
```

Here $\binom{m}{k}\le m^k$ and the nonconstant Fourier modes average to zero. The constant function is an extremizer, $\Vert V\lambda\Vert^2=1/m=1-\gamma$, and $V\bar\lambda=0$. Constant rescaling identifies this model with the counting norm in the lemma.

**Lemma 2.** Suppose $u_j$ are distinct points of the unit circle in an arc of angular length $\ell<1/4$, with angular separation at least $s>0$. If $\max_j\mu_j\le1/4$, there are a unit scalar $\zeta$ and $t$ with

```math
 \frac{s}{4\pi}\le t\le 3\ell,\qquad
 E q_t(\bar\zeta u_j)=0,\qquad q_t(v)=\frac{(1+t)v-1}{1+t-v}. \tag{4}
```

Here and below angular distance is shortest arc distance.

Minimize $\sum_j\mu_j\log |u_j-a|^2-\log(1-|a|^2)$ in the open unit disk. This tends to infinity at the boundary. Indeed along a sequence approaching any one support point only its term can diverge downwards, and $|u_j-a|\ge1-|a|$ with $2\mu_j<1$. Differentiating in $\bar a$ gives $E[u/(1-\bar a u)]=a/(1-|a|^2)$. Multiply by $1-|a|^2$ and subtract $a$ to get $E[(u-a)/(1-\bar a u)]=0$. The arc lies in an open semicircle, so $a\ne0$. Write $a=\zeta/(1+t)$ to obtain the balance in (4). The values of $q_t$ on the circle have modulus one. Their diameter is at least one by balance, while

```math
 |q_t(v)-q_t(w)|=\frac{t(2+t)|v-w|}{|1+t-v||1+t-w|}\le(1+2/t)|v-w|.
```

Thus $t\le2\ell/(1-\ell)\le3\ell$. At most one $u_j$ is at distance less than $s/2$ from $\zeta$. Elsewhere $|1+t-\bar\zeta u_j|\ge s/\pi$ by the chord bound. Since $1+q_t(v)=t(1+v)/(1+t-v)$, we get $1\le E|1+q_t|\le1/2+2\pi t/s$. This proves (4).

## 3. Sampling the resolvent

Write $R_A(z)=(zI-A)^{-1}$. Suppose $K(A)\le K$. Fix $b<\gamma<1$, put $\Delta=\gamma-b$, $p=2/(1+\gamma)$ and $q=2/(1-\gamma)$, so $1/p+1/q=1$. Constants denoted by $C_K$ can change from line to line and are independent of $\gamma$.

**Proposition 3.** For $0<s\le1$, any finite angularly $s$-separated family $u_j$ and any $x$,

```math
 \left(\sum_j\|sR_A((1+s)u_j)x\|^q\right)^{1/q}
 \le B\|x\|,\qquad B=C_K\Delta^{-1-1/q}. \tag{5}
```

First observe that for any $|\zeta|=1$, $U=\bar\zeta A$, $F=I-U$ and $r>0$ the Kreiss inequality gives

```math
 \|Fx\|^2+2r\Re\langle Fx,x\rangle+d^2 r^2\|x\|^2\ge0.
```

Minimizing after division by $2r$ gives $\Re\langle Fx,x\rangle\ge-d\Vert Fx\Vert \Vert x\Vert$. Comparing the squared norms of $(tI-F)x$ and $(tI+F)x$ by $2t\Vert Fx\Vert \Vert x\Vert \le t^2\Vert x\Vert^2+\Vert Fx\Vert^2$ gives

```math
 P=t((1+t)I-U)^{-1},\qquad
 \|2P-I\|\le D,\qquad
 \|q_t(U)\|=\|(2+t)P-(1+t)I\|\le D+(1+K)t. \tag{6}
```

Restrict for now to an arc of length $\ell=\Delta/[12(1+K)]$. Choose arbitrary $\Vert y_j\Vert \le1$, put $v_j=sR_A((1+s)u_j)y_j$, and let $Vc=\sum_j c_j v_j$ as in Lemma 1. Choose a maximizing $c$ by finite dimensional compactness. If some $\mu_j>1/4$, splitting off that term gives $M\le K+(3/4)^{1/p}M$, hence $M\le K/(1-\sqrt{3/4})$.

Otherwise choose $\zeta,t$ by (4), set $w_j=\bar\zeta u_j$ and $\lambda_j=\overline{q_t(w_j)}$. We have

```math
 (U-w_j I)v_j=s(w_j v_j-\bar\zeta y_j),\qquad
 (q_t(U)-q_t(w_j)I)v_j
   =\frac{(2+t)P}{1+t-w_j}(U-w_jI)v_j.
```

The sum of these latter errors with coefficients $c_j\lambda_j$ has norm at most $C_K$. In fact, $t<1$, $\Vert P\Vert \le K$, $\Vert v_j\Vert \le K$, and

```math
 \left\|\left(\frac{s}{|1+t-w_j|}\right)_j\right\|_q
 \le\left\|\left(\frac{s}{|1+t-w_j|}\right)_j\right\|_2\le C .
```

For the last bound split each side of the centre into half-open intervals of length $s$. Each contains at most one point. Use $s/t\le4\pi$ on the first and $\pi/(2k)$ on interval $k\ge1$. Hölder now applies.

Since $q_t(w_j)\lambda_j=1$, (3) and (6) imply

```math
 M\le\|q_t(U)V(c\lambda)\|+C_K
 \le \big(D+(1+K)t\big)\sqrt{1-\gamma}\,M+C_K .
```

The multiplier is at most $\sqrt{1-D^2\Delta}+\Delta/4\le1-\Delta/4$. Thus $M\le C_K/\Delta$. Applying this local estimate to $A^*$ and the conjugate points, then taking the supremum over $y_j$ and over $\Vert c\Vert_p\le1$, proves (5) on one arc with $C_K/\Delta$. Explicitly, with $B_j=sR_A((1+s)u_j)$, the local bound for the adjoint gives

```math
 \left(\sum_j\|B_j x\|^q\right)^{1/q}
 =\sup_{\|c\|_p\le1,\ \|y_j\|\le1}
 \left|\left\langle x,\sum_j c_j B_j^* y_j\right\rangle\right|
 \le C_K\Delta^{-1}\|x\|.
```
 Partitioning the circle into at most $C_K/\Delta$ such arcs proves (5).

## 4. From samples to all powers

Let $\Vert x\Vert =\Vert y\Vert =1$, $f(z)=\langle R_T(z)x,y\rangle$ with the first slot linear. At $z=(1+s)u$,

```math
 s^2|f'(z)|\le \|sR_T(z)x\|\ \|sR_{T^*}(\bar z)y\|.
```

By (5) and Hölder, for $J$ angularly $s$-separated points,

```math
 \sum_j s^2 |f'((1+s)u_j)|\le B^2 J^\gamma . \tag{7}
```

We also need the endpoint values

```math
 \sum_j s |f((1+s)u_j)|\le C_K B^2 J^\gamma . \tag{8}
```

To prove (8), integrate radially outwards. For $s\le r\le1$, colour the points into $h\le\min(J,4r/s)$ classes separated by $r$. Indeed the graph joining pairs at distance less than $r$ has at most $2r/s$ neighbours at any vertex by separation, so greedy colouring suffices. Apply (7) at scale $r$ in each class and sum by concavity. The contribution is at most

```math
 B^2 J^\gamma\int_s^1\frac{s}{r^2}(4r/s)^{1-\gamma}\,dr
 \le 4B^2J^\gamma/\gamma .
```

The endpoint at radius two contributes at most $sJK\le2\pi K$. This proves (8) since $\gamma>b>0$ and we may take $B\ge1$.

Take $s=1/(n+1)$ and $g(\theta)=f((1+s)e^{i\theta})$. Cauchy's coefficient formula for the expansion at infinity and integration by parts give

```math
 |\langle T^n x,y\rangle|
 \le\frac{e s}{2\pi}\int_0^{2\pi}|g'(\theta)|\,d\theta. \tag{9}
```

The Laurent coefficients follow from the Neumann series at infinity, continued to $|z|>1$ by analyticity. Partition the circle into $Q=\lfloor2\pi/s\rfloor$ equal half-open arcs of length in $[s,2s]$. Any selection of $J$ arcs can be coloured with three colours so no adjacent arcs share a colour, including across the seam. One sample per closed arc is then $s$-separated within each colour. Applying (7) at maxima of $|g'|$ and (8) at maxima of $|g|$ gives

```math
 \sum_{\text{selected }I}\left(\int_I|g'|+2\max_{\bar I}|g|\right)
 \le C_K B^2 J^\gamma/s . \tag{10}
```

Here $|g'|=(1+s)|f'|$. Taking all arcs proves the bound with $J=Q$ even in infinite dimension.

For finite $m$, $f$ is rational of degree at most $m$ by factoring the difference of the minimal polynomial at $z$ and at $T$ by $zI-T$. For every real $\alpha$, $h=\Re(e^{-i\alpha}g)$ is rational of degree at most $2m$ in $e^{i\theta}$, since conjugation on the circle replaces that variable by its reciprocal. If nonconstant, $h$ has at most $4m$ critical points by the quotient rule. Select the arcs containing them, so $J\le\min(4m,Q)$. The total variation of $h$ is the sum of increments in absolute value between cyclically consecutive critical points. For segments staying inside an arc, integrate $|g'|$ over those disjoint segments. For segments crossing an arc boundary, charge the two endpoint moduli to their respective arcs. Each selected arc is charged at most twice, once on entry and once on exit, also when a single arc contains every critical point. Thus (10) bounds the variation, trivially also for constant $h$. Finally

```math
 \int |g'|=\tfrac14\int_0^{2\pi}\operatorname{Var}(\Re(e^{-i\alpha}g))\,d\alpha
```

by integrating absolute real projections. With (9) this gives

```math
 \|T^n\|\le C_K\Delta^{-(3-\gamma)} L^\gamma .
```

Choose $\Delta=(1-b)/(2(1+\log L))$. Then $L^\Delta\le e$ and $\Delta^{-(3-\gamma)}\le\Delta^{-(3-b)}$. This proves (2). In dimension $N$ we have $m\le N$ by Cayley-Hamilton, giving the upper half of (1).

## 5. A one-sided weighted shift with prescribed Kreiss bound

On $\ell^2(\lbrace 1,2,\ldots\rbrace)$ let $S e_j=w_j e_{j+1}$ with $w_j=\sqrt{1+b/j}$. We claim $K(S)\le K$. Powers of $S$ have norm at most $\sqrt{n+1}$ at time $n$, by comparison with the telescoping product for $b=1$. Thus all required resolvents exist by their norm-convergent series. Diagonal unitary modulation reduces the proof to $z=1+s$ real, $s>0$.

Write $R=1+s$. We prove positivity of

```math
 H=(RI-S)^*(RI-S)-(1-d^2)s^2 I .
```

Its diagonal is $2R+d^2s^2+b/j$ and its off-diagonal entries are $-Rw_j$. Choose $0<r<1$ by $r+r^{-1}=2+d^2s^2/R$. Use the positive test sequence

```math
 h_j=\frac{j r^{j-1}}{w_1\cdots w_{j-1}} .
```

Then $w_jh_{j+1}/h_j=r(1+1/j)$ and $w_{j-1}h_{j-1}/h_j=r^{-1}(1-(1-b)/j)$ for $j\ge2$. At $j=1$ the absent backward term is zero, smaller than the formula $b/r$. Hence

```math
 \frac{(Hh)_j}{h_j}\ge
 \frac{b-R(r-(1-b)/r)}{j}
 =\frac{bs}{2j}\left(\sqrt{4(1+s)+d^2s^2}-2-d^2s\right)\ge0. \tag{11}
```

The equality uses $(2-b)d=b$ and $R(r^{-1}-r)=ds\sqrt{4R+d^2s^2}$. The final comparison follows by squaring, with difference $(1-d^2)(4s+d^2s^2)$. For finitely supported $x$, expansion gives

```math
 \langle Hx,x\rangle=
 \sum_{j\ge1}Rw_j h_jh_{j+1}
 \left|\frac{x_j}{h_j}-\frac{x_{j+1}}{h_{j+1}}\right|^2
 +\sum_{j\ge1}\frac{(Hh)_j}{h_j}|x_j|^2 .
```

Density proves the claim. In particular every finite forward shift with weights between zero and $w_j$ has Kreiss constant at most $K$. Its resolvent at $z$ is dominated entry by entry in modulus by the corresponding compression of $R_S(|z|)$, by the series. Apply this comparison to the coordinatewise absolute value of the input. This step avoids losing the final diagonal term in a finite truncation of $H$.

## 6. Joining the two ends

Fix $N$, put $m_0=\lfloor N/4\rfloor$ and let $W$ be the finite forward shift with edge weights for $1\le j<N$

```math
 a_j=\begin{cases}
 w_j& j\le m_0,\\
 w_{N-j}& N-j\le m_0,\\
 1&\text{otherwise}.
 \end{cases}
```

Let $W_1$ retain only the left modification of the unit weights and $W_2$ only the right modification. Section 5 gives $K(W_1)\le K$ and $W_2$ is the reversal of $W_1^*$, hence $K(W_2)\le K$.

Put $\phi_j=\pi\min(1/2,\max(0,j/N-1/4))$, and let $E_1,E_2$ be the diagonal matrices with entries $\cos\phi_j,\sin\phi_j$, respectively. Then $E_1^2+E_2^2=I$, and $WE_i=W_iE_i$ since the input coordinates on the opposite modified edges vanish. The two commutators satisfy

```math
 \sum_{i=1}^2\|[W,E_i]x\|^2
 =\sum_{j<N}a_j^2|x_j|^2\,4\sin^2((\phi_{j+1}-\phi_j)/2)
 \le (5/N)^2\|x\|^2, \tag{12}
```

because $a_j\le\sqrt 2$ and $\sqrt2\pi<5$.

Set $\rho=(1+5K/N)^{-1}$ and $T=\rho W$. For $|z|>1$, take the Hilbert direct sum of the two localized inequalities to obtain

```math
 \frac{|z|-\rho}{K}\|x\|
 \le\left(\sum_i\|(zI-\rho W_i)E_i x\|^2\right)^{1/2}
 \le\|(zI-T)x\|+\frac{5\rho}{N}\|x\|.
```

The first inequality uses $|z/\rho|>1$. The second is the triangle inequality and (12). The identity $1-\rho=5K\rho/N$ yields $K(T)\le K$, since $T$ is nilpotent. Yet

```math
 \|T^{N-1}\|=\rho^{N-1}\prod_{j=1}^{m_0}(1+b/j)
 \ge e^{-5K}(m_0+1)^b\ge e^{-5K}(N/4)^b.
```

Here $\log(1+b/j)\ge b\log(1+1/j)$ by concavity. This finishes (1), including $N=1$ with the empty product convention.

**Corollary 4.** For $0<b<1$ the infinite shift of Section 5 has exactly

```math
 K(S)=\frac{2-b}{2\sqrt{1-b}}. 
```

Indeed this expression is $K$ when $b=1-D^{-2}$. If $K(S)<K$, choose $K(S)<K'<K$ with $K'>1$. The last paragraph of Section 5 bounds both one-sided finite shifts by $K'$. Repeat Section 6 using $\rho=(1+5K'/N)^{-1}$ and the original weights. This gives a lower exponent $b$ at $K'$, contradicting (2) because $1-(K'+\sqrt{K'^2-1})^{-2}<b$.

The infimum of $q\ge2$ for which a uniform bound of the form (5) holds at fixed $K$ is $2D^2$. Indeed (5) holds above this number. If it held below, it would also hold at some $2<q'<2D^2$ by norm monotonicity. Applying (7), (9) and the all-arcs derivative estimate in (10) with $\gamma'=1-2/q'<b$ would contradict Section 6 at $n=N-1$. This argument leaves the endpoint sampling inequality open.

## 7. Endpoint and interpretation

If $K(T)\le1$, expanding $\Vert (R\zeta I-T)x\Vert^2\ge(R-1)^2\Vert x\Vert^2$ and sending $R$ to infinity gives $|\langle Tx,x\rangle|\le\Vert x\Vert^2$. Conversely this numerical radius bound implies the exterior lower bound by Cauchy-Schwarz, also for the adjoint, hence invertibility and $K(T)\le1$. For $|z|<1$, $I-zT$ has nonnegative real part, as does its inverse by congruence. Therefore $P(\theta)=\Re (I-r e^{i\theta}T)^{-1}$ for $0<r<1$ is positive with normalized mean $I$. Its Fourier coefficients at positive indices $r^nT^n/2$, $n\ge1$, have norm at most one by applying Cauchy-Schwarz to the integral of $\langle P(\theta)x,y\rangle e^{-in\theta}$. Let $r\uparrow1$. The two-dimensional shift of weight two attains the resulting bound $2$ and has numerical radius one.

Thus $\beta(1)=0$. The asymptotic statements follow directly from the displayed formula in Section 1. In particular the proposed large-$K$ bound would imply $1-b\ge c/K$ for all large $K$, whereas $K(1-b)\to0$. Constants in (1) are allowed to depend on fixed $K$. No uniform equivalence for joint limits in $N,K$ is asserted.

## 8. Literature comparison and scope, 31 December 2026

The search covered arXiv abstracts and full texts, general web results, and domain-restricted searches of GitHub and Hexagon for all three problem families. The statements below describe sources located, including preprints. Search coverage cannot establish priority or exclude unpublished work.

* **Ordinary Kreiss growth.** [Chalmoukis, Tsikalas and Yakubovich, Sections 1 and 6](https://arxiv.org/pdf/2512.10025) formulate the fixed-$K$ problem, report the classical $eKN$ upper bound and Nikolski's $N^{1-2/K}/5$ lower bound for $K>\pi+1$, and obtain lower bounds at small constants under stronger hypotheses. [Lorist, Meyries and Veraar, Theorem 1.6](https://arxiv.org/pdf/2608.06272#page=6) obtain dimension exponent at least $(K-1)/(50+K-1)$ even for the strong Kreiss condition, with unimodular diagonalizable examples. [Arnold, Theorem 1.3(i)](https://arxiv.org/pdf/2608.13397) obtains a power-index upper exponent $1-\tfrac12\log_2(1+(2eK)^{-2})$ for Hilbert spaces. The [project's earlier sublinear result](https://github.com/Zer0codestuff/fast-matrix-multiplication/tree/668e19660c98a24996abd5e659a9b0e91c5dcc06/formalization/nikolski-kreiss), also consulted locally, supplies the critical-arc strategy and an upper exponent of the form $1-c/K^2$ in dimension. Sections 2 to 4 above replace its separation argument with balanced second variation, and use a radial integral to control the values at critical arcs. Sections 5 and 6 give the matching exponent with nilpotents. No assertion here upgrades the lower bound to the strong Kreiss condition. The earlier Lean work does not certify this new theorem.
* **Tridisc.** [Knese, using Kosiński](https://arxiv.org/abs/1508.06488) establishes $C_3(3)=1$. [Hartz](https://doi.org/10.1007/s00208-024-03040-2) records Holbrook's counterexample giving $C_3(4)>1$ and proves an $O(\log(k+1))$ bound for degree at most $k$ in three variables. The precise supremum in dimension four was not identified in this search. [Hexagon 2612.05427, Theorem 1.1](https://hexagonmath.org/pdf/2612.05427v1) reports an $\Omega((\log k)^{1/6})$ lower bound in dimension at most $k^3$, hence also $\Omega((\log N)^{1/6})$ in dimension $N$ by padding. [Ray, Theorem 1](https://arxiv.org/pdf/2612.33651) reports the same degree exponent. A degree cutoff and a matrix-size cutoff impose different constraints. The degree estimate alone gives no such upper bound for unrestricted degree in dimension $N$. For context an elementary dimension upper bound is $\sqrt N$. Normalize $\Vert p\Vert_\infty=1$ and fix a unit vector $x$. The vector $f(z)=p(z,T_2,T_3)x$ has norm at most one by Andô's inequality. Writing its entries as $f_j$, the row $[f_1(T_1),\ldots,f_N(T_1)]$ is contractive by the one-variable unitary dilation theorem. Applying it to $(e_1,\ldots,e_N)$ gives $p(T)x$ and the stated bound. This is a baseline, with no claim of optimality or novelty.
* **Almost normal matrices.** The relevant norm here is the spectral norm. [Kachkovskiy and Safarov](https://arxiv.org/abs/1403.2021) give the square-root order with an absolute constant. [Herrera, equation (1)](https://arxiv.org/pdf/2609.15057#page=2) still uses a symbolic constant for the self-adjoint pair estimate. For $A=X+iY$, $\Vert [A^*,A]\Vert =2\Vert [X,Y]\Vert$, so conventions affect numerical constants. I found no verified numerical universal square-root constant for the specified operator-norm problem. [Hastings](https://arxiv.org/abs/0808.2474) treats constructive approximation, and [Bansil and Kachkovskiy](https://arxiv.org/abs/2608.31000) give a numerical cube-root estimate in normalized Hilbert-Schmidt norm with an additional commutation constraint. [Hastings and Loring](https://arxiv.org/abs/0910.5490) explain the topological obstruction for Hermitian triples. An unrestricted three-matrix analogue is false.
* **Similarity.** [Pisier's counterexample](https://arxiv.org/abs/math/9602207) concerns similarity to contractions even under polynomial boundedness. The present result estimates powers from the ordinary resolvent condition. It gives no sharp condition-number estimate for conjugating a power-bounded matrix to a contraction.

## 9. Reproduction

Run **python3 -I -B verify.py** in this directory. The script checks polynomial identities over the rationals, 1,008 rational tridiagonal factorizations, numerical matrix examples and deliberately invalid variants. For 12 finite shifts it also checks all radii by expanding each leading principal minor of $(RI-T)^*(RI-T)-s^2 I/K^2$ in $s=R-1$. A positive constant term and nonnegative coefficients certify strict positivity for $s\ge0$, and diagonal modulation covers every angle. Finite tests cannot establish the universal inequalities, the compactness arguments or literature priority. Those parts of the manuscript require mathematical review.
