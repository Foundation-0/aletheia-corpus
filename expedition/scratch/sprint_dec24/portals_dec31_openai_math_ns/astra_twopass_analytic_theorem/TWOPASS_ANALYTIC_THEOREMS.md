# Two-pass contraction, Wick–Bernoulli thresholds and dwell windows

For a real invertible transport $U$ and positive diagonal damping $0<D\le I$, put
$R=U^{-1}DU$ and $M=RD$. All norms below are Euclidean operator norms unless marked $F$.
“Safe” means norm at most one. Strict contraction and gain mean norm below and above one, respectively.
Zero damping **rates** give $D=I$. Zero diagonal **entries** are allowed only as limits in box suprema.

| Question | Result |
|---|---|
| Uniform damping box in dimension two | Both the norm and spectral radius have sharp corner formulas. |
| Absolute shear normalization | The kernel prefactors in the **squared** thresholds are $4$ for $R$ and $16$ for $M$, with different arguments and an extra exponential for $M$. PR #67 needs correction. |
| Two-dimensional dwell | There is at most one open gain interval. Its existence, integer sampling and true norm maximum have separate exact tests. |
| Three-dimensional cascade | A standard exponential shear can give exactly two bands. For that shear, equally spaced rates forbid this and yield a sharp $7/9$ example for the shear ratio. General triangular shears can exceed every box vertex. |

## 1. Sharp box bounds in dimension two

Let $U=\left(\begin{smallmatrix}a&b\\c&d\end{smallmatrix}\right)$,
$\Delta=ad-bc\ne0$, $D=\operatorname{diag}(r,t)$ and
$$
h=\frac{ad}{\Delta}=1+\frac{bc}{\Delta},\quad
p=\frac{bd}{\Delta},\quad n=-\frac{ac}{\Delta},\qquad
c_1=h^2+n^2,\quad c_2=h^2+p^2.
$$
In particular $c_1=a^2(c^2+d^2)/\Delta^2$ and $c_2=d^2(a^2+b^2)/\Delta^2$.

**Theorem 1.** Over $0<r,t\le1$,
$$
\boxed{\sup\|M\|^2=K=\max(1,c_1,c_2)},\qquad
\boxed{\sup\rho(M)=L=\max(1,|h|)}.
$$
Thus uniform norm safety is equivalent to $c_1,c_2\le1$. Uniform spectral safety is equivalent to $-2\le bc/\Delta\le0$.

**Proof.** Direct multiplication gives
$$
M=rtI+(r-t)\begin{pmatrix}hr&pt\\nr&-ht\end{pmatrix},
\quad \det M=r^2t^2,\quad \operatorname{tr}M=2rt+h(r-t)^2.
$$
At $(1,1)$ we get $I$. At $(1,0)$ and $(0,1)$ the matrices have at most one nonzero column, of squared length $c_1$ and $c_2$, respectively, and eigenvalues $0,h$. Continuity gives both lower bounds, including when a column vanishes.

Expanding the Frobenius norm gives
$$
\|M\|_F^2=2r^2t^2+(r-t)^2(c_1r^2+2hrt+c_2t^2).
$$
Since $\det(KI-M^\top M)=K^2-K\|M\|_F^2+r^4t^4$, the exact slack is
$$
\begin{aligned}
\det(KI-M^\top M)
&=(K-r^2t^2)^2-K^2(r^2-t^2)^2\\
&\quad+K(r-t)^2\big[(K-c_1)r^2+2(K-h)rt+(K-c_2)t^2\big].
\end{aligned}
$$
The bracket is nonnegative since $h\le\sqrt K\le K$. The first line is nonnegative since
$K-r^2t^2\ge K(1-r^2t^2)\ge K|r^2-t^2|$,
where the second inequality follows by squaring and using $(1-r^4)(1-t^4)\ge0$.
If the larger eigenvalue of $M^\top M$ exceeded $K$, the determinant sign would force the smaller to be at least $K$, contradicting their product $r^4t^4\le K^2$. This completes the analytic sufficiency step left open in `DEF_CERT_STABILITY_STUDY.md`, lines 42–53 and 201–209.

For a real quadratic with nonnegative root product $P\le L^2$, both roots have modulus at most $L$ iff the absolute sum is at most $L+P/L$. For conjugate roots this follows from $2\sqrt P\le L+P/L$. For real roots use their common weak sign and monotonicity of $u+P/u$ for the larger modulus $u\ge\sqrt P$ (the zero pair is immediate). Here
$$
\begin{aligned}
L+\frac{r^2t^2}{L}-|\operatorname{tr}M|
&\ge L+\frac{r^2t^2}{L}-2rt-L(r-t)^2\\
&=L(1-r^2)(1-t^2)+(L-1)rt\,[2-(1+1/L)rt]\ge0.
\end{aligned}
$$
This proves the second formula. For instance $U=I+E_{12}$ gives $h=1$ but $c_2=2$. At $(1,1/2)$ the squared norm exceeds one since $\det(I-M^\top M)=-1/16$.

## 2. Shear thresholds and rate reversal

Take $U=I+sE_{12}$, $r=e^{-\nu a}$, $t=e^{-\nu b}$, with $a=\ell_1,b=\ell_2>0$, $a\ne b$ and $\nu>0$. Write $\delta=b-a$, $A=\nu a$, $B=\nu b$, $C=\nu\delta/2$.
The matrices are
$$
R=\begin{pmatrix}r&s(r-t)\\0&t\end{pmatrix},\qquad
M=\begin{pmatrix}r^2&st(r-t)\\0&t^2\end{pmatrix}.
$$
For $T=\left(\begin{smallmatrix}u&v\\0&w\end{smallmatrix}\right)$ with $|u|,|w|<1$ the first pivot of $I-T^\top T$ is positive and its determinant is $(1-u^2)(1-w^2)-v^2$. Thus the squared thresholds for $|s|$ are
$$
Q_R=\frac{(1-r^2)(1-t^2)}{(r-t)^2},\qquad
Q_M=\frac{(1-r^4)(1-t^4)}{t^2(r-t)^2}
=Q_R\,\frac{(1+r^2)(1+t^2)}{t^2}.
$$
Safety is exactly $s^2\le Q$ with equality giving norm one. For equal rates the off-diagonal vanishes and all shears are safe. The same holds at $\nu=0$ itself. The finite limits as $\nu\downarrow0$ concern **positive** times.

**Theorem 2.** Put $S(u)=\sinh(u)/u$ and $K_u=K(-1;u)=1/S(u)^2$ with values one at zero. The identities $1-r^{2j}=2e^{-jA}\sinh(jA)$ and $r-t=2e^{-(A+B)/2}\sinh C$ give
$$
\boxed{Q_R=\frac{\sinh A\,\sinh B}{\sinh^2 C}
=\frac{4ab}{\delta^2}\frac{K_C}{\sqrt{K_A K_B}}},\qquad
\boxed{Q_M=e^{\delta\nu}\frac{\sinh(2A)\sinh(2B)}{\sinh^2 C}
=\frac{16ab}{\delta^2}e^{\delta\nu}\frac{K_C}{\sqrt{K_{2A}K_{2B}}}}.
$$
Indeed the second exponential quotient is $e^{-2A-2B}/e^{-A-3B}=e^{B-A}$. The positive square roots follow from $S>0$ on the real line.

For the Bernoulli expansion use $z/(e^z-1)=\sum B_n z^n/n!$ in $u\coth u=u+2u/(e^{2u}-1)$. Subtracting $u$ times the derivative of $u\coth u$ from itself gives
$$
K_u=1+\sum_{n\ge1}(1-2n)\frac{2^{2n} B_{2n}}{(2n)!}u^{2n}
=1-u^2/3+u^4/15-2u^6/189+\cdots.
$$
Multiplying $S(jA)S(jB)K_C$ gives quadratic coefficient $e_j=j^2(a^2+b^2)/6-\delta^2/12$. In particular
$$
\begin{aligned}
\frac{\delta^2 Q_R}{4ab}
&=1+\frac{(a+b)^2}{12}\nu^2+
\frac{-a^4+8a^3b+18a^2b^2+8ab^3-b^4}{720}\nu^4+O(\nu^6),\\
\frac{\delta^2 Q_M}{16ab}
&=1+\delta\nu+(e_2+\delta^2/2)\nu^2+
(\delta e_2+\delta^3/6)\nu^3+O(\nu^4).
\end{aligned}
$$
Rate reversal sends $Q_M(a,b;\nu)$ to $e^{-2\delta\nu}Q_M(a,b;\nu)=Q_M(a,b;-\nu)$ as an analytic germ. All odd terms reverse sign. The odd part of the normalized second threshold is exactly $\sinh(\delta\nu)S(2A)S(2B)K_C$. For distinct unit-circle phases the real damping test must instead use the Hermitian Gram matrix. The second column has squared length $1+s^2|r-t|^2$ for either pass, giving threshold zero, with coincident phases as the exception.

**Absolute calibration.** For $(r,t)=(3/5,5/13)$, $r-t=14/65$ and $(1-r^2)(1-t^2)=2304/4225$. Hence $Q_R=576/49$, $|s|=24/7$ and $Q_M=3799296/30625$. The erroneous single-pass scale predicts $48/7$, where the actual single-pass Gram defect has determinant $-6912/4225$. See the line audit and literal patch in the appendix.

## 3. One gain interval in dimension two

Let $a>b>0$, $0<v<1$ and $x>0$. Use damping $(e^{-ax},e^{-bx})$. An integer dwell $k$ means $x=k\tau$, $\tau=-\log v$. Set
$$
z=e^{-(a-b)x},\qquad p=\frac{4b}{a-b},\qquad q=s^2,\qquad
H(z)=\frac{z^p(1-z)^2}{(1-z^p)(1-z^{p+4})}.
$$
Then $M(x)=z^{p/2}\left(\begin{smallmatrix}z^2&s(z-1)\\0&1\end{smallmatrix}\right)$ and
$$
G_q(z)=\det(I-M^\top M)=(1-z^p)(1-z^{p+4})(1-qH(z)).
$$
In particular gain is exactly $qH(z)>1$. The variable $z$ **decreases** with time.

**Theorem 3.** There is a unique $z_*\in(0,1)$ solving
$$
\frac{p}{1-z^p}-\frac{2z}{1-z}+\frac{(p+4)z^{p+4}}{1-z^{p+4}}=0.
$$
The sharp continuous threshold and the small-time threshold are
$$
\boxed{s_*(a/b)^2=\frac{(1-z_*^p)(1-z_*^{p+4})}{z_*^p(1-z_*)^2}},
\qquad s_0^2=p(p+4)=\frac{16ab}{(a-b)^2}>s_*^2 .
$$
This unique-root description is algebraic for rational $p=m/n$ after $z=w^n$ and clearing denominators, discarding endpoints. For arbitrary real $p$ it uses real powers. For instance $p=1$ gives $H=z/(1+z+z^2+z^3+z^4)$ and $1-z_*^2-2z_*^3-3z_*^4=0$, with $11/20<z_*<4/7$.

**Root-count proof.** We use the following form of Descartes' rule. A sum of nonzero multiples of distinct increasing real powers of $z$ has at most as many positive roots, counted with multiplicities, as coefficient sign changes. Divide out the least power. Differentiation then removes the constant term and preserves all remaining signs. Rolle's theorem with multiplicities loses at most one root. If the first two signs agree and there is a first positive root, the function initially moves away from zero, so there is an extra derivative zero before that root. Induction from a single monomial proves the rule.

The continuous extension has $H(0)=0$ and, by expanding the two factors at one,
$$
H(1-\epsilon)=\frac{1+\epsilon+O(\epsilon^2)}{p(p+4)}.
$$
There is an interior maximum. The displayed stationarity equation is $zH'/H=0$. At **any** stationary point $z_0$ set $q=1/H(z_0)>0$. The function
$$
G_q(z)=1-(1+q)z^p+2qz^{p+1}-qz^{p+2}-z^{p+4}+z^{2p+4}
$$
has four sign changes, a root of order at least two at $1$ and a root of order at least two at $z_0$. These exhaust the budget, so each is double. Since $G_q(0)=1$, $G_q$ stays positive elsewhere on $(0,1)$. Consequently every stationary point would be a **unique global maximizer** of $H$. This proves uniqueness and strict increase then decrease in $z$.

### Continuous and sampled decisions

| Shear | Continuous behavior for $x>0$ |
|---|---|
| $\lvert s\rvert<s_*$ | Strict contraction everywhere. |
| $\lvert s\rvert=s_*$ | One contact at $x_*=-\log z_* /(a-b)$, strict contraction elsewhere. |
| $s_*<\lvert s\rvert<s_0$ | Strict contraction at sufficiently small and large times, with one open gain interval $(x_-,x_+)$. |
| $\lvert s\rvert\ge s_0$ | Gain from arbitrarily small positive times up to $x_+$, then strict contraction. Even equality gives initial gain by the linear term in $H(1-\epsilon)$. |

Finite positive endpoints are norm-one contacts from $qH(e^{-(a-b)x})=1$. Put $x_-=0$ in the last case. Whenever a continuous gain interval exists, its entire integer intersection is
$$
k_{\min}=\max(1,\lfloor x_-/\tau\rfloor+1),\qquad
k_{\max}=\lceil x_+/\tau\rceil-1.
$$
It is empty if $k_{\min}>k_{\max}$. There is a genuine sampled band with a safe prefix iff $2\le k_{\min}\le k_{\max}$. For a **strict** prefix require $qH(v^{(a-b)(k_{\min}-1)})<1$ as well, since the last prefix sample can be a contact. For a strict tail require $qH(v^{(a-b)(k_{\max}+1)})<1$. The open-end convention handles exact lattice contacts.

Equivalently the all-integer safety threshold squared is the reciprocal of the larger score at $k=\max(1,\lfloor x_*/\tau\rfloor)$ and $k=\max(1,\lceil x_*/\tau\rceil)$. This follows from strict monotonicity on either side. It can exceed the continuous threshold.

### Exact maximum of the norm itself

Define
$$
T=1+z^4+q(1-z)^2,\qquad
f(z)=\|M(x)\|^2=\frac{z^p}{2}\left(T+\sqrt{T^2-4z^4}\right).
$$
For $q<s_*^2$ the supremum is one, approached only as $x\downarrow0$. For equality the maximum is one at $z_*$. For $q>s_*^2$ the maximum is exactly $f(z_m)$ at $x_m=-\log z_m/(a-b)$, where $z_m$ is the **unique** root in $(0,1)$ satisfying $G_q(z_m)<0$ of the sextic
$$
(p+2)^2\underbrace{[(1+z)^2+q][(1+z^2)^2+q(1-z)^2]}_{C(z)}
-4\underbrace{[(1+z)(1+z^2)+q]^2}_{W(z)^2}=0.
$$
Indeed $T^2-4z^4=(1-z)^2 C$, and differentiation gives $zf'/f=p+2-2W/\sqrt C$ with $W>0$. Squaring adds no sign ambiguity.

To see uniqueness, at a stationary point with $f(z)=c>1$ the function
$$
P_c(z)=c^2-cz^p T+z^{2p+4}
$$
has a multiple zero there. It has the same four sign changes as $G_q$. It also has at least two roots **above** one. In fact $P_c(1)=(c-1)^2>0$, $P_c(c^{1/p})=-qc^2(1-c^{1/p})^2<0$ and $P_c$ tends to positive infinity. Thus the only root below one is double, and $P_c\ge0$ there. The smaller squared singular value is at most $z^{p+4}<1$ by testing the first coordinate. Hence $f\le c$ with equality only at that stationary point. Existence follows from the endpoint limits zero and one and the presence of gain.

### Ordering and the rational dwell example

For $x>0$ let $g(u)=u\coth(ux)$, with $g(0)=1/x$. This function is strictly increasing and convex for $u>0$ since $\sinh(ux)\cosh(ux)>ux$ and $g''(u)=2x(ux\coth(ux)-1)/\sinh^2(ux)>0$. Thus
$g(ja)+g(jb)\ge 2g(j(a+b)/2)>2g(|a-b|/2)$ for $j=1,2$.
This is positivity of the logarithmic derivative in $x$ of the even hyperbolic quotient in Theorem 2. It proves that the single-pass score $1/Q_R$ decreases strictly, and that $1/Q_M$ decreases strictly for the forward order $a<b$. The latter gives the sharp all-time threshold $4\sqrt{ab}/(b-a)$ for that order. The monotonicity statement concerns the gain test. The norm of a general single-pass power can first grow and later decay.

At $(a,b,v,s)=(9,1,99/100,4/3)$ direct substitution in $G_q$ gives signs $+,-,-,+$ at $k=3,4,17,18$. The one-interval theorem proves strict gain **exactly** at $4,\ldots,17$, with strict contraction at every other positive integer. Reversing the rates is strictly safe since $4/3<3/2$. Replacing $v$ by $v^{20}$ misses the whole window. Writing $w=z^{1/2}=v^{4k}$ gives $H=w(1+w)^2/\sum_{i=0}^8w^i$. The derivative in $w$ has signs $-,+$ at $k=9,10$, while the sextic has signs $-,+$ at $k=11,12$. These rational brackets separate the time of the score maximum from that of the norm maximum.

## 4. Triangular cascades and alternating transport

**Theorem 4.** In dimension three, every triangular transport is spectrally safe throughout the damping box. Uniform norm safety holds exactly for diagonal transports. For the standard exponential shear the full box norm is attained in the closure at $(1,0,1)$. The vertex rule fails for general triangular shears. Along a fixed family of positive rates the sharp shear can drop strictly in dimension three, and even the standard exponential shear can have two disjoint gain bands.

### 4.1. A sharp test at each dwell

Left multiplication of $U$ by an invertible diagonal matrix leaves $R$ unchanged. Hence write
$$
U=\begin{pmatrix}1&u&w\\0&1&v\\0&0&1\end{pmatrix},\quad
D=\operatorname{diag}(x,y,z),\quad
M=\begin{pmatrix}x^2&A&C\\0&y^2&B\\0&0&z^2\end{pmatrix},
$$
where multiplication gives
$$
A=uy(x-y),\qquad B=vz(y-z),\qquad C=z[w(x-z)-uv(y-z)].
$$
The eigenvalues are the three diagonal squares. For any unit upper triangular $U$, the box corner with only entry $j$ equal to one gives $M=U^{-1}e_je_j^\top$. The $j$th entry of $U^{-1}e_j$ is one. Norm safety forces every other entry to vanish, so $U=I$ after normalization. The converse follows from $M=D^2$. This proof works in every dimension. In particular the uniform-box critical shear is **zero** in both dimensions for a nontrivial shear family through the identity.

Suppose $0<x,y,z<1$ and put $H=1-x^4$, $K=1-y^4$, $L=1-z^4$.
With $J=KC+y^2AB$, safety is exactly
$$
\boxed{HK-A^2\ge0,\qquad KL-B^2\ge0,\qquad
(HK-A^2)(KL-B^2)\ge J^2.}
$$
Indeed, for input $(\xi,\eta,\zeta)$ subtract the squared output from the squared input and minimize first over $\xi$. This leaves
$\eta^2+\zeta^2-(y^2\eta+B\zeta)^2-z^4\zeta^2-(A\eta+C\zeta)^2/H$.
Completing the square with $h=\eta-y^2B\zeta/K$ gives
$$
K h^2+(L-B^2/K)\zeta^2-(Ah+J\zeta/K)^2/H.
$$
Equivalently the safety test is positivity of
$\left(\begin{smallmatrix}H&A&J/K\\A&K&0\\J/K&0&L-B^2/K\end{smallmatrix}\right)$
by taking its first Schur complement. Eliminating its positive middle pivot instead gives the stated test, including zero adjacent minors. Also
$$
K\det(I-M^\top M)=(HK-A^2)(KL-B^2)-J^2.
$$
If a diagonal entry equals one, its row and column in a contraction must both equal the corresponding coordinate row and column, by testing $M$ and $M^\top$. Remove that coordinate after checking these equalities.

For a common shear parameter choose $(u,v,w)=(s\alpha,s\beta,s^2\gamma)$, which includes every triangular example at $s=1$. Let $A_0,B_0,C_0,J_0$ denote the entries and combination at $s=1$. Define
$$
P=\frac{A_0^2}{HK},\quad Q=\frac{B_0^2}{KL},\quad
T=\frac{J_0}{K\sqrt{HL}},\qquad
\Lambda=\frac{P+Q+\sqrt{(P-Q)^2+4T^2}}2.
$$
The test reads $I_2-s^2\left(\begin{smallmatrix}P&T\\T&Q\end{smallmatrix}\right)\succeq0$.
The squared critical shear is $1/\Lambda$, interpreted as infinity for $\Lambda=0$. For any dwell set it is $1/\sup\Lambda$. Compared with the stricter **adjacent** two-dimensional threshold at fixed damping, the reduction is strict iff $J_0\ne0$. Even for $\alpha=\beta=1,\gamma=1/2$ both links can be active while $J_0=0$, for example $(x,y,z)=(1/4,1/2,47/64)$. There is no universal dimension-only ratio.

With $x,y,z$ positive exponentials of time with positive rates, the three polynomial inequalities above give a finite root characterization of all bands. Each left side after moving terms to the left is a finite sum of real powers of $e^{-\text{time}}$ with constant term one. By the rule proved in Section 3 each has finitely many roots. Test signs between successive roots and the inequalities themselves at contacts. The tail is strictly safe since $M\to0$.

### 4.2. Exact box supremum for the standard exponential shear

Let $N=E_{12}+E_{23}$, $U=\exp(sN)=I+sN+s^2N^2/2$ and $q=s^2$. Define
$$
\kappa=\frac{2+q+q^2+q\sqrt{(1+q)^2+4}}2.
$$
Then $\sup\|M\|^2=\kappa$. To prove this, identify coordinate masks with subsets of $\{1,2,3\}$ and also with their diagonal projections. Write $13$ for the mask $\{1,3\}$, $I$ for the full mask and $R(P)=U^{-1}PU$. At $13$ the nonzero-coordinate Gram block of $M$ is
$\left(\begin{smallmatrix}1&q\\q&1+q+q^2\end{smallmatrix}\right)$,
whose larger eigenvalue is $\kappa$. In particular
$$
\kappa\ge1+q+q^2,\qquad
(\kappa-1)(\kappa-1-q)=\kappa q^2,\qquad
\kappa-1=q(1+\sqrt{1+4\kappa})/2\ge 3q/2.
$$
Averaging the bounds gives $\kappa\ge1+5q/4+q^2/2$.

Every $D$ is an average of nested masks $P_t=\operatorname{diag}(\mathbf1_{d_i\ge t})$ over $0<t<1$. Bilinearity expresses $M$ as the double average of
$B(P,Q)=[R(P)Q+R(Q)P]/2$. It suffices to bound $\|B(P,Q)\|^2$ by $\kappa$ for nested $P\supseteq Q$. Empty $Q$ gives zero.

Except for $2$ and $13$, every mask satisfies $\|R(P)\|^2\le1+q+q^2/4$. This follows for singletons $1,3$ by the rank-one formula $R(i)=U^{-1}e_i e_i^\top U$, and for their complements since a nontrivial projection and its complement have equal norm. In an orthogonal splitting by the range these projections have blocks $\left(\begin{smallmatrix}I&F\\0&0\end{smallmatrix}\right)$ and $\left(\begin{smallmatrix}0&-F\\0&I\end{smallmatrix}\right)$, each of squared norm $1+\|F\|^2$. The triangle inequality handles pairs of these ordinary masks.

For the exceptional pairs the entries follow by keeping the indicated columns of $R(P),R(Q)$. Here $R(2)=(-s,1,0)^\top(0,1,s)$ and $R(13)=I-R(2)$.

| $(P,Q)$ | $\lVert B(P,Q)\rVert_F^2$ |
|---|---|
| $(2,2)$ | $1+q$ |
| $(I,2)$ | $1+q/2+q^2/4$ |
| $(23,2)$ | $(1+q)(1+q/4)$ |
| $(12,2)$ | $1+q/4$ |
| $(13,1)$ | $1+q^2/16$ |
| $(13,3)$ | $1+q+9q^2/16$ |

All are at most $\kappa$. The pair $(13,13)$ gives the lower bound itself. Finally
$$
B(I,13)=\begin{pmatrix}1&s/2&q/2\\0&0&-s/2\\0&0&1\end{pmatrix}.
$$
Combining its parallel first two columns and parallel last two rows by orthogonal transformations gives a two-dimensional triangular block with both diagonal entries $\sqrt{1+q/4}$ and off-diagonal $q/2$. Its squared norm is at most $\kappa$ by the scaled two-dimensional determinant test since $\kappa-1-q/4\ge\sqrt{\kappa}\,q/2$. This exhausts the nested pairs and proves the bound.

**Failure for general triangular shears.** Set $(u,v,w)=(1,1/2,0)$. Substitution gives squared norms at $000,100,010,001,110,101,011,111$ of
$0,1,2,3/2,1,(5+\sqrt5)/4,2,1$, respectively. Yet for $D=\operatorname{diag}(1/100,1,1/2)$,
$$
M(0,8,1)^\top=(-1609/200,65/8,1/4)^\top,\qquad
\|M(0,8,1)^\top\|^2-2\|(0,8,1)\|^2=16003/20000>0.
$$
Thus a vertex formula for the full norm fails already in dimension three, even though the uniform safety criterion remains exact.

### 4.3. Equal gaps, strict lowering and exact ratios

For the standard exponential shear, take arithmetic rates $(a,b,c)$ with $2b=a+c$. Write $u=e^{-a t/2}$ and $v=e^{-c t/2}$ for time $t>0$. Thus $D=\operatorname{diag}(u^2,uv,v^2)$. On the symmetric tensor square use the orthonormal basis
$e_1\otimes e_1,(e_1\otimes e_2+e_2\otimes e_1)/\sqrt2,e_2\otimes e_2$.
In this basis the symmetric square of $I+(s/\sqrt2)E_{12}$ is precisely $\exp(sN)$, and that of $\operatorname{diag}(u,v)$ is $D$. The tensor action preserves products and inverses, so
$$
M_3(s)=\operatorname{Sym}^2 M_2(u,v,s/\sqrt2),\qquad
\|M_3(s)\|=\|M_2(u,v,s/\sqrt2)\|^2.
$$
The norm identity follows by the singular value decomposition, or by testing the tensor square of a maximizing right singular vector for the lower bound and bounding the full tensor product for the upper bound. Thus equally spaced rates allow at most one gain band. For descending rates use Theorem 3 on $(a/2,c/2)$, multiplying its shear threshold by $\sqrt2$. Strict lowering relative to the strongest adjacent pair follows here because $x+z>2y$ and $(x-y)(y-z)>0$, so $J_0>0$ at every positive time including an adjacent score maximizer.

For ascending rates $a<b<c$ the all-positive-time thresholds satisfy
$$
S_3=\sqrt2\,\frac{4\sqrt{ac}}{c-a},\qquad
S_{2,\mathrm{adj}}=\min\left(\frac{4\sqrt{ab}}{b-a},\frac{4\sqrt{bc}}{c-b}\right)=\frac{4\sqrt{ab}}{b-a},
\qquad \frac{S_3}{S_{2,\mathrm{adj}}}=\sqrt{\frac{c}{a+c}} .
$$
In particular **$(64,81,98)$ gives $S_3=224/17$, $S_{2,\mathrm{adj}}=288/17$ and ratio $7/9$**, with distinct rates and both links active. This comparison holds the adjacent shear coefficient fixed. Comparing to the outer pair alone would give $\sqrt2$ instead.

**Strictly descending rates, all integer dwells.** Take $D_k=\operatorname{diag}(x,y,z)^k$ with $z=2/3$, $x^2=9/22$, $y^2=xz$ and positive roots. Then $x<y<z$ and the rates $(-\log x,-\log y,-\log z)$ are arithmetic. At the first dwell the ratio of the two adjacent scores $P/Q=(x/z)^2(1-z^4)/(1-x^4)$ is below one. By the symmetric square, the squared threshold ratio to the stricter pair $(y,z)$ is
$$
\frac{2Q_M(\sqrt x,\sqrt z)}{Q_M(y,z)}
=\frac{2z^2(1-x^2)}{(1-x^2z^2)(1+z^2)}=\frac49,
$$
where $Q_M$ here takes diagonal entries as arguments. To see why the first dwell controls the comparison, put $H_k(d,e)=1/Q_M(d^k,e^k)$ for $0<d<e<1$. Then
$H_{k+1}/H_k<e^4(1+1/k)^2$ because the average of $1,d/e,\ldots,(d/e)^{k-1}$ decreases when the next term is included, and both loss factors in the denominator increase. For $(y,z)$ the bound is at most $4z^4<1$. For $(\sqrt x,\sqrt z)$ it is at most one for $k\ge2$. For $k=1$ keep the exact denominator change, giving a bound $4z^2/[(1+x^2)(1+z^2)]=352/403<1$. Thus **$S_3/S_{2,\mathrm{adj}}=2/3$** over all positive integers.

**Rational damping with a repeated rate.** At $D_k=\operatorname{diag}(r^k,r^k,t^k)$, the only coupling is the column $t^k(r^k-t^k)(-s^2/2,s)^\top$ in the first two coordinates. Orthogonal mixing within that plane reduces to a scalar and one two-dimensional shear of magnitude $|s|\sqrt{1+s^2/4}$. Thus $S_2^2=S_3^2(1+S_3^2/4)$ for any common dwell set. For $r=7/176<t=5/11$, the planar squared threshold at $k=1$ is $1577277/58564$. For $k\ge2$ it is bounded below by $(1-t^8)^2/t^8$ since $0<t^k-r^k<t^k$. This bound exceeds the first value. Hence over all integers $k\ge1$, $S_3^2=1037/121$ and **$S_3/S_2=22/39$**.

### 4.4. Unequal gaps give two disjoint windows

Let $D_k=\operatorname{diag}(z^a,z^b,z^c)$, $z=v_0^k$, where $k>0$ may be real. These two examples have the following **complete** integer gain sets.

| $(a,b,c)$ | $(u,v,w)$ in $U$ | $v_0$ | Integers with gain |
|---|---|---|---|
| $(11,4,1)$ | $(7/3,7/3,49/18)$, exactly $\exp((7/3)N)$ | $32/33$ | $\{2\}\cup\{8,\ldots,13\}$ |
| $(5,2,1)$ | $(4,5,7)$ | $24/25$ | $\{2\}\cup\{5,\ldots,21\}$ |

**Finite coefficient certificate.** Put $P(z)=\det(I-M^\top M)$. For the calculation denote the three diagonal dampings by $d_i=z^{a_i}$ and use the entries $A,B,C$ of Section 4.1 with $x,y,z$ there replaced by $d_1,d_2,d_3$. Then
$$
P=HKL-A^2L-B^2H-C^2K-2d_2^2 ABC+A^2B^2.
$$
The degree is at most $n=4(a+b+c)$. For example, expanding the Gram determinant as the alternating sum of squares of all minors of $M$ gives this bound directly. By the minors formula for products each diagonal factor contributes at most $a+b+c$ to the degree of each minor.

With $p_i=[z^i]P$, form $b_j=\sum_{i=0}^j p_i\binom{n-i}{j-i}$, the coefficients of $(1+h)^nP(h/(1+h))$. The following inclusive index ranges specify every sign. They can be reproduced by direct substitution above or the independent finite-difference procedure below.

| Rates | $+$ | $-$ | zero |
|---|---|---|---|
| $(11,4,1)$ | $0$–$40$, $50$–$57$, $61$ | $41$–$49$, $58$–$60$ | $62$–$64$ |
| $(5,2,1)$ | $0$–$12$, $24$–$26$, $29$ | $13$–$23$, $27$–$28$ | $30$–$32$ |

For a short reproducible algorithm, start with $V_i=P(i)$ for $i=0,\ldots,n$, $B(z)=1$, $F(z)=0$. For $j=0,\ldots,n$ add $V_0B$ to $F$, replace $V$ by its consecutive forward differences, and set $B\gets B(z)(z-j)/(j+1)$. These are the binomial basis polynomials. Their forward differences lower the index by one, so the result interpolates $P$ at all $n+1$ points and equals it identically. Use its coefficients in the formula for $b_j$. The verifier builds $V$ from the original conjugation matrices and checks the complete sign strings.

Each row has four variations, so at most four roots in $0<z<1$ including multiplicities. Direct rational evaluation gives the following leading-minor signs in time order. The first minor is always positive.

| Rates | $k$ | Second leading minor | $P(v_0^k)$ |
|---|---|---|---|
| $(11,4,1)$ | $1,2,3,7,8,13,14$ | `+++++++` | `+-++--+` |
| $(5,2,1)$ | $1,2,3,4,5,21,22$ | `+-+++++` | `+-++--+` |

Thus in the first case there is a root in each of $(1,2),(2,3),(7,8),(13,14)$ in time, and in the second case in $(1,2),(2,3),(4,5),(21,22)$. Each is simple and there are no others. Inertia is constant between determinant zeros by continuity of the symmetric eigenvalues. The positive-definite samples therefore certify the whole initial, intermediate and final safe regions. The negative determinants certify gain throughout the two windows. The four endpoints are positive semidefinite by continuity from the safe side. Dimension three is minimal for two bands within this shear setting.

### 4.5. Alternating transport

For symmetric damping, replacing $U$ by $U^{-\top}$ gives $R^\top$. A pair of retraces has
$\rho(R^\top R)=\|R^\top R\|=\|R\|^2$.
At $D=I$ the pair is the identity. For instance $(r,t,s)=(13/15,5/12,4/3)$ gives $R^\top R(16,13)^\top=(169/144)(16,13)^\top$ and the other eigenvalue $1/9$.

If **each** retrace includes its right damping, the alternating pair is $R^\top D R D$. Conjugating by $D^{1/2}$ gives the Gram matrix of $D^{1/2}R D^{1/2}$. Consequently in every dimension
$$
\rho(R^\top D R D)=\|D^{1/2}R D^{1/2}\|^2
\le \|DR\|\,\|RD\|\le \|D\|^2\|R\|^2 .
$$
The first bound follows from the product before conjugation, and equality holds for scalar damping. In the planar shear the squared threshold for this pair's spectral safety is $(1-r^4)(1-t^4)/(rt(r-t)^2)=e^{-\delta\nu}Q_M$. It is even in $\nu$ and strictly increasing on positive times by Section 3. The odd terms belong to the ordered two-pass norm test.

## Scope and verification

`NO_FORCED_LINK`. These are finite-dimensional identities for specified transport, metric, order and dwell. They imply no continuum instability, nonlinear cascade, PDE blowup, or physical identification of queue and fluid dynamics. Unit-circle damping uses complex conjugation. Real negative time in the formal parity calculation does not extend a contraction claim to growing diagonal entries.

The companion `verify_twopass_analytic_theorems.py` uses integers and rational numbers. Its Taylor checks compare the unnormalized determinants through degree 14, hence test the thresholds through degree 12 after the double zero. The finite grid exercises identities, including degenerate corners. The universal bounds follow from the proofs. The polynomial sign certificates cover the whole positive time axis in the two three-dimensional examples.

## Appendix. Erratum for [REDACTED_SECRET:private_org_ref]#67

**Verdict — correction required.** The unnormalized single-pass $\sinh$ quotient has coefficient **one**. The single-pass kernel quotient has coefficient **$4ab/\delta^2$**. The printed pair of coefficients multiplies $Q_R$ by four. It also fails to describe $Q_M$, which requires both doubled numerator arguments and the order-dependent exponential. The normalized quadratic and quartic coefficients and the $24/7$ matrix test are correct.

The audit compares the supplied local atlas and verifier with the files at [the inspected PR revision](https://github.com/[REDACTED_SECRET:private_org_ref]/tree/73a0548055e3c24ab7afffa0427bd8cd951a1d2b/studies/dec31-operator-convergence-and-rotated-contraction) (`73a0548055e3c24ab7afffa0427bd8cd951a1d2b`). The two verifier sources differ only in comment punctuation at line 936. All line numbers below are one-based **before** patching.

| Local source | PR source | Finding or exact edit |
|---|---|---|
| `DEFINITION_DEC31_CONVERGENCE_ATLAS.md` L24 | `OPERATOR_CONVERGENCE_ATLAS.md` L30 | Replace `\frac{4\sinh` by `\frac{\sinh` once and `\frac{16\lambda_1\lambda_2}` by `\frac{4\lambda_1\lambda_2}` twice. Identify the single-pass model. |
| Atlas L51 | Atlas L74 | Same substitutions, once each. |
| Atlas L52 | Atlas L76 | The series shown is for the normalized kernel **ratio**, since $K_u$ itself starts with $1-u^2/3$. |
| Atlas L25 and L49 | Atlas L31 and L68–70 | L25/L31 should name the decreasing score $\phi$, as L49/L68 already does. The all-dwell conclusion follows from Section 3 here. |
| `FINDINGS.md` L9 | `README.md` L9–11 | Local L9 repeats the erroneous kernel coefficient twice. PR L11 contains it once. Use $4$ in each occurrence. |
| `verify_definition_dec31_convergence.py` L585–597 | `verify_operator_convergence.py` same lines | $U_{12}=s$ and $R_{12}=s(r-t)$ fix the convention. There is no half-shear scaling. |
| Verifier L638–658 and L660–699 | Same | Single-pass score and two-pass margin are correct. The old integer loop stops at 30 and cannot by itself establish a tail theorem. |
| Verifier L803–858 | Same | Bernoulli and inverse-series checks are valid. |
| Verifier L860–864 | Same | Comments state both wrong coefficients. Apply the identical verifier hunks below to the local file under its local name. |
| Verifier L865–879 | Same | `ratio_direct` is $S(A)S(B)K_C$. The squared comparison tests its shape and omits the absolute scale. Label the comparison accordingly. |
| Verifier L881–897 | Same | L885 is a discarded conjecture in a comment. L893–894 compute the right normalized coefficients. Strengthen L895 to cross-multiply the full series against the original determinant. |
| Verifier L899–910 and L975–980 | Same | Distinct phases and the norm-one boundary test remain valid. The latter never compares the boundary to the printed formula. |

Local snapshot SHA-256 values are `bfed410e8f59bda6a42a0fce514d09741f21f994ffc087feb2ebed2c40830835` for the atlas and `91d5537c80933a1500e739007012a2c527cdb7ed5c55b4b8c6ea6618f8b109cd` for its verifier. The diff targets the PR filenames and includes the PR checksum manifest. The local filenames and hashes differ. The original sources remain unchanged.

<details>
<summary>Literal zero-context unified diff against the inspected PR head</summary>

The diff applies from the repository root with `git apply --unidiff-zero`. It was tested on a copy of the five PR files. The updated verifier retains 82,311 checks and 80,971 nulls. Restoring the erroneous scale in the added test fails the absolute threshold check.

```diff
--- a/studies/dec31-operator-convergence-and-rotated-contraction/README.md
+++ b/studies/dec31-operator-convergence-and-rotated-contraction/README.md
@@ -9 +9 @@
-Family 388's viscous ratchet threshold for a non-normal shear factors identically through the Steklov/Wick-Bernoulli kernel of PR #22, $K(-1;u) = u^2/\sinh^2 u$:
+The single-pass threshold for $R=U^{-1}DU$ with $U=I+sE_{12}$ factors identically through the Steklov/Wick-Bernoulli kernel of PR #22, $K(-1;u) = u^2/\sinh^2 u$:
@@ -11 +11 @@
-$$s_{\mathrm{crit}}(\nu)^2 = \frac{16\lambda_1\lambda_2}{(\lambda_2-\lambda_1)^2} \cdot \frac{K\!\left(-1;\, \frac{\nu(\lambda_2-\lambda_1)}{2}\right)}{\sqrt{K(-1;\, \nu\lambda_1)\, K(-1;\, \nu\lambda_2)}}$$
+$$s_{\mathrm{crit}}(\nu)^2 = \frac{4\lambda_1\lambda_2}{(\lambda_2-\lambda_1)^2} \cdot \frac{K\!\left(-1;\, \frac{\nu(\lambda_2-\lambda_1)}{2}\right)}{\sqrt{K(-1;\, \nu\lambda_1)\, K(-1;\, \nu\lambda_2)}}$$
--- a/studies/dec31-operator-convergence-and-rotated-contraction/OPERATOR_CONVERGENCE_ATLAS.md
+++ b/studies/dec31-operator-convergence-and-rotated-contraction/OPERATOR_CONVERGENCE_ATLAS.md
@@ -30,2 +30,2 @@
-| **PR `#21` (`feat/eim1-continuum-wick-duality`, `43ea30f`) & PR `#22` (`feat/wick-bernoulli-phi-continuum`, `edf2ab7`)** | Wick-Bernoulli kernel $K(\sigma; u) = u^2/\sin^2 u$ ($\sigma=+1$ Steklov) / $u^2/\sinh^2 u$ ($\sigma=-1$ queue, $c_n = (2n-1)2^{2n}|B_{2n}|/(2n)!$), 4th-order queue split $C_4^{(Q5)} < 0$; $\phi$-grid discrepancy audit | **388** (`NS I` exact viscous threshold $s_{\mathrm{crit}}(\nu)^2 = \frac{4\sinh(\nu\lambda_1)\sinh(\nu\lambda_2)}{\sinh^2(\nu(\lambda_2-\lambda_1)/2)}$; `NS III` Bode waterbed) | **EXACT ALGEBRAIC KERNEL IDENTITY + HONEST `NO_FORCED_LINK`.** Family 388's viscous threshold factors identically through PR 22's hyperbolic kernel: $s_{\mathrm{crit}}(\nu)^2 = \frac{16\lambda_1\lambda_2}{(\lambda_2-\lambda_1)^2} \frac{K(-1; \nu(\lambda_2-\lambda_1)/2)}{\sqrt{K(-1; \nu\lambda_1) K(-1; \nu\lambda_2)}} = \frac{16\lambda_1\lambda_2}{(\lambda_2-\lambda_1)^2}\bigl(1 + \frac{\nu^2}{12}(\lambda_1+\lambda_2)^2 + \frac{\nu^4}{720}(-\lambda_1^4 + 8\lambda_1^3\lambda_2 + 18\lambda_1^2\lambda_2^2 + 8\lambda_1\lambda_2^3 - \lambda_2^4) + \dots\bigr)$. Wick rotation $\nu \mapsto i\omega$ collapses $s_{\mathrm{crit}} \to 0$ (any $s \neq 0$ amplifies distinct unit-circle phases). `NO_FORCED_LINK` between bounded M/M/1 queue 4th-order mismatch or $\phi$-grid sampling and NS PDE blowup (Parseval waterbed $1 + g^2/(1+a^2)$ is sampling-invariant). | `N1` |
-| **`studies/control-stability-waterbed` (`da137e8`, merged)** | Discrete Schur-Cohn, Bode sensitivity waterbed, `bounded_output_hides_growth`, `switching_paradox` (`[[1/2, 4/3],[0, 1/2]]` & transpose $\to 9/4$), `shortest_stay` (dwell $\ge 4$ safe, $3$ unsafe), `no_rational_ceiling` ($K^2 + K = 1$) | **388** (`NS I` $R = U^{-1} D U$, $R^\top R$, $Q_\theta R$; `NS III:183-238` unstable feedback & quarter-frequency wall); **390** (`GR IV:125-138`) | **EXACT UPGRADE + BANDPASS DWELL-TIME PARADOX.** (1) `switching_paradox`'s Jordan shear ($r = t = 1/2$) cannot arise from $U^{-1} D U$ (`disc == 0`); anisotropic damping $(r,t,s) = (13/15, 5/12, 4/3)$ generates an exact rational-eigenvector upgrade: $R^\top R (16,13) = \frac{169}{144}(16,13)$ (with zero-viscosity null $R^\top R = I$ at $D=I$) AND Pythagorean $Q = \frac{1}{85}\left(\begin{smallmatrix}77&-36\\36&77\end{smallmatrix}\right) \in \mathrm{SO}(2,\mathbb Q)$ hits $Q R(16,13) = \frac{13}{12}(16,13) = \|R\|_2 (16,13)$. (2) **Bandpass Dwell-Time Paradox:** while single-pass $R^k = U^{-1} D^k U$ is strictly monotone in dwell $k$, two-pass frame-dwell $M_k = (U^{-1} D^k U) D^k$ at $v = 99/100, r = v^9, t = v, s = 4/3$ is **safe on $k \in \{1,2,3\}$, explosive on $k \in [4,17]$, and safe again on $k \ge 18$** (shattering monotone dwell intuition). (3) `waterbed` directly matches `NS III`'s quarter-frequency wall (`|H_closed(i)/H_open(i)|^2 = 697/585 > 1`). | `N1` |
+| **PR `#21` (`feat/eim1-continuum-wick-duality`, `43ea30f`) & PR `#22` (`feat/wick-bernoulli-phi-continuum`, `edf2ab7`)** | Wick-Bernoulli kernel $K(\sigma; u) = u^2/\sin^2 u$ ($\sigma=+1$ Steklov) / $u^2/\sinh^2 u$ ($\sigma=-1$ queue, $c_n = (2n-1)2^{2n}|B_{2n}|/(2n)!$), 4th-order queue split $C_4^{(Q5)} < 0$; $\phi$-grid discrepancy audit | **388** (single-pass shear model $R=U^{-1}DU$, $U=I+sE_{12}$ $s_{\mathrm{crit}}(\nu)^2 = \frac{\sinh(\nu\lambda_1)\sinh(\nu\lambda_2)}{\sinh^2(\nu(\lambda_2-\lambda_1)/2)}$; `NS III` Bode waterbed) | **EXACT ALGEBRAIC KERNEL IDENTITY + HONEST `NO_FORCED_LINK`.** The single-pass threshold factors identically through PR 22's hyperbolic kernel: $s_{\mathrm{crit}}(\nu)^2 = \frac{4\lambda_1\lambda_2}{(\lambda_2-\lambda_1)^2} \frac{K(-1; \nu(\lambda_2-\lambda_1)/2)}{\sqrt{K(-1; \nu\lambda_1) K(-1; \nu\lambda_2)}} = \frac{4\lambda_1\lambda_2}{(\lambda_2-\lambda_1)^2}\bigl(1 + \frac{\nu^2}{12}(\lambda_1+\lambda_2)^2 + \frac{\nu^4}{720}(-\lambda_1^4 + 8\lambda_1^3\lambda_2 + 18\lambda_1^2\lambda_2^2 + 8\lambda_1\lambda_2^3 - \lambda_2^4) + \dots\bigr)$. Wick rotation $\nu \mapsto i\omega$ collapses $s_{\mathrm{crit}} \to 0$ (any $s \neq 0$ amplifies distinct unit-circle phases). `NO_FORCED_LINK` between bounded M/M/1 queue 4th-order mismatch or $\phi$-grid sampling and NS PDE blowup (Parseval waterbed $1 + g^2/(1+a^2)$ is sampling-invariant). | `N1` |
+| **`studies/control-stability-waterbed` (`da137e8`, merged)** | Discrete Schur-Cohn, Bode sensitivity waterbed, `bounded_output_hides_growth`, `switching_paradox` (`[[1/2, 4/3],[0, 1/2]]` & transpose $\to 9/4$), `shortest_stay` (dwell $\ge 4$ safe, $3$ unsafe), `no_rational_ceiling` ($K^2 + K = 1$) | **388** (`NS I` $R = U^{-1} D U$, $R^\top R$, $Q_\theta R$; `NS III:183-238` unstable feedback & quarter-frequency wall); **390** (`GR IV:125-138`) | **EXACT UPGRADE + BANDPASS DWELL-TIME PARADOX.** (1) `switching_paradox`'s Jordan shear ($r = t = 1/2$) cannot arise from $U^{-1} D U$ (`disc == 0`); anisotropic damping $(r,t,s) = (13/15, 5/12, 4/3)$ generates an exact rational-eigenvector upgrade: $R^\top R (16,13) = \frac{169}{144}(16,13)$ (with zero-viscosity null $R^\top R = I$ at $D=I$) AND Pythagorean $Q = \frac{1}{85}\left(\begin{smallmatrix}77&-36\\36&77\end{smallmatrix}\right) \in \mathrm{SO}(2,\mathbb Q)$ hits $Q R(16,13) = \frac{13}{12}(16,13) = \|R\|_2 (16,13)$. (2) **Bandpass Dwell-Time Paradox:** while the single-pass gain test $\phi(k)$ of Theorem B decreases strictly in $k$, two-pass frame-dwell $M_k = (U^{-1} D^k U) D^k$ at $v = 99/100, r = v^9, t = v, s = 4/3$ is **safe on $k \in \{1,2,3\}$, explosive on $k \in [4,17]$, and safe again on $k \ge 18$** (shattering monotone dwell intuition). (3) `waterbed` directly matches `NS III`'s quarter-frequency wall (`|H_closed(i)/H_open(i)|^2 = 697/585 > 1`). | `N1` |
@@ -74 +74 @@
-$$s_{\mathrm{crit}}(\nu)^2 = \frac{4\sinh(\nu\lambda_1)\sinh(\nu\lambda_2)}{\sinh^2(\nu(\lambda_2-\lambda_1)/2)} = \frac{16\lambda_1\lambda_2}{(\lambda_2-\lambda_1)^2} \cdot \frac{K\!\left(-1;\, \frac{\nu(\lambda_2-\lambda_1)}{2}\right)}{\sqrt{K(-1;\, \nu\lambda_1)\, K(-1;\, \nu\lambda_2)}}$$
+$$s_{\mathrm{crit}}(\nu)^2 = \frac{\sinh(\nu\lambda_1)\sinh(\nu\lambda_2)}{\sinh^2(\nu(\lambda_2-\lambda_1)/2)} = \frac{4\lambda_1\lambda_2}{(\lambda_2-\lambda_1)^2} \cdot \frac{K\!\left(-1;\, \frac{\nu(\lambda_2-\lambda_1)}{2}\right)}{\sqrt{K(-1;\, \nu\lambda_1)\, K(-1;\, \nu\lambda_2)}}$$
@@ -76 +76 @@
-where $K(-1; u) = u^2/\sinh^2(u)$ is PR 22's exact hyperbolic Wick-Bernoulli kernel, with exact series $1 + \frac{\nu^2}{12}(\lambda_1+\lambda_2)^2 + \frac{\nu^4}{720}(-\lambda_1^4 + 8\lambda_1^3\lambda_2 + 18\lambda_1^2\lambda_2^2 + 8\lambda_1\lambda_2^3 - \lambda_2^4) + O(\nu^6)$.
+where $K(-1; u) = u^2/\sinh^2(u)$ is PR 22's exact hyperbolic Wick-Bernoulli kernel. The kernel ratio in the last display has series $1 + \frac{\nu^2}{12}(\lambda_1+\lambda_2)^2 + \frac{\nu^4}{720}(-\lambda_1^4 + 8\lambda_1^3\lambda_2 + 18\lambda_1^2\lambda_2^2 + 8\lambda_1\lambda_2^3 - \lambda_2^4) + O(\nu^6)$.
--- a/studies/dec31-operator-convergence-and-rotated-contraction/verify_operator_convergence.py
+++ b/studies/dec31-operator-convergence-and-rotated-contraction/verify_operator_convergence.py
@@ -860,5 +860,5 @@
-    # 4.2 Exact representation of Family 388 viscous shear threshold in terms of PR #22 K(-1; u):
-    # s_crit(nu)^2 = 4*sinh(nu*l1)*sinh(nu*l2) / sinh^2(nu*(l2-l1)/2)
-    #              = (16*l1*l2 / (l2-l1)^2) * (sinh(a)/a)*(sinh(b)/b) / (sinh(c)/c)^2
-    #              = (16*l1*l2 / (l2-l1)^2) * K(-1; c) / sqrt(K(-1; a) * K(-1; b))!
-    # Verify exact formal power series in nu^2 for rational pairs (l1, l2)!
+    # 4.2 Single pass R = U^-1 D U. Set a = nu*l1, b = nu*l2, c = (b-a)/2.
+    # s_crit(nu)^2 = sinh(a)*sinh(b) / sinh(c)^2
+    #              = (4*l1*l2 / (l2-l1)^2) * (sinh(a)/a)*(sinh(b)/b) / (sinh(c)/c)^2
+    #              = (4*l1*l2 / (l2-l1)^2) * K(-1; c) / sqrt(K(-1; a) * K(-1; b)).
+    # Verify both the normalized series and its scale against det(I - R^T R).
@@ -879 +879 @@
-              f"Exact Wick-Bernoulli kernel identity for s_crit(nu)^2 at ({l1},{l2})")
+              f"Exact Wick-Bernoulli kernel identity for normalized s_crit(nu)^2 at ({l1},{l2})")
@@ -882,5 +881,0 @@
-        # Let's check:
-        # coeff[0] == 1
-        # coeff[1] == (l1 + l2)^2 / 12
-        # coeff[2] == (1/1440) * (3 l1^4 + 20 l1^3 l2 + 34 l1^2 l2^2 + 20 l1 l2^3 + 3 l2^4)?
-        # Let's compute exact closed form:
@@ -895 +890,12 @@
-        check(ratio_direct[0] == 1, "s_crit ratio nu^0 == 1")
+        # Cross-multiply before truncating. The denominator starts at order two.
+        order = 2 * deg + 2
+        scale = 4 * l1 * l2 / (l2 - l1)**2
+        full = [Fraction(0)] * (order + 1)
+        for i, coeff in enumerate(ratio_direct):
+            full[2 * i] = scale * coeff
+        diff = [((-l1)**i - (-l2)**i) / math.factorial(i) for i in range(order + 1)]
+        losses = [[Fraction(0)] + [-(-2*rate)**i / math.factorial(i) for i in range(1, order + 1)]
+                  for rate in (l1, l2)]
+        check(ratio_direct[0] == 1 and
+              series_mul(full, series_mul(diff, diff, order), order)
+              == series_mul(losses[0], losses[1], order), "absolute single-pass threshold")
--- a/studies/dec31-operator-convergence-and-rotated-contraction/SHA256SUMS.txt
+++ b/studies/dec31-operator-convergence-and-rotated-contraction/SHA256SUMS.txt
@@ -1,2 +1,2 @@
-debac61d4d4a45c1c11847ece64969beaee06a3bdab152011bbf9f8e28dfa753  README.md
-facd240ff89c2f34af5cb515e5278766aa980e9c8adca8afa153114f7df8fbf6  OPERATOR_CONVERGENCE_ATLAS.md
+2b9d78307c3ca803035c0b186647084481d5c188b6160e99f4c2002c48e6e849  README.md
+5df0c2a631c1a3ffd9280ab3e24a9c04bd71e941776dc46b77c8b9a63e2f7764  OPERATOR_CONVERGENCE_ATLAS.md
@@ -4 +4 @@
-2f751c3454e09a981dc805ecf22ca320b945bc968f35a6451ac4453ad1f5dded  verify_operator_convergence.py
+d5742f71505a81adde945e3b2301fef74b4f11614e7df5f781646ec89b0af204  verify_operator_convergence.py
```

</details>
