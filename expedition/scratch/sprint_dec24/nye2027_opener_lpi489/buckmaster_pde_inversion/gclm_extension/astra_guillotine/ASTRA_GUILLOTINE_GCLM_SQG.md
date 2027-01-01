# ASTRA | Forced gCLM and periodic α-SQG spectral audit
Use mean-zero maximal domains, $x=r/n$, $y=1-x$, and gCLM spectral coordinate $z=2\lambda/|a|$. Count open right half-plane (RHP) eigenvalues with multiplicity. For $a\ne1$ the base wave needs the stated forcing.

## 1. Gamma weight and moments — SURVIVED_REFINED
Fourier shifts give $o_s=1-a(s+1/s)/2$, $b_s=a(s-1/s)/2$. Put $\rho_\pm=(1\pm\sqrt{1-a^2})/a$.
Then $w_{s+1}/w_s=-b_{s+1}/o_s=s^2(s+2)/[(s+1)(s-\rho_+)(s-\rho_-)]$, so Gamma recurrence gives $w_s=\Gamma(s)^2(s+1)/[\Gamma(s-\rho_+)\Gamma(s-\rho_-)]\sim s^{1+2/a}$.
This symmetrizes internal links only. At $a=1$ remove the triangular $s=1$ site and take moments on $s>1$. For $0<a<1$ the link at 1 already has the wrong sign.
Write $F_s=2f_s/|a|$, $F_sF_{s+1}=Q_s=(s^2-2s/a+1)(s+2)/(s+1)$, $F_s\sim s$. Differentiating the Gamma ratios gives $(\log F)'=\int_0^\infty e^{-su}K_a(u)/(1+e^{-u})\,du$ on the convergent tail.
$K_a=e^{\rho_+u}+e^{\rho_-u}-e^{-u}+e^{-2u}$ is positive at $+1$ and for $-1\le a<0$. Thus $1/F$ is log completely monotone there. For $|a|>1$ the negative value at $\pi/|\Im\rho_+|$ alone only excludes log complete monotonicity.
For ordinary moments shift the start to $S>1$. A moment measure's Mellin transform and $1/F_{S+z}$ are bounded analytic on $\Re z>0$ by Stirling and agree at positive integers, hence coincide by the Blaschke condition.
The latter has uncancelled poles at $\rho_\pm-S$ but is regular on the real line down through $1/a-S$. A positive Laplace transform must be singular at its finite real abscissa of convergence. This contradiction proves uniqueness with the stated DG conventions.

## 2. Universal H² cliff — SURVIVED_REFINED
On skew rays $m_s=z+Q_s/m_{s+1}$, $R_s=F_s/m_s$. The trial $R_s=1-z/(2s)+O(s^{-2})$ follows by matching the quadratic term in $R_s^{-1}=z/F_s+R_{s+1}$ and propagating $O(s^{-3})$ defects backward as in the [tail proof](../../BUCKMASTER_PDE_INVERSION_REPORT.md).
Thus $R_s(0)=1$, the axis flux gives $\Re R_s(i\tau)>0$, and weighted modes decay like $j^{-(1+\Re z)/2}$. Undoing the weight requires $\Re z>t=3-2/a$ for H², strictly.
For $a>1$ the only positive eigenvalue of the symmetric part after balancing rays is $\sqrt{2+xy}\le3/2$. Trace on any invariant root space excludes two roots with $\Re z\ge t\ge1$, including conjugates. Class zero is skew.
Consequently a qualifying root exists iff $H_xH_y<2+xy$ for $H_s=m_s(t)$, by continuity, simplicity and the positive determinant at infinity. Equality fails H². For $t\ge3/2$ trace alone suffices.
For $1\le t\le3/2$ the verifier encloses derivatives of finite tails on 35 rectangles covering $0\le x\le1/2$. It proves $(\log H_xH_y)_{xx}>-8/9$ and positive $t$ derivative. Since $-(\log(2+xy))''\ge8/9$, symmetry puts the minimum ratio at $1/2$. Uniform bounds pass by integration to the limit.
With $Q_s=((s-1)^2+(t-1)s)(s+2)/(s+1)$, opposite Laurent barriers $(P\pm64)/s^8$ have positive signed cleared residual coefficients about 5. Backward inversion traps the tail by log nonexpansion.
**Certified** $10689464687299591909/10^{19}<a^*_{H^2}<10689464687299591910/10^{19}$. No growing H² modes for any $n\ge2$ at or above it. Even $n$ attain the central fibre.
At depth 160 the enclosing offsets $10^{20}(H_{1/2}-3/2)$ lie in $[-14.15439,-14.10651]$ and $[5.59030,5.63818]$. Depth 161 certifies both narrower printed intervals.
**FALSIFIED_COUNTEREXAMPLE** for the 35-place decimal. Order 16, width $10^7$, start 20 and depth 700 give $A<a^*_{H^2}<A+10^{-40}$ with $A=1.0689464687299591909715673570615821497662$. The 25 CF terms and three quoted fibre roundings survive. Finite prefixes establish no irrationality.

## 3. Class zero — FALSIFIED_COUNTEREXAMPLE
At $a=3/5$ the first three sites have polynomial $z(z^2-38/9)$ and the remaining tail is skew. The half-index is 1, while the printed floor gives 2.
For $0<a<1$ set $k=\lceil\rho_+\rceil$. The first $k$ sites symmetrize to a real Jacobi block $J$ with zero diagonal and squared links $-Q_j>0$ for $j<k$. At integer $\rho_+$ it splits triangularly, giving $\lfloor k/2\rfloor$ positive roots by parity and simplicity.
Otherwise turn on the last diagonal correction $hQ_k/m_{k+1}(z)$ in $zI-J$, $0<h\le1$. No axis zero is possible by positive real part and cyclicity of the last site. An initial zero moves left by first-order perturbation.
No roots enter from infinity since $|R_{k+1}|\le1$ by the [Hausdorff tail argument](../../BUCKMASTER_PDE_INVERSION_REPORT.md) on $s>\rho_+$ ($K_a>0$). At zero the corrected matrix still has $\lfloor k/2\rfloor$ negative eigenvalues, so real crossings to positive definiteness exhaust the count.
Hence $N_0^{half}=\lceil(\rho_+-1)/2\rceil=\#\{2m+1<\rho_+:m\ge0\}$. Jumps occur just below $2k/(k^2+1)$ for odd $k$ ($1,3/5,5/13,7/25,\ldots$). Even cuts $4/5,8/17$ give no jump.

## 4. CCF and the negative branch — SURVIVED_SHIP_MATH0
Put $t=-2/a$, $0<x\le1/2$. At $t=2$, $F_s=s+1$ and $F_xF_y=2+xy$. For $0<t<2$ the product is strictly smaller, so $m_xm_y-(2+xy)$ changes sign on the positive axis.
Indeed with $h(s)=s/(s^2+ts+1)$, $\partial_t\log(F_xF_y)=h(x)+\sum_{j\ge1}(-1)^j[h(j+x)-h(j-x)]$ by alternating recursion.
The first loss is at most $2x^3/[(1-x^2)(t+2)^2]$. For $j\ge2$ differences $h(j-x)-h(j+x)$ are unimodal by integrating $-h'$ ($h''$ has sign $s^3-3s-t$). Alternating loss is at most their maximum $2x/(t+2)^2$. Together these are below $h(x)$.
Let $F_j$ now denote the two-ray diagonal at step $j$. Multiply balanced coefficients by $\sqrt{F_j}$ with signs chosen so $u'_j=F_j(u_{j+1}-u_{j-1})$, $u'_0=F_0(v_0+Bu_0)$, $v_j=u_j+u_{j+1}$, $B=\left(\begin{smallmatrix}-1&b\\b&-1\end{smallmatrix}\right)$, $b=\sqrt{(2+xy)/(F_xF_y)}$.
For $E=\sum|v_j|^2-u_0^*Bu_0$, telescoping gives $E'/2=-\sum v_j^*\Delta F_jv_j-|\sqrt{F_0}Bu_0|^2$. Tail decay above gives vanishing flux even with Jordan logarithms.
For $L_s=s+t/2$, $Q_s=L_sL_{s+1}+(2-t)(t/4+1/(s+1))$ gives $L_s\le F_s\le Q_s/L_{s+1}$ by backward trapping. Thus $\Delta F_s\ge1/2$ for $s\ge1$ and positive for $s\ge1/2$ or $t\ge1$.
On $s\ge1$ both log derivatives of $Q$ decrease in $s$ (clear denominators and expand at 1), hence $F$ increases in both variables by alternating recursion. Convexity of $Q$ in $s$ and six backward steps from $L$ certify $F_{s+1}^2>Q_s$ on 31 of 32 eighth-size boxes.
On $s,t\le1/8$ the verifier bounds $1<F_0<3/2$, $69/50<F_1<8/5$, $F_2<5/2$ on that ray. Add $\Re(\bar v_0v_1)/5$ to $E$. Completing the boundary square costs $F_0/400$ on $v_1$.
The three damping coefficients are bounded below by $3/50,1/3,1/2$ respectively. Mixed terms cost at most $[3(3/2)^2+2(5/2)^2]/400<3/50$ on $v_0$ after absorption.
Backward integration forces strict negativity on RHP root spaces. The negative index is zero at CCF and one per nonzero class below $-1$. Class zero is skew. Parity reflects spectrum and logarithmic tail cutoffs give every $i\tau$, hence $\sigma_{H^{-1/2}}(L_{-1})=i\mathbb R$ and natural-space index $n-1$ for $a<-1$.

## 5. Symmetric Π₂ Hopf pair — SURVIVED_REFINED
For $p=1-\alpha/2\in(0,1]$, $\gamma_s=1-(s^2+\beta^2)^{-p}$, $x=1/2$, $0<\beta<\sqrt3/2$, put $\mu=-\gamma_{1/2}$. The determinant $(z-\mu\gamma_{3/2}/m_{3/2})^2+\mu^2$ excludes real roots. A real zero of the inner function alone cannot prove existence.
Rotate $z=i\lambda$ and fold by reflection. One half has diagonal $(\mu,0,\ldots)$, first opposite links $\pm\sqrt{\mu\gamma_{3/2}}$, then symmetric links $\sqrt{\gamma_s\gamma_{s+1}}$. The other is its negative up to signs. Each is self-adjoint in index one with negative first coordinate.
Pontryagin's invariant subspace theorem gives a nonpositive eigenline. For real $|\lambda|<2$, tail variables $Y_s=\sqrt{\gamma_s}u_s$ obey $Y_{s+1}+Y_{s-1}=\lambda Y_s/\gamma_s$. Transfer matrices have summably varying elliptic diagonalizations, so adjacent norms stay bounded below, excluding square summability.
For $\lambda\ge2$ the tail $T$ requires $1=\lambda/\mu+\gamma_{3/2}\langle e,(\lambda-T)^{-1}e\rangle$ (edge by limit), and $\lambda\le-2$ gives the wrong sign.
Test the resolvent variational form with $Y_s=1/(2s)$ for $s\ge3/2$. Then $2Y_{3/2}+2\sum Y_sY_{s+1}=1$ and $\sum Y_s^2/\gamma_s\le\sum1/[4p(s^2-1)]=1/(3p)<1/\mu$ by concavity and $\mu<4^p-1\le3p$. Thus the RHS exceeds one.
Only a nonreal conjugate pair remains per fold, simple by index one. Unfolding gives exactly one RHP conjugate pair. For $\gamma_s=\log(s^2+\beta^2)$ all real parameters are eventually elliptic and $\sum1/\gamma_s=\infty$. Carleman and core resolvent convergence of $\gamma/p$ tails give the rescaled limit by simple-root continuation.
At $\beta=1/2$ rational resolvent discs and Rouché certify all six rows to radius $10^{-12}$ about verifier centres, including Euler, SQG $0.242642+0.307257i$ (rounded) and log-Euler. The nine-place Euler determinant residual exceeds $10^{-11}$ at depths 200 and 400. Extra digits restore the bound.
For the asymmetric check use $m_xm_y+\gamma_x\gamma_y$. On each positive tail, $R_s=\gamma_s/m_s$ lies between $1/(1+z/\gamma_s)$ and 1 for real $z>0$ by backward induction from 1 using increasing $\gamma_s$. One more Schur step gives the middle sign.
At $\beta=0$ physical horizontal coupling vanishes, and at the upper edge $\mu=0$. Off-centre Euler $x=1/5,\ \beta^2=7/20$ gives determinant signs $+,-,+$ at $1/200,1/3,2$ by tail bounds, hence two positive real roots. This is a spectral result only.

## 6. Prior art — SURVIVED_REFINED
**N0** covers known ingredients. [Jia–Stewart–Šverák](https://arxiv.org/abs/1710.02737) treat DG stability, [Guo–Jiu](https://arxiv.org/abs/2506.02800) excited states, [Pascual-Caballo](https://arxiv.org/abs/2610.03287) all excited-state instability and [Chen–Hou–Huang](https://arxiv.org/abs/1905.06387) self-similar blowup.
[Meshalkin–Sinai](https://doi.org/10.1016/0021-8928(62)90149-1) precede the CF method, [Friedlander–Shvydkoy](https://ems.press/journals/aihpc/articles/4076495) study vanishing viscosity, [Li–Lin](https://arxiv.org/abs/0904.4676) near-Couette shears and [Dullin–Marangell](https://arxiv.org/abs/2101.05920) Euler disk counts. [Lee–Llewellyn Smith](https://arxiv.org/abs/2511.10904) study boundary-forced SQG.
**N1** covers the Gamma extension and sign-index reduction. **N2** candidates are the forced cliff, strict cascade, negative index transition and all-$p$ symmetric pair. Priority remains provisional within this comparison.

## R4 receipt
Python 3.14.8 ran `python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error` on the verifier. All RC=0, stderr 0 B, stdout 1064 B byte-identical by `cmp`. AST found zero asserts and zero inexact literals. Finite certificates use only integers and Fraction.
`sha256sum verify_gclm_sqg_guillotine.py` → `750e09e6b2474ba4f969c705d3ebe14e724254f5c8e8ec1305d059614e1febc4`
Stdout SHA-256 `af5b29e8d301f64d77292fb2e7ef633158810a14c4fbdf2949749d4caf580c33`
