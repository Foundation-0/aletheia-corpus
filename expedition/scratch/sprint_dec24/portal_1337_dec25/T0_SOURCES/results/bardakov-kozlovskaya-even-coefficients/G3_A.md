# Finite endpoint bounds in G3-A

OpenAI Codex prepared this revision of Atharvsinh Jadav’s G3-A argument for [PR #1105](https://github.com/1337isnot1337/solved-conjectures/pull/1105).

This note supplies the G3-A computations in [the interval verifier](analyst/certify_G3_ABC_full_iv.py).
It uses the exponent and kernels in `REGIME2_DERIVATIONS.md` §5.1.
The finite sector and residue identity in `G3-SECTORS.md` and the pole
estimates in `G3-NEAR-POLES.md` supply the discrete correction. The master
positivity inequality and the other cases are separate inputs.

## Scale and geometry

Put $`a=\pi c/n`$, $`\beta=\pi j/n`$, $`y=\sin\beta/\sin(a+\beta)`$,
$`U=cr_0`$, $`d=|D|\ge2`$, $`\sigma=D/d`$, $`p=d/U`$, $`\tau=U\kappa`$.
At a trial endpoint $`u`$, use

```math
\delta=d(1/2-u),\qquad W=du,\qquad
s=\frac{\tau u}{\pi d},\quad x=s^2,\qquad
\frac{U\kappa^2}{d}=\frac{\pi s\kappa}{u}
\le\min(21,0.45\pi s/u).
```

Indeed $`U\kappa^2\lt 42`$ for $`r_0=1`$ and $`U\kappa^2\le60/r_0^2`$ otherwise.
Also $`U\ge\tilde c\ge10d^2`$, $`p\le p_{\max}=1/20`$.
The angular bound $`A`$ from `make_geom` covers $`a+\beta`$ since
$`a\lt \beta`$, $`a+\beta\lt 2\pi/3`$ and $`\sin(a+\beta)\lt 0.45/(2\pi)`$.
Write $`S=\sin A/A`$, $`C=\cos A`$ and $`\mathop{\mathrm{sinc}}(t)=\sin(t)/t`$.
Then $`a\le\kappa/(4\pi S^2)`$, $`n\ge4\pi^2 c S^2/0.45`$ and
$`aC\le\sin(a+\beta)-\sin\beta\le2\sin(a/2)`$. Thus

```math
e=\frac{2\pi a y}{\kappa(1-y)^2}
=\frac{a\sin a}{(\sin(a+\beta)-\sin\beta)^2}
\in[(a/2)\cot(a/2),C^{-2}],\qquad
T(v)=\frac{4y\sin^2(av)}{(1-y)^2}\le\frac{\kappa^2v^2}{2\pi^2S^2 C^2}.
```

Orient the imaginary part by $`\sigma`$ (conjugate when $`D\lt 0`$). In this orientation
$`\zeta'(u)=-2\pi d(s\rho-i b)`$, where
$`\rho=e\mathop{\mathrm{sinc}}(2au)/(1+T(u))\in[\rho_-,\rho_+]`$
with bounds `r_re0` and `te_hi`. The real-axis phase satisfies
$`\Im\zeta(1/2)-\Im\zeta(0)=\pi D`$ before orientation, by
$`1-ye^{ia}=\sin(a)e^{-i\beta}/\sin(a+\beta)`$.
Hence $`b`$ averages to 1 on $`[0,1/2]`$ and

```math
b'(v)=-\sigma B_0v f(v),\qquad
B_0=\frac{4a^2 U y(1+y)}{d(1-y)^3}
\le\frac{3U\kappa^2}{2\pi^2dSC^3},\qquad
f(v)=\frac{\mathop{\mathrm{sinc}}(2av)}{(1+T(v))^2}.
```

The inequality uses $`a/\beta+a/(a+\beta)\le3/2`$. Consequently
$`B_0/x\le3p/(2SC^3u^2)`$ and
$`\Delta_0/d=|b(0)-1|\le B_0/24\le A_{\rm D0} U\kappa^2/d`$,
where $`A_{\rm D0}=1/(16\pi^2 SC^3)`$.
Let $`\bar b`$ be the mean between $`u`$ and $`1/2`$ and $`q=\delta\bar b`$.
The wrapped endpoint phase is $`\alpha=-2\pi\sigma q`$.
With $`f\in[f_{\min},1]`$ up to $`v=0.52`$, integrate $`b'`$ to obtain

```math
b\in 1+\sigma B_0(f/24-fu^2/2),\qquad
\bar b\in 1+\sigma B_0(f/24-f(u^2+u/2+1/4)/6),\qquad
\frac{b-\bar b}{x}\in\sigma\delta\left[0,\frac{B_0(2u+1/2)}{6dx}\right].
```

## Signed projections

Set $`w=ye^{2iau}`$, $`U_0=a(1+w)/(1-w)`$ and
$`V=K+i sJ`$, with $`K=\sigma u\Re U_0/s`$ and $`J=u\Im U_0/x`$.
The bounds follow from $`|U_0|\le a(1+y)/(1-y)`$ and the formula for $`\rho`$.

```math
|sV|\le\frac{3\kappa u}{4\pi SC},\qquad
0\le\sigma K\le\frac{3p}{4SC},\qquad
J=2\pi(a/\kappa)\rho p^2,\qquad xJ=2a\kappa u^2\rho/\pi .
```

Write $`z=s\rho+i b`$, $`m=|z|^2`$, $`H_0=s\rho/(\pi d m)`$, $`t=2au`$.
In the chosen orientation $`P=-\zeta''/(2\tau)=\rho(t\cot t-2xJ+2i sK)`$
and $`|P|=e/(1+T(u))`$. Direct substitution into the rational kernels gives

```math
\begin{aligned}
F_1=\frac{\zeta''}{\zeta'^3}
 &=\frac{\tau}{4\pi^3d^3}(sC_1+iS_1),&
sC_1+iS_1 &= Pz^3/m^3,
\\ F_2=\frac{W_2}{\zeta'}
 &=-\frac{3\tau^2}{8\pi^5d^5}(sC_2+iS_2),&
sC_2+iS_2 &= P^2 z^5/m^5-(2i/3)VPz^4/m^4.
\end{aligned}
```

`A_components` expands the real and imaginary parts before bounding them.
In particular it never divides by a projected parabolic component that can vanish.
Using $`L_1,M_E,N_E`$ as defined in §5.2 of the derivations,
$`M_E'=\zeta' L_1`$, $`N_E'=-\zeta'M_E`$ and $`(W_1/\zeta')'=W_2`$.
The endpoints of the period cancel because $`w`$ and $`e^\zeta`$ have the same values there.
The three integrations by parts for $`g_1`$ give, in the original orientation,
$`2u-1+2\alpha\Im(1/\zeta')`$, $`(\alpha^2-\pi^2/3)\Re F_1`$ and
$`-\alpha(\alpha^2-\pi^2)\Im F_2/3`$, with remainder $`\int N_EW_3`$.
Multiplying by $`d(1+x)/x`$ gives the three terms

```math
-2\delta\frac{1+x}{m}\left(\rho^2+b\frac{b-\bar b}{x}\right),\qquad
(q^2-1/12)\frac{1+x}{W}C_1,\qquad
q(1-4q^2)\frac{1+x}{4W^2}S_2.
```

Before the first hit $`h=\pi(1-2|q|)`$, the same jumps for $`\Psi''/H_0`$ give

```math
-1+qL_1^*-(\pi^2/6-2\pi^2q^2-\theta^2/2)L_2^*+i\theta K_3
+\frac{\int M_EW_3}{H_0},
\quad
L_1^*=\frac{mS_1}{\rho W},\quad
L_2^*=\frac{3xmC_2}{4\pi^2\rho W^2},\quad
K_3=\frac{sm}{2\pi\rho}\left(\frac{C_1}{W}-\frac{3qS_2}{W^2}\right).
```

The real drop after two integrations uses $`\theta^2/12`$ in place of
$`\theta^2/2`$, so its $`L_2^*`$ coefficient has magnitude at most $`\pi^2/6`$
for $`|q|\le0.20`$. After the hit use $`\theta-\pi`$ and
$`q_o=q-\mathop{\mathrm{sgn}}(q)/2`$. The unintegrated coefficient then has magnitude
at most $`\pi^2/3`$ as $`|\theta-\pi|\le \pi(1-2|q_o|)`$.
The real potential is continuous at the hit by local integrability of the logarithm.
For $`q\ne0`$ the real slope vanishes at $`\pi`$ by symmetry. Thus throughout $`[h,\pi]`$
the drop divided by $`H_0`$ is at least
$`h^2 c_{\min}/2-(\pi-h)^2\max(0,1-q_oL_1^*+\pi^2|L_2^*|/3+R)/2`$
using that box's peak curvature bound $`c_{\min}`$ and normalized remainder $`R`$.
For $`q=0`$ the interval consists of the hit alone. Between the uniform lower
bound on the hit and the actual hit the code also takes the minimum with
the integrated peak bound at that lower endpoint.

## Remainders

Use $`Q(v)=|A(v)|/(1-y)`$ with the original kernel numerator $`A(v)`$
and $`h_0=p_0/r_0=\beta/a-\sigma p`$. Expanding the squared modulus gives

```math
\frac{Q(v)^2}{(2\pi d)^2}=(\sigma+\Delta_0/d)^2
 +x(v/u)^2 e\frac{2\pi a}{\kappa}h_0(1+h_0)\mathop{\mathrm{sinc}}^2(av).
```

The factor $`(2\pi a/\kappa)(\beta/a)(1+\beta/a)`$ lies in $`[1,S^{-2}]`$
by monotonicity of sinc. Thus the second coefficient is at most `A_M`,
and at least `A_mu_i` inside $`|v|\le u`$, or `A_mu_o` outside for $`T(v)\le0.05`$.
Indeed $`y\ge1/2`$ implies $`|av|\le0.080`$ in that near region.
In particular $`m\le (1+\Delta_0/d)^2+`$ `A_M` $`x`$.
Writing $`\eta=a Q/(\tau(1-y))`$ gives
$`\eta^2\le [p^2(1+\Delta_0/d)^2+(1+p)(2+p)T(v)]/(SC)^2`$.
The three numerator terms of $`W_3`$ then give
$`|W_3|\le120 C_j\tau^3/Q^6`$ with $`C_j`$ from `CW3_free_bound` for $`j=i,o`$.

Let $`W_-=1-\delta_{\max}\le W`$, $`d_\pm=1\pm\sup(\Delta_0/d)`$ and $`a_s\le s\le b_s`$.
Here $`\delta_{\max}`$ is the upper trial displacement for the bin.
For $`l=2,3`$ put $`\phi_l(t)=(e^{-t}+(\zeta(l)-1)e^{-2t})/\zeta(l)`$,
where $`\zeta(l)`$ here denotes the Riemann zeta value. The polylogarithm
series gives this normalized upper bound when the argument has modulus
at most $`e^{-t}`$. The real derivative of the exponent is $`-2\tau v\rho(v)`$.
Thus for $`z=|v|/u`$ take $`t=\pi W_-a_s c_j|1-z^2|`$ with
$`c_i`$ from `c_rein` and $`c_o`$ from `c_re5`. Define

```math
I_l=\sum_{j=i,o} \int_{J_j} C_j(z)
\frac{\phi_l(\pi W_- a_s c_j|1-z^2|)}
     {(d_-^2+\mu_j a_s^2 z^2)^3}\,dz,\qquad
J_i=[0,1],\quad J_o=[1,\infty).
```

Including both halves of the real interval, the near contributions satisfy

```math
R=\frac{|\int M_EW_3|}{H_0}\le
 \frac{5 b_s^2(d_+^2+M b_s^2)}{8W_-^2\rho_-}I_2,\qquad
E=\frac{d(1+x)}x|\int N_EW_3|\le
 \frac{15\zeta(3)b_s(1+b_s^2)}{4\pi^3W_-^2}I_3 .
```

Here $`M`$ is `A_M`. In a finite bin, with $`u_{\min}=W_-/2`$, bound $`\Delta_0/d`$ by
$`A_{\rm D0}p_{\max}(\pi b_s/u_{\min})^2`$ by substituting
$`\kappa=\pi p s/u`$. On each truncated interval $`z\le Y`$
(with $`Y=1`$ inside), use $`T(v)\le(p_{\max}b_sY)^2/(2S^2 C^2)`$
in $`C_j`$. Beyond $`Y`$ keep the full outer constant.
The upper rectangles use the smaller denominator and
the larger numerator on each cell. For $`B=\pi W_-a_s c_o\gt 0`$ and
$`Y=\sqrt{1+12/B}`$, the remaining exponential integral is at most
$`e^{-12}/(2BY)`$ by $`z^2-Y^2\ge 2Y(z-Y)`$. If $`a_s=0`$, use
$`z^2-1\ge(z-1)^2`$ and absorb the resulting $`s^{-1/2}`$ into each prefactor
before evaluating at $`b_s`$.

On $`T(v)\gt 0.05`$ the integrated polylogarithm bound is $`\zeta(l)F`$ with
$`F=N((1+T_{\rm in})/1.05)^{N/2}`$, $`N=`$ `N_G3`.
This uses length at most $`n`$, $`n\ge N`$ and the checked decreasing exponential.
Since $`Q\ge U q_f`$ and $`a/(1-y)\le\kappa/(2\pi C)`$, direct substitution
gives $`|W_3|\le C_f\tau^3/U^6`$ with `A_qf` and `A_Cf` from the code.
Multiplying by $`1/H_0`$, $`d(1+x)/x`$ or $`d(1+x)`$, respectively, gives
`A_Rfar`, `A_Efar` and `A_xEfar` after using $`s=\kappa u/(\pi p)`$,
$`p\le p_{\max}=1/20`$, $`U\ge40`$ and $`pU=d\ge2`$.

## Bracketing and the reciprocal tail

The trial endpoints are $`\delta=P(s)`$ and $`\delta=-N(s)`$, where

```math
P(s)=\min(0.40/s^2,\max(0.030,0.165/(1+s^2)^{1.4})),\qquad
N(s)=\min(0.030,0.40/s^2).
```

For fixed input they exist on opposite sides of $`u=1/2`$ in $`[0.4175,0.515]`$.
Both $`\delta-P(s(u))`$ and $`\delta+N(s(u))`$ decrease since
$`|sP'(s)|\le2.8(0.165)\lt du`$ on each smooth piece.
The interval between them stays inside these bounds. The checks give
$`|q|\lt 0.20`$ there, so $`g_1`$ is continuous. To bound the signed upper
error at each endpoint keep the common factor $`f=W_-/W\in[0,1]`$.
With terms $`T_i`$ evaluated at denominator $`W_-`$ and sign $`\epsilon`$ of
$`\delta`$, the upper polynomial is
$`\epsilon(T_1+f T_2+f^2 T_3)+f^2E_{\rm near}+E_{\rm far}`$.
Its three Bernstein coefficients are tested for strict negativity. The
intermediate value theorem yields a zero inside the tube. A split at
$`s=2`$ classifies this zero, even when the trial endpoints straddle the split.

For $`s\ge10`$ put $`t=1/s`$, $`Z=\rho+i b t`$, $`m_0=|Z|^2`$.
Then $`sC_1+iS_1=t^3 PZ^3/m_0^3`$ and
$`sC_2+iS_2=t^5(P^2 Z^5/m_0^5-(2i/3)(sV)P Z^4/m_0^4)`$.
Use $`|Z|\ge\rho_-`$ and the bounds on $`P`$ and $`sV`$. Multiply the IVT
test by $`s^2`$ so $`s^2\delta=\pm0.40`$. For the integrals split at $`z=0.70`$,
use $`1-z^2\ge1.70(1-z)`$ on $`[0.70,1]`$ and $`z^2-1\ge2(z-1)`$ above 1.
These two parts are bounded by constants times $`s^{-7}`$.
Below $`0.70`$ the exponential bound gives $`e^{-\pi W_- c_i(1-0.70^2)s}`$.
After multiplication by the prefactors for $`R`$ and $`s^2 E`$, all bounds
decrease from $`s=10`$ by the checked slope inequality.

Finally $`|\log\lambda_*|\le \rho_+\pi s|\delta|(1+1/(2u))`$ by integrating
the real derivative from $`1/2`$. For $`X=\tilde c H_0`$, use
$`1/X\le\pi d(d_+^2/s+Ms)/(\rho_-\tilde c)`$.
Convexity reduces this to endpoints, using $`s\ge\sqrt{40}\,d(0.415)/(\pi\sqrt{\tilde c})`$
in A1 and $`s\le\sqrt{60\tilde c}(0.515)/(\pi d)`$ in A2. Each resulting
term decreases as $`\tilde c`$ increases from $`10d^2`$ and then as $`d`$ increases from 2.

`check_G3A_review` computes the original complex formulas directly.
At $`(n,c,j,r_0,p_0,u)=(4796,51,53,1,1,97/200)`$ the old scale selected
bin 54, whose ceilings for $`U\kappa^2`$ and $`\Delta_0`$ were too small. In the correct
bin 104 the exact second term is positive even though $`3-s^2\lt 0`$.
The regression also includes negative $`D`$ and $`r_0\gt 1`$.
See the [review of PR #1105](https://github.com/1337isnot1337/solved-conjectures/pull/1105#pullrequestreview-6426432039).

## First-pole bounds in A

Use `G3-NEAR-POLES.md` for counting, the height inequalities, returning
and tall poles, and the common `g3_poles.higher` budget. In that note
$`J`$ is our $`d`$, its $`d`$ is $`\tilde c`$ and its endpoint phase $`\delta`$
is our $`q`$. The following refinements specify `A_boundary`.

For $`D\lt 0`$, $`p_0/r_0\gt 1`$. When $`r_0=1`$, $`\beta/a\ge2-p_{\max}`$
with $`p_{\max}=1/20`$, so the estimate on $`B_0`$ improves by a factor
$`k=\frac23[(2-p_{\max})^{-1}+(3-p_{\max})^{-1}]`$.
For $`r_0\ge2`$ the bounds on $`\kappa`$ and $`U\kappa^2`$ improve by at
least half, which is stronger. For A1 put $`D_*(v)=A_{\rm D0}\,0.45\pi\,2/v`$
and for A2 use $`D_*(v)=21A_{\rm D0}`$.
Thus $`B_0/24\le D_*(u)`$, improved to $`kD_*(u)`$ for $`D\lt 0`$.
Here $`l=0.4175`$ in A1, $`l=0.485`$ in A2, $`U_e=0.515`$.
On $`[0,L u]`$ valid lower and upper bounds on $`b`$ are

```math
1-\max\{D_*(l),(12L^2U_e^2-f_{\min})D_*(U_e)\},\qquad
1+\max\{D_*(l),k(12L^2U_e^2-f_{\min})D_*(U_e)\}.
```

Indeed $`b`$ is monotone on this interval. The lower bound for $`b(0)`$
uses $`f`$ only up to $`1/2`$, and the subsequent drift uses $`f\le1`$.
The product $`(12L^2u^2-f_{\min})D_*(u)`$ increases with $`u`$.
For $`L=1`$ call the bounds $`b_-,b_+`$. For $`L=1.19`$ use the upper
bound $`b_o`$ and the checked positivity.

Use the first-pole inequalities with inward denominator
$`2b_+^2/(c_i f)+T_{\rm vertical}s^2`$,
$`f=\max(1,2-z_{\max}/(2\pi d b_- l))`$.
This choice of $`f`$ is conservative since the radial argument for
$`b_{\rm gap}\le z/(2\pi d b_+)`$ permits $`b_+`$ in place of $`b_-`$.
For larger gaps use monotonicity of the radial lower bound.
The outward denominator uses $`b_o^2((1+\epsilon)/c_o+\epsilon/2) +s^2(\rho_+(1+\gamma)+\epsilon/2)`$ with $`\gamma=0.19`$,
$`\epsilon=0.12`$ and the two corresponding caps. The common factor in
the slopes is $`\pi X m/\rho`$ with
$`m\ge((1-D_*(l))^2+\mu_i s^2)/(1+T_{\rm in})`$.
Minimize the ratio of affine functions at $`s^2=0`$ in A1 or $`s^2=4`$ in
A2 and at infinity. The smaller $`|q|\le0.08`$ window uses its own hit
lower bound and a separate evaluation of the inward slope.
