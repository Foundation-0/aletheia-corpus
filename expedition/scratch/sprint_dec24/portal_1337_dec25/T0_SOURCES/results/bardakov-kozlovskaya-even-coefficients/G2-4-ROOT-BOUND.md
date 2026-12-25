# A two-sided Fourier estimate for G2.4

Atharvsinh Jadav (https://github.com/Atharvsinh-codez) contributed the original argument and verifier with a research swarm powered by Gemini 4 Neon Extra High. His source is https://github.com/Atharvsinh-codez/conjectures. This revision was prepared with OpenAI Codex for the review of https://github.com/1337isnot1337/solved-conjectures/pull/1105#pullrequestreview-6426432039.

This note replaces the $`q\ge2`$ phase estimate in G2.3 and the proofs of G2.4 and G2.5. It uses Proposition 5.4 and the real-axis geometry and radius bounds in G2.1–G2.2. The constants are checked in `algebra/certify_G2_D0.py`. G2.6 must use the separate far-arc bound below. This note makes no claim about the other regimes or their verifiers.

The symmetry $`b(-\bar z)=\overline{b(z)}`$ preserves the sign of $`\mathop{\mathrm{Im}}z`$. A contour estimate in the upper half-plane alone leaves the negative frequencies untreated. We bound the zeros that can affect either contour by inverting a single analytic map near its quadratic critical point. We keep both contours strictly inside the first pole of $`b`$ on the lower side.

## 1. Variables and claims

Use the G2 domain with even $`n\ge132`$, $`2\le c<j`$, $`d=\gcd(c,j)\ge2`$, $`q=c/d\ge2`$, $`p_0=j/d`$ and $`p=p_0/q`$. Write

```math
a=\pi c/n,\quad r_1=\sin((p+1)a),\quad r_2=\sin(pa),\quad r_3=\sin a,
\quad R=r_3/r_1,\quad s=r_2/r_1,\quad \kappa=2\pi r_1r_2/r_3.
```

We use $`(p+1)a<.08`$, $`X=q^2\kappa\le2`$, $`T=cq\kappa/2=dX/2\ge.425`$ and $`\ell=q\log\lambda`$ with $`|\ell|\le.60`$ for the **widened** saddle radius $`\lambda=\tilde\lambda`$. In particular $`X\le\min(T,2)`$ and $`d\ge\max(2,T)`$. On $`I=(-n/2,n/2]`$ put

```math
b(z)=\left(\frac{R}{1-se^{2\pi iz/n}}\right)^n e^{-2\pi ipz},
\quad b(x)=|b(x)|e^{i\phi(x)},\quad
u(x)=\ell+q\log|b(x)|,\quad \gamma(x)=q\phi(x).
```

Use the continuous phase with $`\phi(0)=0`$. The identity $`1-se^{ia}=R e^{-ipa}`$ gives $`\phi(\pm c/2)=0`$. Write $`D=I\cap(c/2+\mathbb Z)`$. For a fixed sector $`m`$, assign $`x\in D`$ to the unique ray $`t`$ with $`t\equiv m+p_0(x-c/2)\pmod q`$. Denote that class by $`D_t`$ and its angle by $`\theta_t=((2t+1)\pi+\psi)/q`$ for $`0\le t<q`$. Set

```math
P_t(x)=1-\lambda b(x)e^{i\theta_t},\quad
P(x)=\prod_t P_t(x)=1+e^{u(x)+i(\psi+\gamma(x))},
\quad A(\psi)=\prod_t\prod_{x\in D_t}P_t(x).
```

Let $`H_q^+=q^{-1}\sum_{x\in D}e^{u(x)}/(1+e^{u(x)})^2`$ and $`A_+=\prod_{x\in D}(1+e^{u(x)})^{1/q}`$. For $`|\psi|\le2\pi/3`$, the logs specified below satisfy

```math
\log A(\psi)=\frac1q\sum_{x\in D}\log(1+e^{u(x)+i\psi})+E_{\rm ph}+\mathcal R,\qquad
|E_{\rm ph}|\le\varepsilon_{\rm ph}<.015.
```

For $`0\le v\le2\pi/3`$ define

```math
M(y)=\pi y\sqrt{\frac{2}{\sqrt{1.61^2+y^2}+1.61}},\qquad
g(E)=-\log(1-e^{-E}),\qquad C(y)=2g(.91M(y)),
```

```math
R_{\rm other}=C(\pi)+.007,\qquad
R(v)=C(\pi-v)+R_{\rm other}.
```

Here $`R(v)`$ is a function of the angular cutoff, distinct from the scalar $`R=r_3/r_1`$. Then $`|\mathcal R|\le R(|\psi|)`$, $`R(1.25)<.07`$ and $`R(2\pi/3)<.25`$. On $`2\pi/3\le|\psi|\le\pi`$ we prove

```math
|A(\psi)|/A_+\le
\exp\!\left(R_{\rm far}+\varepsilon_{\rm ph}+\varepsilon_{\rm disc}-1.5H_q^+\right),
\quad R_{\rm far}=R(2\pi/3)+2R_{\rm other}<.29,\quad \varepsilon_{\rm disc}<.10 .
```

All estimates are uniform in the sector, including for $`q\nmid n`$. The case $`q=1`$ retains its separate argument.

## 2. Real-axis phase and logarithms

Put $`w=(q\kappa/c)|x^2-c^2/4|`$ and $`r_x=2|x|/c=\sqrt{1\pm2w/T}`$, using plus outside $`[-c/2,c/2]`$ and minus inside. With $`Q=|1-se^{2\pi ix/n}|^2/R^2-1`$, G2.1 gives

```math
.99966w\le q\log|b(x)|\le1.00186w\quad (|x|\le c/2),\qquad
-q\log|b(x)|\ge .90w\quad (|x|\ge c/2,\ Q<.20).
```

These are real-axis estimates for continuous $`x`$. If $`Q\ge.20`$, then $`u\le .60-n\log(1.20)`$ since $`q\ge2`$.

For $`0\le x\le n/2`$ one has

```math
|\phi''(x)|=\frac{4\pi^2}{n}\frac{s(1-s^2)\sin(2\pi x/n)}{|1-se^{2\pi ix/n}|^4}
\le B_\phi\,\frac{\kappa^2 x}{c^2},\qquad
B_\phi=\frac{2a^2r_3^2(r_1+r_2)}{\pi r_1r_2(r_1-r_2)^3}.
```

Indeed $`r_1-r_2\ge r_3\cos(.08)`$, so $`B_\phi\le 2(1/p+1/(p+1))/(\pi(\mathop{\mathrm{sinc}}(.08)\cos(.08))^3)`$ with $`\mathop{\mathrm{sinc}}v=\sin(v)/v`$. For $`q=2`$ we have $`p\ge3/2`$. For $`q\ge3`$ use $`p>1`$. Thus $`B_\phi/q^2\le .70/4`$. The functions $`B_\phi\kappa^2x(x^2-c^2/4)/(6c^2)\pm\phi(x)`$ are convex and vanish at $`0,c/2`$. They are nonpositive between these points and nonnegative to their right. Oddness then gives, with $`k=7/480`$,

```math
|\gamma(x)|\le kXwr_x\le 2kw\sqrt{1+w}.
```

In particular $`u=0`$ implies $`w\le2/3`$ and $`|\gamma|<\pi/6`$. Thus for any ray with $`\min_{h\in\mathbb Z}|q(2\pi h-\theta_t)|\ge\pi/3`$ its log $`f_t=\log P_t`$ can be defined continuously by starting with $`\phi=0`$ and increasing it to $`\phi(x)`$ through $`\tau\phi(x)`$, $`0\le\tau\le1`$. At $`\phi=0`$ start at radius zero and continue along positive radii. Neither step encounters a zero. At both endpoints of $`I`$ this gives the principal log, since $`|\lambda b|<1`$ there. At central angles the sum over rays is precisely the continued log of $`P(x)`$ by the product identity at radius zero and throughout both continuations.

Pair $`x,-x`$ at central angles. The product of the two $`P`$ factors divided by the positive-phase model $`(1+e^{u+i\psi})^2`$ differs from 1 by at most

```math
D_x=\frac{\sin^2(\tau\gamma/2)}{\sinh^2(u/2)+\cos^2(\psi/2)}.
```

The unpaired $`x=0`$ contributes no error. When present, the unpaired $`x=n/2`$ has $`\gamma=-np_0\pi\in2\pi\mathbb Z`$ and $`u<0`$, hence zero final error without extra winding. On $`Q<.20`$,

```math
D_x\le c_* k^2 X^2 w^2 r_x^2 e^{-bw},\quad c_*=\tfrac43 e^{.60},\quad b=.90,
```

where the scalar $`b`$ here and in the real-axis integrals denotes the decay rate. This follows from $`1/(2\cosh u-1)\le(4/3)e^{-|u|}`$ and $`\sin^2(\tau\gamma/2)\le\gamma^2/4`$. The region $`Q\ge.20`$ contributes at most $`D_*=4n c_* e^{-n\log(1.20)}`$ in total by $`\sin^2\le1`$ and $`(\sinh^2(u/2)+1/4)^{-1}=4/(2\cosh u-1)`$. Bound this decreasing expression at $`n=132`$.

For a nonnegative unimodal function the sum on a mesh of step $`h`$ is at most its integral divided by $`h`$ plus its supremum. This follows by counting points of each superlevel interval. Apply this on each positive half-interval separated at $`c/2`$. The function $`w^2(1\pm 2w/T)e^{-bw}`$ is log-concave on its positive domain and $`w`$ is monotone there. Since $`|dw/dx|=Xr_x/q`$, after dividing by $`q`$ the two integrals together are bounded by

```math
c_* k^2\int_0^\infty w^2 e^{-bw}\left(2+\frac{5+w}{2}\right)\,dw
=c_* k^2(9/b^3+3/b^4).
```

Here $`X\le2`$, $`X\sqrt{1+2w/T}\le2\sqrt{1+w}\le(5+w)/2`$. With $`m_j=(j/b)^je^{-j}`$, the two suprema are bounded by $`p_i=4c_* k^2 m_2`$ and $`p_o=4c_* k^2(m_2+m_3)`$. Thus

```math
D_{\max}\le p_o+D_*<.006,\qquad
q^{-1}\sum_{x>0,\ {\rm paired}}D_x\le
c_* k^2(9/b^3+3/b^4)+(p_i+p_o)/2+D_*<.014.
```

The ratio for each pair stays in the disk around 1 of radius $`D_{\max}`$ along the entire continuation. Dividing the sum bound by $`1-D_{\max}`$ gives $`\varepsilon_{\rm ph}`$ with the claimed branch.

## 3. The two Fourier signs

Let $`\mathcal E_j[f]=\sum_{x\in D_j}f(x)-q^{-1}\sum_{x\in D}f(x)`$. Then $`\mathcal R=\sum_t\mathcal E_t[f_t]`$. We will allow any chosen class $`j(t)`$ per ray, since the estimates forget the class offsets. This is needed in Section 7.

For one ray and one class of offset $`\sigma\in c/2+\mathbb Z`$ modulo $`q`$, the symmetric Fourier series of the periodized function $`f_t1_I`$ gives

```math
\mathcal E_j[f_t]=
\frac1q\sum_{\substack{h\ne0\\q\nmid h}}
 e^{-2\pi i h\sigma/q}\int_I f_t(x)e^{2\pi i hx/q}\,dx
+\text{endpoint correction}.
```

Indeed, periodize on the step $`q`$ and subtract $`1/q`$ times the periodization on the step 1. The terms with $`q\mid h`$ cancel. The series uses half weights at both endpoints, explaining the correction to $`I`$. Integrating by parts gives $`1/(2\pi i h)`$ times the endpoint difference minus the integral of $`f_t'e^{2\pi i hz/q}`$, with the same unit phase. The derivative is meromorphic. Move the integral up for $`h>0`$ and down for $`h<0`$. A zero of $`P_t`$ at $`z`$ inside its respective rectangle, counted with multiplicity, has total absolute contribution at most

```math
\sum_{h\ge1}e^{-hE}/h=g(E),\qquad E=2\pi|\mathop{\mathrm{Im}}z|/q .
```

This assigns each zero to its own half-plane. We will show that the rectangles contain no poles of $`P_t`$.

Use the variables

```math
P_{\rm g}=p(p+1),\quad H=2p+1,\quad h_a=Ha,\quad L=n/(qH)=\pi d/h_a,\quad
S=\frac{\mathop{\mathrm{sinc}}((p+1)a)\mathop{\mathrm{sinc}}(pa)}{\mathop{\mathrm{sinc}} a}.
```

Here $`H`$ is distinct from $`H_q^+`$, and $`P_{\rm g}`$ in the estimates below is the scalar $`p(p+1)`$, unrelated to the ray factors. We have $`.997\le S\le1`$, $`\kappa=2\pi P_{\rm g}aS`$, $`T=nqP_{\rm g}a^2S`$. Since $`H/P_{\rm g}\le16/15`$ at $`q=2`$ and $`H/P_{\rm g}\le3/2`$ at $`q\ge3`$,

```math
h_a=\frac{HX}{2\pi q^2P_{\rm g}S}\le.043\min(T,2),\quad
L\ge73,\quad L\ge \pi^2 d q^2 P_{\rm g} S/H\ge4.37q^2H.
```

The last step uses $`P_{\rm g}/H^2\ge2/9`$. In particular $`q\le\sqrt{L/13}`$. The degree $`N=n(p_0+q)=Lq^2H(H+1)/2`$ is at most $`L^3/75`$, by $`q^2H\le L/4.37`$ and $`H\le L/(4\cdot4.37)`$.

Write $`\tau_0=p/(p+1)`$ and $`\delta=\log(s/\tau_0)`$. From $`0\le1/v-\cot v\le v/(3\mathop{\mathrm{sinc}}(.08))<.34v`$ on $`0<v\le.08`$ (integrate $`v\sin v`$ to bound $`\sin v-v\cos v`$),

```math
0\le H\delta\le.17 h_a^2,\qquad
H\log(1/s)=H\log((H+1)/(H-1))-H\delta>1.99.
```

Put $`Z=e^{2\pi iz/(nq)}`$ and write $`Z^q=e^{t+i\xi}`$ with real $`t=-2\pi\mathop{\mathrm{Im}}z/n`$ and $`\xi=2\pi\mathop{\mathrm{Re}}z/n\in[-\pi,\pi]`$. Then $`E=L|Ht|`$ and

```math
P_j(z)=
\frac{Z^{np_0}(1-s Z^q)^n-\lambda R^n e^{i\theta_j}}
     {Z^{np_0}(1-s Z^q)^n}.
```

Both polynomials have degree $`N`$. Each nonzero $`Z`$ has at most one preimage in the rectangle since the horizontal width is $`n<nq`$. We work with $`|Ht|\le.66`$ so the denominator cannot vanish.

## 4. Inverting near the critical point

For a zero with $`|Ht|<.24`$ put $`w_c=\delta+ia`$, $`w'=\delta+t+i\xi`$, $`r=Hw'`$ and $`x_r=\mathop{\mathrm{Re}}r`$. Define

```math
F(w')=\log\frac{1-\tau_0}{1-\tau_0e^{w'}}-p w',\qquad
K=-nq F(w_c),\qquad B=K+\ell .
```

Use the logarithm real on the real axis. Its argument is well defined because $`|\tau_0e^{w'}|<1`$. Since $`F(w_c)`$ is real, $`K=q\log b(0)-nqF(\delta)`$. The exact zero equation is

```math
nq F(w')=-B+iA_s,\qquad A_s=q(2\pi m'-\theta_j),\quad m'\in\mathbb Z,\qquad A=|A_s|.
```

We require $`A\ge\pi/3`$. Write

```math
G(r)=\frac{2H^2 F(r/H)}{P_{\rm g} r^2}
=1+\frac r3+\sum_{m\ge2}a_mr^m,\qquad
G_*(v)=\frac8{v^2}[-\log(1-v/2)-v/2].
```

The removable values at zero are 1. For $`|r|<2`$, the coefficients obey

```math
0\le a_m\le\frac2{(m+2)2^m},\qquad
a_2=\frac{3-H^{-2}}{24},\quad a_3=\frac{3-2H^{-2}}{60}.
```

To see this, set $`Y=(1+\tau_0 e^{r/H})/(H(1-\tau_0 e^{r/H}))`$ and $`C_0=F''(r/H)/P_{\rm g}`$. Then $`Y(0)=C_0(0)=1`$, $`Y'=(Y^2-H^{-2})/2`$ and $`C_0'=YC_0`$. The series are nonnegative and dominated coefficientwise by $`(1-r/2)^{-1}`$ and $`(1-r/2)^{-2}`$ respectively, by induction on degree. Integrating twice gives the coefficients above and the majorant $`G_*`$. Analyticity follows also from $`H\log(1/\tau_0)\ge2`$.

Since $`G_*(.17\cdot .086^2)<1.001`$,

```math
0\le nqF(\delta)\le T\frac{1.001(.17h_a)^2}{2S},
\qquad .499T\le K\le .501T,
```

using the bound at $`x=0`$ in Section 2 with $`w=T/2`$. Also $`|x_r|<.242`$, $`G(x_r)\le1.09`$ and

```math
C_0(x_r)=\left[\cosh(x_r/(2H))-H\sinh(x_r/(2H))\right]^{-2}
\ge [(1+.242/2)\cosh(.242/6)]^{-2}>.79 .
```

Taking real parts in the zero equation gives the exact identity

```math
(2H\sin(\xi/2))^2
=\frac{H^2}{P_{\rm g} C_0(x_r)}
\left[\exp(2F(x_r/H)+2B/(nq))-1\right].
```

The exponent is nonnegative and at most $`(P_{\rm g}/H^2)(.242^2\cdot1.09+.0119)<.0191`$ because $`2H^2 B/(nqP_{\rm g})\le h_a^2(1.002+1.2/T)\le.0119`$. In this last bound and below, $`h_a^2(C+D/T)`$ for $`C,D\ge0`$ is bounded by $`.086^2(C+D/2)`$ using $`h_a\le.043\min(T,2)`$. Thus the right side is at most $`1.01(.242^2\cdot1.09+.0119)/.79<(6\sin(.314/6))^2`$. Monotonicity of sine on $`[0,\pi/2]`$ and $`H\ge3`$ imply $`|H\xi|<.314`$, hence $`|r|<.4`$.

Now put $`U=r\sqrt{G(r)}`$. On $`|r|=1.2`$, the real part of the quadratic truncation of $`G`$ is at least $`1-D-.4^2/(8D)>.704`$ where $`D=1.2^2 a_2\in[1.2^2(3-1/9)/24,.18]`$. This follows by minimizing in the cosine of the angle. The remaining terms cost at most $`G_*(1.2)-1-.4-.18<.178`$. Thus $`\mathop{\mathrm{Re}}G>.526`$ throughout the disk and we take the square root positive at zero. On the boundary $`|U|>.86`$. Rouché's theorem gives exactly one preimage, with multiplicity, in this disk for each $`|U|<.86`$, defining an analytic inverse $`r=J(U)`$.

For $`|r|\le .4`$, $`|G-1|<.158`$ gives $`|U|<.431`$ and $`|r-U|\le.091|U|`$ by the series for $`G^{-1/2}`$. Since

```math
U^2=\frac{2H^2}{nqP_{\rm g}}(-B+i A_s),
```

there are at most **two** near zeros for each signed label, counted across both half-planes. For one set of rays each signed label occurs on a unique ray and lift $`m'`$ because $`q m'-j`$ runs over the integers exactly once.

Lagrange inversion gives $`[U^m]J=m^{-1}[r^{m-1}]G^{-m/2}`$. Thus

```math
J(U)=U-U^2/6+c_3U^3+c_4U^4+\cdots,\qquad
c_3=(1+3H^{-2})/144\le1/108,\quad
0\le c_4=(1-9H^{-2})/2160\le1/2160,
```

and $`|[U^m]J|\le1.2/(m\cdot .86^m)`$ by the circle $`|r|=1.2`$.

## 5. Signed distances from the real line

The reference distance is

```math
E_0=L|\mathop{\mathrm{Re}}U|
=\pi d\sqrt{S/T}\,\frac{A}{\sqrt{\sqrt{B^2+A^2}+B}}
\ge\sqrt{.997}\,M(A).
```

Use $`B\le.501T+.60`$ and $`d\ge\max(2,T)`$. With these substitutions the bound is smallest at $`T=2`$. For $`T\le2`$ the denominator increases, and for $`T\ge2`$ the expression $`(\sqrt{(.501T+.60)^2+A^2}+.501T+.60)/T`$ decreases. At $`T=2`$ replace $`1.602`$ by $`1.61`$ in the denominator.

**Low labels or large $`B`$.** Suppose $`\pi/3\le A\le5\pi/3`$ or $`B\ge A`$. In the former case
$`|U|^2\le h_a^2(1.002+2(A+.60)/T)<.23^2`$, and in the latter
$`|U|^2\le\sqrt2\,h_a^2(1.002+1.2/T)<.23^2`$.
Take $`U_c=\pm i\sqrt{2H^2K/(nqP_{\rm g})}`$ with the same imaginary sign as $`U`$. These correspond to $`r=H\delta\pm ih_a`$ since $`F(w_c)`$ is real and conjugation interchanges the two signs. In particular $`\mathop{\mathrm{Re}}J(U_c)=H\delta`$ and $`|U_c|<.23`$. The identities for $`U^2-U_c^2`$ and $`\mathop{\mathrm{Im}}(U^2)`$ give

```math
|U-U_c|\le 2\sqrt{1+.60^2/A^2}\,|\mathop{\mathrm{Re}}U|\le2.31|\mathop{\mathrm{Re}}U|,
```

using $`|U+U_c|\ge|\mathop{\mathrm{Im}}U|`$. Also
$`|\mathop{\mathrm{Re}}(U^2-U_c^2)|/6\le .60\cdot .23\,|\mathop{\mathrm{Re}}U|/(3A)<.044|\mathop{\mathrm{Re}}U|`$.
On the disk of radius $`.23`$ the derivative of $`J(U)-U+U^2/6`$ has modulus bounded by

```math
\frac{3\cdot.23^2}{108}+\frac{4\cdot.23^3}{2160}
+\frac{1.2}{.86}\frac{(.23/.86)^4}{1-.23/.86}<.012 .
```

Consequently $`E=L|\mathop{\mathrm{Re}}J(U)-H\delta|\ge.92E_0\ge.91M(A)`$.

**Remaining labels.** If $`A\ge5\pi/3`$ and $`B<A`$, then $`T\le(A+.60)/.499`$, so $`|U|\ge h_a\sqrt{2AS/T}\ge .94h_a`$. Also $`|\mathop{\mathrm{Re}}U|\ge\sqrt{(1-1/\sqrt2)/2}|U|>.382|U|`$. Using $`|r-U|\le.091|U|`$ and $`H\delta\le .17h_a^2`$,

```math
E\ge \left(1-\frac{.091}{.382}-\frac{.17\cdot .086}{.382\cdot .94}\right)E_0\ge .72 E_0.
```

The function $`M(A)`$ increases, as does $`M(A)/\sqrt A`$. Evaluating at $`5\pi/3`$ and $`2\pi`$ now proves, in both cases,

```math
E\ge .91M(\pi)\quad(A\ge\pi),\qquad
E\ge 2.75\sqrt A\quad(A\ge 2\pi).
```

## 6. Summing the errors

At $`|\psi|\le2\pi/3`$ the two innermost signed labels have absolute sizes $`\pi-|\psi|`$ and $`\pi+|\psi|`$, with cost at most $`C(\pi-|\psi|)+C(\pi)`$. The other pairs have sizes $`(2m+1)\pi\pm|\psi|\ge2m\pi`$ for $`m\ge1`$. This last bound also applies for $`|\psi|\le\pi`$ after omitting the nearest ray, leaving at most one innermost label of size $`\ge\pi`$. Put $`v=2.75\sqrt{2\pi}`$. The cost of all higher near zeros is bounded by

```math
4\sum_{m\ge1}g(v\sqrt m)
\le \frac{4e^{-v}}{1-e^{-v}}\left(1+\frac{2(v+1)}{v^2}\right),
```

by the first term and the integral from 1. For the remaining zeros, those with $`|Ht|\ge.24`$, the crude count $`qN`$ costs at most

```math
\sqrt{L/13}\,\frac{L^3}{75}\frac{e^{-.24 L}}{1-e^{-.24 L}} .
```

For the horizontal lines, choose $`|Ht|\in[.56,.66]`$ separately for each sign and ray. In terms of $`\log|Z|`$ the available interval has length $`.10/(qH)`$. Excluding distance $`\Delta=.02/(qH(N+1))`$ from each of the at most $`N`$ numerator-root log radii leaves positive length. Nonzero denominator roots are also farther than $`\Delta`$ since $`H\log(1/s)>1.99`$. Thus $`|Z/(Z-Z_j)|\le(1-e^{-\Delta})^{-1}\le1+1/\Delta`$ for each root of either polynomial, including the origin. As $`dZ/dz=2\pi i Z/(nq)`$,

```math
\int_{\rm line}|f_t'(z)|\,|dz|\le\frac{2\pi}q 2N(1+50L(N+1)).
```

The factor $`1/(2\pi |h|)`$ after integration by parts, both signs and at most $`q`$ rays give total line cost at most

```math
4N(1+50L(N+1))\frac{e^{-.56L}}{1-e^{-.56L}} .
```

Here and above substitute $`N\le L^3/75`$ and take $`L=73`$. The expressions decrease thereafter since $`.24L>7/2`$ and $`.56L>7`$.

At $`\mathop{\mathrm{Re}}z=\pm n/2`$ use $`Z^q=-e^t`$, $`R\le1/(2\cos a)<.502`$, $`p/H<1/2`$ and $`\lambda\le e^{.30}`$. Throughout the sides,

```math
|\lambda b(z)|\le e^{.30}\left(\frac{R e^{-pt}}{1+se^t}\right)^n
\le e^{.30}(.70)^n=:\eta .
```

In particular $`|f_t|\le2\eta`$ at the real endpoints, $`|f_t'|\le4\pi(p+1)\eta`$ on the sides, and there are no boundary zeros. The endpoint correction from half weights costs at most $`4\eta`$ per ray. For the endpoint terms after integration by parts use the bounded symmetric sine series
$`\left|\sum_{h\ne0}e^{2\pi ih y}/(2\pi ih)\right|\le1/2`$ (the Fourier series of $`1/2-\{y\}`$, value zero at integers). Removing $`q\mid h`$ increases the bound to at most $`1/2+1/(2q)\le1`$. Both endpoints therefore cost at most another $`4\eta`$ per ray.

On each vertical side the exponential integrates to at most $`q/(2\pi |h|)`$. Both sides and signs together cost at most $`(2\pi/3)q(p+1)\eta`$ per ray by $`\sum_{h\ge1}h^{-2}=\pi^2/6`$. Thus all endpoint and side contributions together are bounded by $`12 n^3\eta`$ using $`q\le n`$ and $`p+1\le n`$. This decreases for $`n\ge132`$. The total of higher near labels, distant residues, horizontal lines, endpoints and sides is less than $`.007`$. The Fourier estimate follows. With the nearest ray omitted for $`2\pi/3\le|\psi|\le\pi`$, the same calculation gives $`R_{\rm other}`$ for any selection of one class for each remaining ray.

## 7. Far arc and G2.6

For $`2\pi/3\le|\psi|\le\pi`$ take $`\psi'=\mathop{\mathrm{sgn}}(\psi)\,2\pi/3`$ and let $`t_0`$ be the nearest ray to zero at $`\psi`$. Primes on products in this section denote evaluation at $`\psi'`$. On the residue class $`D_{t_0}`$ replace $`P_{t_0}`$ by

```math
\widehat P_{t_0}=\frac{P'}{\prod_{t\ne t_0}P_t}.
```

The denominator is nonzero by Section 2. Leave every other assigned factor unchanged. This operation replaces the **whole product at a point of that class** by $`P'`$ in the quotient $`P_{t_0}/\widehat P_{t_0}=P/P'`$. This choice keeps the small factors at the $`q`$-th power scale, including the effect of $`\gamma`$.

Write $`\widehat A`$ for the resulting sampled product. Subtracting $`q^{-1}\sum_D\log|P'|`$ from $`\log|\widehat A|`$ gives

```math
\sum_t\mathcal E_{t_0}[\log|P'_t|]
+\sum_{t\ne t_0}(\mathcal E_t-\mathcal E_{t_0})[\log|P_t|].
```

Section 6 bounds the three sums by $`R(2\pi/3)+2R_{\rm other}`$. By Section 2 the mean differs from the corresponding positive-phase mean by at most $`\varepsilon_{\rm ph}`$. For a single positive-phase factor at $`\psi'`$ its log modulus relative to the same factor at 0 is
$`\tfrac12\log(1-4h(u)\sin^2(\psi'/2))\le-1.5h(u)`$ where $`h(u)=e^u/(1+e^u)^2`$. This gives the required curvature term.

It remains to bound the increase when restoring $`P/P'`$ on $`D_{t_0}`$. A vanishing numerator only helps the upper bound. Write $`\beta=\pi-|\psi|\in[0,\pi/3]`$, $`\beta'=\pi/3`$, and $`\sigma=-\mathop{\mathrm{sgn}}(\psi)`$. Then

```math
\log|P/P'|=
\frac12\log\frac{\sinh^2(u/2)+\sin^2((\gamma+\sigma\beta)/2)}
                       {\sinh^2(u/2)+\sin^2((\gamma+\sigma\beta')/2)} .
```

If $`|\gamma|\le\pi/6`$, the numerator angle has no greater absolute size than the denominator angle, and both lie in $`[-\pi/2,\pi/2]`$ before halving. Hence positive cost requires $`|\gamma|>\pi/6`$. By Section 2 this implies $`w>W=6`$, since $`2k W\sqrt{1+W}<\pi/6`$. On $`Q<.20`$ it follows that $`|u|\ge bw-.60\ge4.8`$. Bound the positive part of the difference of the two squared sines by $`(6\gamma/\pi)^2`$, use $`\log(1+y)\le y`$, and obtain

```math
\log^+|P/P'|\le c_D X^2 w^2 r_x^2 e^{-bw},\qquad
c_D=\frac{2(6k/\pi)^2e^{.60}}{(1-e^{-4.8})^2}.
```

The $`Q\ge.20`$ region contributes at most $`3n\exp(.60-n\log(1.20))`$ in total by $`1/(2\sinh^2(u/2))\le3e^{-|u|}`$. Use $`n=132`$ there. On each sign of the real axis use the same integral-plus-supremum argument as in Section 2, now on the step **$`q`$** mesh without dividing the sum by $`q`$. The integrals use $`Xr_x\le2`$ inside, $`Xr_x\le2(1+w)`$ outside. For the suprema use $`X^2 r_x^2\le4`$ inside and $`\le4(1+w)`$ outside, with $`w^j e^{-bw}`$ decreasing for $`w\ge W`$, $`j=2,3`$. Truncating a unimodal function to an interval preserves unimodality. With $`I_j=\int_W^\infty w^j e^{-bw}\,dw`$ this proves

```math
\varepsilon_{\rm disc}\le
2c_D\left[4W^2(2+W)e^{-bW}+2(2I_2+I_3)\right]
+3\cdot132\exp(.60-132\log(1.20))<.10 .
```

The factor 2 counts the two signs of $`x`$. No symmetry of the assigned mesh is assumed.

In G2.6 use the increasing $`R(v)`$ at the upper angular endpoint of each central subinterval, including the central interval in the scaled tail. On the far arc use `eps_far_q2 = iv_ub(R_far + eps_ph_q2_log + eps_far_disc)` and `c_far_val = iv.mpf('1.5')`. The phase and far-arc bounds hold for every radius in the stated widened range, so this replacement does not require a second choice of the radius in G2.7. Part B of the script uses floating-point samples as a diagnostic. The analytic bounds above are independent of those samples.

## 8. Interface to the integral bound

For clarity, the positive-phase model here means the factors $`1+y e^{i\psi}`$ with $`y=e^u>0`$. At a single point put $`h=y/(1+y)^2`$ and $`z=|1-y|/(1+y)`$. The normalized log modulus is $`\tfrac12\log(1-4h\sin^2(\psi/2))`$. Its upper bound is $`-2h\sin^2(\psi/2)`$ and its lower bound is $`2h\log\cos^2(\psi/2)`$ by concavity in $`4h\in[0,1]`$. The absolute derivative of the phase after subtracting its tangent at zero is

```math
h(1-\cos\psi)\frac{z}{\cos^2(\psi/2)+z^2\sin^2(\psi/2)} .
```

Maximizing the fraction over $`0\le z\le1`$ gives 1 for $`|\psi|\le\pi/2`$ and $`1/\sin|\psi|`$ further out to $`2\pi/3`$. Integration gives the two expressions `P_ph` in G2.6. The positive factor $`q^{-1}`$ in the sum changes $`\sum h`$ to $`H_q^+`$. Proposition 5.4 contributes $`e^{-id\psi}`$, and the residual linear term at the perturbed radius uses the separate `eps_shift` bound in G2.7.

The lower bound for the central integral uses the cosine only after verifying that the phase upper bound is below $`\pi/2`$ on each bin. For the other arcs it subtracts the absolute integral bounds. With $`H_q^+\ge60`$ put $`s=\sqrt{H_q^+}\,|\psi|`$. On $`s\le1.6`$, $`|\psi|-\sin|\psi|\le|\psi|^3/6`$. Further out to $`|\psi|=2\pi/3`$ use $`2\sin^2(\psi/2)\ge27\psi^2/(8\pi^2)`$. The estimates on the far arc decrease after scaling by $`\sqrt{H_q^+}`$ for $`H_q^+\ge60`$.

In the comparison with the full integral, take $`L^1`$ to mean the integral of the absolute value of the **pure** integrand with the same measure and radius. Under the G2.7 relative perturbation bound $`E_{\rm cubic}`$, the difference of the integrals has modulus at most $`E_{\rm cubic} L^1`$. This explains the direct subtraction in `certify_hayman_iv`. If one instead normalizes by the absolute integral of the full integrand, divide the resulting positive lower bound by $`1+E_{\rm cubic}`$. Proposition 5.4 gives the same positive prefactor and $`e^{-id\psi}`$ outside $`A(\psi)`$ in each sector of the pure integral.
