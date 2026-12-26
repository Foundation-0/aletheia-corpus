# Continuum estimates for G3-B and G3-C

Atharvsinh Jadav (https://github.com/Atharvsinh-codez) contributed the original framework and interval programs, with a research swarm powered by Gemini 4 Neon Extra High. His source is https://github.com/Atharvsinh-codez/conjectures. This supplement and the revised G3-B estimates were prepared with OpenAI Codex for https://github.com/1337isnot1337/solved-conjectures/pull/1105.

Both cases have $`|D|=1`$. This argument uses the identities of `REGIME2_DERIVATIONS.md`, Sections 5.1–5.2, the finite sector formula in [G3-SECTORS.md](G3-SECTORS.md), the strip estimates in [G3-NEAR-POLES.md](G3-NEAR-POLES.md), and the horizontal saddle and valley estimates in [G3-VALLEY.md](G3-VALLEY.md). The numerical bounds refer to [certify_G3_ABC_full_iv.py](analyst/certify_G3_ABC_full_iv.py). The perturbation and master integral have their own hypotheses. This note supplies their continuum inputs for B and C.

## Coordinates and signed jump terms

Use the [signed projections in G3-A](G3_A.md#signed-projections), with the following notation for $`|D|=1`$. Put $`r=r_0`$, $`d=c/r`$, $`a=\pi c/n`$, $`\beta=\pi j/n`$, $`A=a+\beta`$, $`y=\sin\beta/\sin A`$, $`\sigma=D`$ and $`p=1/(cr)`$. Thus $`p`$ differs from the numerator $`p_0`$ of the approximating rational. Write $`S=\sin A_{\max}/A_{\max}`$ and $`C=\cos A_{\max}`$ with the angular upper bound of `make_geom`. Throughout B and C, $`r\kappa\le.45`$, $`\tau^2\le60d`$ and $`rc\kappa^2\le42`$, since $`rc\kappa^2\le60/r^2`$ for $`r\ge2`$ and $`c\kappa^2\le42`$ otherwise. Let $`\tau=cr\kappa`$, $`u=u_0`$, $`s=\tau u/\pi`$, and $`Q(v)=|\zeta'(v)|\sqrt{1+T(v)}`$ for the real variable $`v`$, where $`T(v)=4y\sin^2(av)/(1-y)^2`$. Use the positive orientation of the imaginary derivative, conjugating when $`D=-1`$. Then

```math
\zeta'(u)=-2\pi(s\rho-i b),\quad Z=s\rho+i b,\quad m=|Z|^2,\quad
H_0=\frac{s\rho}{\pi m},\quad
q=\frac{\sigma\chi(-u)}{2\pi}=\frac12-\int_0^u b(v)\,dv.
```

Here $`b(v)=1+\sigma(\delta_0-\delta_2(v))`$ and $`\chi`$ is the original, unwrapped phase. As in the sector formula $`\Lambda=\lambda^r`$ and $`\Re\zeta(1/2)=0`$, so $`|\log\lambda|\le|\Re\zeta(u)|`$. In particular $`\int_0^{1/2}b(v)\,dv=1/2`$, and $`q=(1/2-u)\bar b`$ for the mean between $`u`$ and $`1/2`$. The coefficients $`\rho_-,\rho_+`$ are `r_re0` and `te_hi`. Use the notation $`P=-\zeta''(u)/(2\tau)`$, $`t=2au`$, $`V=K+i sJ`$ of the signed projection calculation. Explicitly, with $`w=ye^{2iau}`$ and $`U_0=a(1+w)/(1-w)`$,

```math
K=\sigma u\Re U_0/s,\qquad J=u\Im U_0/s^2=2\pi (a/\kappa)\rho p^2,\qquad
P=\rho(t\cot t-2s^2J+2i sK).
```

These are real-axis identities from differentiation. Useful consequences are

```math
|P|\le\rho_+,\qquad |sV|\le\frac{3\kappa u}{4\pi SC},\qquad |K|\le\frac{3p}{4SC}.
```

Define the real projections by

```math
s C_1+i S_1=\frac{P Z^3}{m^3},\qquad
s C_2+i S_2=\frac{P^2 Z^5}{m^5}-\frac{2i V P Z^4}{3m^4}.
```

The jump identities apply for either sign of $`D`$. Return to the original orientation for $`\alpha,F_1,F_2`$ in the formula for $`g_1`$. In the original direction the imaginary terms may reverse sign, which preserves all the absolute bounds below. For $`|q|\lt1/2`$ the real derivative in the radial variable at angle zero is

```math
g_1=-2(1/2-u)\left(1-\frac{b\bar b}{m}\right)
 +(\alpha^2-\pi^2/3)\Re F_1-\frac{\alpha(\alpha^2-\pi^2)}3\Im F_2+\int N_E W_3,
```

where $`\alpha=-2\pi\sigma q`$, $`F_1=\zeta''/\zeta'^3`$ and $`F_2=W_2/\zeta'`$ at $`u`$. The factors of the two projections in $`F_1,F_2`$ have magnitudes $`\tau/(4\pi^3)`$ and $`3\tau^2/(8\pi^5)`$. Put $`h=\pi(1-2|q|)`$. Before the hit, $`|\theta|\lt h`$, the real part of $`\Psi''/H_0`$ is

```math
-1+q L_1-(\pi^2/6-2\pi^2 q^2-\theta^2/2)L_2
 +\Re\int M_E W_3/H_0,\qquad
L_1=\frac{m S_1}{\rho u},\quad L_2=\frac{3s^2m C_2}{4\pi^2\rho u^2}.
```

Its imaginary part apart from the remainder has magnitude at most $`|\theta|K_3`$ where

```math
K_3=\frac{s m}{2\pi\rho}\left(\frac{|C_1|}u+\frac{3|q|\,|S_2|}{u^2}\right).
```

Thus every projection below accounts for the mixing of real and imaginary parts in these products.

## A common bound for the third kernel

Let $`\Delta`$ bound $`\delta_0`$ as in the strip argument. Direct expansion of $`Q^2`$ gives

```math
\frac{Q(v)^2}{4\pi^2}=(D+\delta_0)^2+c^2p_0(r+p_0)T(v).
```

The coefficient of $`(\tau v/\pi)^2`$ in the second term is bounded below by $`\mu_i`$ within $`|v|\le u`$ and by $`\mu_o`$ for $`T(v)\le .05`$ outside. It is bounded above by $`M`$ at $`u`$. These are `mob_in`, `mob_out` and `M_hi` in the code. Indeed inserting $`p_0/r=\beta/a-D/(cr)`$ costs the two factors $`1\pm1/c_{\min}`$ and $`1\pm1/(2c_{\min})`$. The remaining coefficient equals

```math
\frac{\beta}{\sin\beta}\frac{A}{\sin A}
 \left(\frac{\sin a}{\sin A-\sin\beta}\right)^2\mathop{\mathrm{sinc}}^2(av).
```

It lies between $`S^4\,\texttt{te\_lo}\,\mathop{\mathrm{sinc}}^2(av)`$ and $`\rho_+/S^4`$. Use $`|av|\le .55\,\texttt{th\_m}`$ inside and $`|av|\le .080`$ when $`T(v)\le.05`$. In particular $`m\le(1+\Delta)^2+Ms^2`$.

Write $`e=a\sin a/(\sin A-\sin\beta)^2`$ and $`\eta=aQ/(\tau(1-y))`$. The three terms of the rational formula for $`W_3`$ give

```math
|W_3|\le\frac{\tau^3}{Q^6}
\left[15(2e)^3+40(2e)^2\eta+24(2e)\eta^2\right].
```

Since $`2\pi a/(\kappa(1-y))\le a/(\beta SC)`$, the expression for $`Q^2`$ gives
$`\eta^2\le[p^2(1+\Delta)^2+(1+p)(2+p)T(v)]/(SC)^2`$.
Thus $`|W_3|\le120 C_j\tau^3/Q^6`$ where $`C_j`$ is `CW3_free_bound` for $`j=i,o`$.

For $`T(v)\gt.05`$, let $`Q_f`$ and $`C_f`$ be `Q_T5` and `C_W3_T5`. We have

```math
\tau/Q\le\frac{\kappa}{2\pi(1-1/c_{\min})\sqrt{.05}}\le Q_f,\qquad
a/(1-y)\le\texttt{thc\_1ms}.
```

Substitution gives $`|W_3|\le C_f\tau/Q^4`$. The integrated polylogarithm bound in this region is $`\zeta(l)F_f`$ where $`F_f`$ is `far_r5`, by the period length and the decreasing exponential
$`n((1+T_{\rm in})/1.05)^{n/2}`$. In B divide by $`H_0`$ and use $`Q\ge2\pi(1-\Delta)`$. With $`d_\pm=1\pm\Delta`$, $`l_B=.48`$, $`U_B=.52`$ this contributes at most

```math
\frac{\zeta(2)F_f C_f}{\rho_-}
\left(\frac{d_+^2}{16\pi^2 d_-^4 l_B}
 +\frac{M U_B Q_f^2}{4\pi^2 d_-^2}\right).
```

In C divide by $`\tau/(2\pi^2)`$ instead. This gives the term `far_R3_C`. The same bounds also cover $`N_E`$ because $`|\mathop{\mathrm{Li}}_3(z)|\le\mathop{\mathrm{Li}}_2(|z|)`$.

## B. Large $`\tau`$

Here $`\tau\ge40`$ implies $`c\ge88`$, $`d\ge40^2/60`$ and $`d/\tau\ge2/3`$. This follows from $`r\kappa\le.45`$ and $`\tau^2\le60d`$. Work on $`l_B\le u\le U_B`$, so $`s\ge s_0=19.2/\pi`$. The routine `compute_R3_free` starts at the lower endpoint of the interval for $`s_0`$.

### Normalization and the real integral

Set $`z=|v|/u`$, $`B_j=c_j\pi l_B s`$, where $`c_i,c_o`$ are `c_rein` and `c_re5`. On the inside and outside intervals $`[0,1]`$ and $`[1,\infty)`$ with $`T(v)\le.05`$, respectively, the polylogarithm arguments have modulus at most $`e^{-B_j|1-z^2|}`$. The exponential majorant for either order 2 or order 3 is $`\zeta(2)e^{-B_j|1-z^2|}`$. On compact intervals we improve this by using

```math
f(E)=\frac{e^{-E}+(\zeta(2)-1)e^{-2E}}{\zeta(2)}
```

in place of $`e^{-E}`$. This follows by separating the first term of the positive dilogarithm series. Both estimates apply to the absolute value of $`N_E`$ as well.

The two halves of the period give the following factor before the integral in $`z`$ after division by $`H_0`$,

```math
\frac{2\cdot120 C_j \zeta(2)\tau^3 u}{(2\pi)^6}\,
\frac{\pi^2(d_+^2+M s^2)}{\tau\rho_- u}
=\frac{5 C_j s^2(d_+^2+M s^2)}{8\rho_-u^2}.
```

Here $`\tau=\pi s/u`$. In particular no extra $`1/\pi^2`$ remains in this factor. The integrand after taking out the factor is at most

```math
\frac{f(B_j|1-z^2|)}{(d_-^2+\mu_j s^2 z^2)^3}
```

or the version with the single exponential. In the outer integral use $`z^2-1\ge2(z-1)`$ and bound the denominator at $`z=1`$, for an integral at most $`1/(2B_o(d_-^2+\mu_o s^2)^3)`$.

For $`s_0\le s\le15`$ divide the interval into 120 cells. In a cell $`[s_a,s_b]`$ one may reduce $`\Delta`$ to $`\min(\Delta,\texttt{C\_D0}\cdot.45\pi s_b/l_B)`$ because $`rc\kappa^2=\tau\kappa`$. Use $`s_b`$ for the prefactor and $`s_a`$ in the integral. Divide $`[0,1]`$ into 96 equal rectangles. For each rectangle evaluate the numerator at the right endpoint and the reciprocal denominator at the left.

For $`s\ge15`$ use the full $`\Delta`$ and the single exponential. In the inner integral split at $`x=.50`$ and $`y_1=.82`$. On $`[y_1,1]`$ use $`1-z^2\ge(1+y_1)(1-z)`$ and $`(\mu_i s^2y_1^2)^3`$ below the denominator. On $`[x,y_1]`$ use the exponential at $`y_1`$ and $`(\mu_i s^2x^2)^3`$ below the denominator. On $`[0,x]`$ use the exponential at $`x`$ and $`d_-^6`$ below the denominator. In the outer integral drop $`d_-^2`$. Each resulting expression including its prefactor is decreasing for $`s\ge15`$. For the innermost one this uses $`B_i(1-x^2)\gt4`$. This proves `r3_B` for **both** remainders divided by $`H_0`$. The sharpened dilogarithm majorant is used without multiplying by a ratio of zeta values.

### Absolute bounds for the endpoint projections

Set $`b_+=1+\Delta_{U_B}`$ with the drift of [G3-NEAR-POLES.md](G3-NEAR-POLES.md), $`Z_0=s\rho_-`$, $`V_+=3\cdot.45 U_B/(4\pi SC)`$. Then $`0\lt b,\bar b\le b_+`$ and $`|sV|\le V_+`$. The code checks $`2b_+\lt s_0\rho_-`$. By the triangle inequality,

```math
|s C_1+i S_1|\le N_1=\rho_+/Z_0^3,\quad
m|s C_2+i S_2|\le M_2=\rho_+^2/Z_0^3+2V_+\rho_+/(3s Z_0^2),
\quad N_2=M_2/Z_0^2 .
```

Thus $`|s C_2+i S_2|\le N_2`$. Here $`N_1,M_2`$ scale as $`s^{-3}`$ and $`N_2`$ as $`s^{-5}`$. For the first imaginary projection use $`|\Im P|\le2\rho_+ V_+`$, giving

```math
|L_1|\le
\frac{\rho_+}{\rho_- l_B}
\left(\frac{3 Z_0^2 b_+-b_+^3}{(Z_0^2+b_+^2)^2}+\frac{2V_+}{Z_0}\right).
```

Indeed $`(3a_1^2 b-b^3)/(a_1^2+b^2)^2`$ increases in $`b`$ and decreases in $`a_1`$ on $`0\le b\le a_1/2`$, by differentiation. Apply this at $`a_1=s\rho`$ and include the imaginary part of $`P`$ times the real part of $`Z^3`$. Also

```math
|L_2|\le\frac{3s M_2}{4\pi^2\rho_-l_B^2},\qquad
K_3\le\frac{\rho_+/(l_B Z_0)+3|q|s M_2/l_B^2}{2\pi\rho_-}.
```

All three upper bounds can be evaluated at $`s=s_0`$.

### The saddle and angular bounds

At $`u=1/2\pm .80/\tau`$, $`|q|\le b_+|1/2-u|\le .020 b_+\lt .20`$. Multiply the formula for $`g_1`$ by $`\tau`$. The leading term has the sign of $`u-1/2`$ and magnitude at least $`1.60(1-b_+^2/Z_0^2)`$. The next two terms have combined absolute value at most

```math
\frac{\pi s^2 N_1}{12l_B^2}
+.80\,\frac{b_+ s^2 N_2}{4l_B^2}.
```

This uses $`|\alpha^2-\pi^2/3|\le\pi^2/3`$ and $`|\alpha|\le 2\pi b_+(.80/\tau)`$. The scaled remainder is at most $`\texttt{r3\_B}/(\rho_- l_B)`$ since $`\tau H_0\le1/(\rho_-u)`$. Evaluating at $`s=s_0`$ is conservative. The positive difference `ivt_B_margin` gives opposite signs. Continuity throughout the bracket follows from the unwrapped hit bound. Hence there is a root with $`|u-1/2|\le .80/\tau`$, and the real derivative bound gives $`|\log\lambda|\le \rho_+\cdot.80(1/2+U_B)\lt\log3`$.

At the root, $`X=dH_0`$ has reciprocal

```math
1/X=\frac{\pi m}{d s\rho}\le
\rho_+(\tau/d) U_B+\frac{\pi^2 b_+^2}{d\tau l_B\rho_-}.
```

Use $`\tau/d\le1.5`$ and $`d\tau\ge 40^3/60`$. Put $`q_+=.020 b_+`$. Twice integrating the real second derivative from zero replaces $`\theta^2/2`$ by $`\theta^2/12`$ in its effective curvature. Hence the bracket multiplying $`L_2`$ has magnitude at most $`\pi^2/6`$ up to the hit, since $`|q|\le q_+\lt.20`$. This yields `c_lo_B` and `c_hi_B`. The imaginary cubic term uses the bound on $`K_3`$ above.

Beyond the hit, recenter at $`\pi`$ as in [G3_A.md](G3_A.md), with $`q_o=q-\mathop{\mathrm{sgn}}(q)/2`$. The unintegrated bracket has magnitude at most $`\pi^2/3`$. The real slope vanishes at $`\pi`$ whenever the hit precedes $`\pi`$. Thus the negative real curvature divided by $`H_0`$ is at most $`1+|L_1|/2+\pi^2 |L_2|/3+\texttt{r3\_B}`$ there. Integrate back from $`\pi`$ and subtract this bound times $`(2\pi q_+)^2/2`$ from the drop at the earliest hit $`\pi(1-2q_+)`$. This gives `c_drop_B`, also valid between the earliest and actual hits. At $`q=0`$ only the pre-hit bound is needed. The pole routines can use $`u\in[l_B,U_B]`$, $`s\ge s_0`$, both signs of $`q`$ up to $`q_+`$, and this lower bound on $`X`$.

## C. Small $`\tau`$

Now $`0\lt\tau\le\tau_C=1.05`$. We have $`d\ge40/\tau^2`$, $`\kappa\le\tau^3/40`$, $`rc\kappa^2\le\tau^4/40`$, and $`0\lt u\le U=.42`$. Put $`h_C=\tau/(2\pi^2)`$ and $`X=d h_C`$. This is a different scale from $`dH_0`$ in B.

### Third kernel at the small scale

Let $`A_C=\pi^2(1-\Delta)^2`$. Dividing by $`h_C`$ and taking both sides of the real interval gives the prefactor $`2\cdot120\cdot2\pi^2/2^6=15\pi^2/2`$ for the following integrals. For $`|v|\le u`$ the integrand is bounded by

```math
C_i\zeta(2)\frac{\tau^2}{(A_C+\mu_i\tau^2 v^2)^3}.
```

It increases in $`\tau`$ throughout this interval since $`\mu_i\tau_C^2 U^2\lt A_C/2`$. Extending the interval to $`[0,U]`$ on the positive side and using ten left rectangles bounds the integral. For $`v\ge u`$ put $`z=\sqrt{\tau}(v-u)`$. The positive-side integrand in $`z`$ is at most

```math
C_o\,\frac{\tau^{3/2}\mathop{\mathrm{Li}}_2(e^{-c_o z^2})}
               {(A_C+\mu_o\tau z^2)^3}.
```

Set $`Z_*=\sqrt{A_C/(\mu_o\tau_C)}`$. For $`z\le Z_*`$ the maximum in $`\tau`$ occurs at $`\tau_C`$. Use 60 left rectangles with the increasing dilogarithm evaluated at the upper argument. In this range $`\mu_o\gt.94`$ gives $`Z_*^2\lt11`$, so all arguments exceed $`10^{-18}`$. Either use $`\zeta(2)`$ or sum 15 powers and bound the rest by $`r^{16}/(256(1-r))`$. For $`z\ge Z_*`$ the maximum of the rational factor occurs at $`\tau=A_C/(\mu_o z^2)`$ and is at most $`\tau_C^{3/2}/(8 A_C^3)`$. Integrate the remaining $`\zeta(2)e^{-c_o z^2}`$ by the Gaussian tail bound. Including the previously bounded region $`T(v)\gt.05`$ gives `R3_C` for $`\int M_E W_3/h_C`$.

### Signed projections at the small scale

The geometry in `GC`, with $`\kappa\le1.05^3/40`$, gives $`\rho_-\gt.99996`$, $`\rho_+\lt1.00003`$, $`\Delta\lt.000194`$, $`s\lt.141`$ and $`|b-1|\lt.00023`$ by the drift formula. Since $`a\le\kappa/(4\pi S^2)`$ and $`p\le1/d`$, the formulas above give

```math
|K|\le.0208,\quad |J|\le.00039,\quad |V|\le.0209,\quad
|P|\le1.00003,\quad |\Im P|\le.0417s .
```

Also $`|P-1|\lt.0061`$, using $`|t|\lt .002`$ and $`0\le1-t\cot t\le t^2/2`$. Put $`R=.99977`$, $`P_*=1.00003`$ and $`P_I=.0417`$, so $`|Z|\ge R`$. Expanding around the imaginary axis gives

```math
\begin{aligned}
|C_1|&\le 3P_*\rho_+/R^4+P_I/R^3\lt3.05,
\\ |C_2|&\le 5\rho_+P_*^2/R^6+2P_*P_I/R^5
\\ &\quad+\frac23\left[
\frac{|J|P_*+|K|P_I}{R^4}+\frac{4|K|P_*\rho_+}{R^5}
\right]\lt5.16,
\\ |S_2|&\le P_*^2/R^5+\frac{2|V|P_*}{3R^4}\lt1.017 .
\end{aligned}
```

For the first two inequalities use $`|\Re Z^j|\le j s\rho_+ |Z|^{j-1}`$ for odd $`j`$ and $`|\Im Z^4|\le4s\rho_+|Z|^3`$. These follow by integrating from $`i b`$ along a horizontal segment. The terms with $`P_I`$ retain the imaginary part of the finite numerator. Compare $`P/(s\rho-i b)^3`$ with $`1/(s-i)^3`$ on the segment joining the denominators. Its distance from zero is at least $`R`$, so

```math
\left|S_1-\frac{3s^2-1}{(1+s^2)^3}\right|
\le \frac{.0061}{R^3}+
\frac{3(.141\cdot.00004+.00023)}{R^4}\lt.008 .
```

Here $`0\lt q\lt1/2`$ because $`b`$ is close to one, and $`|q-(1/2-u)|\le .00023u`$. Directly,
$`|\rho/m-1/(1+s^2)|\lt.00051`$ using $`|m-1-s^2|\lt.000463`$. Thus the leading two terms of $`-\Re\Psi''/h_C`$ differ from

```math
\frac{2u}{1+s^2}+(1-2u)\frac{1-3s^2}{(1+s^2)^3}
```

by at most $`.00051\cdot.84+.008+.00023\cdot.84\lt.009`$. The code encloses this expression on 20 rectangles in $`u`$ and $`0\le s\le\tau_C u_{\rm right}/\pi`$. Its error allowance `err_HB1_C` exceeds $`.02`$. This uses `rel_B1_C` only as an available positive allowance.

For $`|\theta|\le\pi(1-2q)`$ one has $`|\pi^2/6-2\pi^2 q^2-\theta^2/2|\le\pi^2/3`$. Multiplication by $`H_0/h_C=2u\rho/m`$ shows that the absolute second jump in the real curvature divided by $`h_C`$ is at most $`\tau_C^2 U\,|C_2|/(2\pi^2)`$. The imaginary linear coefficient after this normalization is bounded by $`\tau_C(U|C_1|+3|S_2|/2)/\pi^2`$. These fit `ReB2_C` and `K3_C` since `rel_B1_C` exceeds $`.02`$ and `mult_B2_C` exceeds $`1.05`$. The third-kernel remainder completes the bounds `c_lo_C`, `c_hi_C`, and `R3_C` for the remaining imaginary curvature throughout the pre-hit interval.

### A positive radius cutoff

Write $`g_1(u)=\partial_{\log\Lambda}\Re\Psi(0;u)`$ with $`\log\Lambda=-\Re\zeta(u)`$. For $`u\gt0`$ harmonicity at the center implies

```math
g_1'(u)=(-\Re\Psi''(0;u))(-\Re\zeta'(u)).
```

The two factors are positive. The [horizontal-saddle calculation](G3-VALLEY.md) gives $`g_1(0+)\le\delta_0/(1-\delta_0)`$ and bounds $`-g_1(0+)`$ by this residue allowance plus the absolute moment sum. Specifically if $`E_*=\tau_C\,\texttt{exp\_s\_lo}`$, use

```math
-g_1(0+)\le\frac{\delta_0}{1-\delta_0}
 +(1+\rho_I)\left(\sqrt{\frac{\pi}{c_{5,s}\tau}}+\texttt{far\_s\_err\_C}\right)e^{-E_*/\tau}.
```

Here $`\rho_I,c_{5,s}`$ are `rho_I` and `c_re5_s`. The horizontal tail is normalized to the same integral in the real coordinate. Since $`E_*/\tau_C\gt 2.5`$, both $`\tau^{-5/2}e^{-E_*/\tau}`$ and $`\tau^{-2}e^{-E_*/\tau}`$ increase throughout this interval. Dividing by $`\tau^2`$ and using $`\delta_0\le\texttt{C\_D0}\,\tau^4/40`$ gives `neg_g1_0_div_t2_ub`. But

```math
\frac{g_1(U)-g_1(0+)}{\tau^2}
\ge \frac{\texttt{c\_lo\_C}\,\rho_- U^2}{2\pi^2},
```

which is checked to exceed that upper bound. Thus $`g_1(U)\gt0`$.

Take $`c_u=1.22`$ and $`u_f=\min(U,c_u/(d\tau^3)^{1/4})`$. Use $`u=u_f`$ if $`g_1(u_f)\ge0`$. Otherwise choose a zero on $`(u_f,U)`$. This choice accommodates $`D=-1`$ even when there is no positive zero. If the chosen $`g_1`$ is nonzero, the upper curvature estimate at the cutoff gives

```math
\frac{d g_1(u)}{\sqrt X}\le
\frac{\texttt{c\_hi\_C}\,\rho_+c_u^2}{\sqrt2\pi}
+\frac{\sqrt2\pi\,\texttt{C\_D0}\,\tau_C^{5/2}}{(1-\Delta)\sqrt{40}},
```

using $`\delta_0\le \texttt{C\_D0}\,\tau^2/d`$ and $`d\tau^2\ge40`$. Squaring yields `g1_mis_C`. Also $`|\log\lambda|\le\rho_+\tau_C/4`$ by integrating the real derivative from $`u`$ to $`1/2`$.

### Width and valley clipping

Since $`b(v)\gt0`$, the hit angle $`\pi(1-2q)=2\pi\int_0^u b(v)\,dv`$ increases with $`u`$. More precisely, the bound on the average of $`\delta_2`$ in [G3-NEAR-POLES.md](G3-NEAR-POLES.md) gives $`\pi(1-2q)\ge2\pi(1-\Delta)u`$. The positive arc $`|\theta|\le f\pi u`$ with $`f=1.42`$ therefore lies strictly before the hit. On this arc the signed pole estimates use $`d\ge40/\tau_C^2`$, $`d\tau\ge40/\tau_C`$, $`0\lt u\le U`$, and $`u\ge u_f`$. In scaled coordinates the guaranteed width is

```math
f\pi u\sqrt X\ge
\min\!\left(f\pi U\sqrt X,\ \frac{f c_u(2\pi^2)^{1/4}}{\sqrt{2\tau_C}}X^{1/4}\right).
```

The bin-dependent width `th_use` and the scaled tail width `Z_core_big` use these lower bounds. A ratio $`|\theta|/\texttt{th\_use}`$ gives a conservative upper bound for $`|\theta|/(f\pi u)`$. Between the chosen width and the hit, integrate the pre-hit Gaussian upper bound with the valley pole factor. Extending that positive upper integral to $`\pi`$ only increases it.

If the [valley estimate](G3-VALLEY.md) supplies a drop of at least $`c_D\tau u^2`$ in the unscaled continuum potential beyond the hit, the lower bound for $`d`$ times this drop is

```math
\min\!\left(2\pi^2 c_D U^2 X,\quad
    \frac{\sqrt2\pi c_D c_u^2}{\tau_C}\sqrt X\right).
```

In a finite bin evaluate the minimum at its lower $`X`$ endpoint. In the unbounded tail each exponent $`t`$ must exceed 1 at the starting point so that $`\sqrt X e^{-t}`$ decreases for each of the two choices. Their maximum then decreases too. This retains the cap at $`U`$ in both cases.
