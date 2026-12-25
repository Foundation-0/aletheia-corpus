# G1.3. From the finite phase to the Gaussian phase

Atharvsinh Jadav (https://github.com/Atharvsinh-codez) contributed the original argument and interval program with a research swarm powered by Gemini 4 Neon Extra High. His source is https://github.com/Atharvsinh-codez/conjectures. This derivation and the corresponding corrections to [the program](algebra/certify_G1_minor.py) were prepared with OpenAI Codex for https://github.com/1337isnot1337/solved-conjectures/pull/1105.

Use the domain of G1 in [the proposed proof](PROOF.md) and the factor indexing in [G1-HARMONICS.md](G1-HARMONICS.md). Here we bound the difference between the two phases, uniformly in the circle angle. This part uses $`n\ge132`$ even, $`2\le c\lt j`$, $`\kappa\lt2.5`$, $`c\kappa^2\lt42`$, and $`c^2\kappa\ge.88`$. It also uses the Regime 2 restrictions on the angles. The harmonic and continued-fraction estimates for the Gaussian phase are separate.

## Coordinates and paired phases

Write $`\beta=\phi+j\pi`$, $`\eta=2\pi x/n`$, $`b(x)=((r_3/r_1)/(1-s_j e^{i\eta}))^n e^{-2\pi i jx/c}`$ and $`\varphi(x)=\arg b(x)`$ continued from zero. Then $`b(c/2)=1`$ and $`\varphi(c/2)=0`$. For each positive integer $`m`$ let

```math
y=m/c,\qquad T=c\kappa,\qquad
x_\pm=c/2\pm m,\qquad u_\pm=\kappa m(1\pm y)=Ty(1\pm y).
```

This $`T`$ is `T1` in the code. Use the minus sign only for $`m\lt c/2`$, handling the midpoint separately. Put $`v_-=\log|b(x_-)|`$, $`v_+=-\log|b(x_+)|`$, $`r_\pm=e^{-v_\pm}`$ and $`\delta_\pm=\varphi(x_\pm)`$. Below we specify a replacement for $`v_+`$ and $`\delta_+`$ beyond the active outer region.

For $`0\le r\lt1`$ define

```math
h(r,\alpha)=\Im\left(\log(1-r e^{i(\beta+\alpha)})+
                         \log(1-r e^{i(\beta-\alpha)})\right)
```

with both logs continued from $`r=0`$. Put $`\alpha=2\pi jm/c`$. At the inner point $`x_-`$ the factor has argument parameter $`\alpha-\delta_- -\beta`$. At the outer point $`x_+`$ it has parameter $`\alpha+\delta_++\beta`$. Thus, using reflection in $`x`$, the four-factor phase for $`m\lt c/2`$ is

```math
h(r_+,\alpha+\delta_+)-h(r_-,\alpha-\delta_-).
```

The Gaussian phase puts $`\delta_\pm=0`$, $`v_\pm=u_\pm`$. For $`m\ge c/2`$ the same outer pair occurs alone. If $`c`$ is even, the inner midpoint $`x=0`$ occurs once with zero phase displacement and Gaussian exponent $`T/4`$. The two boundary factors are outside these phases.

For $`|z|=r`$, the real part of $`z/(1-z)`$ ranges from $`-r/(1+r)`$ to $`r/(1-r)`$ and its imaginary part has absolute value at most $`r/(1-r^2)`$. This follows by mapping the circle by $`z\mapsto z/(1-z)`$. Differentiating the two logs gives

```math
|h_\alpha|\le\frac{2r}{1-r^2}=\frac1{\sinh v},\qquad
|h_r|\le\frac2{1-r^2},\qquad
|h_{r\alpha}|\le\frac2{(1-r)^2},\qquad r=e^{-v}.
```

For a singleton the radial bound is halved. To remove the displacements in a four-factor phase, first move the outer argument to $`\alpha-\delta_-`$, then move both arguments together to $`\alpha`$. Integrating the mixed derivative over the interval of radii gives the total bound

```math
P=\frac{|\delta_++\delta_-|}{\sinh v_+}
+|\delta_-|\frac{2|r_+-r_-|}{(1-r_+)(1-r_-)}.
```

The last fraction is $`|\coth(v_+/2)-\coth(v_-/2)|\le 2|v_+-v_-|/(v_+v_-)`$ by integrating the derivative and using $`\sinh t\ge t`$. For an outer pair alone use $`|\delta_+|/\sinh v_+`$, with the option to replace $`|\delta_+|`$ by $`\pi`$ for an individual sample by periodicity. Next change each exponent from $`v`$ to $`u`$. If $`|v-u|\le\epsilon u`$ and $`\min(v,u)\ge a u`$, the pair costs at most

```math
M=\frac{\epsilon u}{\sinh(a u)} .
```

These estimates use continuous sums of factor logarithms throughout. The exact phase needs no principal-value reduction.

## Geometry and truncation

Write $`\theta=\pi c/n`$ and $`b_0=.0819`$. The [real-axis geometry in Section 3](REGIME2_DERIVATIONS.md) applies with $`q=1`$ in the definition of the log modulus, using only $`j\gt c`$ and the initial Regime 2 angle bound. Here $`A=\pi(c+j)/n\le 2b_0\kappa`$ since $`\sin(2b_0\kappa)\gt\kappa/(2\pi)`$ on $`0\lt\kappa\le2.5`$ by monotonicity of sinc. Thus $`\theta\le t_0=b_0\kappa`$. For an upper cap on $`\kappa`$ use its endpoint in $`t_0`$. Define

```math
Q(x)=\frac{|1-s_j e^{2\pi ix/n}|^2}{(r_3/r_1)^2}-1,
\qquad
Q_0=\frac\kappa\pi\tan(t_0/2),\qquad
C_i=\frac{-\log(1-Q_0)}{Q_0}\frac{\tan(t_0/2)}{t_0/2},\qquad
C_o=\frac{t_0}{\sin t_0}.
```

Then $`1\le v_-/u_-\le C_i`$. Indeed the product of sinc factors in the formula for $`|Q|`$ divided by $`\mathop{\mathrm{sinc}}\theta`$ has minimum 1 at $`x=c/2`$ and maximum $`\tan(\theta/2)/(\theta/2)`$ at zero by concavity of log sinc. Also $`-Q(0)\le Q_0`$.

On the active outer interval $`c/2\le x_+\le L`$ with $`Q(L)=.20`$, we have

```math
a_o=\max(.857,1-E_o)\le v_+/u_+\le C_o,\qquad
E_o=\frac{C_o u_+}{n}+\frac{\theta^2}6\big((1+y)^2+y^2\big).
```

Here $`\log(1+Q)/Q\ge1-Q/2`$, $`Q\le2C_o u_+/n`$ and $`\mathop{\mathrm{sinc}}z\ge1-z^2/6`$. The fixed lower bound follows as in Section 3 using $`L\lt.10n`$, $`K\ge2\cos\theta`$ for $`K=r_1r_2/r_3^2`$, and $`t_0\le.0819\cdot2.5`$. For the modulus error use $`\epsilon_i=C_i-1`$ and either $`\max(1-a_o,C_o-1)`$ or the larger $`\epsilon_o=\max(E_o,C_o-1)`$. The identity

```math
E_o\le\frac{b_0^2\kappa^2}6+
\left(\frac{b_0 C_o}{\pi}+\frac{b_0^2}3\right)\frac{\kappa u_+}c
```

uses $`1/n\le b_0\kappa/(\pi c)`$.

**Missing and discarded points.** For all outer $`x_+\gt L`$ replace the exact factors by a pair with $`v_+=u_+`$. Keep $`\delta_+=\varphi(x_+)`$ if $`m\lt c/2`$, so that $`x_+\lt c`$ and the four-factor comparison still applies. Otherwise set $`\delta_+=0`$. These replacements extend to infinity. They satisfy the same exponent bounds. We pay for the full omitted exact phase and the added phase by absolute values.

In fact $`|\Im\log(1-r e^{i\omega})|\le r/(1-r^2)`$ follows by integrating the radial derivative. On the omitted exact points $`r\le1.20^{-n/2}`$. At $`x=L`$ the Gaussian exponent $`u(x)=(\kappa/c)(x^2-c^2/4)`$ is at least $`.10n/C_o\ge.099n`$ by the upper bound on $`Q`$. Also $`n\kappa/c\ge4\pi^2\mathop{\mathrm{sinc}}^2(2b_0\cdot2.5)\gt36`$. Hence $`u'(x)\ge2\sqrt{.099n\kappa/c}\gt3`$ for every $`x\ge L`$. On both sides together the sum of the added radii is at most $`2e^{-.099n}/(1-e^{-3})\le n\cdot1.20^{-n/2}`$. The total charge, including the possible singleton at $`n/2`$, is therefore at most

```math
\frac{2\cdot132\cdot1.20^{-66}}{1-1.20^{-132}}=\texttt{S\_dead\_fn}
```

with upward enclosure in the program.

## Displacements and the direct finite sum

Set $`R_0=1+1/(2\cos t_0)`$ and

```math
A_o=\frac{2R_0}{\pi\mathop{\mathrm{sinc}}^2 t_0},\quad
A_i=\frac{A_o}{\cos^3(2t_0)},\quad C_p=A_i/12,\quad
C=\frac1{\mathop{\mathrm{sinc}}(t_0/2)\cos^2(2t_0)}.
```

The phase differentiation in Section 3 gives $`|\varphi''(x)|\le A_i\kappa^2 x/c^2`$ on $`0\le x\le c/2`$ and the same bound with $`A_o`$ on the outer interval. The comparison parabola for the inner phase and integration outside give

```math
\begin{aligned}
|\delta_-|&\le\min\left(C_p\kappa^2m,
  \frac{A_i\kappa^2}{6c^2}(c/2-m)m(c-m)\right),
\\ |\delta_+|&\le C_p\kappa^2 m+
\frac{A_o\kappa^2}{c^2}\left(\frac{cm^2}4+\frac{m^3}6\right),
\\ |\delta_++\delta_-|&\le \frac{A_i\kappa^2m^2}{2c}\qquad (m\lt c/2).
\end{aligned}
```

For the last bound integrate $`\varphi''(c/2-z)+\varphi''(c/2+z)`$ against $`m-z`$ on $`[0,m]`$ and use $`A_o\le A_i`$.

The log modulus has derivative $`-\kappa`$ at $`c/2`$ and second derivative bounded in modulus by $`2C\kappa/c`$. Taylor's formula therefore gives

```math
|v_+-v_-|\le2C\kappa m^2/c,\qquad
|r_+-r_-|\le\max(r_+,r_-)\left(1-e^{-2C\kappa m^2/c}\right).
```

The first bound remains true for the replacement $`v_+=u_+`$ since $`|u_+-\kappa m|=\kappa m^2/c`$ and $`C\ge1`$. In `r_diff_ub` the code takes the smaller of the second bound and the distance bound from opposite interval endpoints.

For $`2\le c\le19`$ take $`\kappa\ge.88/c^2`$. For $`20\le c\le39`$ and $`T\ge7`$ take $`\kappa\ge7/c`$. The upper cap is $`\min(2.5,\sqrt{42/c})`$. On each geometric bin `_cert_discrete_c_bin` uses the formulas above directly. In particular the radius variation for the modulus comparison is at most $`e^{-a u_{\min}}\epsilon u_{\max}`$. The midpoint has half the paired radial cost.

For outer points alone stop once $`U=\kappa_{\min}m(1+m/c)\gt16`$. Write $`a=.857`$ and $`s=\kappa_{\min}(1+2m/c)`$. At the subsequent displacement $`m+l`$ the exponent $`u_+`$ is at least $`U+sl`$. Both $`e^{-a u}`$ and $`u e^{-a u}`$ decrease here, $`\epsilon_o`$ can be replaced by $`.15`$ using $`.857\le v_+/u_+\le1.008`$, and $`1/\sinh(a u)\le4e^{-a u}`$. Since $`m\ge2`$ and $`s/U\le2/m\le1`$, the phase and modulus tails are respectively bounded by

```math
\frac{4\pi e^{-a U}}{1-e^{-a s}},\qquad
\frac{4\cdot.15\,U e^{-a U}}{(1-e^{-a s})^2}.
```

The code may increase the numerator $`U`$ in the second expression to the upper bin endpoint.

## Lattice sums in the remaining ranges

For a nonnegative step function on consecutive intervals of lengths $`l_j`$ with heights $`b_j`$ and $`b_0=0`$ just before the first interval, its sum on any lattice of spacing $`s`$ is at most

```math
s^{-1}\sum_j b_j l_j+\sum_j\max(0,b_j-b_{j-1}).
```

Indeed at a fixed level each component of the superlevel set has point count at most its length divided by $`s`$ plus one. Integrate over the level. Use half-open intervals with the final endpoint assigned if needed. The function `step_variation` uses all upward changes in the actual upper heights. For a continuous unimodal bound the same argument uses its supremum. For a decreasing bound on a ray this is its initial value.

At fixed $`T\in[T_a,T_b]\subset[.05,50]`$ take $`c_0\ge20`$, or $`c_0\ge40`$ for $`T_a\ge7`$, raised further to $`\lfloor T_a^2/42\rfloor+1`$ if larger. The inequalities $`c\kappa^2\lt42`$ and $`T\le T_b`$ imply $`c\ge c_0`$ in this remaining range and $`\kappa\le K(c)=\min(\sqrt{42/c},T_b/c)`$. Use $`K(c_0)`$ for geometry. The quantities $`c\epsilon_i`$ and $`c\epsilon_o`$ with the larger unclamped error are bounded by their formulas at $`c_0`$, using $`K(c_0)`$, $`1/n\le b_0 K(c_0)/(\pi c_0)`$ and fixed upper endpoints of $`y`$ and $`u_+`$. Indeed $`cK(c)^2`$ and $`K(c)`$ decrease weakly. Also $`(C_i-1)/\kappa^2`$ and $`(C_o-1)/\kappa^2`$ are nondecreasing. This follows from nonnegative power series, since $`\tan z`$ has positive odd coefficients by its differential equation, $`\sec z`$ has positive even coefficients, and $`z/\sin z=\prod_{j\ge1}\sec(z/2^j)`$ by repeated doubling. The series for $`-\log(1-z)/z`$ also has positive coefficients.

The step $`1/c`$ in $`y`$ requires upper bounds on $`cP`$ and $`cM`$ before taking integrals. On the first of 160 cells in $`0\le y\le1/2`$ use the reciprocal estimate for the coth difference and $`\sinh v\ge v`$ to obtain

```math
cP\le\frac{A_i T y}{2a_o}+
\frac{4 C C_p T y}{a_o(1-y^2)},\qquad
cM\le c\epsilon/a .
```

The code uses larger positive factors for the modulus bound. Elsewhere use the two-radius estimate directly. For $`y\ge1/2`$ only the outer phase is left, with

```math
c|\delta_+|\le T_b^2\left(C_p y+A_o(y^2/4+y^3/6)\right).
```

This bound retains the factor $`c`$ from the lattice. The program uses the upper endpoints on each of the outer cells until $`U=T_a y(1+y)\gt32`$, and checks that such a cell is reached. Each integral uses the lengths in $`y`$ and each upward-change sum is divided by $`c_0`$.

For the remaining ray put $`a=.857`$ and $`U_0=T_a y_0(1+y_0)`$ at its beginning. Use $`1/\sinh(a U)\le 2e^{-a U}/(1-e^{-2a U_0})`$ and

```math
\begin{aligned}
c|\delta_+|&\le (2C_p+A_o)(T_b/T_a)^2 U^2,
\\ c\,\epsilon_o u_+&\le A_* U^2+B_* U,
\\ A_*&=c_0\left(\frac{b_0 K(c_0) C_o}{\pi c_0}
                    +\frac{2t_0^2}{3T_a}\right)(T_b/T_a)^2,\qquad
B_*=c_0(C_o-1)T_b/T_a .
\end{aligned}
```

These follow from $`y\ge1/2`$, $`1+2y+2y^2\le4y(1+y)`$ and the formula for $`E_o`$. Both polynomial-exponential bounds decrease. Integrate in $`U`$ dividing by $`T_a(1+2y_0)`$, then add the first height divided by $`c_0`$ as in `P_tail`, `A_tail` and `B_tail`.

## Tail with $`0\lt T\le.05`$

Take $`c_0=20`$, $`T_0=.05`$ and $`\kappa_0=T_0/c_0`$. Use these upper caps in the geometry. For $`u=u_+`$, put

```math
E_0=b_0^2\kappa_0/3,\qquad
E_1=(b_0 C_o/\pi+b_0^2/3)/c_0,\qquad
a_s=1-\kappa_0(E_0+12 E_1)\gt.999 .
```

Then $`|v_+-u|\le\kappa(E_0 u+E_1 u^2)`$ by the formula for $`E_o`$ and the monotonicity of $`(C_o-1)/\kappa`$. Up to $`u=12`$ use $`v_+\ge a_s u`$ and beyond it $`v_+\ge.857u`$. The paired region has $`u_+\le.75T`$. Bound its sum using at most $`c/2`$ terms, the first-cell bound for $`cP`$ above at $`y=1/2`$, and $`M\le\epsilon/a`$. For this last bound $`c\epsilon_i\le c_0(C_i-1)`$ and $`c\epsilon_o\le c_0(1-a_s)`$ since $`c\kappa\le T_0`$. The midpoint costs at most $`C_i-1`$.

For the outer region $`y\ge1/2`$, $`u=Ty(1+y)`$ and $`du/dm=\kappa(1+2y)`$. The polynomial phase bound gives

```math
|\delta_+|\le\kappa\left(C_p Ty+\frac{A_o}{12}u(1+2y)\right),
\qquad \kappa(1+2y)\le\kappa_0+2\sqrt{\kappa_0/c_0}\sqrt u .
```

Indeed $`3y^2+2y^3\le y(1+y)(1+2y)`$. The term $`y/\sinh(a u)`$ decreases since $`y/u`$ and $`u/\sinh(a u)`$ both decrease. The terms $`u^j/\sinh(a u)`$ for $`j\ge1`$ are log-concave in $`u`$, as is $`u(1+2y)/\sinh(a u)`$ since $`1+2y=\sqrt{1+4u/T}`$. Thus each term has the integral plus supremum bound on the $`m`$ lattice.

On the first part use $`a=a_s`$ and extend the positive bounds if convenient. In the integral the factor $`\kappa(1+2y)`$ cancels exactly for the second phase term. For the first use $`y/(1+2y)\le1/2`$ and

```math
\int_{.75T}^\infty\frac{du}{\sinh(a u)}
=\frac1a\log\coth(.375aT)\le\frac1a\log\frac4{aT}.
```

Here $`\coth x\le1+1/x`$ and $`T\log(4/(aT))`$ increases in this range. For the modulus integral discard $`1/(1+2y)\le1`$. The remaining integrals use

```math
\int_0^\infty\frac{u\,du}{\sinh(a u)}=\frac{\pi^2}{4a^2},
\qquad
\int_0^\infty\frac{u^2\,du}{\sinh(a u)}=\frac{7\zeta(3)}{2a^3}
```

by summing odd exponentials. For the three suprema of $`u^j/\sinh(a u)`$, use $`1/a`$ for $`j=1`$, and the checked 0.01-wide rectangles in `M_3half_iv` and `M_2_iv` divided by $`a^j`$ for $`j=3/2,2`$. Below $`.5`$ in the scaled coordinate use $`\sinh z\ge z`$. Beyond 6 and 8 respectively the bounds decrease by logarithmic differentiation.

For $`u\ge12`$ repeat the same integral and supremum bounds with $`a=.857`$ and $`1/\sinh(a u)\le 2e^{-a u}/(1-e^{-24a})`$. The polynomial-exponential factors are decreasing, so the peak terms use $`u=12`$. For a ray starting at $`U`$ define

```math
J_0=1/a,\qquad J_j=(U^j+jJ_{j-1})/a.
```

Then $`\int_U^\infty u^j e^{-a u}\,du=e^{-aU}J_j`$ by integration by parts. This gives `out_ph_s` and `out_md_s`.

## Tail with $`T\ge50`$

Here $`c\ge60`$ and $`\kappa\le\kappa_L=42/50`$. Use $`w=\kappa m`$, with lattice spacing $`\kappa`$. For $`0\le w\le15`$ we have $`y=w/T\le.30`$, so only paired points occur. Use $`u_\pm=w(1\pm w/T)`$. The 300 cells give upper bounds for $`P/\kappa`$ and $`M/\kappa`$ by the same formulas, with $`|\delta_-|/\kappa\le C_p w`$ and $`|\delta_++\delta_-|/\kappa\le A_i w^2/(2T)`$. For the first cell this is the displayed bound on $`cP`$ divided by $`T`$, and $`M/\kappa\le\epsilon/(a\kappa)`$. For each sum take the integral of the cell heights and add $`\kappa_L`$ times the sum of their upward jumps. Use the same upper endpoints in both terms. The program applies the multiplier after computing the variation because rounding individual scaled heights upward can decrease a jump.

For $`w\ge15`$ and $`y\lt1/2`$ the inner and outer radii are at most $`e^{-w/2}`$ and $`e^{-.857w}`$ respectively. The paired phase is bounded by

```math
\frac{2\kappa e^{-w/2}}{(1-e^{-15/2})^2}
\left(C_p w+\frac{A_i w^2}{2\cdot50}\right).
```

The same prefactor times $`((C_i-1)/\kappa_L)w`$ bounds the inner modulus error, with $`C_i`$ evaluated at the cap. This uses monotonicity of the error divided by $`\kappa`$ and $`u_-\le w`$. The midpoint uses $`u_-=T/4\ge12.5`$.

For the outer phase alone use the polynomial with its full scale,

```math
|\delta_+|\le\kappa\left(C_p w+
A_o\left(\frac{w^2}{4\cdot50}+\frac{w^3}{6\cdot50^2}\right)\right).
```

For the outer modulus at all remaining points, $`|v_+-u_+|/\kappa\le C_0u_++C_1u_+^2`$ where

```math
C_0=\max\left((C_o-1)/\kappa_L,b_0^2\kappa_L/3\right),
\qquad C_1=\frac{b_0 C_o}{60\pi}+\frac{2 b_0^2\kappa_L}{3\cdot50}.
```

Indeed $`1/c\le1/60`$ and $`1/c=\kappa/T\le\kappa_L/50`$ in the two terms of the earlier coefficient of $`u_+/c`$. With $`a=.857`$ use $`u_+\ge w`$ and monotonicity of $`u^j e^{-a u}`$ for $`u\ge15`$ and $`j\le3`$. Integrate the resulting envelopes from 15 with the $`J_j`$ recurrence and include their values at 15 multiplied by $`\kappa_L`$. This proves the tail bounds with the lattice scale retained. Add the dead contribution once in each branch, then take the maximum of the four results in `S_mspace_global`.
