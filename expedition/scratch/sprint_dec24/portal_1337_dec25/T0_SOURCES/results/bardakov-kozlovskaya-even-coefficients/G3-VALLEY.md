# Axial saddle and post-hit drop for G3-C and small radii in G3-D

OpenAI Codex prepared this repair of Atharvsinh Jadav’s argument for [PR #1105](https://github.com/1337isnot1337/solved-conjectures/pull/1105). Use the [finite sector potential](G3-SECTORS.md). This proves the estimates used in `valley_coefficients`, `v0_valley_drop_floor_iv`, and the harmonic tails, including the formula for the initial derivative in `cauchy_horiz_saddle_iv`. The pre-hit curvature and the bounds on the discrete pole factors are separate estimates.

## Geometry and inverse

Here $`r=r_0,\ p=p_0,\ \sigma=D=rj-cp=\pm1,\ d=c/r,\ \tau=cr\kappa`$. Write $`\alpha=\pi c/n,\ \beta=\pi j/n,\ A=\alpha+\beta,\ s=\sin\beta/\sin A,\ L=n/(2c)`$ and

```math
\zeta(x)=rn\log\frac{\rho}{1-se^{2i\alpha x}}+i\pi D-2\pi i pcx,\qquad
\ell(v)=\Re\zeta(0)-\Re\zeta(v),\qquad z(x)=e^{\ell+\zeta(x)-\Re\zeta(0)+i\theta}.
```

Take $`0\lt v\le U,\ \ell=\ell(v),\ \log\Lambda=\ell-\Re\zeta(0)`$. For $`V(\ell,\theta)=\Re\Psi`$ we have, off the hit angles,

```math
g(\ell,\theta)=\partial_\ell V=-1+\Re\int_{-L}^L\frac{z}{1+z}\,dx,\qquad g_1(\ell)=g(\ell,0).
```

The integrand of the real log potential is $`\log|1+z|`$ on both sides of the cuts. Thus the moving cuts contribute no boundary terms. At the peak the potential is locally the real part of a holomorphic function of $`\ell+i\theta`$, so $`g_1'(\ell)=-V_{\theta\theta}(\ell,0)`$.

All calls here have $`d\ge d_-\ge36,\ 0\lt\tau\le t_b\lt3,\ c\ge36,\ n\ge1000`$. Write $`T_-,T_+,R`$ for `te_lo`, `te_hi`, `r_re0`, and $`C,\Delta`$ for `C_D0`, `Del0`. By the real derivative bounds of `G3-NEAR-POLES.md`,

```math
0\le\delta_0=cr\left(\frac{s}{1-s}-\frac jc\right)
\le Ccr\kappa^2\le\Delta,\qquad
R\tau v^2\le\ell(v)\le T_+\tau v^2\le\ell_*=T_+t_b U^2.
```

Indeed $`\ell'(v)/(2\tau v)=a(0)\mathop{\mathrm{sinc}}(2\alpha v)/(1+T(v))`$, with $`T(v)=4s\sin^2(\alpha v)/(1-s)^2`$ and $`a(0)=(\alpha/2)\cot(\alpha/2)\sec^2(\beta+\alpha/2)\in[T_-,T_+]`$. For $`v\le.52`$, $`T(v)\le2a(0)\kappa\alpha v^2/\pi\le\gamma v^2`$ with $`\gamma=`$ `gam`, by $`\alpha/\kappa\le1/(4\pi S^2)`$. Here $`S`$ is the lower sinc bound of the geometry routine, and the last bound follows from $`\sin\beta\sin A\ge2S^2\alpha^2`$.

Move the integration line to $`x+i\sigma h`$, with $`h\ge0`$. Put

```math
\begin{aligned}
w_h&=s e^{-2\sigma\alpha h}, & F(h)&=\Re\zeta(0)-\Re\zeta(i\sigma h),
\\ b(h)&=\sigma c\left(\frac{r w_h}{1-w_h}-p\right),
& a(h)&=\frac{2\pi\alpha w_h}{\kappa(1-w_h)^2}.
\end{aligned}
```

Then $`F'=2\pi b,\ F''=-2\tau a,\ b(0)=1+\sigma\delta_0`$. The first stationary point $`h_s`$ has $`w_{h_s}=p/(p+r)`$. Since $`r(j-c)\ge1`$, we have $`p\ge r`$. The whole path stays in $`[1/2,1)`$ in the $`w`$ coordinate and meets no logarithmic singularity. With

```math
\omega=\frac{1+\Delta}{2d_-},\qquad
a_-=T_-\frac{1-\omega}{(1+\omega)^2},\qquad
a_+=T_+\frac{1+\omega}{(1-\omega)^2},
```

we have $`a_-\le a(h)\le a_+`$. In fact $`w_h/(1-w_h)`$ varies by at most $`(1+\Delta)/(cr)\le2\omega`$ and stays at least one. The ratios of its values at any two points, and of those values plus one, are at most $`1+2\omega`$ and $`1+\omega`$ respectively. Their product bounds the ratio of the two curvatures.

Integrating $`d b^2/dF=-\tau a/\pi^2`$ gives

```math
\frac{\pi^2(1-\Delta)^2}{a_+\tau}\le E_s=F(h_s)
\le\frac{\pi^2(1+\Delta)^2}{a_-\tau}.
```

The code checks $`\ell_*\lt1`$ and $`\ell_*\lt E_-=\pi^2(1-\Delta)^2/(a_+t_b)`$. There is a unique ascending inverse $`F(h_\ell)=\ell`$ on $`(0,h_s)`$. It satisfies

```math
b_\ell=b(h_\ell)\ge b_*=\sqrt{(1-\Delta)^2-a_+t_b\ell_*/\pi^2}\gt0.
```

## Shift, residue and Fourier series

For $`0\le h\lt h_\ell`$, $`f(x,h)=\log|z(x+i\sigma h)|`$ decreases strictly on $`0\lt x\lt L`$. It starts positive and ends negative since $`(1+w_h)/(1-w_h)\ge3`$. The two level points are $`\pm x(h)`$ with $`x(0)=v`$, coalescing at zero for $`h=h_\ell`$. Above this height the level is empty up to $`h_s`$. Along the positive branch,

```math
\Phi(h)=\sigma(\Im\zeta(x(h)+i\sigma h)-\pi D),\qquad
\Phi'(h)=\frac{f_x^2+f_h^2}{f_x}\lt0.
```

The derivative follows from the Cauchy-Riemann equations. The negative branch has the opposite phase. Thus $`\Phi`$ decreases from $`q(v)=\sigma(\Im\zeta(v)-\pi D)`$ to zero. The drift checks $`\Delta_U\lt1,\ 2U(1+\Delta_U)\lt1`$ in `valley_coefficients` imply that $`q(v)`$ increases and lies in $`(0,\pi)`$. Here $`\Delta_U=\max(1,K U^2-1)\Delta`$ as in `G3-NEAR-POLES.md`. The same argument applies when bracketing at $`v\le.48`$, since there $`\Delta\le.0065\,t_b^2/d_-\lt.002,\ K\le12.2,\ T_+\le1.006`$ imply both drift inequalities and $`\ell_*\lt\min(1,E_-)`$.

For $`q(v)\lt\theta\le\pi`$ the shift crosses no pole. For $`\theta=0`$ it crosses exactly the axial pole $`i\sigma h_\ell`$. Its contribution to the original integral is $`2\pi i\sigma/\zeta'(i\sigma h_\ell)=1/b_\ell`$. The vertical sides cancel by $`2L`$-periodicity. These statements hold for all $`0\lt\ell'\le\ell`$ since $`q`$ is increasing.

For $`m\ge1`$ define

```math
I_m=\int_{-L}^{L}\exp(m[\zeta(x+i\sigma h_s)-\zeta(0)])\,dx
=\frac nc(1-s)^{nrm}s^{npm}\binom{nrm+npm-1}{npm}\gt0 .
```

For the equality, shift the analytic integrand back to the real axis and use the coefficient of $`e^{2i\alpha npm x}`$ in the binomial series. Since $`D`$ is odd, expansion of $`z/(1+z)`$ on the shifted line, where $`|z|\le e^{\ell_*-E_-}\lt1`$, yields

```math
g_1(\ell)=-1+\frac1{b_\ell}-\sum_{m\ge1}e^{m\ell}I_m,\qquad
g(\ell,\theta)=-1-\sum_{m\ge1}e^{m\ell}I_m\cos(m\theta).
```

In particular $`g_1(0+)=-\sigma\delta_0/(1+\sigma\delta_0)-\sum_m I_m`$, including the positive residue correction for $`D=-1`$.

For $`\ell\lt0`$ the original logarithm expands on the real axis and gives $`V(\ell,0)-V(\ell,\theta)=-\sum_m (1-\cos m\theta)e^{m\ell}I_m/m`$. Continue to zero and then integrate the two displayed derivative formulas, using $`d\ell=2\pi b_\ell\,dh_\ell`$. This proves the exact post-hit identity

```math
V(\ell,0)-V(\ell,\theta)=2\pi h_\ell-
\sum_{m\ge1}\frac{1-\cos(m\theta)}m e^{m\ell}I_m,\qquad q(v)\le\theta\le\pi.
```

Continuity at zero and at a hit follows by factoring the simple zero locally. The only singular part is an integral of $`\log|x-x_0|`$, continuous as the complex root $`x_0`$ approaches the real interval. Symmetry handles negative angles.

## Initial derivative and fixed trials

On the saddle line the modulus of the integrand for $`I_m`$ equals $`e^{-mE_s}(1+T_s(x))^{-nrm/2}`$, with $`T_s`$ obtained from $`T`$ by replacing $`s`$ by $`w_{h_s}`$. Where $`T_s\le.05`$, $`|\alpha x|\le.08`$ since $`w_{h_s}\ge1/2`$. The second factor is at most $`e^{-m c_s\tau x^2}`$ with $`c_s=a_-\mathop{\mathrm{sinc}}(.16)/1.05`$, using $`\log(1+T_s)\ge T_s/1.05`$. Elsewhere its integral is at most $`F_{\rm far}/c`$, where $`F_{\rm far}=N(1.05)^{-N/2}`$ for any certified $`1000\le N\le n`$, by monotonicity. The lower bound `n_min` follows from $`n=2\pi^2 j(c+j)\mathop{\mathrm{sinc}}\beta\mathop{\mathrm{sinc}}A/(c\kappa\mathop{\mathrm{sinc}}\alpha)`$ and $`j(c+j)/c\ge23`$. In particular

```math
I_m\le e^{-mE_s}\left(\sqrt{\frac{\pi}{m c_s\tau}}+\frac{F_{\rm far}}c\right).
```

For the lower estimate on $`I_1`$ put $`t=\sqrt\tau x`$. The interval $`|t|\le2`$ lies in the integration range since $`\alpha\le\kappa/(4\pi S^2),\ \kappa\le\tau/d`$, with $`S`$ as above. The modulus divided by $`e^{-E_s}`$ is at least $`e^{-a_+t^2}`$ by $`\log(1+T_s)\le T_s`$. The phase has zero derivative at zero. Using the formula for $`\delta_2`$ at $`w_{h_s}`$ bounds its derivative by $`4\tau a_+\alpha x^2/(1-w_{h_s})`$. Hence its absolute value is at most

```math
\frac43 a_+\frac{\kappa/\sqrt\tau}{2\pi S\cos A\,(1-\omega)}|t|^3 .
```

Indeed $`\alpha/(1-s)\le\kappa/(2\pi S\cos A)`$ and $`(1-s)/(1-w_{h_s})\le1+\omega`$. Case C uses $`\kappa/\sqrt\tau\le t_b^{5/2}/40`$, and D uses $`t_b/(d_-\sqrt{t_a})`$ for $`0\lt t_a\le\tau`$. The 40 right-endpoint rectangles times the cosine lower bound, less the Gaussian tail $`e^{-4c_s}/(2c_s)`$ and $`F_{\rm far}`$, divided by $`\sqrt\pi`$, give the lower bound $`C_1`$ (`c_I1_lo`) for $`I_1/(e^{-E_s}\sqrt{\pi/\tau})`$. The far term absorbs $`\sqrt\tau/c`$. Dividing the geometric bound for $`m\ge2`$ by this lower bound on $`I_1`$ gives `rho_I`, since $`\sqrt\tau/(c\sqrt\pi\,C_1)\lt1`$ by $`C_1\gt.70`$. This justifies the initial derivative enclosures in both routines.

For a **fixed** trial $`v\ge v_-`$ we use no sign condition on $`g_1`$. Since $`2\pi h_\ell\ge\ell/(1+\Delta)`$, with $`Q=e^{\ell_*-E_-}`$ the drop is at least

```math
\frac{R t_a v_-^2}{1+\Delta}
-2\left(\sqrt{\frac{\pi}{c_s t_a}}+F_{\rm far}\right)\frac Q{1-Q}.
```

The routine uses this estimate only when positive. A bin straddling the hit takes the smaller of the post-hit bound and the pre-hit quadratic bound.

## Exact saddle and clipped harmonic radii

For $`g_1(\ell)\ge0`$, positivity of $`I_m`$ yields $`\sum_m e^{m\ell} I_m/m\le 1/b_\ell-1`$. By the inverse estimate,

```math
\frac1{b_\ell}-1\le\frac{\delta_0}{b_*}+
\frac{a_+t_b\ell}{\pi^2 b_*(1-\Delta+b_*)}.
```

Indeed $`b(0)-b_\ell=(b(0)^2-b_\ell^2)/(b(0)+b_\ell)`$. The resulting drop is at least

```math
B\ell-\frac{2\delta_0}{b_*},\qquad
B=\frac1{1+\Delta}-\frac{2a_+t_b}{\pi^2 b_*(1-\Delta+b_*)}\gt0 .
```

For a D box certified to contain an exact saddle we can therefore also use $`BRt_av_-^2-2\Delta/b_*`$. For the C and D harmonic tails set $`v_f=\min(U,c_u/(d\tau^3)^{1/4})`$. Use $`v_f`$ if $`g_1(\ell(v_f))\ge0`$. Otherwise the positive derivative at $`U`$ from the harmonicity bound gives a zero between $`v_f`$ and $`U`$. Both choices give $`g_1\ge0`$ and $`v\ge v_f`$.

Because $`\delta_0\le C\tau^2/d`$, the drop divided by $`\tau v^2`$ is at least $`BR-2Ct_b^2/(b_*M)`$, with

```math
d\tau v^2\ge\min\left(d\tau U^2,\frac{c_u^2\sqrt{d\tau^2}}{\tau^{3/2}}\right)\ge M.
```

Case C uses $`d\tau\ge40/t_b,\ d\tau^2\ge40`$. Case D uses $`d\tau\ge d_-t_a,\ d\tau^2\ge d_-t_a^2`$. In either case the two alternatives in the minimum persist after rescaling. For $`X=d\tau/(2\pi^2)`$ the lower exponent is the **minimum** of the linear and square-root lower bounds. The scaled tails $`\sqrt X e^{-aX}`$ and $`\sqrt X e^{-b\sqrt X}`$ both decrease once both exponents exceed one.
