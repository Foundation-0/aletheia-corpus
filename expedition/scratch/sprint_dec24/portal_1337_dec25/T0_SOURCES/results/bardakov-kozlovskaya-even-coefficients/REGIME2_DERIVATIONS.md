# Self-Contained Analytic Derivations for Regime 2 ($`\kappa < 2.5`$, $`n \ge 132`$)

These notes accompany the proof in Sections 5 and 6 of [PROOF.md](PROOF.md). The interval scripts check inequalities on boxes. The [review record](REVIEW.md) covers the analytic reductions from the theorem to those boxes. The links below identify the new arguments for the two signs of the Fourier mode and the finite sector phase.

Throughout this document, fix even $`n = 2m \ge 132`$, an interior slice $`2 \le c \le \lfloor (n - 3)/3 \rfloor`$, a strictly interior sample index $`j \in \mathcal{J}_{n,c} = \{c + 1, \dots, m - \lceil c/2 \rceil - \mathbf{1}_{c \text{ even}}\}`$, and

```math
\theta_c := \frac{c\pi}{n}, \quad \psi_j := \frac{j\pi}{n}, \quad \alpha_1 := \frac{(j+c)\pi}{n}, \quad r_1 := \sin\alpha_1, \quad r_2 := \sin\psi_j, \quad r_3 := \sin\theta_c,
```

```math
s_j := \frac{r_2}{r_1} \in (0, 1), \quad R_y := s_j^n, \quad R_z := \left(\frac{r_3}{r_1}\right)^n, \quad \kappa := 2\pi\frac{r_1 r_2}{r_3} < 2.5.
```

Set $`d := \gcd(c, j) \ge 1`$, $`q := c/d \ge 1`$, $`X := q^2 \kappa`$, and denote the unperturbed Theorem 4.2 integrand by

```math
F_{\mathrm{pure}}(w) := B^{\mathrm{pure}}(w)\, F_3^{\mathrm{pure}}(w), \qquad B^{\mathrm{pure}}(w) := 2 - Z - Z^{-1}, \qquad Z := (-1)^j w^{-1},
```

```math
F_3^{\mathrm{pure}}(w) := \prod_{\mathrm{small}}(1 - u_k Z)\prod_{\mathrm{large}}(1 - u_k^{-1} Z^{-1}), \qquad u_k := (-1)^j R_z^{-1}(1 - s_j e^{i\eta_k})^n, \qquad a_k := u_k^{-1}.
```

---

## 1. R2.1 and sub-regime 2A

The bounds in this section correspond to [`certify_R2_1_and_2A_iv.py`](analyst/certify_R2_1_and_2A_iv.py). Write $`a=\theta_c,\ b=\psi_j,\ s=s_j,\ A=0.409284,\ S=\mathop{\mathrm{sinc}} A,\ \mathop{\mathrm{sinc}} x=\sin(x)/x`$. Use $`N=132`$, $`T=R_z/R_y`$ and $`Q=T^{1-1/N}`$.

### 1.1 Angles and decay

By Lemma 4.1, $`0<a<b<\pi/2`$ and $`a+b<2\pi/3`$. If $`a+b\ge\pi/2`$, then $`\kappa>2\pi\sin(a+b)\ge\pi\sqrt3`$. Thus $`a+b<\pi/2`$ here and $`\sin(a+b)<2.5/(2\pi)<\sin A`$ gives $`2a<a+b<A`$. Set $`X_0=(A/2)\cot(A/2)`$. The sine addition formula and the midpoint inequality of Lemma 4.1 give

```math
R_z\le(2\cos(A/2))^{-n},\qquad R_y\le e^{-2\pi\cot A},\qquad
T\le e^{-(j-c)\pi\cot((a+b)/2)} .
```

Since $`x\cot x`$ decreases and $`a+b\le\kappa/(2\pi S)`$,

```math
\pi\cot((a+b)/2)\ge\frac{2\pi X_0}{a+b}\ge \frac{C_{\exp}}{\kappa},
\qquad C_{\exp}=4\pi^2 S X_0 .
```

For $`b\le2a`$, $`T/a\le a^{-1} e^{-2\pi X_0/(3a)}`$, increasing up to $`A/2`$. For $`b>2a`$, $`T/a\le n(2\cos(A/2))^{-n}/(2\pi)`$, decreasing for $`n\ge N`$.

If $`c\kappa^2\le C_1`$, use $`\kappa\ge2\pi^2 S^2 j(j+c)/(cn)`$ and $`2j^2-c(j+c)=(2j+c)(j-c)>0`$. Then

```math
C_1\ge\frac{4\pi^4 S^4}{n^2}\frac{j^2(j+c)^2}{c}
>\frac{2\pi^4 S^4}{n^2}(j+c)^3,\qquad
\frac{a+b}{2}\le\frac{\pi K}{2} n^{-1/3},\qquad
K=\left(\frac{C_1}{2\pi^4 S^4}\right)^{1/3}.
```

It follows that $`T\le e^{-c_{\rm se} n^{1/3}}`$ with $`c_{\rm se}=2X_0/K`$. For $`C_1=42`$ this gives $`c_{\rm se}\ge3.16793`$. The function $`n^p e^{-h n^{1/3}}`$ decreases when $`h n^{1/3}>3p`$. Below we also use this argument with a smaller angle bound and $`C_1=0.405`$.

### 1.2 Pointwise cubic perturbation

Denote the three displayed upper bounds on $`R_z,R_y,T`$ in Section 1.1 by $`R_{z,*},R_{y,*},T_*`$, evaluated at $`N`$ and with $`j-c=1,\ a+b=A`$ for $`T_*`$. Also put $`Q_*=T_*^{1-1/N}`$. For $`|w|\le1`$ Lemma 4.2 isolates the roots with $`\rho_x=10^{-40}`$ and $`u_y=1.001T`$. The script checks the second inequality at $`T_*`$ since its left side divided by $`T`$ decreases in $`T`$. For the actual errors, division of the cubic equation by the two factors away from zero gives

```math
|\delta_x|\le\frac{R_y R_z}{(1-\rho_x)(1-R_{y,*}-\rho_x)}
\le1.001R_y R_z\le 3\cdot10^{-13}T,\qquad
|\tilde\delta_y|\le\frac{T}{(1-u_y)(1-R_{y,*}-u_y R_{y,*})}\le1.0001 T .
```

In fact we may shrink the radii in Lemma 4.2 to $`\rho'_x=1.001R_y R_z`$ and $`u'_y=1.0001T`$. The lower bounds on the two remaining factors in each denominator only improve, and the coefficient comparisons in the script are strict. Use these radii when applying Lemmas 4.2–4.5 pointwise. They imply $`|\delta_y|,|\delta_z|,-\log(1-|\delta_y|)\le1.0002T`$ by the definitions in Theorem 4.2, and the same bounds hold for $`\bar\delta_y,\bar\delta_z,L_{\rm dy}`$ of Lemma 4.2. Throughout, quotients $`f(x)/x`$ for power series with nonnegative coefficients and zero constant term are increasing. In particular all the bounds on these quotients use the **upper** endpoint only after extracting the pointwise factor $`T`$.

For $`F_1`$ we can use $`2nR_y R_z\le2N R_{y,*} R_{z,*}`$ for the exponent. In the bound on $`F_2`$ let $`L=-\log(1-|\delta_y|)`$. By the binomial inequality of Lemma 4.2,

```math
n|\varepsilon_s|\le L,\qquad
\frac{r_2}{r_3}L\le1.002 T^{1-1/n}\le1.002Q .
```

Since $`m e^{-m\pi\cot(A/2)}`$ decreases for $`m\ge1`$, $`(j-c)L\le1.0002 T_*`$, covered by `L_dy_1`. By Lemma 4.3, $`|L_{\rm sum}-c|\le j-c+1/2+2r_2/r_3`$. Both normalized absolute sums there are at most $`1/(\pi a)`$ because $`\log(4/a)<1/a`$ for $`a\le A/2`$. Thus $`L^2\le1.003 T^2`$ and the bound on $`T/a`$ justify `t_2_max`. For the boundary factors $`|\varepsilon_\pm|\le e^{1.002Q_*}-1`$ and also $`|\varepsilon_\pm|\le c_\varepsilon Q`$ using $`c_\varepsilon=(e^{c_\eta Q_*}-1)/Q_*`$ with $`c_\eta=-\log(1-1.001Q_*)/Q_*`$. Indeed $`(r_2/r_3)L\le1.0002Q`$. Applying Lemma 4.5 with $`|\delta_x|\le3\cdot10^{-13}Q`$ and $`|\delta_y|\le1.001Q`$ gives `R_bdy_coeff` after division by $`Q`$.

For any root, $`|a_k^{\rm alg}|\le(r_2/r_3)/\cos A`$ by $`r_1-r_2\ge a\cos A`$. Consequently for $`P_k=(1+a_k^{\rm alg}\varepsilon_s)^n/(1+\delta_z)`$,

```math
|\log P_k|\le Q\left(
\frac{1.002}{\cos A\,(1-1.002Q_* /(N\cos A))}
+\frac{1.0002}{1-1.0002Q_*}
\right).
```

Here and below such logarithms use the power series near one. Exponentiating bounds both $`|P_k-1|`$ and $`|P_k^{-1}-1|`$ by $`1.005(1+\sec A)Q`$ as checked in the script.

### 1.3 Mirror roots in 2A

Assume $`c\kappa^2\ge42`$ and write $`L=c\kappa\ge L_0=16.8`$, $`f=.26,\ \gamma=\mathop{\mathrm{sinc}}(A/4),\ \gamma_z=(A/2)/\sin(A/2)`$. For $`1\le m\le c/2`$ set $`h=2\pi m/n`$. On the positive side let $`U_m`$ denote the scaled root $`u_k`$ at $`a-h`$ and $`V_m`$ the reciprocal root $`a_k`$ at $`a+h`$. These are the $`n`$-th powers of $`(1-se^{i(a-h)})/(1-se^{ia})`$ and $`(1-se^{ia})/(1-se^{i(a+h)})`$, respectively. The quotient before taking powers satisfies

```math
\frac{(1-se^{i(a-h)})(1-se^{i(a+h)})}{(1-se^{ia})^2}
=1+D_m,\qquad
D_m=\frac{4s e^{ia}\sin^2(h/2)}{(1-se^{ia})^2}.
```

By $`1-se^{ia}=(r_3/r_1)e^{-ib}`$, $`\arg D_m=a+2b<2A<\pi/2`$. Thus $`|V_m|\le|U_m|`$, and integration on the segment from 1 gives $`|\mathrm{Log}(1+D_m)|\le|D_m|`$. In particular

```math
|U_m|\le e^{-\gamma\kappa m(1-m/c)},\qquad
n|\mathrm{Log}(1+D_m)|\le 2\gamma_z\kappa m^2/c .
```

The first bound follows from Lemma 4.4 with $`a\le A/2`$. For the second use $`s/|1-se^{ia}|^2=\kappa/(2\pi\sin a)`$ and $`\sin(h/2)\le\pi m/n`$.

When $`m\le fc`$, pair $`1-U_m Z`$ with $`1-\overline{V_m}Z^{-1}`$ and do the same with conjugate roots. Here $`|Z|=1`$. Interpolating from $`V_m`$ to $`U_m`$ by multiplication by $`\exp(t n\mathrm{Log}(1+D_m))`$ for $`0\le t\le1`$ keeps the modulus at most $`|U_m|`$. Differentiating the logarithm along that path bounds the absolute phase from the two pairs by

```math
\frac{4\gamma_z\kappa}{c}\,\frac{m^2}{e^{a_1\kappa m}-1},
\qquad a_1=\gamma(1-f).
```

For a nonnegative unimodal function the sum over a grid is at most its integral divided by the mesh plus its maximum, by comparing the two monotone sides with rectangles. For $`g(t)=t^2/(e^t-1)`$ the integral is $`2\zeta(3)`$ by geometric expansion and the positive maximizer solves $`(2-t)e^t=2`$. The resulting bound is `S1` after using $`c\kappa^2\ge42,\ L\ge L_0`$.

For $`fc<m\le c/2`$ use the chord
$`x(1-x)\ge f(1-f)+(1/2-f)(x-f)`$ on $`[f,1/2]`$. With $`A_L=\gamma f(1-f)L`$ the four individual logarithms cost at most

```math
\frac{4e^{-A_L}}{1-e^{-A_L}}\left(1+\frac1{\gamma(1/2-f)\kappa}\right)
```

in total, by a decreasing sum versus integral. Use $`1/\kappa\le L/42`$ and then $`L=L_0`$ as $`A_{L_0}>1`$. This is `S2`. The real central small root for even $`c`$ can also be budgeted separately by `S_mid`. The remaining large roots satisfy

```math
|V_m|\le\left(1+\frac{4\kappa m}{\pi n}\right)^{-n/2}
\le\left(1+\frac{2c_{\rm int}\kappa m}{N}\right)^{-N/2},\qquad c_{\rm int}=2/\pi.
```

For $`m>c/2`$ bound the sum of this envelope by its value at $`c/2`$ plus its integral from there. Multiply by two and divide by one minus the endpoint bound for the log series. Substituting $`1/\kappa\le L/42`$ gives `S_int` at $`L=L_0`$ since $`L(1+c_{\rm int}L/N)^{1-N/2}`$ is decreasing there and thereafter. These bounds prove the phase estimate $`|\arg F_3^{\rm pure}|\le B_{2A}`$, where `B_2A = S1 + S2 + S_mid + S_int`.

### 1.4 Perturbation and oscillation in 2A

For a factor $`1-z`$ with $`|z|<1`$, replacing $`z`$ by $`zP_k^{\pm1}`$ changes the ratio to its original value by at most $`1.005(1+\sec A)Q|z|/(1-|z|)`$. On the small side use $`|z|\le e^{-\gamma\kappa m/2}`$ and

```math
\sum_{m\ge1}\frac{e^{-tm}}{1-e^{-tm}}\le\frac{e^{-t}}{(1-e^{-t})^2}\le t^{-2}.
```

On the large side use the weaker envelope $`(1+2\kappa m/(\pi N))^{-N/2}`$. Its sum is at most $`1+\pi N/(2(N/2-1)\kappa)`$, and the denominator is at least $`\kappa/(\pi+\kappa)`$ by Bernoulli's inequality. Including both sides of the lattice gives `S_denom_25` after multiplication by the perturbation and evaluation at $`\kappa=2.5`$. Indeed $`Q\le e^{-C_{\exp,\mathrm{pert}}/\kappa}`$, where $`C_{\exp,\mathrm{pert}}=(131/132)C_{\exp}`$, and each $`\kappa^{-p}e^{-C_{\exp,\mathrm{pert}}/\kappa}`$ increases up to $`2.5`$ for $`0\le p\le2`$. The product inequality $`|\prod(1+z_i)-1|\le\exp(\sum |z_i|)-1`$, with the analogous bounds on $`F_1,F_2`$, gives `Delta_123_max`.

For the log oscillation use $`\log((1+r)/(1-r))`$ per factor of modulus parameter $`r`$. A progression bounded by $`e^{-tm}`$ costs at most

```math
\log\coth(t/2)+\frac1t\int_0^\infty\log\coth(x/2)\,dx
\le\frac{t_{\max}\log(1+2/t_{\max})+\pi^2/4}{t}
```

for $`t\le t_{\max}`$. This follows by summing the odd powers in the log series and using monotonicity of $`x\log(1+2/x)`$. For small roots take $`t=a_1\kappa`$ up to $`fc`$ and charge the remainder at twice `S2 + S_mid`.

For large roots with $`m\le n/6`$ set $`u=\pi m/n`$. The exact modulus squared before taking the inverse power is at least $`1+(2\kappa/\pi)\sin u`$ by Lemma 4.4. Here $`\sin u\ge(3/\pi)u`$ and $`(2\kappa/\pi)\sin u\le2.5/\pi`$. For the other large roots use $`\sin u\ge(2/\pi)u`$ and the upper bound $`5/\pi`$ for that increment. Using the decreasing quotient $`\log(1+x)/x`$ gives the two exponential rates `a_lg1` and `a_lg2` times $`\kappa`$. The latter tail starts at exponent at least $`21a_{\rm lg2}/\kappa`$ since $`n>3c`$. The endpoint and integral bounds increase up to $`\kappa=2.5`$, because this exponent exceeds one. The integral uses $`\log((1+r)/(1-r))\le2r/(1-r)`$.

The resulting bound is $`\exp(C_{\rm osc}/\kappa+c_{\rm osc})`$ on the ratio of maximum to minimum. Since $`C_{\rm osc}<C_{\exp,\mathrm{pert}}`$, the boundary error after multiplication by this ratio is again bounded at $`\kappa=2.5`$. The denominator in Theorem 5.2 is at least $`4\pi\min|F_3^{\rm pure}|`$, which gives the factor $`1/2`$ in `bdy_ratio_max`.

### Using the oscillation estimate in G1

The [G1 program](algebra/certify_G1_minor.py) uses the same pointwise perturbation bounds with $`N=132`$. For a large root use the stronger bound from Section 1.3,

```math
r_m\le(1+4\kappa m/(\pi N))^{-N/2}.
```

For $`m\ge1`$, Bernoulli's inequality gives $`r_m\le(1+2\kappa/\pi)^{-1}`$. Bound the sum of the displayed envelope by one plus its integral from zero. The two sides of the lattice then contribute at most

```math
2\frac{1+2\kappa/\pi}{2\kappa/\pi}
\left(1+\frac{\pi N}{4(N/2-1)\kappa}\right)
```

to the sum of $`r_m/(1-r_m)`$. For the small roots use $`e^{-\gamma\kappa m/2}`$ on the whole range as in Section 1.4.

For log oscillation, the decreasing positive function $`\log\coth(x/2)`$ gives a sum at positive multiples of $`t`$ bounded by $`\pi^2/(4t)`$ by integration from zero. Use $`t=\gamma\kappa/2`$ for small roots and $`t=a_{\rm lg1}\kappa`$ for large roots up to $`n/6`$. For the tail, $`j(j+c)/c\ge(c+1)(2c+1)/c\ge7.5`$, so the exponent at $`n/6`$ is at least

```math
T_{\rm lg2}=\frac52\pi^2 S_\alpha^2 a_{\rm lg2}.
```

The endpoint and integral estimates of Section 1.4 now give `osc_const_lg2_p` and `C_osc_lg2_p`. This calculation holds without the hypothesis of 2A.

## 2. Sub-regime 2C

Here $`z_0=cq\kappa\le C_2=.90`$. The notation and bounds in this section correspond to [`certify_R2_3_iv.py`](analyst/certify_R2_3_iv.py). Write $`a=\theta_c,\ b=\psi_j,\ s=s_j,\ p=j/d`$, so $`j/c=p/q`$ in lowest terms. Use $`A=.07169`$ for all $`q`$ or $`A=.03583`$ for $`q\ge2`$, and $`S=\mathop{\mathrm{sinc}} A`$. Indeed $`\kappa\le.45`$ or $`.225`$ respectively, and Section 1.1 gives $`a+b<A`$. The same lower bound on $`\kappa`$ gives $`n\ge2\pi^2 S^2 j(j+c)/(c\kappa)`$. For $`q=1`$ use $`j\ge2c`$, and otherwise use $`j\ge c+1`$. The respective lower bounds for $`n`$ are

```math
N_1=\frac{24\pi^2}{.45}\left(\frac{\sin(.07169)}{.07169}\right)^2>525,\qquad
N_2=\frac{15\pi^2}{.225}\left(\frac{\sin(.03583)}{.03583}\right)^2>657.
```

Use $`N=\min(N_1,N_2)`$ throughout Section 2.6. The first bound is about $`525.477752`$. Rounding it down to $`525`$ before substitution would increase the upper bound on the cubic error beyond the stated value.

### 2.1 The radius

Use the $`n`$ integers $`k`$ with $`-n/2<k-c/2\le n/2`$. Put $`v_k=(k-c/2)/c,\ \eta_k=2av_k,\ \rho=\sin a/\sin(a+b)`$. Then

```math
a_k=(-1)^j\left(\frac{\rho}{1-s e^{2iav_k}}\right)^n,\qquad
A_0=\left(\frac{\rho}{1-s}\right)^n>1,\qquad
x_k=(\lambda |a_k|)^q=W(1+T(v_k))^{-nq/2},
```

where $`W=(\lambda A_0)^q`$, $`T(v)=4s\sin^2(av)/(1-s)^2`$. The maximum $`A_0`$ is taken over the **continuous** angle. For odd $`c`$ the lattice misses angle zero. We have

```math
\xi=\frac{2\pi a s}{\kappa(1-s)^2}
=\frac{(a/2)\cot(a/2)}{\cos^2(b+a/2)},\qquad
1\le\frac a{\sin a}\le\xi\le\sec^2 A,\qquad
\frac{nq}{2}T(v)=\xi z_0 v^2\mathop{\mathrm{sinc}}^2(av).
```

In particular $`x_k\ge W e^{-a_u v_k^2}`$ with $`a_u=C_2\sec^2 A`$. To prove $`c^{-1}\sum_k x_k/(1+x_k)>1`$ at a trial $`W`$, use Poisson summation on the infinite grid of spacing $`1/c`$ for $`f(v)=W e^{-a_u v^2}/(1+W e^{-a_u v^2})`$. Translation of the grid contributes unimodular factors. The zero mode is

```math
I=\sqrt{\frac{\pi}{a_u}}\sum_{m\ge1}\frac{(-1)^{m-1}W^m}{\sqrt m}.
```

For $`|\Im v|\le y=.80`$ and $`|\Re v|\le\pi/(3a_u y)`$ the exponential has argument at most $`2\pi/3`$ in absolute value, so the denominator has modulus at least $`\sqrt3/2`$. Elsewhere in the strip the numerator has modulus at most $`r_f=W\exp(a_u y^2-\pi^2/(9a_u y^2))<1/2`$. Write $`b_f=\min(\sqrt3/2,1-r_f)`$. The vertical edges vanish by Gaussian decay. Shifting each nonzero mode toward decay gives total error at most

```math
\frac{W e^{a_u y^2}}{b_f}\sqrt{\frac{\pi}{a_u}}\,
\frac{2e^{-4\pi y}}{1-e^{-4\pi y}},
```

since $`c\ge2`$. The omitted lattice points obey $`|v_k|\ge\pi/(2a)\ge L=\pi/(2A)`$. Their normalized contribution is at most $`2e^{-a_u L^2}/(1-e^{-a_u L})`$, by summing the geometric majorant of ratio $`e^{-2a_u L/c}`$ and using $`c(1-r)\ge1-r^c`$.

The script checks $`I`$ minus these errors exceeds one at $`W=.836`$, or $`W=.832`$ when $`q\ge2`$. Consequently strict monotonicity gives a unique $`\lambda_*`$ solving $`\sum_k x_k/(1+x_k)=c`$ with $`0<W_0=(\lambda_* A_0)^q<W`$ and $`\lambda_*<1`$. From here on $`W`$ denotes the applicable trial upper bound. At the saddle,

```math
H=H_q=\frac1q\sum_k\frac{x_k}{(1+x_k)^2}\ge\frac{d}{1+W}\ge .54466\,d.
```

### 2.2 The sector expansion

Set $`z=(-1)^j w=\lambda_* e^{i((2\nu+1)\pi+\theta)/q}`$ with $`0\le\nu<q`$ and $`-\pi\le\theta\le\pi`$. Factoring the small and boundary roots as in Theorem 4.2 gives

```math
F_{\rm pure}=(-1)^c U z^{-c}\prod_k(1-a_k z),\qquad
U=\prod_{1\le k\lt c}a_k^{-1}.
```

Conjugate pairing gives $`U/|U|=(-1)^{j(c-1)}`$. The exponent $`c+j(c-1)+d`$ is even. For even $`d`$ this follows at once, and for odd $`d`$ its parity is that of $`(p+1)(q+1)`$, even by coprimality. Hence the prefactor is $`|U|\lambda_*^{-c}e^{-id\theta}`$ on every sector.

Define the real phase

```math
\phi(v)=nq\arg\frac1{1-s e^{2iav}}-2\pi qjv .
```

The argument is principal. At a lattice point, $`\pi qj+2\pi qjv_k=2\pi p k`$, so $`a_k^q=|a_k|^q e^{i\phi(v_k)}`$. Expand the logs in their absolutely convergent series since $`|a_k z|<1`$. Keeping multiples of $`q`$ and using $`z^q=-\lambda_*^q e^{i\theta}`$ gives

```math
\begin{aligned}
F_{\rm pure}&=F_{\rm main}\exp(R_{\rm non}^{\,*}+R_{\rm ph}),
\\ F_{\rm main}&=|U|\lambda_*^{-c}e^{-id\theta}
\exp\left(\frac1q\sum_k\mathrm{Log}(1+x_k e^{i\theta})\right),
\\ R_{\rm non}^{\,*}&=-\sum_{\substack{r\ge1\\q\nmid r}}\frac{z^r}{r}\sum_k a_k^r,
\\ R_{\rm ph}&=\frac1q\sum_k\left(\mathrm{Log}(1+x_k e^{i(\theta+\phi(v_k))})
-\mathrm{Log}(1+x_k e^{i\theta})\right).
\end{aligned}
```

The main product is identical across sectors and its value at $`\theta=0`$ is positive. The Jacobian $`1/q`$ cancels from the ratio in Theorem 5.3.

### 2.3 The main product

Let $`t=|\theta|<\pi`$ and $`G(\theta)=F_{\rm main}(\theta)/F_{\rm main}(0)`$ in sector coordinates. For each factor $`1+x e^{i\theta}`$ set $`h=x/(1+x)^2`$. The real part of the normalized log is $`\frac12\log(1-4h\sin^2(t/2))`$. Concavity in $`4h\in[0,1]`$ gives the chord lower bound and tangent upper bound. Subtract the linear phase $`x\theta/(1+x)`$ whose sum with weights $`1/q`$ cancels the monomial phase. The remaining absolute phase derivative is

```math
\frac{h\,|1-x|}{1+x}\frac{1-\cos t}{1-4h\sin^2(t/2)}
\le 2h\tan^2(t/2).
```

Thus the continuous log from zero satisfies

```math
4H\log\cos(t/2)\le\Re\log G(\theta)\le -2H\sin^2(t/2),\qquad
|\Im\log G(\theta)|\le 2H\big(2\tan(t/2)-t\big).
```

For $`H\ge5`$ put $`t_0=(2.5/H)^{1/3}`$, $`u_*=(2.5/5)^{1/3}/2`$. On $`[0,t_0]`$ integrate $`\tan u\le u/\cos u_*`$ and its square. This gives $`\log|G|\ge-Ht^2/(2\cos u_*)`$ and absolute phase at most $`2.5/(6\cos^2 u_*)`$. On $`[0,\pi/2]`$ use $`\sin(t/2)\ge\sqrt2 t/\pi`$ for the upper Gaussian, and beyond $`\pi/2`$ use $`|G|\le e^{-H}`$. In units $`\sqrt H/\pi`$ times the half integral, write $`B=2.5^{2/3}5^{1/3}\le Ht_0^2`$, $`a_0=1/(2\cos u_*)`$. The lower core, upper remaining tail and total upper bound are respectively

```math
\frac{\cos(2.5/(6\cos^2 u_*))}{2\sqrt{\pi a_0}}
\left(1-\frac{e^{-a_0 B}}{\sqrt{\pi a_0 B}}\right),\qquad
\frac{\pi e^{-4B/\pi^2}}{8\sqrt B}+\frac{\sqrt5}{2}e^{-5},\qquad
\frac{\sqrt\pi}{4}+\frac{\sqrt5}{2}e^{-5}.
```

These follow from $`\int_x^\infty e^{-u^2}du\le e^{-x^2}/(2x)`$. For $`.544\le H\le5`$ the program uses 150 boxes with 120 angular cells per portion. The trial cutoff only selects cells. A lower positive contribution is taken only when the entire phase interval lies below $`\pi/2`$. Otherwise the upper modulus is subtracted. Both estimates yield a ratio at least $`.4738`$.


### 2.4 Nonmultiples of q

Here $`q\ge2`$, since otherwise $`R_{\rm non}^{\,*}=0`$. Write $`\mu=s/(1-s)=j/c+\delta`$. We use

```math
0\le\delta\le C_{\rm sh}\frac jc(a+b)^2,\qquad
C_{\rm sh}=\frac{49/96}{1-(49/96)A^2}.
```

The lower bound follows from decreasing sinc in $`\sin b/b\ge\sin(a+b)/(a+b)`$. For the upper bound divide $`\sin b`$ by $`2\sin(a/2)\cos(b+a/2)`$. The product $`\mathop{\mathrm{sinc}}(a/2)\cos(b+a/2)`$ is at least $`1-(49/96)(a+b)^2`$, using $`a\le(a+b)/2`$. Since $`(j/c)(a+b)\le\kappa/(2\pi S^2)`$ and $`a+b\le\kappa/(2\pi S)`$,

```math
\delta\le\frac{C_{\rm sh}\kappa^2}{4\pi^2 S^3},\qquad
rq\delta\le\frac{x K_{\rm drift}}{c^2},\qquad
x=r/q,\quad K_{\rm drift}=\frac{C_{\rm sh} C_2^2}{4\pi^2 S^3}.
```

For each positive $`r`$ expand $`(1-s e^{i\eta_k})^{-nr}`$. The sum over the grid kills all indices except $`nt`$, with a sign $`(-1)^{ct}`$ at those indices. Taking absolute values gives

```math
\frac{\lambda_*^r}{r}\left|\sum_k a_k^r\right|
\le\frac nr W^x \sum_{t\ge0} P_t,\qquad
P_t=(1-s)^{nr}s^{nt}\binom{n(r+t)-1}{nt}.
```

Let $`T_r=r\mu>r`$, $`D(t)=t\log(t/T_r)-(r+t)\log((r+t)/(r+T_r))`$. For integers $`t\ge1`$, Stirling's formula gives

```math
P_t\le P_*\sqrt{\frac{T_r(r+T_r)}{t(r+t)}}\, e^{-nD(t)},\qquad
P_*=\sqrt{\frac{r}{2\pi nT_r(r+T_r)}}.
```

Indeed convert the binomial to $`\frac r{r+t}\binom{n(r+t)}{nt}`$. The normalized Stirling correction $`m!e^m/(\sqrt{2\pi m}\,m^m)`$ decreases to one, as follows by taking the ratio and using $`(m+1/2)\log(1+1/m)>1`$. Its factor in the quotient is therefore at most one.

Put $`Z'=z_0/d^2\le C_2,\ \gamma=\mathop{\mathrm{sinc}}(A/4)\cos^2 A`$. By the identity for $`\xi`$ in Section 2.1,

```math
\frac nr P_*=\sqrt{\frac\pi{\xi Z'}}\,x^{-3/2}
\le C_{\rm pref}(Z')^{-1/2}x^{-3/2},\quad
C_{\rm pref}=\sqrt{\frac{\pi}{\mathop{\mathrm{sinc}}(A/2)}},\qquad
A_r=\frac{nr}{2T_r(r+T_r)}
=\frac{\pi^2 q^2}{x Z'\xi}\ge\frac{\gamma\pi^2 c^2}{x C_2}.
```

#### Divergence and lattice tails

We have $`D(T_r)=D'(T_r)=0,\ D''(t)=r/(t(r+t))`$. Integrating twice to the left gives, for $`0\le u<T_r`$,

```math
nD(T_r-u)\ge A_r u^2\left(1+\frac{u}{3T_r}\right),
```

since $`D''(T_r-v)/D''(T_r)\ge1+v/T_r`$. To the right the same quotient at $`T_r+v`$ is at least $`[(1+v/r)(1+v/(2r))]^{-1}\ge(1+3v/(4r))^{-2}`$. For $`y=3u/(4r)`$ integration gives

```math
nD(T_r+u)\ge A_r u^2\frac{2(y-\log(1+y))}{y^2}
\ge\frac{A_r u^2}{1+u/(2r)}.
```

The second inequality follows by differentiating $`y-y^2/(2+4y/3)-\log(1+y)`$, whose derivative is nonnegative for $`y\ge0`$. Use continuity at zero.

Write $`r=\ell q+s'`$ with $`1\le s'<q`$. First take $`x<12c^2`$, so $`A_r\ge\gamma\pi^2/(12C_2)>.90`$ and $`rq\delta\le12K_{\rm drift}<.13`$. If $`\{rp/q\}=k/q`$, $`1\le k<q`$, then the distances from $`T_r`$ to the first integers on its left and right are

```math
u_L=(k+rq\delta)/q,\qquad u_R=(q-k-rq\delta)/q.
```

There is one residue for each $`k`$ in a block, on each side after relabeling $`k\mapsto q-k`$ on the right. The script uses one for $`k=1`$ and allows two for each larger $`k`$.

On the left the nearest integer has prefactor at most $`T_r/\lfloor T_r\rfloor\le(2\ell+2)/(2\ell+1)`$ since $`r\ge2\ell+1`$. All further positive integers at $`u=u_L+j'`$ for $`j'\ge1`$ cost at most

```math
2P_* e^{-A_r u_L^2} e^{-A_r(j')^2}.
```

For $`j'=1`$ the prefactor is at most $`1+u=2+u_L`$ and the spare factor $`e^{-2 A_r u_L}`$ suffices. For $`j'\ge2`$ and $`t\ge T_r/2`$ the prefactor is at most two. For $`t<T_r/2`$ use $`(1+u)e^{-A_r u^2/6}\le 3e^{-.6}<2`$ from the extra term in the left inequality. Finally $`P_0=(1+\mu)^{-nr}\le P_*e^{-A_r T_r^2}`$, since $`A_rT_r^2\le nr/2`$, $`1/P_*\le\sqrt{2\pi nr}(1+\mu)`$ and $`2^{nr-1}e^{-nr/2}>\sqrt{2\pi nr}`$ for $`nr\ge657`$. Here $`T_r^2\ge u_L^2+(\ell+1)^2`$. Summing with $`(j')^2\ge1+3(j'-1)`$ gives `tail_L` with room to spare.

On the right the prefactor is at most one. For the first integer use $`F_R=9/14`$ at $`\ell=0`$ and $`F_R=(4\ell+2)/(4\ell+3)`$ otherwise in $`nD\ge A_r F_R u_R^2`$. Convexity gives an additional exponent of at least $`nD(T_r+j')\ge A_r j'/2`$ for each displacement $`j'\ge1`$. This proves `tail_R`.

#### Summation of blocks

For $`0\le\ell\le47`$ use $`A_r\ge4\gamma\pi^2/((\ell+1)C_2)`$ in the tails and $`\epsilon_\ell=(\ell+1)K_{\rm drift}/4`$ for the drift. The nearest exponents are bounded below by $`M k^2/(x Z')`$ after relabeling on the right, with

```math
M_L=\gamma\pi^2,\qquad M_R=F_R\gamma\pi^2(1-\epsilon_\ell)^2.
```

Maximize $`(Z')^{-1/2}x^{-3/2}W^x e^{-Mk^2/(xZ')}`$ over $`0<Z'\le C_2`$ and $`\ell\le x\le\ell+1,\ x>0`$. The maximum in $`Z'`$ occurs at $`\min(C_2,2Mk^2/x)`$. If it is always at $`C_2`$, the only positive stationary point in $`x`$ solves $`(-\log W)x^2+3x/2=Mk^2/C_2`$. The objective tends to zero as $`x\downarrow0`$. Otherwise allow all $`Z'>0`$ and use $`W^\ell/(\ell k\sqrt{2\exp(1) M})`$ with $`\ell>0`$. For $`k\ge3`$ the program checks the first alternative and sums by $`k^2\ge9+7(k-3)`$. This yields `phi_side` and the geometric tail in each block.

In the remaining blocks $`48\le\ell<12c^2`$, use $`A_r\ge\gamma\pi^2/(12 C_2)`$ and $`M=(6/7)\gamma\pi^2(1-12K_{\rm drift})^2`$ for both sides. Before summing over $`k`$, replace $`x^{-3/2}W^x`$ by $`\ell^{-3/2}W^\ell`$ and $`x`$ in the Gaussian by $`\ell+1`$. The Gaussian sum is at most $`\sqrt{\pi(\ell+1) Z'/(4M)}`$ by integration. Thus $`\sqrt{\ell+1}/\ell^{3/2}\le2/\ell`$ and summing $`W^\ell/\ell`$ gives `tail_A` using the two prefactors and the two lattice tails.

For $`x\ge12c^2`$ bound all harmonics without using the drift. The saddle equation gives $`\sum_k x_k\le c(1+W)`$, so

```math
\sum_{r\ge12c^2 q}\frac1r\sum_k x_k^{r/q}
\le\frac{(1+W)W^{12c^2}}{12 c q W(1-W^{1/q})}
\le\frac{(1+W)W^{48}}{24(-\log W)W^2},
```

since $`1-W^{1/q}\ge(-\log W)W/q`$. This is `tail_B`.


### 2.5 The phase of the multiples of q

Use $`J=2`$ for $`q=1`$ and $`J=1`$ otherwise, so $`j/c\ge J`$. In either case the shift bound in Section 2.4 applies with the corresponding $`A`$. Differentiating $`\phi`$ gives

```math
\phi'(v)=2\pi cq\left(\delta-\frac{1+s}{2(1-s)}
\frac{T(v)}{1+T(v)}\right).
```

Use $`(j/c)(a+b)\le\kappa/(2\pi S^2)`$, $`a+b\le\kappa/(2\pi S^2 J)`$, and $`a/(1-s)\le(a+b)/(\mathop{\mathrm{sinc}}(A/4)\cos A)`$. By integration and $`|\sin(av)|\le a|v|`$,

```math
\begin{aligned}
|\phi(v)|&\le2\pi cq\delta |v|+\frac{2}{3}z_0 \xi(1+s)\frac{a}{1-s}|v|^3
\le\frac{z_0^2}{d q^2}(K_1|v|+K_3|v|^3),
\\ K_1&=\frac{C_{\rm sh}}{2\pi S^4 J},\qquad
K_3=\frac{(4/3)\sec^2 A}{2\pi S^2 J\mathop{\mathrm{sinc}}(A/4)\cos A}.
\end{aligned}
```

Reflection $`k\mapsto c-k`$ modulo $`n`$ preserves $`x_k`$ and reverses $`\phi(v_k)`$ modulo $`2\pi`$. At a self-paired endpoint the phase is zero modulo $`2\pi`$ since $`n`$ is even. Average the log series with its reflected copy. Since $`1-\cos(m\phi)\le m^2\phi^2/2`$,

```math
|R_{\rm ph}|\le\frac1{2q}\sum_k\frac{x_k}{(1-x_k)^2}\phi(v_k)^2 .
```

For degrees $`i=1,2,3`$ the three weighted moments to bound, before inserting $`K_1^2/2,K_1K_3,K_3^2/2`$, are

```math
\frac{z_0^4}{d q^4}\frac1c\sum_k v_k^{2i}\frac{x_k}{(1-x_k)^2}.
```

Write $`N`$ for the applicable lower bound on $`n`$ from Section 2, $`\gamma=\mathop{\mathrm{sinc}}(A/4)\cos^2 A`$ and $`V=9`$. On $`|v|\le V/\sqrt{z_0}`$ we have $`2a|v|\le V/(S\sqrt N)=\eta`$ since $`4a^2/z_0\le1/(n S^2)`$ by the lower bound on $`\kappa`$. Also $`T(v)\le2\sec^2 A\,V^2/N=B`$. Hence

```math
x_k\le W e^{-\gamma_g z_0 v_k^2},\qquad
\gamma_g=\gamma\mathop{\mathrm{sinc}}^2(\eta/2)\frac{\log(1+B)}B .
```

Expand $`x/(1-x)^2=\sum_{m\ge1} m x^m`$. The integral and maximum of $`u^{2i}e^{-u^2}`$ on the full line are $`I_i=\Gamma(i+1/2)`$ and $`M_i=(i/\exp(1))^i`$. On each half-line use unimodality as in Section 1.3. Extending the Gaussian envelope to the infinite grid bounds the inner contribution by

```math
\frac{z_0^4}{d q^4}
\left(
\frac{I_i\mathop{\mathrm{Li}}_{i-1/2}(W)}{(\gamma_g z_0)^{i+1/2}}
+\frac{2M_i\mathop{\mathrm{Li}}_{i-1}(W)}{c(\gamma_g z_0)^i}
\right).
```

The powers of $`z_0`$ after cancellation are positive. Substitute $`C_2`$ only at this stage, as in `mom_b`. For the pointwise estimate of $`x_k\phi(v_k)^2/(1-x_k)^2`$, retain one maximum with no grid factor, replacing $`1/(dq^4)`$ by $`1/(d^2q^4)`$. The script retains $`1/(1-\mathrm{Delta}_{\max})\ge1`$ as extra slack, using this inner bound for $`\mathrm{Delta}_{\max}<.05`$. The log-series inequality above already holds on the entire grid.

For the outer range put $`u=\sqrt{z_0}|v|,\ M=N/2,\ B_t=4\gamma/\pi^2`$. Since $`|av|\le\pi/2`$, use $`\mathop{\mathrm{sinc}}(av)\ge2/\pi`$ in Section 2.1 and monotonicity of $`(1+B_tu^2/M)^{-M}`$ in $`M`$ to get

```math
x_k\le W(1+B_tu^2/M)^{-M},\qquad
u^{2i}(1+B_tu^2/M)^{-M}\le (M/B_t)^i(1+B_tu^2/M)^{i-M}.
```

Use $`(1-x_k)^{-2}\le(1-W)^{-2}`$. On each side the last decreasing envelope is bounded in the grid sum by its value at $`V`$ plus its integral times $`c/\sqrt{z_0}`$. For the integral insert $`u/V\ge1`$ and integrate the power. Dropping the factor $`1/c\le1`$ in the normalized point term and using $`z_0\le C_2`$ after cancellation gives `t_mom` and `Ep_tail`. This proves the phase bounds in Theorem 5.3.

### 2.6 Cubic correction and conclusion

On the circle $`\lambda_*<1`$ put $`P'_k=(1+a_k^{\rm alg}\varepsilon_s)^n`$. Comparing the resultant before and after perturbation, with $`(1+\delta_y)(1+\delta_z)=(1+\delta_x)^{-3}`$, gives the exact ratio

```math
\frac{F_{\rm full}}{F_{\rm pure}}
=(1+\delta_x)^n\prod_k\left(1+
\frac{P'_k-1-\delta_z a_k z}{1-a_k z}\right).
```

Use Section 1.2 with $`Q_n=T^{1-1/n}`$ in the pointwise bounds, since $`(r_2/r_3)T=Q_n`$. Here $`A\le.07169`$, so $`|P'_k-1|\le e^{1.002Q_n/\cos A}-1\le1.01 Q_n`$. Also $`|\delta_z|\le1.0002 Q_n`$. Taking the common $`W=.836`$,

```math
|1-a_k z|\ge1-W^{1/q}\ge (-\log W)W/n.
```

Since $`c\kappa^2\le.405`$, Section 1.1 with $`A=.07169,\ C_1=.405`$ gives $`Q_n\le e^{-(1-1/N)c_{\rm se}n^{1/3}}`$ at the common lower bound $`N=\min(N_1,N_2)`$. The program checks that $`n^2`$ times this envelope decreases for $`n\ge N`$. Each increment in the displayed product has modulus below $`1/2`$, so $`|\log(1+h)|\le2|h|`$ bounds the absolute log correction by

```math
E_{\rm cubic}=\frac{20 N^2 e^{-(1-1/N)c_{\rm se}N^{1/3}}}{(-\log W)W}
<6.90\cdot10^{-48}.
```

Combining the sector expansion with this correction gives $`|F_{\rm full}-F_{\rm main}|\le |F_{\rm main}|(\exp(R_{\rm non}+E_{\rm phase}+E_{\rm cubic})-1)`$. Integrating proves the ratios in Theorem 5.3.

---

## 3. Piece G2. Major arcs with $`D=0`$

Atharvsinh Jadav supplied the original proof and [interval program](algebra/certify_G2_D0.py). The revisions here and the two supplementary notes were prepared with OpenAI Codex for [PR 1105](https://github.com/1337isnot1337/solved-conjectures/pull/1105).

Use the domain of [Proposition 5.4](PROOF.md), with $`d=\gcd(c,j)\ge2`$, $`q=c/d`$, $`p_0=j/d`$, $`p=j/c`$, $`X=q^2\kappa`$, and $`T=cq\kappa/2=dX/2\ge.425`$. Thus $`X\le2`$ when $`q\ge2`$, $`\kappa\lt2.5`$ always, and $`c\kappa^2\lt42`$. The grid is $`I\cap(c/2+\mathbb Z)`$ with $`I=(-n/2,n/2]`$. Write

```math
a=\theta_c,\quad A=\alpha_1,\quad s=s_j,\quad
b(z)=\left(\frac{r_3/r_1}{1-se^{2\pi i z/n}}\right)^n e^{-2\pi i p z},
\quad u(x)=\ell+q\log|b(x)|,\quad \ell=\log\Lambda=q\log\lambda .
```

The factors $`(-1)^j`$ and $`e^{\pi i p c}`$ in Proposition 5.4 cancel. In a sector $`z_{\rm var}^q=-\Lambda e^{i\psi}`$ the pure product has the positive prefactor of that proposition times $`e^{-id\psi}A_m(\psi)`$, with $`A_m`$ the product on the assigned rays. The averaged positive model is

```math
\exp\left(-id\psi+\frac1q\sum_k\log(1+e^{u(x_k)+i\psi})\right),
\qquad A_+=\exp\left(\frac1q\sum_k\log(1+e^{u(x_k)})\right).
```

In particular the two derivatives determining its saddle and curvature are $`M_q^+-d`$ and $`H_q^+`$ with the $`1/q`$ included. The positive prefactor, $`A_+`$, and the angular Jacobian $`1/q`$ are the same in the numerator and absolute integral. For $`q\ge2`$ the non-averaged part depends on the sector. Its bound below is uniform in $`m`$.

### 3.1 Geometry and modulus

Put $`\mathop{\mathrm{sinc}}(z)=\sin(z)/z`$ with value 1 at zero. The Regime 2 angular bound gives $`A\lt.13032\pi`$. For $`q\ge2`$ one has $`\kappa\le.50`$, hence $`A\lt.02537\pi`$. For $`q=1`$ we have $`j\ge2c`$, $`a\le A/3`$, and $`\sin(\pi j/n)/\sin a\ge2\cos a`$. Thus $`\sin A\cos(A/3)\le2.5/(4\pi)`$. The left side is increasing on the initial angular range, giving $`A\lt.065\pi`$. Use $`a_{\max}=A_{\max}/2`$ for $`q\ge2`$ and $`a_{\max}=A_{\max}/3`$ for $`q=1`$. Since $`\sin(\pi j/n)\sin A\ge2a^2\mathop{\mathrm{sinc}}^2 A_{\max}`$,

```math
\frac nc\ge\frac{4\pi^2\mathop{\mathrm{sinc}}^2 A_{\max}}{\kappa}\gt 9 .
```

With $`K=r_1r_2/r_3^2`$,

```math
Q(x)=\frac{|1-se^{2\pi ix/n}|^2}{(r_3/r_1)^2}-1
=4K\big(\sin^2(\pi x/n)-\sin^2(a/2)\big),
\qquad q\log|b(x)|=-\frac{nq}2\log(1+Q(x)).
```

In particular $`Q`$ increases on $`[0,n/2]`$. For $`q\ge2`$, $`K\ge2\cos a`$, and for $`q=1`$, $`K\ge2\cos a\,(3-4\sin^2 a)`$. At $`\rho=.060`$ and $`.050`$ respectively the verifier gives $`Q(\rho n)\gt.20`$ and, in the latter case, $`Q(\rho n)\gt.50`$. Let $`L`$ be the positive solution of $`Q(L)=.20`$. Then $`c/2\lt L\lt\rho n`$. On $`|x|\ge L`$,

```math
|b(x)|^q\le1.20^{-n/2},\qquad
n\cdot 1.20^{-n/2}\le132\cdot 1.20^{-66}=\texttt{tail\_sum\_Q20}
```

where the code uses an upper enclosure. This region is called the dead tail.

Set $`t=2x/c`$ for $`x\ge0`$, $`w=(T/2)|1-t^2|`$. In the notation of the verifier, the bounds are

```math
\begin{aligned}
c_{i,-}w\le u-\ell\le c_{i,+}w &&(0\le x\le c/2),
\\ c_{o,-}w\le \ell-u\le c_{o,+}w &&(c/2\le x\le L).
\end{aligned}
```

The upper bound $`\ell-u\le c_{o,+}w`$ holds all the way to $`n/2`$. Indeed $`nq|Q|/(2w)`$ is the product of the two sinc factors at $`\pi x/n\pm a/2`$ divided by $`\mathop{\mathrm{sinc}}a`$, with the limiting interpretation at $`w=0`$. Inside, the product is at least $`\mathop{\mathrm{sinc}}(a_{\max})\mathop{\mathrm{sinc}}(a_{\max}/2)`$, and $`-Q(0)=(\kappa/\pi)\tan(a/2)`$. Outside up to $`L`$, the product is bounded below by its value at $`\rho`$ and $`a_{\max}`$, since sinc decreases and $`\log\mathop{\mathrm{sinc}}`$ is concave here. Also $`\log(1+Q)/Q`$ decreases for $`Q\gt-1`$. Using its endpoint values and the upper bound 1 for the sinc product gives `c_in_lo`, `c_in_hi`, `c_out_lo`, `c_out_hi` with the appropriate branch suffix.

For $`\beta=b'/b`$ one has

```math
\beta'(z)=-\frac{4\pi^2}{n}\frac{se^{2\pi iz/n}}{(1-se^{2\pi iz/n})^2},
\qquad
|\beta'(z)|\le\frac{2\kappa}{c}C_{u''},\qquad
C_{u''}=\frac1{\mathop{\mathrm{sinc}}(a_{\max}/2)\cos^2 A_{\max}}
```

when $`\Im z\ge0`$. This follows by bounding the fraction in modulus by $`s/(1-s)^2`$ and using $`r_1-r_2=2\sin(a/2)\cos(A-a/2)`$. On the real axis $`|u''(x)|\le2q\kappa C_{u''}/c`$, and direct differentiation gives

```math
-\frac{du}{dt}=\frac{Tt\,\mathop{\mathrm{sinc}}(at)}
{\mathop{\mathrm{sinc}}(a)(1+Q(ct/2))}.
```

Consequently, with $`S=\mathop{\mathrm{sinc}}a_{\max}`$ and $`B=1/(1-\sup(-Q(0)))`$ as in `slope_in`, the ratio $`-(du/dt)/(Tt)`$ is between $`S`$ and $`B/S`$ for $`0\lt t\le1`$. For $`1\le t\le 2L/c`$ it lies between $`\mathop{\mathrm{sinc}}(2\pi\rho)/1.2`$ and $`c_{o,+}`$.

### 3.2 Saddle bracket and curvature

Write $`\sigma(v)=(1+e^{-v})^{-1}`$, $`h=\sigma'`$ and $`g=\sigma`$ or $`h`$. The full grid sums $`q^{-1}\sum g(u(x_k))`$ are $`M_q^+`$ and $`H_q^+`$ respectively. The saddle $`\Lambda_*`$ with $`M_q^+=d`$ exists uniquely because $`M_q^+`$ increases strictly from zero to $`n/q\gt d`$. The continuum counterpart of either sum is

```math
\frac1q\int_I g(u(x))\,dx=d\int_0^{n/c}g(u(ct/2))\,dt .
```

**Direct grid for $`q=1,\ 2\le c\le10`$.** In `M_disc` and `M_d` take $`\kappa\in[.85/c,\min(2.5,\sqrt{42/c})]`$. Use the nonnegative half of the grid, doubling paired samples. All displayed finite sums stop before $`n/2`$ since $`n\ge132`$. The lower bound for $`\sigma`$ uses $`\ell-u\le c_{o,+}w`$ even beyond $`L`$. A lower bound for $`h`$ on such points can also use the minimum on the model interval. Indeed the true $`u`$ is negative there since $`\ell\le.90`$, and $`h`$ is increasing up to zero. For the upper bound for $`\sigma`$ sum the outer majorant through $`L`$, extending its nonnegative sum beyond $`L`$ if necessary, and pay separately for all points beyond $`L`$ with $`\Lambda`$ times `tail_sum_Q20`. The remaining Gaussian sum is bounded by the first term divided by one minus the largest successive ratio. The first omitted abscissa is at least $`29.5`$ or $`31.5`$ respectively. The verifier checks both bracketing signs, then uses the minimum of $`h`$ at the two endpoints of each interval for $`u`$ in the curvature sum. Omitting further positive terms gives a lower bound.

**Continuum cases $`q=1,\ c\ge11`$ or $`q\ge2`$.** Work with $`-.75\le\ell\le.90`$ and set $`F(x)=g(u(x))`$. For the grid of either parity apply Euler–Maclaurin on $`[-L,L]`$, including endpoint weights $`1/2`$ if an endpoint is a grid point. The two value terms together cost at most $`F(L)`$ and the two derivative terms cost at most $`|F'(L)|/6`$, since $`|\{x\}-1/2|\le1/2`$ and $`|B_2(\{x\})/2|\le1/12`$ after translating the grid. Evenness gives the remainder bound $`\int_0^L |F''|/6`$.

Put $`D_n=\Lambda\,1.20^{-n/2}`$. On the discarded part, $`0\le F\le D_n`$. Each of the discarded sum and integral is in $`[0,(n-2L+1)D_n]`$, so their difference costs at most $`(n-2L+1)D_n`$. Also $`|g'|\le g`$, and $`|u'(L)|\le2C_{u''}(q\kappa/c)L\lt.6L`$ since $`q\kappa\le1`$ for $`q\ge2`$ and $`c\ge11`$ in the other continuum case. As $`L\ge2`$, all endpoint and discarded contributions together cost at most $`nD_n`$. Thus

```math
\left|\frac1q\sum_k F(x_k)-\frac1q\int_I F(x)\,dx\right|
\le\frac1{6q}\int_0^L\big(|g''(u)|\,|u'|^2+|g'(u)|\,|u''|\big)\,dx
+\Lambda\cdot\texttt{tail\_sum\_Q20}.
```

In the first integral change variables using $`|u'|\,dx=-du`$. The other factor is at most $`C_{u''}q\kappa`$ inside. Outside use $`t\le\sqrt{1+2(\ell-u)/(c_{o,-}T)}`$. In the second integral set $`x=ct/2`$. The derivative contribution is therefore bounded by

```math
\frac{C_{u''}\kappa}{6}
\left(\int_{\mathbb R}|g''(v)|\,dv+
\sqrt{\frac{2}{c_{o,-}T}}\,J(g;\ell)+
\int_0^{2L/c}|g'(u(ct/2))|\,dt\right),
\qquad
J(g;\ell)=\int_0^\infty\sqrt z\,|g''(\ell-z)|\,dz .
```

The first integral equals $`1/2`$ for $`\sigma`$ and $`2/(3\sqrt3)`$ for $`h`$, by the extrema of $`h`$ and $`h'`$ respectively. For $`J`$, `cert_J_sqrt_iv` splits the $`\ell`$-range into 16 and $`[0,18]`$ into 180. It uses $`|\sigma''|=h|\tanh(v/2)|`$, $`|h''|=h|1-6h|`$, and the minimum and maximum of $`h`$ on each argument interval. The remaining tail is at most $`e^{\ell-18}19/\sqrt{18}`$ by $`\sqrt z\le z/\sqrt{18}`$. The final integral uses the same derivative bounds with 16 inner and 24 outer intervals in `compute_em_disc_iv`. Past $`t_*=\sqrt{1+18/T_a}`$ the exponential tail is bounded by its majorant at $`t_*`$ divided by $`c_{o,-}T_a t_*`$, using the tangent to the quadratic. These bounds are needed only up to $`2L/c`$.

**Finite bins.** The routine `certify_cont_branch` uses 30 bins $`[T_a,T_b]`$ covering $`[.425,14]`$. Bound $`X`$ by the branch cap, also by $`21/T_a`$ for $`q=1`$ since $`c\kappa^2\lt42`$. Then $`d=2T/X`$, $`d\ge d_{\min}`$, and $`\kappa/d\le\min(\kappa_{\max}/d_{\min},2T_b/(d_{\min}^2 q_{\min}^2))`$. The mean error is divided by $`d`$, the curvature error is kept in absolute units. For `Jh` take upper sums for the mean divided by $`d`$ up to $`t_*`$ and the same exponential tail, with the additional dead contribution bounded by $`\Lambda\cdot\texttt{tail\_sum\_Q20}`$ since $`c\ge1`$. For `Jl` take lower sums up to $`t_*`$. Both endpoints of the resulting bracket are checked within the prior log range and against the mean inequalities.

To bound the curvature from below use either the direct $`t`$ sum `H_t` or the substitution $`z=|u-\ell|`$ in `H_ftc`. The largest $`t`$ retained by a lower sum is at most 9, within the period by Section 3.1. For the substitution, the inner range covers $`0\le z\le c_{i,-}T_a/2`$. The outer range covers $`0\le z\le6`$ before the dead tail since $`(nq/2)\log(1.20)\gt6`$. In these two ranges, respectively,

```math
T\left|\frac{dt}{dz}\right|\ge
\frac1{(B/S)\sqrt{1-2z/(c_{i,+}T_b)}},\qquad
T\left|\frac{dt}{dz}\right|\ge
\frac1{c_{o,+}\sqrt{1+2z/(c_{o,-}T_a)}} .
```

These follow from the endpoint slope bounds in Section 3.1. Multiply the resulting integral by a lower bound for $`d/T`$. For every log-radius interval take the larger of the two resulting lower bounds and subtract the Euler–Maclaurin error.

**Unbounded tail.** Let $`T\ge T_0=14`$. Here $`d/T\ge1`$. The discretization error in $`T(M_q^+/d-1)`$ is bounded by `disc_T_coeff`, using $`T/d=X/2\le1`$. For the last integral in the derivative bound, $`|g'|\le h`$. On $`t\ge1`$ up to $`2L/c`$ and on $`1/2\le t\le1`$, use the two slope lower bounds in Section 3.1 and $`\int_{\mathbb R} h=1`$. On $`0\le t\le1/2`$ use $`h\le e^{-u}`$. Together these give

```math
T\int_0^{2L/c}|g'(u(ct/2))|\,dt
\le\frac{1.2}{\mathop{\mathrm{sinc}}(2\pi\rho)}+\frac2S+
\frac{T_0}2 e^{.75-3c_{i,-}T_0/8}.
```

The last term decreases with $`T_0`$ here. The curvature lower bound uses the same $`z`$ substitution with $`T_a=T_0`$ and the inner square root replaced by 1.

The two saddle tests compare the outer gain with the inner loss after subtracting the integral of $`\mathbf 1_{0\le t\le1}`$ and multiplying by $`T`$. For `tail_lo_gap` the inner loss is bounded below by integrating $`\sigma(-\ell-z)/(B/S)`$ up to $`c_{i,-}T_0/2`$. The outer gain before the dead tail is at most $`\log(1+\Lambda)/c_{o,-}`$ by using $`w=T(t^2-1)/2`$ and $`T\,dt\le dw`$. The dead part costs at most $`(T/c)nD_n\le T_0\Lambda\cdot\texttt{tail\_sum\_Q20}`$ since $`T/c=q\kappa/2\le1`$ here.

For `tail_hi_gap` use the outer lower Jacobian bound through $`z=6`$ and $`\sigma(\ell-z)`$. For the inner loss put $`a_0=c_{i,-}`$, $`F_0(z)=\sigma(-\ell-z)`$ and $`z_0=.35a_0 T_0`$. The upper trial has $`\ell\ge0`$. The loss is at most

```math
T\int_0^1 F_0\big(a_0 T(1-t^2)/2\big)\,dt .
```

On $`z=a_0 T(1-t^2)/2\le z_0`$ use $`T|dt/dz|\le1/(a_0\sqrt{1-2z/(a_0T_0)})`$. For $`z\ge z_0`$ set $`Y=T/T_0`$ and $`t=\sqrt{1-.70/Y}\,v`$. Then $`z-z_0=(a_0T_0/2)(Y-.70)(1-v^2)`$. Using $`F_0(z_0+w)\le(1+e^{-z_0})F_0(z_0)e^{-w}`$ and $`1-v^2\ge1-v`$, this part is at most

```math
T_0 F_0(z_0)\,\frac{2(1+e^{-z_0})}{a_0T_0}\sqrt{\frac{Y}{Y-.70}}
\lt .60\,T_0F_0(z_0).
```

This explains the fixed endpoint term for every $`T\ge14`$. The code checks both tail signs and the prior log range. Finally the [annulus estimate](G2-7-ANNULUS.md) gives $`|\log(\tilde\Lambda/\Lambda_*)|\le\delta_{\rm rad}=.35\cdot10^{-4}`$. Widen the log-radius intervals by this amount. Since $`|h'/h|\le1`$, multiplying all curvature lower bounds by $`e^{-\delta_{\rm rad}}`$ suffices. The checks use the unrounded lower endpoints for $`H_1^+(\tilde\Lambda)\gt.62017`$ and $`H_q^+(\tilde\Lambda)\gt.59425`$ for $`q\ge2`$.

### 3.3 Conjugate pairs for $`q=1`$

Let $`\phi`$ be the continuous phase of $`b`$ with $`\phi(0)=0`$. The identity $`1-se^{ia}=(r_3/r_1)e^{-i\pi j/n}`$ gives $`\phi(c/2)=0`$ with this determination. Reflection gives oddness. For a pair $`x,-x`$ the modulus of the difference between its ratio to the positive model and one equals

```math
D(x;C)=\frac{\sin^2(\phi(x)/2)}{\sinh^2(u(x)/2)+C},
\qquad C=\cos^2(\psi/2).
```

For $`|\psi|\le1.75`$ use the upper bound obtained with $`C=\cos^2(.875)`$. For the modulus estimates below use the auxiliary sum with $`C=1`$. The unpaired samples at 0 and $`n/2`$, when present, have zero phase modulo $`2\pi`$, since $`n`$ is even and $`p`$ is an integer.

**Dead tail.** The bounds for $`Q\le.20`$ are used only where they apply. For $`.20\le Q(x)\le.50`$ and $`x\gt0`$ we have $`x\le.050n`$ and

```math
\frac n2\frac{Q'(x)}{1+Q(x)}
\ge\frac{4\pi\sqrt{.20 K}\cos(.050\pi)}3\gt4 .
```

Indeed $`Q'=4\pi K\sin(2\pi x/n)/n`$ and $`\sin(\pi x/n)\ge\sqrt{.20/(4K)}`$. Thus the positive samples here have successive $`e^u`$ ratios at most $`e^{-4}`$. For $`Q\ge.50`$ use $`n\cdot 1.50^{-n/2}\le132\cdot1.50^{-66}`$. With $`E=e^{.90}1.20^{-66}`$, the entire dead contribution to either sum, and hence to each individual term, is at most

```math
\frac4{(1-E)^2}\left(\frac{E}{1-e^{-4}}+
e^{.90}132\cdot 1.50^{-66}\right)\lt.000061 .
```

This is `dead_phase_q1`. The near-region sum is increased by this bound before taking logarithms.

**Near region.** Differentiating the phase gives

```math
0\le-\phi''(x)=\frac{4\pi^2}{n}
\frac{s(1-s^2)\sin(2\pi x/n)}{|1-se^{2\pi ix/n}|^4}
\le A_{\rm in/out}\,\frac{\kappa^2}{c^2}\,x\qquad (0\le x\le n/2).
```

Use the subscripts $`i`$ inside and $`o`$ outside $`c/2`$. The outer denominator is at least $`(r_3/r_1)^4`$, and the inner one at least $`((r_1-r_2)/r_1)^4`$. Use $`r_1-r_2\le r_3`$, $`r_1-r_2\ge r_3\cos A_{\max}`$, and $`r_3/r_1+r_3/r_2\le1/(3-4\sin^2 a_{\max})+1/(2\cos a_{\max})`$. This gives $`A_o`$ equal to twice this upper bound divided by $`\pi S^2`$ and $`A_i=A_o/\cos^3 A_{\max}`$, as in `A_out_q1` and `A_in_q1`. The same differentiation for $`q\ge2`$ can use $`1+1/(2\cos a_{\max})`$ in place of the sum bound.

On $`[0,c/2]`$ the concave phase lies below $`A_i\kappa^2 x(c^2/4-x^2)/(6c^2)`$, by comparison of second derivatives and endpoints. It follows also that $`|\phi'(c/2)|\le C_p\kappa^2`$ with $`C_p=A_i/12`$. Outside, integrate the second derivative bound twice starting there. With $`\rho_i=C_p/c_{i,-}`$ and $`y=x/c-1/2`$ outside, we obtain

```math
\frac{|\phi(x)|}2\le
\begin{cases}
\kappa\rho_i c_{i,+}w t/2,&0\le x\le c/2,
\\ \kappa T(C_p y+A_o y^2/4+A_o y^3/6),&x\ge c/2.
\end{cases}
```

For the sine squared use the square of that bound. For the denominator take $`\sinh^2(z_+/2)+C`$ with $`z=c_{i,-}w+\ell_{\min}`$ inside, $`z=c_{o,-}w-\ell_{\max}`$ outside and $`z_+=\max(z,0)`$. The endpoints include the radius widening.

For $`c\le10`$, `certify_E_phase_q1_small` uses 28 $`\kappa`$-bins per $`c`$, rechecks the two signs of `M_d`, and sums over the positive grid through index 31. For subsequent samples still in the near region use $`\sin^2\le1`$ and $`\ell-u\ge c_{o,-}w`$ with $`x\ge32`$. Successive $`w`$ increments are at least $`64\kappa/c`$. Thus `tail32` covers the sum, and the first bound covers its supremum.

**From integrals to samples for $`c\ge11`$.** Each of the two continuous majorants is unimodal, so its sum on a grid of step 1 is bounded by its integral plus its supremum. This follows by counting points in each superlevel interval and integrating the count.

To prove unimodality, write the majorant up to a positive factor as $`P(v)^2/(\cosh z_++B_0)`$ with $`B_0=2C-1\ge-.20`$. Inside take $`v=w`$, $`P=v\sqrt{1-2v/T}`$, or $`P=v`$ if bounding $`t`$ by 1. Outside use $`v=y`$, $`P=a_1 v+a_2 v^2+a_3 v^3`$ with coefficients $`C_p,A_o/4,A_o/6`$. In both cases $`z=z(v)`$ equals $`a'v-b'`$ or $`a'v(1+v)-b'`$ with $`a'\gt0`$ and $`b'\le.90`$. When $`P'\le0`$ the majorant is decreasing. On the initial part with $`P'\gt0`$ put $`G=2P'/(Pz')`$. Then $`d\log G/dv\le-1/(3v)`$. Inside, $`vP'/P`$ is nonincreasing. Outside, $`a_2^2\ge a_1a_3`$ gives $`3v((P')^2-PP'')\ge P'P`$ by expansion, and $`z'`$ increases. Thus

```math
\frac{d\log G}{dz}\le-\frac1{6(z+b')}.
```

For $`z\gt0`$, compare $`G`$ with $`f(z)=\sinh z/(\cosh z+B_0)`$. Its log derivative is $`(1+B_0\cosh z)/(\sinh z(\cosh z+B_0))`$. This can be negative only if $`\cosh z\gt5`$, hence $`z\gt2.2`$, where it is at least $`-.20/\sinh z\gt-1/(6(z+.90))`$. The last comparison follows from $`\sinh z\gt1.2(z+.90)`$ there. Consequently $`G/f`$ decreases. For $`z\le0`$ the denominator is constant. This proves at most one change from increasing to decreasing.

**Quadrature.** Inside use $`dx=(T/X)\,dt`$ or $`|dx|=dw/(X\sqrt{1-2w/T})`$. Outside, $`w=2Ty(1+y)`$ and $`dx=dw/(X\sqrt{1+2w/T})`$. Here $`X=\kappa`$, so the integral majorants scale linearly in $`X`$ after extracting the square of the phase bound, while their suprema scale quadratically. On $`T\in[T_a,T_b]`$ take $`X\le\min(\sqrt{42/11},2T_b/11,21/T_a)`$. The routine `certify_E_phase_iv` splits each listed finite bin in two through $`T=22`$, with 80 rectangles in $`t`$ inside and 200 rectangles in $`w`$ through 20 outside.

For the outer polynomial use $`r=\sqrt{1+2w/T}`$ and

```math
Ty=\frac w{1+r},\qquad
Ty^2=\frac w2\,\frac{r-1}{r+1},\qquad
Ty^3=Ty^2\,\frac{r-1}2 .
```

At fixed $`w`$ the first increases and the last two decrease with $`T`$. All three increase with $`w`$. For $`w\ge20`$ use $`Ty,Ty^2\le w/2`$ and $`Ty^3\le w^{3/2}/(2\sqrt{2T_a})`$. Bound $`1/\sinh^2(z/2)`$ by $`4e^{-z}/(1-e^{-z(20)})^2`$, and discard $`1/r\le1`$ in the integral. The squared polynomial is bounded by twice the sum of squares of its linear and $`w^{3/2}`$ bounds. Integrate $`w^2 e^{-c_{o,-}w}`$ and $`w^3 e^{-c_{o,-}w}`$ exactly. The corresponding pointwise envelope decreases past 20, so its initial value is included in the supremum.

For $`T\ge22`$ the outer calculation uses $`T_a=22`$ and $`T_b=\infty`$. Inside discard the factor $`t\le1`$ in the phase bound throughout this case. On $`w\in[0,8.8]`$ the Jacobian is bounded above by its value at $`T=22`$ after removing $`1/X`$. On $`[8.8,.40T]`$ use $`\sqrt5`$ for that bound and integrate the exponential majorant for $`w^2/\sinh^2(z/2)`$ through infinity, as in the outer calculation. The pointwise majorant decreases for $`w\ge8.8`$. On $`t\le\sqrt{.20}`$ use $`.40T\le w\le T/2`$. The integral is then bounded by a constant times $`T^3 e^{-.40 c_{i,-}T}`$, decreasing on this tail.

**Logarithm and modulus.** For $`|\psi|\le1.75`$ the pair bounds hold along the interpolation from zero to the final phase since $`|\sin(\tau\phi/2)|\le\min(1,|\phi|/2)`$ for $`0\le\tau\le1`$. Each ratio lies in a disk centered at 1 of radius at most $`\Delta_{\max}\lt1`$. Dividing the sum bound by $`1-\Delta_{\max}`$ bounds the absolute sum of the continued logarithms.

For $`C=1`$ write $`S_{\rm AMGM}`$ for the sum bound. Relative to the two factors of $`A_+`$, the geometric mean inequality for the squared moduli gives

```math
\frac{|(1+e^{u+i(\psi+\phi)})(1+e^{u+i(\psi-\phi)})|}{(1+e^u)^2}
\le1-2h(u)(1-\cos\psi\cos\phi).
```

Use $`\log(1-y)\le-y`$ and $`D(x;1)=4h(u)\sin^2(\phi/2)`$. For $`|\psi|\le2\pi/3`$ the correction to $`-2H_1^+\sin^2(\psi/2)`$ is at most $`S_{\rm AMGM}/2`$ since $`\cos\psi\ge-1/2`$. For $`2\pi/3\le|\psi|\le\pi`$ the log modulus is at most $`-1.5H_1^++S_{\rm AMGM}`$. The unpaired terms satisfy their individual positive-model bounds. These are exactly the two upper bounds used on the portions outside the positive arc, including when its endpoint is below $`1.75`$.

### 3.4 Conjugate pairs for $`q\ge2`$, Fourier modes and the far arc

The case $`q=1`$ has no modes with $`q\nmid h`$. It retains its separate pair and arithmetic–geometric mean estimates. For $`q\ge2`$ use the [two-sided estimate](G2-4-ROOT-BOUND.md) with $`X=q^2\kappa`$, $`T=cq\kappa/2`$, $`p=j/c`$ and $`\ell=\log\tilde\Lambda`$. The bounds in G2.1–G2.2 give $`(p+1)\pi c/n<.08`$ and $`|\ell|\le.60`$ after widening. In the notation of the note, $`H=2p+1`$ is a geometric parameter, distinct from the curvature $`H_q^+`$.

1. **G2.3.** The phase vanishes at zero and at $`c/2`$. A curvature estimate and pairing at $`\pm x`$ give a logarithmic cost below $`.015`$ for $`|\psi|\le2\pi/3`$.
2. **G2.4.** For $`h>0`$ move the derivative integral upward and for $`h<0`$ move it downward. In each direction choose a horizontal line avoiding small neighborhoods of the numerator roots. The entire rectangle lies above the first pole of the lower denominator. Local inversion bounds the number and height of the near zeros across the two rectangles. The [sum](G2-4-ROOT-BOUND.md#6-summing-the-errors) also accounts for distant residues, both horizontal lines, both sides, and the endpoint corrections when $`q\nmid n`$.
3. **G2.5.** For $`2\pi/3\le|\psi|\le\pi`$ remove the nearest ray from the estimate and compare the full product on its assigned class with that at $`\psi'=\mathop{\mathrm{sgn}}(\psi)2\pi/3`$. The [far-arc estimate](G2-4-ROOT-BOUND.md#7-far-arc-and-g26) bounds the cost of restoring that class even when a factor vanishes.
4. **G2.6–G2.7.** In `certify_hayman_iv` the curvature bins up to $`60`$ and the scaled estimate above $`60`$ use [the pure absolute integral](G2-4-ROOT-BOUND.md#8-interface-to-the-integral-bound) as denominator. The [multiplicative comparison](G2-7-ANNULUS.md) uses cancellation of the three prefactors and bounds the separated root product. The relative cubic error can then be subtracted directly.

---

## 4. Piece G1 (Dirichlet Minor Arcs; `algebra/certify_G1_minor.py`)

### 4.1 Hubbard–Stratonovich Zero-Cancellation Duality Kernel (Lemma G1.1; [harmonic expansion](G1-HARMONICS.md))
The [Gaussian phase derivation](G1-HARMONICS.md) includes the deleted endpoints, the lattice factor $`c/2`$ and the sign in the definition of $`D`$. For harmonic $`r`$ the integral uses $`T=rc\kappa/2`$ and frequency $`\nu=|rj-kc|`$. At a nearest integer $`k`$ the frequency is $`D_r=c\,\mathrm{dist}(rj/c,\mathbb Z)`$. When $`\nu>0`$ put $`t=T/(\pi\nu)`$ and $`\varepsilon=\sqrt{t/(\pi\nu)}`$. The difference of the paired rational functions has a factor $`u^2`$. With $`u=\varepsilon Z`$ the resulting identity is

```math
2\pi^2 \nu^2 D(t\pi\nu, \nu) = \mathbb{E}_{Z \sim \mathcal{N}(0, 1)}\bigl[Z^2 F(t, \varepsilon Z)\bigr], \qquad F(t, u) := \frac{8 t^2\bigl((t^2 + 1)(t^2 - 3) - u^4\bigr)}{D_1(t, u)\, D_2(t, u)},
```

where $`D_1 := ((t+u)^2+1)((t-u)^2+1) \ge \max(2t^2+1, 2u^2+1)`$ and $`D_2 := (t^2+(1+u)^2)(t^2+(1-u)^2) \ge \max(t^2(t^2+2), 2t^2(1+u^2))`$. Consequently, for **all** $`t > 0`$ and **all** $`u \in \mathbb{R}`$,

```math
|F(t, u)| \le \frac{8 t^2(t^4 + 2 t^2 + 3)}{(2t^2 + 1) t^2 (t^2 + 2)} + \frac{8 t^2 u^4}{(2u^2 + 1)\cdot 2t^2(1 + u^2)} \le 12 + 2 = 14.
```

The uniform bound $`|F|\le14`$ controls the Gaussian tail $`|Z|>7`$ by less than $`2\cdot10^{-9}`$. For $`t\le.05`$ the [interval program](algebra/certify_G1_minor.py) estimates the scaled integrand on the central range and charges the complementary Gaussian tail separately, obtaining $`H_D(t)\le24.45912t^2`$. The inverse-square decay at $`t\ge12`$ follows from the [subtracted integral](G1-HARMONICS.md#quantities-bounded-by-the-checker) with $`T=t\pi\nu`$. Its bound is $`4(I_1(T)+Te^{-T})/t^2\le8.4520/t^2`$. On $`.05\le t\le12`$ the program uses a centered interval enclosure, uniform in $`\nu\ge1`$.

### 4.2 Continued fractions and the finite phase error (G1.2–G1.5)

The [continued-fraction estimates](G1-CONTINUED-FRACTIONS.md) start with the frequencies in [the Gaussian phase](G1-HARMONICS.md). They cover ties, zero shifts, the two sides of each remaining pair and the tails in the program. The [finite phase comparison](G1-PHASE.md) bounds the error when returning to the original lattice.

1. **Symmetry normalization:** Since $`D_r`$ is invariant under $`j/c \mapsto (c - j)/c`$, set $`\alpha := \min(\{j/c\}, 1 - \{j/c\}) = [0; a_1, \dots, a_s] \in (0, 1/2]`$ with $`a_1 \ge 2`$ and $`a_s \ge 2`$.
2. **Exact $`D_r^2`$-cancellation identity (see also Jadav’s [integer identity with denominators cleared](https://github.com/Atharvsinh-codez/conjectures/blob/6c8354c70ee58c7902347b7f7a2d2b533f2328ae/lean/ConjecturesCore/BoundaryAndSample.lean#L164)):** For every $`r \ge 1`$ with $`D_r > 0`$, substituting $`t_r = \frac{r c \kappa}{2\pi D_r}`$ gives identically

```math
\frac{1}{4\pi^2}\frac{c}{r D_r^2} H_D(t_r) = \frac{t_r^2 H_D(t_r)}{c\kappa^2 r^3} \le \frac{U_{2H}}{c\kappa^2 r^3}, \qquad U_{2H} := \sup_{u > 0} u^2 H_D(u) \le 9.3423.
```

Summing across all high continued-fraction levels $`k \ge k_2 + 1`$ via $`q_{k_2 + m} \ge F_{m+1} q_{k_2}`$ bounds `CONV + SEMI` simultaneously across all four minor-arc contrapositive branches using the convergent Fibonacci sum $`S_{\mathrm{fib}3} = \sum_{m \ge 1} F_{m+1}^{-3}`$, while backward Fibonacci monotonicity $`D_{k_2 + j} \ge F_{L-j+2} d`$ coupled with forward growth $`t_{k_2 + j} \ge F_{j+1}^2 t_{k_2}`$ bounds `REST(k)` unconditionally across all depths $`L \ge 1`$.
3. **Minor-arc contrapositive boxes (`B1`, `B2a`, `B2b`, `Case A`):** Every point in Box G1 fails at least one of the four inner Piece G3 inequalities ($`M = \frac{c}{r_0 D^2} \ge 10`$, $`r_0 \kappa \le 0.45`$, $`r_0^3 c\kappa^2 \le 60`$, $`\tilde c\tau^2/D^4 = 4\pi^2 M t^2 \ge 45`$) at every convergent $`r_0 = q_k`$. Splitting by the largest level $`k_1`$ with $`t_{k_1} \le 1.50`$ (`B1`: $`k_1 = s - 1`$; `B2a`/`B2b`: $`k_1 \le s - 2`$; `Case A`: $`t_0 > 1.50`$) maps every $`(n, c, j)`$ into finitely many compact parameter boxes plus certified analytic tails, giving $`S^{\mathrm{Gauss}} + S_{k \ne 0} \le 1.25848`$.
4. **Finite-$`n`$ $`m`$-space difference & unit-circle perturbation ([phase comparison](G1-PHASE.md)):** Comparing the exact finite-$`n`$ phase $`\Phi^{\mathrm{ex}}`$ to $`\Phi^G`$ term-by-term in $`m`$-space certifies $`|\Phi^{\mathrm{ex}} - \Phi^G| \le 0.273664`$, yielding $`|\Phi^{\mathrm{ex}}| \le 1.53215 < \pi/2`$. Finally, Lemma G1.5 applies the universal Regime 2 oscillation bound (using $`n\kappa_{\mathrm{trig}} \ge 15\pi^2 S_\alpha^2`$, zero reliance on $`c\kappa^2 \ge 42`$) to certify $`I_{\mathrm{full}}(1)/L^1(1) \ge +0.03784 > 0`$.

---

## 5. Piece G3 ($`D \ne 0`$ Major Arcs; `analyst/certify_G3_ABC_full_iv.py`, `analyst/certify_G3_D_full_iv.py`)

In Box G3, $`r_0 j = c p_0 + D`$ ($`\gcd(p_0, r_0) = 1`$, $`D \ne 0`$), $`\tilde{c} := c/r_0 \ge 10 D^2`$, $`r_0\kappa \le 0.45`$, $`r_0^3 c\kappa^2 \le 60`$, $`\tilde{c}\tau^2 / D^4 \ge 40`$ ($`\tau := c r_0 \kappa`$), and $`c\kappa^2 < 42`$.

### 5.1 Complete Algebraic Proof of the $`(1-w)`$-Free Rational Kernels (Sub-Lemma G3.1)
On $`u \in [-L_n, L_n]`$ ($`L_n := \frac{n}{2c}`$), recall

```math
\zeta(u) := r_0 n \log\left(\frac{r_3/r_1}{1 - s_j e^{2 i u \theta_c}}\right) + i\pi r_0 j - 2\pi i c p_0\left(u + \frac{1}{2}\right), \qquad w(u) := s_j e^{2 i u \theta_c}.
```

Differentiating directly using $`w'(u) = 2 i \theta_c w(u)`$ and $`2\theta_c n = 2\pi c`$ gives

```math
\zeta'(u) = \frac{r_0 n \cdot 2 i \theta_c w}{1 - w} - 2\pi i c p_0 = \frac{2\pi i c\bigl((r_0 + p_0) w - p_0\bigr)}{1 - w} =: \frac{A(u)}{1 - w(u)}.
```

Differentiating $`\zeta'(u)`$ once more using $`A'(u) = 2\pi i c(r_0 + p_0)(2 i \theta_c w) = -4\pi c (r_0 + p_0)\theta_c w`$ yields

```math
\zeta''(u) = \frac{A'(1 - w) + A w'}{(1 - w)^2} = \frac{2\pi i c(2 i \theta_c w)\bigl[(r_0 + p_0)(1 - w) + ((r_0 + p_0) w - p_0)\bigr]}{(1 - w)^2} = \frac{-4\pi c r_0 \theta_c w}{(1 - w)^2} =: \frac{-B w}{(1 - w)^2},
```

where $`B := 4\pi c r_0 \theta_c`$. In particular, we have the exact algebraic relation

```math
A'(u)(1 - w(u)) = -B w(u) - A(u) w'(u) = -B w(u) - (2 i \theta_c) A(u) w(u).
```

From these three exact identities, every factor of $`(1 - w)`$ cancels algebraically in the first three IBP kernels:

1. **First kernel $`W_{1,\mathrm{fin}}`$:**

```math
W_{1,\mathrm{fin}}(u) := -\frac{\zeta''(u)}{\zeta'(u)^2} = -\frac{-B w / (1 - w)^2}{A^2 / (1 - w)^2} = \frac{B w}{A^2}.
```

2. **Second kernel $`W_{2,\mathrm{fin}}`$:** Since $`\frac{\zeta''}{\zeta'^3} = -\frac{W_{1,\mathrm{fin}}}{\zeta'} = -\frac{B w(1 - w)}{A^3}`$, differentiating with the quotient rule and substituting $`A'(1 - w) = -B w - A w'`$ gives

```math
W_{2,\mathrm{fin}}(u) := -\frac{d}{du}\left(\frac{\zeta''}{\zeta'^3}\right) = \frac{d}{du}\left(\frac{B w(1 - w)}{A^3}\right) = \frac{B w'(1 - 2w) A - 3 B w(1 - w) A'}{A^4}
```

```math
= \frac{B w'(1 - 2w) A - 3 B w(-B w - A w')}{A^4} = \frac{3 B^2 w^2 + A B w'(1 + w)}{A^4} = \frac{3 B^2 w^2 + (2 i \theta_c) A B w(1 + w)}{A^4}.
```

3. **Third kernel $`W_{3,\mathrm{fin}}`$:** Writing $`\frac{W_{2,\mathrm{fin}}}{\zeta'} = \frac{3 B^2 w^2(1 - w) + (2i\theta_c) A B w(1 - w^2)}{A^5}`$, applying $`\frac{d}{du}`$ and again substituting $`A'(1 - w) = -B w - A w'`$ (and $`A'(1 - w^2) = (1 + w)(-B w - A w')`$) cancels $`(1 - w)`$ identically:

```math
W_{3,\mathrm{fin}}(u) := \frac{d}{du}\left(\frac{W_{2,\mathrm{fin}}}{\zeta'}\right) = \frac{15 B^3 w^3 + 10(2i\theta_c) A B^2 w^2(1 + w) - 4\theta_c^2 A^2 B w(1 + 4w + w^2)}{A^6}.
```

These exact rational formulas match `W1_free`, `W2_free`, and `CW3_free_*` in `certify_G3_ABC_full_iv.py` and `certify_G3_D_full_iv.py`.

### 5.2 Complete Algebraic Proof of All Four Finite-$`n`$ IBP Identities (Sub-Lemma G3.2)
Fix $`u_0 \in (0, 0.52]`$, $`\Lambda := e^{-\mathop{\mathrm{Re}}\zeta(u_0)}`$, and $`z(u, \theta) := \Lambda e^{\zeta(u) + i\theta}`$. Because $`\mathop{\mathrm{Re}}\zeta(u)`$ is even and strictly decreasing on $`[0, L_n]`$, we have $`|z(u, \theta)| > 1`$ for $`|u| < u_0`$, $`|z(\pm u_0, \theta)| = 1`$, and $`|z(u, \theta)| < 1`$ for $`|u| > u_0`$. Write $`z(\pm u_0, \theta) = e^{i\alpha_\pm(\theta)}`$ where $`\alpha_\pm(\theta) := \mathop{\mathrm{wrap}}_{(-\pi, \pi]}(\mathop{\mathrm{Im}}\zeta(\pm u_0) + \theta)`$, and assume $`\alpha_\pm(\theta) \ne \pm\pi`$ (the non-hit condition enforced on every peak evaluation).

Define piecewise on $`[-L_n, L_n] \setminus \{\pm u_0\}`$:

```math
L_1(u, \theta) := \begin{cases} \log(1 + z^{-1}) & (|u| < u_0), \\ \log(1 + z) & (|u| > u_0), \end{cases} \qquad
M_E(u, \theta) := \begin{cases} \mathop{\mathrm{Li}}_2(-z^{-1}) & (|u| < u_0), \\ -\mathop{\mathrm{Li}}_2(-z) & (|u| > u_0), \end{cases} \qquad
N_E(u, \theta) := \begin{cases} \mathop{\mathrm{Li}}_3(-z^{-1}) & (|u| < u_0), \\ \mathop{\mathrm{Li}}_3(-z) & (|u| > u_0). \end{cases}
```

Since $`\frac{\partial z}{\partial u} = \zeta'(u) z`$, $`\frac{\partial z}{\partial\theta} = i z`$, and $`\frac{d}{dw}\mathop{\mathrm{Li}}_s(w) = \frac{1}{w}\mathop{\mathrm{Li}}_{s-1}(w)`$ (with $`\mathop{\mathrm{Li}}_1(-w) = -\log(1 + w)`$), **every piece satisfies the exact same differential equations on all three subintervals $`(-L_n, -u_0)`$, $`(-u_0, u_0)`$, and $`(u_0, L_n)`$:**

```math
\frac{\partial L_1}{\partial u} = \begin{cases} -\zeta'\frac{1}{1+z} & (|u| < u_0), \\ +\zeta'\frac{z}{1+z} & (|u| > u_0), \end{cases}
\qquad \frac{\partial M_E}{\partial u} = \zeta'(u)\, L_1(u, \theta), \qquad \frac{\partial N_E}{\partial u} = -\zeta'(u)\, M_E(u, \theta),
```

and

```math
\frac{\partial M_E}{\partial \theta} = i\, L_1(u, \theta), \qquad \frac{\partial N_E}{\partial \theta} = -i\, M_E(u, \theta).
```

At the jump points $`u = \pm u_0`$, let $`\Delta_{u_0} F := F(u_0^+) - F(u_0^-)`$ and $`\Delta_{-u_0} F := F((-u_0)^+) - F((-u_0)^-)`$ (noting that crossing $`-u_0`$ goes from outside to inside, reversing sign relative to $`+u_0`$!). For any $`\alpha \in (-\pi, \pi)`$, the exact Fourier/Bernoulli inversion formulas for polylogarithms on the unit circle (Jonquière's identities) give:
1. **$`L_1`$ jump:** $`\log(1 + e^{i\alpha}) - \log(1 + e^{-i\alpha}) = \log(e^{i\alpha}) = i\alpha`$, so $`\Delta_{u_0} L_1 = i\alpha_+(\theta)`$ and $`\Delta_{-u_0} L_1 = -i\alpha_-(\theta)`$.
2. **$`M_E`$ jump:** Using $`\mathop{\mathrm{Li}}_2(-e^{i\alpha}) + \mathop{\mathrm{Li}}_2(-e^{-i\alpha}) = 2\sum_{m=1}^{\infty}\frac{(-1)^m\cos(m\alpha)}{m^2} = \frac{\alpha^2}{2} - \frac{\pi^2}{6}`$ on $`[-\pi, \pi]`$,

```math
\Delta_{u_0} M_E = -\mathop{\mathrm{Li}}_2(-e^{i\alpha_+}) - \mathop{\mathrm{Li}}_2(-e^{-i\alpha_+}) = \frac{\pi^2}{6} - \frac{\alpha_+^2}{2}, \qquad \Delta_{-u_0} M_E = -\left(\frac{\pi^2}{6} - \frac{\alpha_-^2}{2}\right).
```

3. **$`N_E`$ jump:** Using $`\mathop{\mathrm{Li}}_3(-e^{i\alpha}) - \mathop{\mathrm{Li}}_3(-e^{-i\alpha}) = 2i\sum_{m=1}^{\infty}\frac{(-1)^m\sin(m\alpha)}{m^3} = \frac{i}{6}\alpha(\alpha^2 - \pi^2)`$ on $`[-\pi, \pi]`$,

```math
\Delta_{u_0} N_E = \frac{i}{6}\alpha_+(\alpha_+^2 - \pi^2), \qquad \Delta_{-u_0} N_E = -\frac{i}{6}\alpha_-(\alpha_-^2 - \pi^2).
```

At $`u=\pm L_n`$ one has $`|z|=\Lambda(r_3/(r_1+r_2))^{nr_0}`$. The values of $`z`$ at these endpoints agree because its exponential factors have the same period $`2L_n`$. So do $`L_1,M_E,N_E`$ and the rational kernels multiplying them. All outer boundary terms in the integrations by parts below cancel exactly.

Use the [sector branch](G3-SECTORS.md#continuous-logarithms-and-windings) for the complex identities on the peak. Beyond a hit angle, the valley estimate from Identity 1 uses only the real part of the integrated formula. The real part continues through the hit because the local singularity is logarithmically integrable. The [axial shift](G3-VALLEY.md) gives a separate post-hit estimate in the small-radius cases.

Now integrate by parts on $`(-L_n, -u_0) \cup (-u_0, u_0) \cup (u_0, L_n)`$ using the general piecewise IBP formula $`\int_{-L_n}^{L_n} f'(u) g(u)\,du = [fg]_{-L_n}^{L_n} - (\Delta_{-u_0} f) g(-u_0) - (\Delta_{u_0} f) g(u_0) - \int_{-L_n}^{L_n} f(u) g'(u)\,du`$:

- **Identity 1 (1-step `W_1` identity for $`\Psi_{\mathrm{fin}}'(\theta)`$ and $`\Psi_{\mathrm{fin}}(\theta) - \Psi_{\mathrm{fin}}(0)`$):**
  Differentiating $`\Psi_{\mathrm{fin}}(\theta; u_0) = -\log\Lambda - i\theta + \int_{-L_n}^{L_n} \log(1 + z)\,du`$ gives

```math
\frac{\Psi_{\mathrm{fin}}'(\theta)}{i} = -1 + \int_{-L_n}^{L_n} \frac{z}{1 + z}\,du = (2u_0 - 1) + \int_{-L_n}^{-u_0} \frac{z}{1+z}\,du - \int_{-u_0}^{u_0}\frac{1}{1+z}\,du + \int_{u_0}^{L_n}\frac{z}{1+z}\,du = (2u_0 - 1) + \int_{-L_n}^{L_n} \frac{\partial L_1}{\partial u}\frac{1}{\zeta'(u)}\,du.
```

Applying piecewise IBP with $`f = L_1`$ and $`g = 1/\zeta'`$ (where $`g' = -\zeta''/\zeta'^2 = W_{1,\mathrm{fin}}`$) gives

```math
\frac{\Psi_{\mathrm{fin}}'(\theta)}{i} = (2u_0 - 1) - \frac{i\alpha_+(\theta)}{\zeta'(u_0)} + \frac{i\alpha_-(\theta)}{\zeta'(-u_0)} - \int_{-L_n}^{L_n} L_1(u, \theta)\, W_{1,\mathrm{fin}}(u)\,du.
```

Integrating $`\Psi_{\mathrm{fin}}'(t) = i(\cdots)`$ from $`t = 0`$ to $`\theta`$ and using $`\int_0^\theta i L_1(u, t)\,dt = M_E(u, \theta) - M_E(u, 0)`$ yields **Sub-Lemma G3.2(1)** identically:

```math
\Psi_{\mathrm{fin}}(\theta) - \Psi_{\mathrm{fin}}(0) = i(2u_0 - 1)\theta + \int_0^\theta\left(\frac{\alpha_+(t)}{\zeta'(u_0)} - \frac{\alpha_-(t)}{\zeta'(-u_0)}\right)\,dt - \int_{-L_n}^{L_n}\bigl(M_E(u, \theta) - M_E(u, 0)\bigr)\,W_{1,\mathrm{fin}}(u)\,du.
```

- **Identity 2 (2-step `W_2` identity for $`g_{1,\mathrm{fin}}(u_0)`$):**
  Setting $`\theta = 0`$ in Identity 1 and applying piecewise IBP to $`-\int L_1 W_{1,\mathrm{fin}}\,du = -\int \frac{\partial M_E}{\partial u}\bigl(\frac{W_{1,\mathrm{fin}}}{\zeta'}\bigr)\,du`$ with $`g = -\frac{W_{1,\mathrm{fin}}}{\zeta'} = \frac{\zeta''}{\zeta'^3}`$ (so $`-g' = W_{2,\mathrm{fin}}`$) produces the jump term $`-\Delta_{u_0} M_E \cdot \frac{\zeta''(u_0)}{\zeta'(u_0)^3} - \Delta_{-u_0} M_E \cdot \frac{\zeta''(-u_0)}{\zeta'(-u_0)^3} = (\frac{\alpha_+(0)^2}{2} - \frac{\pi^2}{6})(\frac{\zeta''(u_0)}{\zeta'(u_0)^3} - \frac{\zeta''(-u_0)}{\zeta'(-u_0)^3})`$ (using $`\alpha_-(0) = -\alpha_+(0)`$ by conjugation symmetry $`\zeta(-u)=\overline{\zeta(u)}+2\pi iD`$) plus $`+\int_{-L_n}^{L_n} M_E(u, 0)\, W_{2,\mathrm{fin}}(u)\,du`$, proving **Sub-Lemma G3.2(2a)** identically.
- **Identity 3 (2-step `W_2` and 3-step `W_3` identities for $`\Psi_{\mathrm{fin}}''(\theta)`$):**
  Differentiating Identity 1 with respect to $`\theta`$ (using $`\alpha_\pm'(\theta) = 1`$ and $`\frac{\partial L_1}{\partial\theta} = \frac{i}{\zeta'}\frac{\partial L_1}{\partial u}`$) gives

```math
\Psi_{\mathrm{fin}}''(\theta) = \left(\frac{1}{\zeta'(u_0)} - \frac{1}{\zeta'(-u_0)}\right) + \int_{-L_n}^{L_n} \frac{\partial L_1}{\partial u}\left(\frac{W_{1,\mathrm{fin}}}{\zeta'}\right)\,du.
```

Applying piecewise IBP with $`f = L_1`$ and $`g = \frac{W_{1,\mathrm{fin}}}{\zeta'} = -\frac{\zeta''}{\zeta'^3}`$ ($`-g' = -W_{2,\mathrm{fin}}`$) gives **Sub-Lemma G3.2(2b)**:

```math
\Psi_{\mathrm{fin}}''(\theta) = \left(\frac{1}{\zeta'(u_0)} - \frac{1}{\zeta'(-u_0)}\right) + i\left(\frac{\alpha_+(\theta)\zeta''(u_0)}{\zeta'(u_0)^3} - \frac{\alpha_-(\theta)\zeta''(-u_0)}{\zeta'(-u_0)^3}\right) - \int_{-L_n}^{L_n} L_1(u, \theta)\,W_{2,\mathrm{fin}}(u)\,du.
```

Integrating $`-\int \frac{\partial M_E}{\partial u}\bigl(\frac{W_{2,\mathrm{fin}}}{\zeta'}\bigr)\,du`$ by parts one more time (using $`\frac{d}{du}(W_{2,\mathrm{fin}}/\zeta') = W_{3,\mathrm{fin}}`$) immediately gives **Sub-Lemma G3.2(3)**:

```math
\Psi_{\mathrm{fin}}''(\theta) = -H_{\mathrm{fin}0} + B_{1,\mathrm{fin}}(\theta) + B_{2,\mathrm{fin}}(\theta) + \int_{-L_n}^{L_n} M_E(u, \theta)\, W_{3,\mathrm{fin}}(u)\,du.
```

- **Identity 4 (Parabola $`\mathop{\mathrm{Li}}_3 / W_2`$ identity in `_check_par_li3_id`):**
  For the parabola model $`\zeta_{\mathrm{par}}(u) = -\tau u^2 + i(\pi + 2\pi u)`$, $`W_{1,\mathrm{par}}/\zeta_{\mathrm{par}}' = -\frac{\zeta_{\mathrm{par}}''}{\zeta_{\mathrm{par}}'^3} = -\frac{\tau/4}{(\tau u - i\pi)^3}`$ has derivative $`W_{2,\mathrm{par}}(u)`$. Integrating $`-\int (M_E(u,\theta) - M_E(u,0)) W_{1,\mathrm{par}}\,du = \int \frac{\partial}{\partial u}(N_E(u,\theta) - N_E(u,0))\frac{W_{1,\mathrm{par}}}{\zeta_{\mathrm{par}}'}\,du`$ by parts once using the exact $`N_E`$ jump $`\Delta_{\pm u_0} N_E = \pm\frac{i}{6}\alpha_\pm(\alpha_\pm^2 - \pi^2)`$ yields

```math
-\int (M_E(u,\theta) - M_E(u,0))\, W_{1,\mathrm{par}}(u)\,du = \bigl(b_N(\theta) - b_N(0)\bigr) - \int (N_E(u,\theta) - N_E(u,0))\, W_{2,\mathrm{par}}(u)\,du,
```

where $`b_N(\theta) = \frac{-i\tau}{24}\left(\frac{\alpha_+(\theta)(\pi^2 - \alpha_+(\theta)^2)}{(\tau u_0 - i\pi)^3} - \frac{\alpha_-(\theta)(\pi^2 - \alpha_-(\theta)^2)}{(-\tau u_0 - i\pi)^3}\right)`$. This proves the exact identity algebraically (and Part 0 of `certify_G3_D_full_iv.py` independently sanity-checks code transcription to $`< 10^{-8}`$).
- **Identity 5 (Exact harmonicity):** Because $`\Psi_{\mathrm{fin}}(\log\Lambda + i\theta)`$ is holomorphic in $`s = \log\Lambda + i\theta`$, $`\frac{\partial}{\partial(\log\Lambda)}(\frac{1}{i}\frac{\partial\Psi_{\mathrm{fin}}}{\partial\theta}) = -\frac{\partial^2\Psi_{\mathrm{fin}}}{\partial\theta^2}`$. By the chain rule with $`\log\Lambda(u_0) = -\mathop{\mathrm{Re}}\zeta(u_0)`$, taking real parts at $`\theta = 0`$ gives

```math
\frac{d}{du_0} g_{1,\mathrm{fin}}(u_0) = \bigl(-\mathop{\mathrm{Re}}\Psi_{\mathrm{fin}}''(0; u_0)\bigr)\cdot\bigl(-\mathop{\mathrm{Re}}\zeta'(u_0)\bigr).
```

### 5.3 Sector normalization, residues and box parameters (G3.3–G3.4)

1. **Sector identity.** Write $`z_\nu=(-1)^j w_\nu=\lambda\exp(i((2\nu+1)\pi+\theta)/r_0)`$. Then $`z_\nu^{r_0}=-\Lambda e^{i\theta}`$. With $`U=\prod_{t=1}^{c-1}a_t^{-1}`$, the [finite sector calculation](G3-SECTORS.md#exact-sector-formula) gives

```math
F_{\mathrm{pure}}(w_\nu)
=|U|\exp\big(\tilde c\,\Psi_{\mathrm{fin}}+E_\nu+i\pi\Gamma_\nu\big).
```

The calculation specifies the logarithms in $`\Psi_{\mathrm{fin}}`$ and determines $`\Gamma_\nu`$ by counting endpoint windings. The phase factor is one on $`|\mathop{\mathrm{Im}}\zeta(-u_0)|+|\theta|\lt\pi`$, using the **unwrapped** imaginary part. Elsewhere use the modulus bound. The same positive factor $`|U|`$ and Jacobian $`1/r_0`$ occur in both integrals and cancel in their ratio.

2. **Residues.** The [two signs of the Fourier index](G3-SECTORS.md#all-fourier-modes-by-residues) use interior and exterior residues respectively. The latter include the term $`-n\log(1-(-1)^c s_j^n)`$. The total absolute error from this term and the roots with $`|\mathop{\mathrm{Im}} u|\ge r_0/2`$ is [bounded](G3-SECTORS.md#uniform-remainder-beyond-the-strip) by $`1.4\cdot10^{-11}`$. It fits within the allowance $`100e^{-9\pi}/(1-e^{-9\pi})`$ alone. The remaining roots require [separate height and counting bounds](G3-NEAR-POLES.md).

3. **Passage from $`(n, c, j, r_0, D)`$ to the G3-A/B/C/D boxes (`make_params` in `certify_G3_D_full_iv.py`):** On any box $`(\tau \in [\tau_a, \tau_b],\, \tilde{c} \in [\tilde{c}_{\mathrm{lo}}, \tilde{c}_{\mathrm{hi}}])`$ with $`|D| = 1`$:
   - From $`\tau = \tilde{c} r_0 (r_0\kappa) \le 0.45\,\tilde{c}_{\mathrm{hi}} r_0`$, the integer $`r_0`$ satisfies $`r_0 \ge r_{0,\min} := \lceil \tau_a / (0.45\,\tilde{c}_{\mathrm{hi}}) \rceil`$;
   - Hence $`c = r_0 \tilde{c} \ge c_{\min} := \max(r_{0,\min}\tilde{c}_{\mathrm{lo}},\, \tau_a / 0.45)`$, and $`\kappa = \tau / (c r_0) \le \min(0.45/r_{0,\min},\, \tau_b/c_{\min})`$;
   - For the perturbation parameter $`r_0 c \kappa^2`$, $`r_0 = 1 \implies r_0 c\kappa^2 = c\kappa^2 < 42`$ while $`r_0 \ge 2 \implies r_0 c\kappa^2 = (r_0^3 c\kappa^2)/r_0^2 \le 60/4 = 15 < 42`$, and $`r_0 c\kappa^2 = \tau\kappa = \tau^2/(\tilde{c} r_0^2) = \tilde{c}(r_0\kappa)^2`$, yielding the exact uniform box ceiling

```math
r_0 c \kappa^2 \le \min\left(42,\; 0.45\,\tau_b,\; \frac{\tau_b^2}{\tilde{c}_{\mathrm{lo}} r_{0,\min}^2},\; 0.2025\,\tilde{c}_{\mathrm{hi}}\right).
```

   - With $`|D|\ge2`$ set $`s=\tau u_0/(\pi|D|)`$ at the **actual trial point**. The [endpoint calculation](G3_A.md) brackets a root of $`g_1`$ before splitting at $`s=2`$. It keeps the real and imaginary components of each finite jump term and controls the tails separately. With $`|D|=1`$ use C for $`0<\tau\le1.05`$, D for $`1.05\le\tau\le40`$ and B for $`\tau\ge40`$. The three bands in D have 3, 7 and 27 consecutive intervals. The lower bound tested after the annulus perturbation is $`0.05`$.

### 5.4 Absolute phase in the G3-D comparison

Write $`a=\pi c/n`$, $`b=\pi j/n`$, $`X=\sin b`$, $`Y=\sin(a+b)`$ and $`s=X/Y`$. Let $`A`$ be the upper bound for $`a+b`$ used in `box_geom`, and $`S=\sin A/A`$. Here $`0<a<b`$ and $`a+b\le A<\pi/2`$. For $`D=1`$ the phase relative to the parabola is

```math
E(u)=r_0\left[n\arg\frac{1}{1-s e^{2iau}}-2\pi j u\right].
```

The argument is continuous since $`s<1`$. It gives $`E(0)=0`$ and $`E(1/2)=0`$ since $`Y-X e^{ia}=\sin(a)e^{-ib}`$. The modulus is normalized at $`u_0`$, but the phase at that point generally differs from the parabolic phase. Direct differentiation gives

```math
E''(u)=-4\pi a c r_0\,\frac{s(1-s^2)\sin(2au)}{|1-se^{2iau}|^4},
\qquad
|E''(u)|\le K u,\quad
K=8\pi a^2 c r_0\frac{s(1+s)}{(1-s)^3}\quad (u\ge0).
```

Both functions $`Ku(1/4-u^2)/6\pm E(u)`$ are concave on the positive half-line and vanish at $`0`$ and $`1/2`$. They are nonnegative between these two points. Beyond $`1/2`$, the secant through the two zeros bounds both functions above by zero. Oddness gives the same absolute estimate on the negative half-line. For $`D=-1`$ reflect the coordinate to compare phases modulo $`2\pi`$. The error changes sign, preserving its magnitude.

Using $`\kappa=2\pi XY/\sin a`$, $`X\ge bS`$, $`Y\ge(a+b)S`$ and $`Y-X\ge a\cos A`$ gives

```math
\frac{K}{6r_0c\kappa^2}
=\frac{a^2\sin^2 a}{3\pi(Y-X)^3}\left(\frac1X+\frac1Y\right)
\le\frac{a/b+a/(a+b)}{3\pi S\cos^3 A}
\le\frac{1}{2\pi S\cos^3 A}.
```

Thus every bin $`l\le |u|\le h`$ in `dzeta_err_bound` uses

```math
|E(u)|\le\frac{r_0c\kappa^2\,h}{2\pi S\cos^3 A}
\max\bigl(|1/4-l^2|,|1/4-h^2|\bigr).
```

The real part still uses a difference anchored at $`u_0`$. The regression in `check_absolute_phase` evaluates both components directly for $`(n,c,j,r_0,p_0)=(32000,30,31,1,1)`$ at $`u_0=0.42`$, at the [review point](https://github.com/1337isnot1337/solved-conjectures/pull/1105#pullrequestreview-6426432039) $`u=0.419`$, and at two exterior points.

For G3-A use the [signed projections](G3_A.md). The other cases use the [G3-B and G3-C estimates](G3-BC.md) and the [small-radius G3-D bounds](G3-D-CURVATURE.md). In particular the projections are estimates for individual real and imaginary parts. A relative bound for a complex number alone would give no relative error control on a small component.

#### From the phase enclosure to the kernels

Reflect by $`u=\sigma x`$ with $`\sigma=D=\pm1`$. Keep $`a=\theta_c`$, $`s=s_j`$ and write $`A_{\rm num}`$ for the numerator in Section 5.1, to distinguish it from the angle bound. Put

```math
\begin{aligned}
w&=s e^{2i\sigma ax},\quad P=\sigma A_{\rm num}(\sigma x)/(1-s),\quad P_0=-2\tau x+2\pi i,
\\ \delta_0&=r_0(cs/(1-s)-j),\quad e=2\pi as/(\kappa(1-s)^2),\quad \gamma=a/(1-s),
\\ B_*&=(1+p_0/r_0)(1-s)=1-\frac{(D+\delta_0)(1-s)}{cr_0}.
\end{aligned}
```

Using the double-angle identity in $`w-s`$ gives

```math
P=2\pi i(1+\sigma\delta_0)
-2\tau e B_*x\big(\mathrm{sinc}(2ax)+i\sigma ax\,\mathrm{sinc}^2(ax)\big).
```

For $`0\le\delta_0\le\Delta`$, $`|B_*-1|\le(1+\Delta)/(2c)`$ since $`s\gt1/2`$. The imaginary errors in $`P-P_0`$ have opposite signs. Thus `eps_P_bound` uses the larger of the two bounds. For the real part use $`|1-\mathrm{sinc}(2ax)|\le(2ax)^2/6`$ and the bounds on $`e`$ from `box_geom`. Divide both errors by $`|P_0|`$ and combine them in quadrature for $`\epsilon\ge|P/P_0-1|`$.

Set $`C_*=2\tau e\exp(2i\sigma ax)`$. The reflected identities are

```math
W_1=C_*/P^2,\qquad W_2=3 C_*^2/P^4+2i\sigma\gamma C_*(1+w)/P^3 .
```

Their parabolic values are $`2\tau/P_0^2`$ and $`3(2\tau)^2/P_0^4`$. Use $`|(P_0/P)^k-1|\le(1-\epsilon)^{-k}-1`$ by the binomial series. Since $`1-e_-\le e_+-1`$ for the endpoints in `box_geom`, for $`m=1,2`$ we have $`|e^m\exp(2im\sigma ax)-1|\le e_+^m-1+2ma|x|`$. Combining the two relative errors and their product bounds the first term in each kernel. For the second term of $`W_2`$ use $`|1+w|\le2`$ and $`|P|\le(1+\epsilon)|P_0|`$. Dividing by the parabolic modulus costs at most $`(1-\epsilon)^{-4}(4/3)e_+\gamma(1+\epsilon)|P_0|/(2\tau)`$. These are `rel_W1` and `rel_W2`.

At the right endpoint write $`\zeta'_{\rm reflected}(u_0)=-a_0+i b_0`$, $`\delta=1/2-u_0`$ and let $`2\pi\delta_f`$ be the phase increment from $`u_0`$ to $`1/2`$. Combining the two terms in the first jump gives

```math
T_1=-\frac{2\delta a_0^2}{a_0^2+b_0^2}
+\frac{2b_0(2\pi\delta_f-b_0\delta)}{a_0^2+b_0^2}.
```

The drift estimate bounds the variation of the imaginary derivative here by $`2\pi C_{D2}r_0 c\kappa^2\max(u_0,1/2)^2`$. Multiply by $`|\delta|`$ for the residual in parentheses. For the next jump bound $`|\zeta'_{\rm reflected}/P_0-1|\le\epsilon_z`$ using the real derivative range and the imaginary error $`2\pi\max(\Delta,C_{D2}r_0 c\kappa^2 u_0^2)`$. Thus $`-W_1/\zeta'_{\rm reflected}`$ differs from its parabolic value by at most $`(1+\mathrm{rel}_{W_1})/(1-\epsilon_z)-1`$ times the **complex modulus** of that value. Project after bounding this error.

#### Angular and radial differences

On a cell lying entirely inside or entirely outside the endpoint take $`Z=z^{-1}`$ or $`Z=z`$, respectively, with the angular shift included. Interpolate the logarithm of $`Z`$ linearly between the parabolic and exact values, using the absolute phase enclosure above. Its length is at most $`\eta`$, the result of `dzeta_err_bound`. The radial bounds at both ends give $`|Z|\le r\le1`$ on the segment. For $`L=\log(1+Z)`$ and $`\mathcal D=Z\,d/dZ`$, take $`d`$ a lower bound on $`|1+Z|`$ also valid at all smaller radii. Then

```math
|L|\le\min(-\log(1-r),r/d),\quad
|\mathcal D L|\le r/d,\quad
|\mathcal D^2 L|\le r/d^2,\quad
|\mathcal D^3 L|\le 2r/d^3.
```

The second bound for $`|L|`$ follows by radial integration. A valid $`d`$ is the larger of $`1-r`$ and $`\sin(\min(\pi/2,\beta))`$, with $`\beta`$ a lower bound on the distance to the nearest odd multiple of $`\pi`$ over the phase interval. For angular derivatives this interval includes the intervening shifts between $`-\theta`$ and $`\theta`$. Near a radial hit, use $`-\log |Z|\ge\alpha|x-u_0|`$ and integrate the majorant $`\log((1+y)/y)`$ at $`y=\alpha|x-u_0|`$ with primitive $`(1+y)\log(1+y)-y\log y`$. This is `int_mlog_ub`.

For an angular function $`F`$ put

```math
\mathcal E F=\tfrac12(F(t)+F(-t))-F(0),\qquad
\mathcal O F=\tfrac12(F(t)-F(-t))-tF'(0).
```

Reflection in $`x`$ conjugates the kernels. Thus the real change uses $`\mathcal E`$ and the imaginary change after subtracting the slope uses $`\mathcal O`$ on the positive half. By Taylor's theorem their bounds on $`[-t,t]`$ are
$`\min(2\sup |F|,t^2\sup|F''|/2)`$ and
$`\min(\sup|F|+t|F'(0)|,t^3\sup|F'''|/6)`$.
For the signed polylogarithms $`M,N`$ in Section 5.2, differentiation by $`\mathcal D`$ lowers the order by one, with signs fixed by the choice of $`Z`$. Use $`|\mathrm{Li}_k(-Z)|\le\mathrm{Li}_k(r)\le r\zeta(k)`$ for $`k=2,3`$.

To compare an angular difference of $`M W_1`$ add and subtract the finite $`M`$ times the parabolic $`W_1`$. This gives the parabolic kernel modulus times the sum of two terms. The first is $`\eta`$ times a bound on the same angular difference of $`L`$ along the interpolation. The second is `rel_W1` times a bound for the difference of $`M`$ at the finite endpoint. For $`g_1`$ and $`\Psi''`$, use the same decomposition for $`L`$, with $`\mathcal D L`$ in its error and kernels $`W_1,W_2`$, respectively. On a cell straddling $`u_0`$ bound both integrals separately. This costs $`(2+\mathrm{rel}_{W_1})|W_{1,\mathrm{par}}|`$ times the bound on the $`M`$ difference, and $`|W_{2,\mathrm{par}}|`$ times the bound on the omitted parabolic $`N`$ difference, before doubling. The endpoint interval in `delta_fin_iv` covers the possible phases there.

The parabolic $`\mathrm{Li}_3`$ series uses $`\cos(mt)-1`$ and $`\pm i(\sin(mt)-mt)`$, with the minus sign inside and the plus sign outside. For the tail past $`m=M_0`$ use $`\sum_{m>M_0}m^{-k}\le M_0^{1-k}/(k-1)`$ for $`k>1`$ with $`r^{M_0+1}`$, or the geometric series for $`r<1`$, and $`|\cos y-1|\le y^2/2`$, $`|\sin y-y|\le |y|^3/6`$. In the region before the first hit the two $`N`$ jump terms follow by expanding Identity 4 with $`J=\tau/(\tau u_0-i\pi)^3`$. They are $`\pi\delta\,\mathrm{Im}(J)t^2/2`$ for the real term and $`\mathrm{Re}(J)t^3/12`$ for the imaginary remainder. The one-step real boundary drop is $`H_0(t^2/2-\pi(t-\pi(1-2|\delta_f|))_+)`$. It increases up to the hit and decreases from there to $`\pi`$.

Finally, $`Q=|P|=|\zeta'|\sqrt{1+T}`$ is at least $`2\pi(1-\Delta)`$. In $`T\le.05`$ the [near-pole estimate](G3-NEAR-POLES.md) adds a positive quadratic term in $`x`$ to the lower bound on $`Q^2`$. The kernel formulas give
$`|W_1|\le 2\tau e_+/Q^2`$ and $`|W_2|\le3(2\tau e_+)^2/Q^4+8\gamma\tau e_+/Q^3`$.
Starting at $`x=L_0>u_0`$ in this region the integrated radial weight is at most $`\exp(-c_5\tau(L_0^2-u_0^2))/(2c_5\tau L_0)`$ by inserting $`x/L_0\ge1`$ in the Gaussian integral. For $`T>.05`$ use $`n((1+T_{\rm in})/1.05)^{n/2}`$ for the two sides together, with monotonicity checked at the lower endpoint for $`n`$. This gives the tail estimates in `W1_W2_fin_tail_ub`.

### 5.5 Valley estimates for G3-C and the harmonic tails of G3-D

Write $`d=\tilde c`$, $`X=d\tau/(2\pi^2)`$ and $`\tau\le\tau_b`$. The construction takes $`u_0`$ at least as large as $`\min(U,c_u/(d\tau^3)^{1/4})`$. If the unscaled drop is at least $`c_{\rm drop}d\tau u_0^2`$, the lower bound from this choice is

```math
c_{\rm drop}\min\left(2\pi^2 U^2 X,\frac{\sqrt{2}\,\pi c_u^2}{\tau_b}\sqrt X\right).
```

The [axial estimate](G3-VALLEY.md) supplies the drop coefficient. The first expression is linear in $`X`$, the second is proportional to $`\sqrt X`$, and both increase. On a finite bin use the smaller value at the left endpoint. The code writes the linear term, including $`c_{\rm drop}`$, as `drop_floor * Xa / X_min`. On the infinite tail the extra weight is $`\sqrt X`$. For $`a>0`$ and $`b\in\{1/2,1\}`$ the function $`\sqrt X\exp(-a X^b)`$ decreases once $`a X^b>1`$. Both programs check this sufficient condition at the start of the tail. The larger of the two weighted upper bounds then decreases too.

In G3-C, $`\tau=1.05`$ and $`d=40/\tau^2`$ give a linear term of $`6.72`$ before the common factor. The square-root term exceeds $`8.74`$. In D1-H take $`d=115`$, $`\tau=1.05`$, $`\tau_b=1.25`$, $`U=0.24`$ and $`c_u=1.08`$. The linear term is $`6.9552`$ and the other term exceeds $`10.25`$. In each example the larger exponent would overstate the guarantee.

### 5.6 Integral comparison in cases G3-A, B and C

Here is the passage to `certify_positivity_all_X` in the [interval program](analyst/certify_G3_ABC_full_iv.py). Divide each pure sector by $`|U|\exp(\tilde c\,\Re\Psi_{\rm fin}(0))`$, the same positive factor for all sectors. Write $`F`$ for the normalized function, $`t=|\theta|`$ and $`E(t)`$ for the bound on the logarithmic error. The scale $`X`$ is $`\tilde c H_0`$ in [A](G3_A.md) and [B](G3-BC.md) and $`\tilde c\,\tau/(2\pi^2)`$ in C. Let $`g,\epsilon,K`$ be `g1_mis`, `eps_im2` and `K3_im`.

On the central arc the winding factor is one. The first derivative of the main phase at the center has absolute value at most $`\sqrt{gX}`$. The bound on its second derivative at distance $`v`$ is $`X(\epsilon+Kv)`$. Integrating twice and adding the error gives

```math
|\arg F|\le P(t)=E(t)+\sqrt{gX}\,t+\epsilon Xt^2/2+KXt^3/6.
```

The real curvature bounds similarly give

```math
\exp(-E(t)-c_{\rm hi}Xt^2/2)\le|F|\le
\exp(E(t)-c_{\rm lo}Xt^2/2).
```

Where $`P(t)\lt\pi/2`$, multiply the lower modulus by $`\cos P(t)`$ to bound the real part from below. Elsewhere subtract the upper modulus. Between the central arc and the first hit use the upper Gaussian with the valley factor. Beyond the hit use the [valley drop](G3-VALLEY.md). Extending a positive error integral over a larger arc only increases this cost.

Below $`X=25`$ the program uses 60 intervals in $`X`$ and 60 in $`t`$ on the central arc. For $`X\ge25`$, set $`z=t\sqrt X`$. The program checks that $`0\le z\le1.55`$ lies inside the central arc and uses

```math
\int_a^\infty e^{-cz^2/2}\,dz\le\frac{e^{-ca^2/2}}{ca}
\qquad (c,a>0)
```

for the Gaussian tails, by inserting the factor $`z/a\ge1`$. The common Jacobian cancels in the ratio. The same bounds apply on both halves of every sector. Divide the resulting positive lower bound for the real integral by the upper bound for the absolute integral, then subtract the [annulus loss](G3-ANNULUS.md).
