# Passing from the pure integral to the cubic in G3

This calculation applies to all cases of [G3](PROOF.md) in Atharvsinh Jadav’s argument. OpenAI Codex supplied the estimate during [review](REVIEW.md). The two interval programs use the [same numerical bounds](analyst/g3_annulus.py). The algebraic cancellation is the one in [G2.7](G2-7-ANNULUS.md#exact-cancellation).

Use $`a=\theta_c`$, $`b=\psi_j`$, $`A=a+b`$, $`T=R_z/R_y`$, $`Q=T^{131/132}`$ and $`\varepsilon=10^{-5}`$. In this section $`L(\lambda)`$ denotes the angular mean of $`|F_{\rm pure}|`$ at radius $`\lambda`$, while $`I_{\rm pure}`$ and $`I_{\rm full}`$ denote the real angular means of the two integrands. We show that for each radius $`\lambda_*`$ used to estimate the pure integral there is a nearby $`\tilde\lambda`$ with

```math
\frac{I_{\rm full}(\tilde\lambda)}{L(\lambda_*)}
\ge \frac{I_{\rm pure}(\lambda_*)}{L(\lambda_*)}-3\cdot 10^{-16}.
```

## Uniform decay

We have $`0\lt a\lt b\lt \pi/2`$, $`A\lt2\pi/3`$ and $`\sin A\le\kappa/(2\pi)\le .45/(2\pi)`$. Hence $`A\lt.072`$. Put $`S=\mathrm{sinc}(.072)\gt.999`$ and $`C=\cos(.072)\gt.997`$. Integrating the cotangent on $`[b,A]`$ gives $`R_y\le\exp(-c\pi\cot A)\lt10^{-5}`$. The midpoint bound on $`[a,b]`$ gives

```math
-\log T\ge (j-c)\pi\cot(A/2)\ge\frac{2\pi\cos(.036)}{A}\gt87.
```

In particular $`T\lt10^{-35}`$. Since $`\kappa\ge2\pi^2 S^2j(j+c)/(nc)`$ and $`2j^2\gt c(j+c)`$,

```math
42\gt c\kappa^2\gt \frac{2\pi^4 S^4(j+c)^3}{n^2},
\qquad
A\lt \pi\left(\frac{42}{2\pi^4S^4}\right)^{1/3} n^{-1/3}
\lt .61\pi n^{-1/3}.
```

Consequently $`Q\le\min(\exp(-83),\exp(-3n^{1/3}))`$. Up to $`n=50000`$ use the first bound. Beyond that point $`n^3\exp(-3n^{1/3})`$ is decreasing by logarithmic differentiation. Both estimates give $`n^3 Q\lt1.3\cdot10^{-22}`$.

## Trial radii

In [the finite sector formula](G3-SECTORS.md) we have $`\lambda_*^{r_0}=\exp(-\mathrm{Re}\,\zeta(u_0))`$. Write $`s_j=\sin b/\sin A`$. For $`0\le u\le.52`$, direct differentiation gives

```math
-\mathrm{Re}\,\zeta'(u)=2\tau u\,
 \frac{a\sin a}{(\sin A-\sin b)^2}
 \frac{\mathrm{sinc}(2au)}{1+4s_j\sin^2(au)/(1-s_j)^2}.
```

The product of the two fractions lies in $`[0,1.01]`$ because $`\sin A-\sin b\ge aC`$. Using $`\mathrm{Re}\,\zeta(1/2)=0`$ gives $`\log\lambda_*\le 1.01\tau(u_0^2-1/4)_+/r_0`$, where the subscript means positive part.

- For [A](G3_A.md#bracketing-and-the-reciprocal-tail) only $`u_0\gt1/2`$ needs consideration. Set $`s=\tau u_0/(\pi|D|)`$ and $`\gamma=|D|(u_0-1/2)`$. The upper end of the bracket gives $`\gamma\le\min(.030,.40/s^2)`$ throughout it since the cap is nonincreasing. Thus $`\tau(u_0^2-1/4)=\pi s\gamma(1+1/(2u_0))\le2\pi\sqrt{.012}`$.
- For [B](G3-BC.md), $`u_0\le1/2+.80/\tau\le.52`$, giving $`\tau(u_0^2-1/4)\le.80(1.02)`$.
- For C and D use $`\tau\le40`$ and $`u_0\le.52`$.

All give $`0\lt\lambda_*\le3`$. We do not need a positive lower bound independent of the parameters.

## Product on the shifted circle

For $`|w|\le3.01`$ in Lemma 4.2 use $`\rho_x=4R_y^2T`$ and $`u_y=4T`$. The other two factors in each of the strict inequalities have product at least $`.99\gt 3.01/4`$. The range and separation conditions follow from $`R_y\lt10^{-5}`$ and $`T\lt10^{-35}`$. Thus

```math
D_y=\frac{u_y+\rho_x}{1-\rho_x}\le4.01T,\quad
|\delta_z|\le\frac{3\rho_x+D_y}{1-3\rho_x-D_y}\le5T,\quad
n|\varepsilon_s|\le\frac{D_y}{1-D_y}\le5T.
```

For all indices, including the small and boundary roots, $`|a_k^{\rm alg}|\le r_2/(r_1-r_2)\le T^{-1/n}/C`$ since $`\sin A-\sin b\ge\sin a\, C`$. As $`n\ge132`$, this gives $`n|a_k^{\rm alg}\varepsilon_s|\le6Q`$. Put $`V_k=(1+a_k^{\rm alg}\varepsilon_s)^n`$ and $`\tilde a_k=a_k(1+\delta_z)/V_k`$. The binomial series and Bernoulli’s inequality give

```math
\left|\frac{\tilde a_k}{a_k}-1\right|
\le (1+5T)(1-6Q/n)^{-n}-1
\le \frac{1+5Q}{1-6Q}-1\le13Q.
```

The [product cancellation](G2-7-ANNULUS.md#exact-cancellation) uses only the algebraic identities of Theorem 4.2, the nonvanishing of the $`V_k`$ and avoidance of the pure roots on the chosen circle. With $`V=(-1)^jw`$ it gives

```math
\frac{F_{\rm full}}{F_{\rm pure}}
=\left(\frac{x-y}{1-t}\right)^n\prod_k\frac{1-\tilde a_k V}{1-a_k V}.
```

Each of the first $`n`$ factors differs from one by at most $`(\rho_x+u_yR_y)/(1-R_y)\le T`$. Both boundary values $`a_k`$ equal one. There are at most $`n-1`$ distinct forbidden moduli $`|a_k|^{-1}`$. Split $`\lambda_*[1-\varepsilon/n,1+\varepsilon/n]`$ into $`n`$ equal intervals. Take the midpoint $`\tilde\lambda`$ of one whose interior has no forbidden modulus. It is at distance at least $`\lambda_*\varepsilon/n^2`$ from every forbidden value and satisfies $`\tilde\lambda\lt 3.01`$. At every angle there,

```math
\frac{|a_k V|}{|1-a_k V|}
\le\frac{\tilde\lambda}{|\tilde\lambda-|a_k|^{-1}|}
\le(1+\varepsilon/n)n^2/\varepsilon .
```

The sum of the absolute deviations from one of all $`2n`$ factors is at most
$`nT+13(1+\varepsilon/n)n^3Q/\varepsilon\le1.4\cdot10^6 n^3 Q\lt1.82\cdot10^{-16}`$.
Expanding the product and bounding the elementary symmetric terms by the exponential series gives $`|F_{\rm full}/F_{\rm pure}-1|\lt2\cdot10^{-16}`$.

## Comparison of the integrals

The real coefficients of the cubic and uniqueness in the real-centered disks imply $`x(\bar w)=\overline{x(w)}`$ and likewise for the other roots. Taking the branch near one and pairing $`\eta`$ with $`-\eta`$ preserves conjugation, including at real singletons. Thus both angular means are real. They are independent of the radius by Laurent coefficient extraction on the punctured disk of Theorem 4.2.

The polynomial $`P(w)=w^c F_{\rm pure}(w)`$ has degree $`n`$ and is nonzero. The angular mean of its modulus is nondecreasing by subharmonicity. The same holds for $`w^n P(1/w)`$. Applying the former at $`\tilde\lambda\le\lambda_*`$ and the latter at $`\tilde\lambda\ge\lambda_*`$ gives

```math
\frac{L(\tilde\lambda)}{L(\lambda_*)}
\le \max\big((\lambda_*/\tilde\lambda)^c,(\tilde\lambda/\lambda_*)^{n-c}\big)
\le (1-\varepsilon/n)^{-n}\le\frac1{1-\varepsilon}.
```

Integration of the product estimate now gives the claimed inequality. The [interval helper](analyst/g3_annulus.py) subtracts $`(\exp(1.82\cdot10^{-16})-1)/(1-\varepsilon)`$ with outward rounding. Positivity of the resulting lower bound gives the required sign by Theorem 4.2.
