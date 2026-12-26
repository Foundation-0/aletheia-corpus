# G2.7. One annulus for the cubic perturbation

Atharvsinh Jadav (https://github.com/Atharvsinh-codez) contributed the original
argument and verifier with a research swarm powered by Gemini 4 Neon Extra
High. His source is https://github.com/Atharvsinh-codez/conjectures.
OpenAI Codex prepared this supplement for
https://github.com/1337isnot1337/solved-conjectures/pull/1105.
It gives the cancellation of the prefactor and the estimates used by
`cert_E_cubic_branch_iv` in the [interval verifier](algebra/certify_G2_D0.py).

## Domain and claim

Take even $`n=2m\ge N_0=132`$, $`2\le c\le\lfloor(n-3)/3\rfloor`$ and

```math
c+1\le j\le m-\lceil c/2\rceil-\mathbf 1_{c\ \mathrm{even}},
\qquad d=\gcd(c,j)\ge2,\quad q=c/d,\quad p_0=j/d .
```

Use the notation of [the proof](PROOF.md) with

```math
a=\pi c/n,\quad b=\pi j/n,\quad A=a+b,\quad
r_1=\sin A,\quad r_2=\sin b,\quad r_3=\sin a,\quad
s_j=r_2/r_1,\quad \kappa=2\pi r_1r_2/r_3 .
```

In Box G2, $`\kappa\lt2.5`$, $`c\kappa^2\lt42`$, $`cq\kappa\ge.85`$,
and $`q^2\kappa\le2`$ if $`q\ge2`$. Put $`R_y=s_j^n`$,
$`R_z=(r_3/r_1)^n`$, $`t=(-1)^cR_y`$ and $`v=R_z/R_y`$.
The $`n`$ values of $`e^{i\eta_k}`$ are all the roots of
$`U^n=(-1)^c`$, with $`\eta_k\in(-\pi,\pi]`$. Set

```math
w_k=(1-s_je^{i\eta_k})^n,\qquad a_k=(-1)^j R_z/w_k,\qquad
a_k^{\mathrm{alg}}=\frac{-s_je^{i\eta_k}}{1-s_je^{i\eta_k}},\qquad
z_{\mathrm{var}}=(-1)^j w.
```

Let $`\lambda_*`$ be the positive saddle of G2.2. There is a radius
$`\tilde\lambda\in\lambda_*[1-\varepsilon/n,1+\varepsilon/n]`$,
where $`\varepsilon=10^{-4}`$, such that on the entire circle
$`|w|=\tilde\lambda`$,

```math
\left|\frac{F_{\mathrm{full}}(w)}{F_{\mathrm{pure}}(w)}-1\right|
 \le E_{\mathrm{cubic}}\le
 \begin{cases}
 1.8182\cdot10^{-12} & q=1,
 \\ 1.61581\cdot10^{-31} & q\ge2 .
 \end{cases}
```

We use the G2.2 radius bounds and the cubic identity of Theorem 4.2.
The phase and modulus estimates of G2.3–G2.6 are separate inputs to
the final integral comparison.

## Uniform decay

We have $`0\lt a\lt b\lt\pi/2`$ and $`A\lt2\pi/3`$. Since
$`2\pi\sin A\le\kappa\lt2.5`$, we get $`A\lt.41`$.
Use the upper bound $`A_*=.065\pi`$ for $`q=1`$ and
$`A_*=.02537\pi`$ for $`q\ge2`$. In the first case $`j\ge2c`$ gives
$`\kappa\ge4\pi\sin A\cos(A/3)`$, whose right-hand side
increases on this interval. In the second case $`\kappa\le.5`$.
G2.1 checks the two endpoint inequalities.

Integrating cotangent on $`[b,A]`$ gives the first bound below. Its
convexity on $`[a,b]`$ gives the second by the midpoint estimate, since
$`j-c\ge d\ge2`$.

```math
R_y\le e^{-c\pi\cot A}\le\bar R_y=e^{-2\pi\cot A_*},
\qquad
v\le e^{-(j-c)\pi\cot(A/2)}\le\bar v=e^{-2\pi\cot(A_*/2)} .
```

Both ceilings are below $`10^{-5}`$. Also $`r_1\le r_2+r_3\le2r_2`$ and
$`r_3\le\pi c/n`$ give $`\kappa\ge nr_1^2/c`$. Combining this with
$`\kappa\ge2\pi r_1`$ and $`c\kappa^2\lt42`$ yields

```math
r_1^2\le\min\left(\frac{\sqrt{42c}}{n},\frac{42}{4\pi^2 c}\right),
\qquad r_1\le (441/\pi^2)^{1/6} n^{-1/3}.
```

Since $`2\pi\cot(A/2)\ge4\pi\cos(A/2)/A`$, using $`A_1=.065\pi`$
in both branches gives

```math
v\le e^{-C_{\mathrm{se}} n^{1/3}},\qquad
C_{\mathrm{se}}=\frac{4\pi\cos(A_1/2)(\sin A_1/A_1)}{(441/\pi^2)^{1/6}}
 \gt 6.50 .
```

## Uniform cubic bounds

Write $`W`$ for `w_rad_max`. The G2.2 upper bounds on
$`\Lambda_*=\lambda_*^q`$ give $`\lambda_*(1+\varepsilon/n)\le W\lt2.40`$.
For $`q\ge2`$ use $`\lambda_*\le\max(1,\Lambda_*)`$.
For $`|w|\le W`$ consider $`U(U-1)(U-t)=tR_z w`$. In the notation of
Lemma 4.2 take

```math
C=W+.10,\qquad \rho=C R_y^2v,\qquad u=(W+.05)v .
```

The circles about $`1`$ and $`t`$ of radii $`\rho`$ and $`uR_y`$
are disjoint. On the first the modulus of the cubic on the left is at
least $`\rho(1-\rho)(1-R_y-\rho)`$. On the second it is at least
$`u R_y^2(1-u)(1-R_y-uR_y)`$. In both expressions the last two
factors have product greater than $`.9999`$. Both lower bounds exceed
$`W R_y^2v`$. Rouché's theorem gives one simple root in each disk and
uniqueness gives holomorphic branches $`x,y`$ throughout a neighborhood
of the closed $`w`$ disk. Write $`z`$ for the third root and set

```math
\xi=x=1+\delta_x,\qquad
\upsilon=\frac{y}{tx}=1+\delta_y,\qquad
\omega=\frac{1}{\xi^3\upsilon}=1+\delta_z,\qquad
\varepsilon_s=\upsilon^{1/n}-1 .
```

Thus $`z/x=R_z w\omega`$. The slightly smaller radius at $`t`$ above
leaves room to bound the perturbation by $`v`$ itself. In fact
$`\rho\le2.5\cdot10^{-10}v`$ and

```math
D_y=|\delta_y|\le\frac{u+\rho}{1-\rho}\le(W+.051)v,\qquad
D_y+3\rho\le(W+.052)v .
```

The geometric and binomial series for the inverse powers and for the
principal root give

```math
\begin{aligned}
|\delta_z|&\le\frac{1}{(1-\rho)^3(1-D_y)}-1
 \le\frac{3\rho+D_y}{1-3\rho-D_y}\le Cv,
\\ n|\varepsilon_s|&\le n(1-(1-D_y)^{1/n})
 \le-\log(1-D_y)\le\frac{D_y}{1-D_y}\le Cv .
\end{aligned}
```

For the binomial bound, the coefficients after the constant term of
$`(1-h)^{1/n}`$ are all nonpositive.

## Exact cancellation

Put $`V_k=(1+a_k^{\mathrm{alg}}\varepsilon_s)^n`$ and abbreviate
$`z_{\mathrm{var}}`$ by $`\zeta`$. The small, boundary and large indices
satisfy $`|\eta_k|\lt a`$, $`|\eta_k|=a`$ and $`|\eta_k|\gt a`$,
respectively. There are $`c-1`$ small indices. At the two boundary
indices $`a_k=1`$ since $`1-s_je^{\pm ia}=(r_3/r_1)e^{\mp ib}`$.
The next section proves $`V_k\ne0`$ for all indices. Theorem 4.2
writes the full integrand as

```math
\begin{aligned}
F_{\mathrm{full}}
 &=
 \xi^{n-3c}\frac{\prod_{\mathrm{large}}V_k}{\upsilon^c}
 \frac{-\zeta}{\omega}
 \left(\omega-\frac{V_+}{\zeta}\right)
 \left(\omega-\frac{V_-}{\zeta}\right)
 \\ &\quad{}\cdot
 \prod_{\mathrm{small}}\left(1-\frac{V_k}{\omega a_k\zeta}\right)
 \prod_{\mathrm{large}}\left(1-\frac{\omega a_k\zeta}{V_k}\right).
\end{aligned}
```

The pure integrand sets $`\xi,\upsilon,\omega,V_k`$ equal to one.
Take $`\tilde a_k=a_k\omega/V_k`$. Reversing each small factor gives
$`-V_k/(\omega a_k\zeta)`$ times $`1-\tilde a_k\zeta`$.
The two boundary factors including $`-\zeta/\omega`$ give the
prefactor $`-V_+V_-/(\omega\zeta)`$ times the two forward factors.
Relative to the pure integrand this supplies

```math
F_{\mathrm{pref}}=\frac{\prod_{\mathrm{small},\,\mathrm{boundary}}V_k}{\omega^c}.
```

It follows that wherever the pure integrand is nonzero,

```math
\frac{F_{\mathrm{full}}}{F_{\mathrm{pure}}}
 =P\prod_k\frac{1-\tilde a_k\zeta}{1-a_k\zeta},\qquad
P=\xi^{n-3c}\frac{\prod_{\mathrm{large}}V_k}{\upsilon^c}F_{\mathrm{pref}}
 =\xi^n\prod_k V_k
 =\left(\frac{x-y}{1-t}\right)^n.
```

The last equality uses the full set of roots of $`U^n=(-1)^c`$,

```math
\prod_k(1+a_k^{\mathrm{alg}}\varepsilon_s)
=\prod_k\frac{1-s_je^{i\eta_k}(1+\varepsilon_s)}{1-s_je^{i\eta_k}}
=\frac{1-t\upsilon}{1-t}.
```

In particular the $`n`$ equal factors of $`P`$ satisfy

```math
\left|\frac{x-y}{1-t}-1\right|
 \le\frac{\rho+uR_y}{1-R_y}
 \le Cv\frac{R_y^2+R_y}{1-R_y}.
```

## Uniform relative change of each root

Use $`Q=v^{1-1/N_0}`$ and $`\bar Q=\bar v^{1-1/N_0}`$.
Since $`r_1-r_2\ge a\cos A\ge r_3\cos A_*`$,

```math
|a_k^{\mathrm{alg}}|\le\frac{r_2}{r_1-r_2}
 \le\frac{v^{-1/n}}{\cos A_*},\qquad
n|a_k^{\mathrm{alg}}\varepsilon_s|
 \le\frac{C}{\cos A_*}v^{1-1/n}\le\frac{C}{\cos A_*}Q .
```

To match the verifier, let $`C_y,C_L,C_z,\eta`$ be the upper bounds
`c_dy`, `c_Ldy`, `c_dz` and `c_eta_all`. The formulas with
$`\bar\rho=C\bar R_y^2\bar v`$ are

```math
\begin{aligned}
C_y&=\frac{C+\bar\rho/\bar Q}{1-\bar\rho},&
C_L&=\frac{-\log(1-C_y\bar Q)}{\bar Q},
\\ C_z&=\frac{(1-\bar\rho)^{-3}(1-C_y\bar Q)^{-1}-1}{\bar Q},&
\eta&=C_L/\cos A_* .
\end{aligned}
```

Only $`C_z\ge C_y\ge C`$, $`C_L\ge C_y`$ and
$`\eta\bar Q\lt1`$ are needed. The first two comparisons follow from
the nonnegative power series and remain valid with outward upper
endpoints. For exact inputs, $`\bar Q\lt2\cdot10^{-5}`$ and
$`\bar\rho/\bar Q\le2.5\cdot10^{-10}`$ give $`C_y\lt2.51`$,
$`C_L\lt2.52`$ and $`\eta\lt2.6`$. With interval rounding, use the
upper endpoint of $`\bar Q`$ throughout and check the product
$`\eta\bar Q\lt1`$ directly.
For $`0\le h\le\bar Q`$ put

```math
f(h)=(1+C_z h)\exp\left(\frac{\eta h}{1-\eta h/N_0}\right)-1,\qquad
C_*=\frac{f(\bar Q)}{\bar Q}.
```

In particular $`V_k\ne0`$ for every $`k`$. The binomial series for the
inverse power gives

```math
\left|\frac{\tilde a_k}{a_k}-1\right|
 \le(1+C_z Q)(1-\eta Q/n)^{-n}-1
 \le f(Q)\le C_* Q .
```

The exponential bound uses $`-\log(1-x)\le x/(1-x)`$.
The last step follows from convexity and $`f(0)=0`$, since the power
series of $`f`$ has nonnegative coefficients. This is `c_eta_root`.

## Radius choice and remainder

Partition $`\lambda_*[1-\varepsilon/n,1+\varepsilon/n]`$ into
$`n+1`$ equal intervals. At most $`n`$ intervals have a number $`|a_k|^{-1}`$
in their interior. Choose the midpoint $`\tilde\lambda`$ of one of the
remaining intervals.
Even if a forbidden modulus occurs at an endpoint,

```math
\bigl|\tilde\lambda-|a_k|^{-1}\bigr|
 \ge \frac{\varepsilon\lambda_*}{n(n+1)} .
```

Thus the pure integrand is nonzero there, and the reverse triangle
inequality cancels the factor $`|a_k|`$ in

```math
\left|\frac{1-\tilde a_k\zeta}{1-a_k\zeta}-1\right|
 \le\frac{|a_k| C_* Q\tilde\lambda}
 {|a_k|\bigl|\tilde\lambda-|a_k|^{-1}\bigr|}
 \le(1+\varepsilon/N_0)\frac{n(n+1)}{\varepsilon} C_* Q .
```

Let $`C_e=(1-1/N_0)C_{\mathrm{se}}`$. With $`N=2200`$ for $`q=1`$
and $`N=100000`$ for $`q\ge2`$, set

```math
M_3=\max\left(N^3\bar Q,\ N^3e^{-C_e N^{1/3}}\right),
\qquad M_1=M_3/N_0^2 .
```

For $`n\le N`$ use $`Q\le\bar Q`$. For $`n\ge N`$ use uniform
decay and the fact that $`x^3e^{-C_e x^{1/3}}`$ decreases for
$`C_e x^{1/3}\gt9`$, already true at $`N_0`$.
Consequently $`n^3Q\le M_3`$ and $`nQ\le M_1`$.

By the prefactor estimate,
$`n|(x-y)/(1-t)-1|\le3C_LM_1`$. This is covered by
`log_F12p`, whose additional terms are nonnegative. The sum for the
other $`n`$ factors is bounded by `log_roots`. The two bounds are

```math
\begin{aligned}
B_P&=M_1\left(C\bar R_y^2+3C_L+C_L^2\bar Q/\pi^2
             +C_z+\frac{\eta}{1-\eta\bar Q/N_0}\right),
\\ B_R&=(1+\varepsilon/N_0)(1+1/N_0)\,C_* M_3/\varepsilon .
\end{aligned}
```

Expanding a product gives
$`|\prod_i(1+h_i)-1|\le\prod_i(1+|h_i|)-1\le\exp(\sum_i|h_i|)-1`$.
Thus $`E_{\mathrm{cubic}}=\exp(B_P+B_R)-1`$ suffices.
Rounding the verifier's upper endpoints upwards gives the two bounds
in the claim.

## Shift of the saddle and comparison of integrals

Write $`\tilde\Lambda=\tilde\lambda^q`$ and
$`\Lambda_*=\lambda_*^q`$. The power series for
$`-x\log(1-\varepsilon/x)`$ shows it decreases for $`x\ge N_0`$.
Since $`q\le n/3`$,

```math
|\log(\tilde\Lambda/\Lambda_*)|
 \le-q\log(1-\varepsilon/n)
 \le-(N_0/3)\log(1-\varepsilon/N_0)
 \le .35\varepsilon .
```

This is the widening used in G2.2. For
$`u_k=\log(\Lambda|a_k|^q)`$, let
$`\sigma(u)=e^u/(1+e^u)`$, $`h=\sigma'`$,
$`M_q^+=q^{-1}\sum_k\sigma(u_k)`$ and $`H_q^+=q^{-1}\sum_k h(u_k)`$.
Then $`|(\log h)'|\le1`$ gives
$`H_q^+(\tilde\Lambda)\ge e^{-.35\varepsilon}H_q^+(\Lambda_*)`$.
Also $`dM_q^+/d\log\Lambda=H_q^+\le n/(4q)`$ and
$`M_q^+(\Lambda_*)=d`$. For $`|\psi|\le\pi`$ the residual linear phase
in Proposition 5.4 therefore satisfies

```math
|\psi(M_q^+(\tilde\Lambda)-d)|
 \le-\frac{\pi N_0}{4}\log(1-\varepsilon/N_0)
 \le7.854\cdot10^{-5}.
```

At $`w=\tilde\lambda e^{i\phi}`$ let $`I_{\mathrm{full}}`$ and
$`I_{\mathrm{pure}}`$ integrate their respective integrands against
$`d\phi/(2\pi)`$. They are real by conjugation. Put
$`L^1=\int_{-\pi}^{\pi}|F_{\mathrm{pure}}(w)|\,d\phi/(2\pi)`$ on this
same circle. The positive prefactor in Theorem 4.2 cancels if included
in all three integrals. The pointwise estimate yields

```math
|I_{\mathrm{full}}-I_{\mathrm{pure}}|\le E_{\mathrm{cubic}}L^1,\qquad
\frac{I_{\mathrm{full}}}{L^1}\ge\frac{I_{\mathrm{pure}}}{L^1}-E_{\mathrm{cubic}}.
```

This is the direct subtraction in `certify_hayman_iv` and in
[the G2.6 integral comparison](G2-4-ROOT-BOUND.md#8-interface-to-the-integral-bound).
For normalization by the absolute integral of the full integrand,
divide a positive lower bound on the right by $`1+E_{\mathrm{cubic}}`$.
