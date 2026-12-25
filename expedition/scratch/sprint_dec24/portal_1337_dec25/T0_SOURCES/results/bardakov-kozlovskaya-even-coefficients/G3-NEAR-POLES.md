# The remaining poles in G3

OpenAI Codex prepared this correction during [review of PR #1105](https://github.com/1337isnot1337/solved-conjectures/pull/1105#pullrequestreview-6426432039). It uses Atharvsinh Jadav’s notation. See the [review record](REVIEW.md) for the scope of the checks.

This argument uses the notation in [G3-SECTORS.md](G3-SECTORS.md) and accompanies [analyst/g3_poles.py](analyst/g3_poles.py). It applies to the poles with $`|\Im u|\lt r/2`$. It establishes multiplicities and error bounds given the saddle brackets and the lower bounds on the peak parameter used by the calling routines. Those brackets and lower bounds require their own proofs.

Write $`J=|D|,\ \epsilon=\mathrm{sign}(D)`$. In this note $`h=\epsilon\Im u`$ is a **signed** height and $`v=|h|`$. Write $`E=2\pi d v`$ and $`l(E)=-\log(1-e^{-E})`$. Each pole costs at most $`l(E)`$ in the absolute logarithm, or contributes at most $`1+e^{-E}`$ to the modulus.

## Real derivatives and strip geometry

For $`0\le x\le L`$, put $`T(x)=4s\sin^2(\alpha x)/(1-s)^2`$. The identities are

```math
\begin{aligned}
\Re\zeta(x)-\Re\zeta(0)&=-\frac{rn}{2}\log(1+T(x)),
\\ \frac{\chi'(x)}{2\pi}&= D+\delta_0-\delta_2(x),
\\ \delta_0&=rc\left(\frac{X}{Y-X}-\frac\beta\alpha\right),\qquad
\delta_2(x)=\frac{rc(1+s)}{2(1-s)}\frac{T(x)}{1+T(x)} .
\end{aligned}
```

Use the geometric constants in `make_geom` or `box_geom`, denoting `C_D0` by $`C`$, `K_D2` by $`K`$, `te_hi` by $`T_0`$, and `c_rein`, `c_re5` by $`c_i,c_5`$. Uniformly $`C\le.0065,\ K\le12.2,\ T_0\le1.006,\ c_5\gt.947`$. If $`\Delta_0`$ bounds $`Crc\kappa^2`$, then

```math
0\le\delta_0\le\Delta_0,\qquad
0\le\delta_2(x)-\delta_2(t)\le K\delta_0(x^2-t^2)\quad(0\le t\le x\le L).
```

Indeed $`\delta_0/(rc)=A\beta(\mathrm{sinc}\,\beta-\mathrm{sinc}\,A)/(\alpha(Y-X))`$. Integrating $`-\mathrm{sinc}'\,x`$ between $`(x/3)(1-A^2/10)`$ and $`x/3`$ gives bounds on $`\delta_0/(rc)`$ of $`A\beta(A+\beta)/(6\alpha)`$ times $`1-A^2/10`$ and $`1/\cos A`$. The upper bound is at most $`\kappa^2/(16\pi^2 S^4\cos A)`$, with $`S=\sin A/A`$, covered by $`C\kappa^2`$. For the difference bound use $`\sin^2(\alpha x)-\sin^2(\alpha t)\le\alpha^2(x^2-t^2)`$ and $`Y-X\ge\alpha\cos A`$. This gives the coefficient $`12/((1-A^2/10)\cos^3 A)`$, covered by $`K`$.

For any upper endpoint $`U`$, set

```math
\Delta_U=\max(1,KU^2-1)\Delta_0,\qquad J_U=J+\Delta_U .
```

Thus $`|\delta_0-\delta_2(x)|\le\Delta_U`$ on $`[0,U]`$. For $`U\le.52`$ the universal $`\Delta_0\le.273`$ gives $`\Delta_U\lt.63`$. One can always use this universal choice for the proof even where a calling routine supplies a looser upper bound. In particular $`\epsilon\chi'(x)\gt0`$ there. This accounts for the sign of $`D`$ when $`\delta_2(x)`$ exceeds $`2\delta_0`$.

The coefficient $`|\zeta''(0)|/(2\tau)=(\alpha/2)\cot(\alpha/2)\sec^2(\beta+\alpha/2)`$ lies between `te_lo` and $`T_0`$. Also $`T(x)\le\texttt{gam}\,x^2`$, by $`Y-X\ge\alpha\cos A`$ and $`2\alpha^2\le A\beta`$. Differentiating the first real identity in $`x^2`$ therefore bounds the magnitude of this derivative by $`T_0\tau`$ above, and below by $`c_i\tau`$ for $`x\le.52`$ or $`c_5\tau`$ for $`T(x)\le.05`$. The latter uses $`\sin^2(\alpha x)\le.05/8`$.

In the strip let $`F(x,h)=\log\Lambda+\Re\zeta(x+i\epsilon h)`$. Put $`s_h=s e^{-2\epsilon\alpha h}`$ and define $`T_h`$ by replacing $`s`$ with $`s_h`$. Write $`B=\log(1/s)/(2\alpha)\gt6.9r`$. Since $`v/B\lt.0725`$, the bounds on the shifted second derivative give

```math
|\zeta''(x+i\epsilon h)|\le 2\tau T_0\,2^{v/B}/(1-v/B)^2\le 2\tau T_s,\qquad T_s=1.23 .
```

For clarity, $`1.006\,2^{.0725}/(1-.0725)^2\lt1.23`$. The same concavity estimate as for the far poles gives $`T(x)\le 2^{.0725}(1+.0725)^2 T_h(x)`$. Taylor's formula yields

```math
\frac{F(0,h)}{rn}\le
\frac{(.28+T_s/4)(r\kappa)^2}{4\pi^2 S^2}+\frac{\pi(J+\delta_0)}{n}\lt.008.
```

Here $`\alpha\le\kappa/(4\pi S^2),\ J/c\le.1,\ \delta_0\le.273`$. Consequently $`F(x,h)\ge0`$ implies $`T_h(x)\le e^{.016}-1`$ and $`T(x)\lt.02`$. In particular the level cannot reach $`L`$. On $`0\le x\le.52`$ we have $`F_{hh}\gt0`$ throughout the strip. In fact its sign is the sign of $`2s_h/(1+s_h^2)-T_h(x)`$, which is positive there by $`s_h\gt.47`$ and $`T_h(x)\le2^{.0725}(1-.0725)^{-2}\texttt{gam}\,x^2`$.

## Counting and phase distances

At each height $`F_x\lt0`$ for $`0\lt x\lt L`$. Thus a positive abscissa $`x(h)`$ on $`F=0`$ exists exactly when $`F(0,h)\gt0`$ and is then unique. Along this curve

```math
\Phi(h)=\epsilon\big(\Im\zeta(x(h)+i\epsilon h)-\pi D\big),\qquad
\Phi'(h)=\frac{F_x^2+F_h^2}{F_x}\lt0.
```

This follows by implicit differentiation and the Cauchy–Riemann equations. On a missing interval extend $`\Phi`$ by zero, its value at an axial endpoint. The extended function is nonincreasing. Reflection gives the opposite phase at negative $`x`$. Exclude the axial target $`\pi D+\theta\equiv\pi\bmod 2\pi`$ as well as the two hit angles, a finite exceptional set. Every remaining pole is simple since $`F_x\ne0`$. On each side of $`x=0`$ and in each direction of $`h`$, a phase target can occur at most once.

Write $`\delta=\epsilon\chi(-u_0)/(2\pi)`$. Then $`\Phi(0)=\pi J-2\pi\delta`$. If $`|\delta|\lt1/2`$, the first possible distances to the target in the two directions (one for each sign of $`x`$) are

```math
h\gt0:\quad \pi-2\pi\delta\pm\theta,\qquad
h\lt0:\quad \pi+2\pi\delta\pm\theta ,
```

reduced into $`(0,2\pi)`$. Further distances increase by $`2\pi`$. This counts at most four first poles, and all subsequent distances indexed by $`m\ge1`$ are at least $`2\pi m`$.

The peak condition in the sector identity is $`|\theta|\lt q=\pi(1-2|\delta|)`$. For $`t=|\theta|\lt q`$, if $`\delta\ge0`$, first inward distances are at least $`q-t,q`$ and outward distances at least $`\pi-t,\pi`$. Interchange the roles if $`\delta\lt0`$. In general the two smaller distances on the two sides are the circular distances from $`t`$ to $`\pm q`$. The other two distances are at least $`\pi`$. The smaller pair have sum at least $`\min(4\pi|\delta|,2\pi-4\pi|\delta|)`$ and, before a hit, are at least $`q-t,\min(q+t,\pi-t)`$. These are exactly the separation rules used in the valley bounds. For a fixed sum lower bound $`s_0`$, the product of two factors $`1+e^{-\min(a t,b)}`$ is maximized at $`(0,s_0)`$, by monotonicity and convexity of the logarithm of each factor.

For the width checks use the unwrapped relation
$`\delta=J(1/2-u_0)-\epsilon\int_0^{u_0}(\delta_0-\delta_2(t))\,dt`$.
The integral vanishes at $`1/2`$. Its magnitude is bounded by $`(\Delta_0+K\Delta_0\max(u_0,1/2)^2)|1/2-u_0|`$, and also by $`.39\Delta_0`$ for $`u_0\le.505`$. For the latter bound, monotonicity of $`\delta_2`$ gives an integral between $`0`$ and $`u_0\delta_0`$ up to $`1/2`$. For $`.39\le u_0\le.505`$ integrate from $`1/2`$ and use $`.11\max(1,12.2\cdot.505^2-1)\lt.39`$. This justifies the errors in the hit-angle checks given the saddle brackets. In the small-$`u_0`$ harmonic cases $`J=1`$ and $`U\le.42`$, the peak distance is at least $`2\pi(1-\Delta_0)u_0`$ since $`K U^2/3\lt2`$ and the supplied $`\Delta_0`$ is below $`.001`$.

## Height inequalities

Here $`U\le.52`$ bounds $`u_0`$. For $`h\lt0`$ the abscissa must exceed $`u_0`$, by convexity and $`F_h(x,0)\lt0`$ on $`[0,u_0]`$. A returning pole with $`h\gt0,\ x\ge u_0`$ has $`F(u_0,h)\ge0`$, so Taylor expansion at $`u_0`$ gives

```math
E\ge4\pi^2 J (1-\Delta_U/J)(d/\tau)/T_s .
```

Budget up to two first inward poles separately if returning or if $`E\ge8d/d_{\min}`$. This uses twice the cost at the smaller of $`8`$ and the return bound. All remaining first inward poles have $`0\le x\le u_0`$ and $`v\lt8/(2\pi d_{\min})`$.

**Inside.** Put $`b=u_0-x`$ and $`A_0=2\pi J_U`$. For the distance $`\Delta`$ one has

```math
c_i\tau b(2u_0-b)\le A_0 v,\qquad
\Delta\le A_0 b + 2\tau T u_0 v.
```

The first follows by convexity in $`h`$ at $`x`$ and the real derivative bound. The second follows by integrating horizontally on the real axis and then vertically, since $`|\Re\zeta'(x+i y)|\le2\tau T x`$ by integrating the second derivative from $`i y`$. Use $`T=T_s`$ in general. For the remaining first poles use $`T=T_0 2^\eta/(1-\eta)^2,\ \eta=8/(2\pi d_{\min}\cdot6.9)`$.

**Outside.** Put $`b=x-u_0,\ V=x^2-u_0^2,\ c_e=c_5-\pi K C\cdot.45\gt.83`$. For either sign of $`h`$,

```math
\begin{aligned}
c_e\tau V&\le 2\pi J_U v+\tau T_s v^2,
\\ \Delta&\le 2\pi J_U b+2\tau T_0 (u_0+b)v +\tau T_s v^2
+\min(\pi K\Delta_0 V b,\ .21\cdot 2\tau T_0 b v).
\end{aligned}
```

For the first estimate, Taylor-expand vertically at $`x`$ and bound $`|\chi'(x)|\le2\pi(J_U+K\delta_0 V)`$. Absorb $`2\pi K\delta_0 v/\tau\le\pi K C r\kappa`$. For the second, integrate the real phase and use $`\int_{u_0}^x (t^2-u_0^2)\,dt\le b V/2`$, then take two Taylor terms vertically. For the alternative last term use

```math
\pi K\delta_0 V\le
\frac{\pi K C}{c_e}\left(\frac{2\pi J_U}{rc}+T_s\kappa v\right)\tau v
\le .42\tau v .
```

For this numerical inequality one may take the smaller of the supplied drift bound and the universal one before substitution, so $`J_U/(rc)\le.163`$ and $`\kappa v\le.225`$. The resulting upper bounds are increasing in the supplied drift.

In `Outer`, the variable `v` is the upper bound on $`J^2 V`$ obtained from the first inequality, and `b` bounds $`J b`$ by solving the quadratic. Substituting these into the second inequality gives the increasing function `phase` of $`E`$. The input lower bounds on $`d,\ d/\tau,\ d\tau`$ for $`J\ge2`$ scale at least as $`J^2,J,J^3`$. Thus each upper coefficient is bounded by its value at the smallest $`J`$. Bisection only returns a value at which the upper phase is strictly below the required distance. For fixed boxes one may replace $`d`$ throughout by $`d_{\min}`$, obtaining lower bounds for $`2\pi d_{\min}v`$ that subsequently scale by $`d/d_{\min}`$.


## Summing the higher poles

For inward poles inside $`u_0`$ put $`H=J_U/J,\ e=\pi^2(d/\tau)/(T_s U)`$ and $`b_*=1/(2JH)`$. For $`m\ge1`$ the angular inequality implies $`E\ge(2m-1)e`$ if $`b\le b_*`$. Otherwise the radial inequality gives

```math
E\ge E_*=\frac{c_i d\tau}{JH}(2u_{\min} b_*-b_*^2).
```

There are at most $`\lceil JHU\rceil`$ indices through that integer. Beyond it, $`E\ge2(m-\lceil JHU\rceil)e`$ directly from $`b\le U`$. When $`J=1`$ the count is at most one. For $`J\ge2`$ use $`JHU+1`$ and evaluate at $`J=2`$, with $`H`$ fixed at its upper bound. Indeed $`E_*`$ grows at least linearly in $`J`$ since $`d\tau\ge20J^3`$ and $`2u_{\min}-b_*`$ increases. The product of the linear count and $`l(E_*)`$ decreases once $`E_*\ge1`$, by its exponential series. The two geometric progressions in `higher` use $`l(E+t)\le e^{-t}l(E)`$. There are two signs of $`x`$.

Outer poles have at most four occurrences for each $`m\ge1`$. The code inverts the phase bound through $`m=15`$. For higher indices $`E\ge E_{15}`$ and $`J b\le\sqrt{c_1/E_{15}+c_2}\,E`$ where $`c_1,c_2`$ bound $`J^2 V`$ by $`c_1 E+c_2 E^2`$. The second, linear correction in `phase` now gives $`\Delta\le A E^2`$ with the coefficient in `tail_rate`. Hence $`E\ge a\sqrt m,\ a=\sqrt{2\pi/A}`$. With $`t=a\sqrt{15}\gt5`$, summing from $`m=16`$ costs at most $`1.01\int_{15}^\infty e^{-a\sqrt x}\,dx=2.02(t+1)e^{-t}/a^2`$ per direction and side.

## First poles

For the fixed boxes in D, write $`K_i=c_i\tau,\ C_i=2\tau T u_0`$. The inner constraints give

```math
v\ge\max\!\left(\frac{K_i b(2u_0-b)}{A_0},\frac{\Delta-A_0 b}{C_i}\right).
```

The minimum on $`0\le b\le u_0`$ is attained at the first crossing or at the endpoint. Equating the terms gives $`(A_0^2+2K_i C_i u_0)b-K_i C_i b^2=A_0\Delta`$. The code takes the rationalized smaller root, bounding its numerator below and denominator above, then caps at $`u_{\min}`$. If no crossing occurs before the endpoint, the first term at $`u_0`$ is still a lower bound. Taking the lesser of this result and the outer bound handles either sign of the first pole.

For A and B write $`s_*=\tau u_0/(\pi J)`$, $`X_*=d H_{\rm fin,0}`$. The only upper comparison of the continuum curvature scale needed here is

```math
X_* \le \frac{d\, T_0 (1+T_{\rm in})\tau u_0}
  {\pi^2 J^2\big[(1-\Delta_0/J)^2+M s_*^2\big]},
```

where $`M`$ is `mob_in`. To see this, $`H_{\rm fin,0}=-2\Re\zeta'(u_0)/|\zeta'(u_0)|^2`$. In the squared modulus use

```math
\frac{|\zeta'(u)|^2}{4\pi^2}=
\frac{(D+\delta_0)^2+c^2 p(r+p)T(u)}{1+T(u)} .
```

The coefficient $`\pi^2 c^2 p(r+p) T(u)/(\tau u)^2`$ is at least $`M`$. Indeed $`p/r=\beta/\alpha-D/(rc)`$, and at $`D=0`$ in this substitution the coefficient is
$`(\beta/X)(A/Y)(\sin\alpha/(Y-X))^2\mathrm{sinc}^2(\alpha u)`$.
The substitution of $`D`$ costs at most the factors $`(1-J/c)(1-J/(2c))`$ from below, and $`(\sin\alpha/(Y-X))^2\ge S^2`$. This gives the implemented lower bound.

For a required inner distance $`z\le z_{\max}`$, set $`f=\max(1,2-z_{\max}/(2\pi(J-\Delta_0)u_{\min}))`$. Then

```math
v\ge\frac{c_i\tau f u_0\,z}{A_0^2+2\tau^2 T c_i f u_0^2}.
```

Indeed $`2u_0-b\ge f u_0`$ for $`b\le z/A_0`$. For larger $`b`$ use the radial inequality at $`z/A_0`$ by monotonicity. Combining with the comparison for $`X_*`$ gives the inward slope. The ratio of affine functions of $`s_*^2`$ takes its minimum at the lower endpoint or infinity. For A use the tighter drift, abscissa range and real curvature comparison in `G3_A.md`. In particular A1b evaluates the slope with its own hit-angle bound.

For the outer slope write $`J'=J_{(1+a)U}`$. In B take $`a=.22,\ e_0=.20`$. In A use $`a=.19,\ e_0=.12`$ and the sharper bounds on $`J'`$ from `G3_A.md`. Either $`\tau T_s v\ge 2\pi e_0 J'`$, or $`x\ge(1+a)u_0`$, or neither. The first gives `E_eps_cut`. In the second when the first fails, $`F((1+a)u_0,h)\ge0`$ gives
$`c_5\tau(2a+a^2)u_0^2\le2\pi J'(1+e_0)v`$,
giving `E_ad_cut`. Otherwise use the drift $`J'`$ throughout the shorter interval, so

```math
c_5\tau(2u_0)b\le2\pi J'(1+e_0)v,\qquad
\Delta\le2\pi J'b+2\tau T_0(1+a)u_0 v+2\pi e_0 J'v .
```

Bound $`2\pi J'\le(\pi J')^2/(\tau u_0)+\tau u_0`$ and apply the same comparison for $`X_*`$. This gives `a_out` and its two caps. To evaluate the caps one uses $`J'=J`$ times a fixed upper ratio, so both lower bounds increase with $`J`$.

Finally in C and the harmonic tail of D, $`J=1`$, $`u_0\le U\le.42`$, and $`2c_i\tau u_0\le A_0`$. If the required inner distance is $`z`$, either $`b`$ or $`v`$ is at least $`b_0=z/(A_0+2\tau T u_0)`$. In either case $`v\ge c_i\tau(2u_0 b_0-b_0^2)/A_0`$ for $`b_0\le u_0`$. Use the angular lower bound $`z=\pi u_0(2(1-\Delta_0)-f)`$ at $`|\theta|\le f\pi u_0`$. When the prescribed floor attains $`U`$ use $`u_0=U`$. Otherwise $`u_0\ge c_u/(d\tau^3)^{1/4}`$ gives $`d\tau u_0^2\ge c_u^2\sqrt{d\tau^2}/\tau^{3/2}`$. These give the two inner bounds.

For the outer bound when $`u_0=U`$ use `Outer` directly. In the other case take $`a^2=1.70`$ in C or $`1.65`$ in D. For $`E`$ below the second proposed outer bound the checked inequalities give $`\tau T_s v\le.02\cdot2\pi J_{aU}`$ and
$`(2\tau T_0 a u_0 v+\tau T_s v^2)/u_0\le.35`$.
If $`x\ge a u_0`$, Taylor expansion at $`a u_0`$ now gives $`c_5\tau(a^2-1)u_0^2\le1.02\cdot 2\pi J_{aU}v`$, contradicting this proposed bound via the floor. Otherwise $`\Delta/u_0\le 2\pi J_{aU}(a-1)+.35`$, less than the required $`\pi(1/U-f)`$. This proves the outer bound. The opposite valley factors use the lesser of the outer estimate at angle $`\pi`$ and the inside estimate $`E\ge\pi(\pi-2\pi J_U U)(d/\tau)/(T_s U)`$ from the angular inequality. This permits the nearest target to switch direction after a hit.
