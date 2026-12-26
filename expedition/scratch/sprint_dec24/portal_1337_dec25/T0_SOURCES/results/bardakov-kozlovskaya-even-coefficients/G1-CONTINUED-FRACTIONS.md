# G1.2. Continued fractions and the Gaussian phase

Atharvsinh Jadav and the collaborators credited in the [overview](README.md)
developed the [proposed proof](PROOF.md). OpenAI Codex supplied this
derivation and revised the [G1.2 checker](algebra/certify_G1_minor.py)
during [review of PR #1105](https://github.com/1337isnot1337/solved-conjectures/pull/1105).

This section bounds the sum of the absolute contributions in
[G1-HARMONICS.md](G1-HARMONICS.md). The finite phase comparison is separate.
We use $`d=\gcd(j,c)`$, $`q=c/d\ge2`$, $`X=q^2\kappa`$,
$`0<\kappa<2.5`$, $`c\kappa^2<42`$ and the exclusion of G3 below.
Here $`X\ge0.88`$ for $`d=1`$ and $`X\ge2`$ for $`d\ge2`$.

Put $`C=1/(4\pi^2)`$, $`C_0=C\zeta(3)`$ and let $`H(t)`$ denote the
supremum of the absolute Gaussian expectation in G1.1 over positive integer
frequencies. Write $`B(t)=tH(t)/(2\pi)`$. Subscripts $`*`$ denote global
suprema. Use $`U(T)=\sup_{0<t\le T}t^2H(t)`$ and $`U=U(\infty)`$.
The program uses upper bounds for these quantities. For a nonzero signed
frequency of magnitude $`D`$ and harmonic $`r\ge1`$ the summand is at most

```math
P(r,D)=\frac{Cc}{rD^2}H(z),
\qquad z=\frac{rc\kappa}{2\pi D},
\qquad P(r,D)=\frac{z^2H(z)}{c\kappa^2r^3}
             =\frac{B(z)}{\kappa r^2D}.
```

## Frequencies outside the continued-fraction sum

The signed frequencies at $`r`$ are $`rj+c\mathbb Z`$. The zero terms
give $`S_q`$ in [G1-HARMONICS.md](G1-HARMONICS.md). Their arguments are
$`\ell dX/2\ge0.44\ell`$. Thus $`\ell\ge30`$ permits the
$`T\ge13`$ estimate and $`\sum_{\ell\ge30}\ell^{-3}\le1/(2\cdot29^2)`$.
For large $`d`$ or $`X`$ the same estimate from $`\ell=1`$ gives
$`2C_{D0}\zeta(3)/(dX^2)`$. Use the sharper constant once $`dX/2\ge30`$.
This explains the integer loop and geometric intervals in `S_q_largeX_iv`.

For $`r\ge q`$ and every $`\nu\ge1`$, each sign of $`d\nu`$ selects one
residue of $`r`$ modulo $`q`$ because $`j/d`$ is a unit modulo $`q`$.
Write $`r=q(m+\theta)`$ with $`m\ge1`$, $`0\le\theta<1`$. The two shifts
are complementary unless $`q\mid\nu`$, when both are zero. The latter
option is impossible for $`\nu=1`$. Each sign contributes at most

```math
\frac{C}{d\nu^2}\sum_{m\ge1}\frac{H((m+\theta)X/(2\pi\nu))}{m+\theta}.
```

This gives `S_SetI_ub_iv`, with one common shift for each sign over all
$`m`$. For its tails join the increasing quadratic and decreasing
inverse-square envelopes from G1.1 to the step function on $`[0.05,12]`$.
Raise the left side of the step function to at least the first joining
value and the right side to at least the last. The checker verifies that
the peak still suffices. Let $`I_-,I_+`$ be the two integrals of this
unimodal majorant against $`dt/t`$, including the peak bin on both sides.

For sample abscissae $`x=m+\theta`$ and any fixed scale $`u>0`$, compare
$`H(ux)/x`$ to the integral of the majorant on $`[ux,u(x+1)]`$ on the
rising side and on $`[u(x-1),ux]`$ on the falling side. The factors are
at most two and one, since $`\log(1+1/x)\ge1/(x+1)`$ and
$`-\log(1-1/x)\ge1/x`$ for $`x>1`$. Choose one point of the peak.
At most two adjacent samples straddling it remain, costing at most
$`(1+1/2)H_*`$ for the full sum and $`2H_*/m_0`$ starting at $`m_0`$.
This proves the bounds using `CF_log_bound` and `S_SetI_tail_m_iv`.
When the tail starts past the peak, keep the first term and integrate
from that point. At $`t\ge12`$ the analytic inverse-square tail applies.
The remaining $`\nu`$ tail uses $`\sum_{\nu>N}\nu^{-2}\le1/N`$.

For $`1\le r<q`$ select one nearest frequency. In a tie the second
frequency remains among the others. Divide all other distances by $`c`$.
Each $`k\ge1`$ gives one distance in $`[k-1/2,k]`$ and one in
$`[k,k+1/2]`$. Write $`u=r\kappa`$. With the factor $`C/(cr)`$ outside,
the sum of $`H(u/(2\pi x))/x^2`$ over these distances $`x`$ is bounded
by `G_kne0_ub_iv`. For $`k\ge16`$ the midpoint and right-endpoint sums
of $`x^{-2}`$ each cost at most $`\int_{15}^\infty x^{-2}dx=1/15`$.
Below $`u=0.02`$ the quadratic envelope uses a fourth-power sum at most
$`16+2\zeta(4)`$, isolating the distance $`1/2`$. Join this to the
unimodal table through $`u=1600`$ and use the same integral argument
for the truncated sample sum. For the rest use the decreasing function

```math
g(x)=\min\{H_*/x^2,\ U(2\pi/u)^2\}.
```

The sum is bounded by the right-endpoint sum on the half-integer grid,
hence by $`2\int_0^\infty g(x)\,dx=8\pi\sqrt{H_*U}/u`$. With
$`R=\lceil1600/\kappa\rceil`$ we have
$`\sum_{r\ge R}1/(\kappa r^2)\le1/(\kappa(R-1))\le1/(1600-2.5)`$.
This works even though the displacement varies with $`r`$.
For $`2\le c<30`$ the checker can instead overcount by summing through
$`r=c-1`$, using the given upper bounds for $`\kappa`$ and, for
$`d=1`$, the additional bound $`X_{\rm hi}/c^2`$.
For $`d=1`$ and $`c\ge c_0\ge30`$ one also has $`u<X_{\rm hi}/c_0`$.
When this is below the peak, `S_kne0_d1_ub_iv` may truncate the rising
integral there and bound the final sample by the prefix maximum.

## One nearest frequency at each remaining harmonic

Take $`\alpha=\min(\{j/c\},1-\{j/c\})=[0;a_1,\ldots,a_s]`$ with
$`a_1,a_s\ge2`$. Use convergents $`p_k/q_k`$ starting at
$`(p_{-1},q_{-1})=(1,0)`$ and $`(p_0,q_0)=(0,1)`$. Then
$`q_s=q`$. Put $`E_k=c|q_k\alpha-p_k|`$, called $`D_k`$ at a
convergent in the program. The signed errors alternate, so

```math
E_{-1}=c,\quad E_s=0,\quad E_{s-1}=d,\quad
E_{k-1}=a_{k+1}E_k+E_{k+1},\quad
c=q_kE_{k-1}+q_{k-1}E_k.
```

The last equality is the unit determinant identity. Partition $`1\le r<q`$
by $`q_k\le r<q_{k+1}`$. On this level use

```math
a=a_{k+1},\quad x=q_{k-1}/q_k,\quad y=E_{k+1}/E_k,\quad
A=a+y,\quad E=E_k,\quad
M=\frac{c}{q_k E^2}=\frac{A+x}{E},\quad t=t_k=\frac{q_kc\kappa}{2\pi E}.
```

Thus $`0\le x,y<1`$. Let $`\epsilon=0.45`$. When $`q_k\kappa>\epsilon`$,
the second bound below in each case follows from
$`P\le q_kB(z)/(\epsilon r^2 D)`$.

* **Multiples, `CONV`.** For $`r=mq_k`$ use $`D=mE`$, $`z=t`$.
  Summing $`m^{-3}`$ costs at most $`C_0 M H(t)`$, or
  $`\zeta(3) B(t)/(\epsilon q_kE)`$ under the extra hypothesis.
* **Intermediate fractions, `SEMI`.** For $`1\le u<a`$ use
  $`r=(a-u)q_k+q_{k-1}`$, $`D=(u+y)E`$ on the opposite side and
  $`z=(a-u+x)t/(u+y)`$. The coefficient of $`H(z)`$ is
  $`C(A+x)/(E(a-u+x)(u+y)^2)\le Ca/(E(a-u)u^2)`$.
  The ratio decreases with $`x`$, then with $`y`$. The alternative
  coefficient of $`B(z)`$ is at most $`1/(\epsilon q_k E(a-u)^2u)`$.

At $`k=0`$ the two lists include both possible representatives
$`rE_0`$ and $`c-rE_0`$. Use only the representative selected as nearest,
overcounting by nonnegative terms when convenient. If $`s=1`$, assign
the midpoint tie to `CONV`. The second list then only needs
$`u\le\lfloor(q-1)/2\rfloor`$. There is no remainder at level zero.
At $`k\ge1`$ both displayed distances are below $`c/2`$ since
$`E_{k-1}<c/q_k`$ and $`q_k\ge2`$.

## The two sides of `REST`

Partition a level with $`k\ge1`$ into bands
$`m q_k\le r<\min((m+1)q_k,q_{k+1})`$, $`1\le m\le a`$.
Any two signed residues in such a band have circular separation at least
$`E_{k-1}`$. Indeed, for $`0<h<q_k`$ and any integer $`p`$, expand
$`(p,h)`$ in the integral basis furnished by convergents $`k-1,k`$.
The first coefficient is nonzero. If the second is nonzero, the two
coefficients have opposite signs by the bound on $`h`$. Thus the signed
errors add in magnitude, proving $`c|h\alpha-p|\ge E_{k-1}`$.

Orient the residues so the multiple has positive sign. The two reference
points $`mq_k`$ and $`mq_k+q_{k-1}`$ have residues
$`mE`$ and $`-(A-m)E`$. For $`m=a`$ the second point is the excluded
endpoint $`q_{k+1}`$, still available for the separation argument.
On each side the reference point is closest to zero by separation.
After removing these points, the distances at rank $`v\ge1`$ on the
two sides are at least

```math
(v+\delta)E_{k-1},\quad(v+1-\delta)E_{k-1},
\qquad \delta=m/A.
```

Missing entries contribute zero. Convexity in $`0\le\delta\le1`$ bounds
the sum of the inverse $`p`$th powers by $`w_p(v)/E_{k-1}^p`$ with
$`w_p(v)=v^{-p}+(v+1)^{-p}`$. In particular every $`z`$ in the pair
is at most $`T=(m+1)t_{\rm hi}/(va)`$. Since
$`(A+x)/A^2\le(a+1)/a^2`$, the two estimates for the pair are

```math
\frac{C(a+1)w_2(v)}{m a^2 E}\sup_{z\le T}H(z),\qquad
\frac{w_1(v)}{\epsilon m^2a q_kE}\sup_{z\le T}B(z).
```

There is also a separate bound on **both terms together**.
Use $`H(z)\le U(T)/z^2`$ or $`B(z)\le U(T)/(2\pi z)`$ before summing.
All distance factors cancel. With $`r/q_k\ge m`$ the resulting bounds are

```math
\frac{2C(a+2)U(T)}{E m^3 t_{\rm lo}^2},\qquad
\frac{2U(T)}{2\pi\epsilon q_k E m^3 t_{\rm lo}}.
```

Dividing by the prefactors in the preceding display gives
$`U(T)/L_2^2`$ and $`U(T)/(2\pi L_1)`$, where

```math
L_2=\frac{mt_{\rm lo}}a\sqrt{\frac{w_2(v)(a+1)}{2(a+2)}},\qquad
L_1=\frac{mt_{\rm lo}}{2a}w_1(v).
```

`H2_sup_iv` and `tH1_sup_iv` implement the minima with these two
normalizers, dropping the division at zero. For $`T\le0.05`$ the direct
quadratic bound alone suffices. The $`L_i`$ serve only to combine
bounds for a pair. Neither sample needs to satisfy $`z\ge L_i`$.
For $`a=1`$ the table normalized by $`E_{k-1}`$ uses
$`(A+x)/A\le2`$ and $`A(A+x)\le6`$, giving prefactor
$`2Cw_2(v)/E_{k-1}`$ and $`L_2=t_{\rm lo}\sqrt{w_2(v)/6}`$.
The rank tails use
$`\sum_{v\ge b}w_2(v)\le b^{-2}+2/b`$ and the complete sum
$`W=2\zeta(2)-1`$. For omitted bands use
$`\sum_{m=b+1}^a1/m\le\log(a/b)`$.

## Digit tails and earlier levels

Let $`h_a=\sum_{i=1}^a1/i`$. The full `SEMI` weight is
$`2h_{a-1}/a+\sum_{u<a}u^{-2}`$. The alternative weight sum is
this divided by $`a`$, by changing $`u`$ to $`a-u`$.
For a tail beginning at $`b\ge2`$, partial fractions give

```math
\sum_{u=b}^{a-1}\frac{a}{(a-u)u^2}
=\frac{h_{a-b}+h_{a-1}-h_{b-1}}a+\sum_{u=b}^{a-1}u^{-2}
\le\frac{2\log a+2\gamma-h_{b-1}}a+\frac1{b-1}.
```

Here $`h_{a-1}\le\log a+\gamma`$ by monotonicity of
$`h_{a-1}-\log a`$ toward $`\gamma`$. Also
$`h_a\le\log a+\gamma+1/(2a)`$ by the trapezoidal bound for
$`1/x`$ on $`[a,N]`$ and passage to the limit.
Differentiation gives the maximum in `C_semi_tail_iv` and shows that
the displayed full-weight upper bound and
$`(a+1)(\log a+\gamma+1/(2a))/a^2`$ decrease for $`a\ge3`$.
These estimates justify the large-digit blocks. A bounded block
$`a_L\le a\le a_U`$ also permits $`z\ge t_{\rm lo}/a_U`$ on `SEMI`.

For an earlier level suppose $`at\le b\le3`$. The table
`Phi_amin_tab` bounds $`E`$ times the whole level for digits above
a specified minimum. For $`a\le60`$ it uses contiguous intervals of
$`t`$ through $`3/a`$ and prefix maxima. For $`a\ge61`$ use
$`(a+2)/a^2\le63/61^2`$ for `CONV` and $`z\le2b/61`$ for `REST`.
For each fixed $`1\le u\le10`$, evaluate the decreasing weight at
$`a=61`$ but take $`z\le b/u`$. In fact
$`(a-u+1)/a`$ increases to one for $`u>1`$. For example
$`[0;2,1,183,1000]`$ at $`k=2,u=2`$ gives $`x=2/3`$,
$`y=1/1000`$. Choosing $`b=(a+x)t`$ yields
$`z/b=545000/(551\cdot2001)>30/61`$, so using the endpoint
$`a=61`$ for the argument would miss this value.

Write $`H(z)\le Qz^2`$ for the global quadratic bound. The checker
bounds the kernel divided by $`t^2`$ directly on the low bins with the
same centered derivative estimate as in G1.1, and divides the envelope
by the squared left endpoint elsewhere. On `SEMI` the weight times
$`z^2`$ is at most $`4b^2/u^4`$ since $`a-u+1\le2(a-u)`$.
Thus $`u\ge11`$ costs a coefficient at most $`4/3000`$.
On `REST` use $`z=(r/q_k)t E/D`$ before the rank sum. The coefficient
of $`CQ t^2/E`$ is at most

```math
\frac{a+1}{a^4}\sum_{m=1}^{a}(m+1)\sum_{v\ge1}w_4(v)\le4W .
```

Together with $`(a+2)/a^2\le3`$, this proves the independent bound
$`[3C_0+ C(4\zeta(4)+4W)]Qb^2`$ used in `C_Phi_quad`.
For $`a=1`$ one can instead use $`M\le 2/E+E_{k+1}/E^2`$,
the `REST` prefactor $`C(1+E/E_{k-1})/E_{k-1}`$ and
$`z\le2t E/(vE_{k-1})`$, as in `level_a1_exact_iv`.

## Which boxes cover a point

For a convergent $`q_k`$, undoing the reduction and reflection of
$`j/c`$ yields a coprime pair with error of magnitude $`E_k>0`$.
The G3 exclusion therefore ensures at least one of the following
alternatives, in the checker's branch order.

```math
M<10,\qquad q_k\kappa>\epsilon,\qquad
4\pi^2 Mt^2<45,\qquad 4\pi^2t^2/M>60.
```

The last two expressions on the left equal
$`c^3q_k\kappa^2/E^4`$ and $`q_k^3c\kappa^2`$.
When $`M\ge10`$, the fourth branch is impossible for $`t\le1.5`$,
and the third is impossible for $`t>1.5`$. In the first branch
$`E\ge\lceil a/10\rceil`$. In the third use
$`MH(t)\le45 Q/(4\pi^2)`$ or the quadratic prefix bound.
In the fourth with $`M\ge10`$ use $`a\ge9`$,
$`t\ge\sqrt{600}/(2\pi)`$ and
$`C_0 M H(t)\le\zeta(3)U/60`$. These give the comparisons for
`CONV` and the corresponding hypotheses for `SEMI` and `REST`.

The $`t_k`$ strictly increase. Call levels through $`1.5`$ low and
the others high. A high level implies
$`X=2\pi(a_s+x)t_{s-1}>6\pi`$ by considering the final level.
In particular $`q\ge3`$. If all levels are high (case A), $`k=0`$
has no `REST`. When $`s=1`$, $`X>3\pi a_1`$. When $`s\ge2`$,
$`q\ge5`$ and $`E_0\ge2d`$, so $`X=2\pi q(E_0/d)t_0>30\pi`$.

**B1.** When all levels are low put $`k=s-1`$. Now $`E=d`$,
$`y=0`$, $`Mt=X/(2\pi d)`$ and for `SEMI`,
$`z=X/(2\pi u)-t`$. For $`s=1`$, $`q=a_s`$ and $`x=0`$.
Otherwise $`q_k\ge2`$, $`q\ge2a_s+1`$ and
$`xt=X/(2\pi)-a_s t`$. These identities bound the arguments,
the `SEMI` weights and the earlier levels. In particular
$`a_{s-1}\ge\lfloor1/x_{\rm hi}\rfloor`$.
The low-level condition gives $`a_s\ge\lfloor X/(3\pi)\rfloor`$.
The checker separates $`a_s\le24`$ from $`a_s\ge25`$ up to
$`X=120`$. Above this cut $`a_s\ge12`$. Branch 1 then requires
$`t\ge120/(20\pi d)`$ and branch 3 requires
$`t\le45d/(240\pi)`$. For $`d=1,s=1`$ one even has
$`a_s\ge13`$, so branch 2 gives $`t\ge13\epsilon/(2\pi)`$.
The $`d`$ boxes are $`1,\ldots,12`$ and $`d\ge13`$.

**B2.** Otherwise put $`k=k_1`$ at the last low level,
$`k_2=k+1`$, $`N=E_k/d\ge2`$ and $`h=E_{k_2}/d`$.
B2a is $`h=1`$, hence $`k_2=s-1`$. B2b has
$`2\le h<N`$. In particular $`N\ge3`$, and at $`N=3`$ the
remaining errors in units of $`d`$ are exactly $`2,1,0`$. Use

```math
y=h/N,\qquad
X=2\pi N^2(a+x+y)t,\qquad
t_{k_2}=\frac{N}{h}(a+x)t,\qquad
c\ge q_{k_2}E_k .
```

The cases $`k=0`$, $`a_k\ge2`$ and $`a_k=1`$ give respectively
$`x=0`$, $`0<x\le1/2`$ and $`1/2<x<1`$. Their lower bounds for
$`q_{k_2}`$ are $`a,2a+1,3a+2`$, with $`a\ge2`$ in the first case.
The checker splits $`d=1,\ldots,4`$ and $`d\ge5`$,
$`N=2,\ldots,11`$ and $`N\ge12`$, using either exact integers
or whole digit blocks. On unbounded $`d`$ or $`N`$ it retains both
branches 1 and 3. For a slice with $`C_0 M H(t)>\eta`$,
put $`\mu=\eta/(C_0 Q)`$, using the quadratic prefix through
$`t_{\rm hi}`$. Then $`(a+2)t^2>E_k\mu`$, so

```math
at>E_k\mu/t_{\rm hi}-2t_{\rm hi},\qquad
a>E_k\mu/t_{\rm hi}^2-2 .
```

These lower bounds justify the refinements in `eval_B2_ladder`.
All maxima used as lower bounds for arguments and table lookups take
lower interval endpoints. The preliminary B2 comparison against $`1.15`$
accepts the coarser bound only when that bound itself suffices.

**Levels before the last low one.** If $`i<k`$ then
$`a_{i+1}t_i\le(q_{i+1}/q_k)(E_k/E_i)t_k`$.
In B1 the normalized errors backwards start with $`1,a_s`$.
For $`i\le k-2`$ one may use $`q_{i+1}/q_k\le x`$. If the
preceding digit is one, `level_a1_exact_iv` uses the successive
errors $`a_s,a_s+1`$. For a lower cutoff on $`a_s`$, both
$`(1+a_s/(a_s+1))/(a_s+1)`$ and
$`(a_s/(a_s+1))xt_k/a_s`$ decrease for fixed upper bound on $`xt_k`$.

In B2 put $`b=a_k`$ and $`e=a_{k-1}`$ when these digits exist.
Reading backwards from $`k`$, the errors in units of $`d`$ are

```math
N,\qquad A'=aN+h,\qquad B'=bA'+N,\qquad eB'+A'.
```

The first step uses $`a=a_{k+1}`$, even though the level to be
bounded has digit $`b`$. For example, at $`(n,c,j)=(1024,8,11)`$
the digits are $`2,1,2`$. With $`k=1`$ the first two errors are
$`2,3`$, whereas $`bN+h=5`$. The check `check_B2_indices`
also covers $`(1200,13,18)`$ and $`(2048,13,18)`$ at different
indices of the same continued fraction.

For each digit block use a lower bound $`a_0`$ on $`a`$,
taking the lower endpoint or $`4`$, whichever is smaller.
Split $`b=1`$ and $`b\ge2`$, with lower endpoint $`b_0`$.
Then $`A'\ge A_0=a_0N+1`$ and $`B'\ge B_0=b_0A_0+N`$
since $`h\ge1`$ in both B2a and B2b. Also $`x\le1/b_0`$.
Write $`\Phi_{\ge m}(z)`$ for the preceding level table with
minimum digit $`m`$, on the range $`a_{i+1}t_i\le z`$.
The contributions at $`i=k-1,k-2`$ together are at most

```math
\frac{1}{d}\left[
\frac{\Phi_{\ge b_0}(Nt_{\rm hi}/A_0)}{A_0}
+\frac{\Phi_{\ge 1}(Nt_{\rm hi}/(b_0B_0))}{B_0}
\right].
```

Indeed $`q_{i+1}/q_k`$ equals $`1`$ and $`x`$, respectively.
A missing level costs zero. In `B2_earlier_split_iv`, on the
unbounded block $`N\ge12`$, replace $`N/(fN+g)`$ in the argument
by $`1/f`$ and $`1/(fN+g)`$ outside by $`1/(12f+g)`$.

Thereafter lower-bound successive errors by adding the previous two,
as permitted by the recurrence. In B2 the resulting bounds start at
$`3N+2,5N+3,\ldots`$ for $`i=k-3,k-4,\ldots`$ in units of $`d`$.
The quadratic bound gives inverse cubes of these lower bounds.
After the explicitly summed steps the additive sequence has ratios in
$`[3/2,2]`$, an invariant interval under $`r\mapsto1+1/r`$.
This proves the geometric tails even if there are fewer levels.

## Direct residue calculation for short B2 blocks

For some small digits the preceding estimates lose too much by treating
levels separately. There is a second way to sum **all** nonzero
frequencies for $`1\le r<q`$. In this range $`q`$ does not divide
$`r`$, so there are no zero frequencies. Keep $`S_q`$ and the terms
with $`r\ge q`$ unchanged. Take the smaller of the two complete bounds.
The test against $`1.21`$ only decides when to compute the second one.

Put $`W=N(a+x)+h=q/q_k`$ and $`Z=X/(2\pi)=NWt`$. The Euclidean
algorithm gives $`\gcd(N,h)=1`$, since the successive normalized
errors end at $`1,0`$. Choose integers $`u,v`$ with $`vN-uh=1`$.
By the signs of the two successive errors, the products of $`j/d`$
with $`q_k,q_{k+1}`$ are congruent to $`N,-h`$ modulo $`q`$, up to a
common sign. Thus $`u q_{k+1}+v q_k`$ is an inverse up to sign.
Dividing by $`q`$ gives the function

```math
g(x)=\frac{u(a+x)+v}{W},\qquad g'(x)=-\frac{1}{W^2}.
```

For each positive integer $`m`$, the two frequencies $`\pm dm`$
require $`r/q=\rho`$ and $`1-\rho`$, where $`\rho=\{m g(x)\}`$.
If $`\rho=0`$, neither residue occurs. When $`\rho=1/2`$ both
frequencies occur at the same harmonic and both are counted.
For either fraction $`w>0`$ the formula for $`P`$ gives

```math
P(qw,dm)=\frac{C}{d}\frac{H(wZ/m)}{wm^2}
\le\frac{C}{d}\frac{QZ^2w}{m^4}.
```

The pair therefore costs at most $`CQZ^2/(dm^4)`$. For $`m>24`$
the sum of $`m^{-4}`$ is at most $`1/(3\cdot24^3)`$ by integration.

`B2_residue_sum` divides the current range of $`x`$ into closed
intervals with endpoints in sixteenths. The case $`x=0`$ uses the
singleton. On each cell evaluate the two endpoints of $`mg`$ by
integer products. Subtract the floor of the minimum. If the new upper
endpoint exceeds one, retain the pair bound. Otherwise take the two
enclosing intervals for $`w`$ and bound each term above by the quadratic
expression. When $`w_{\rm lo}>0`$ one may also use

```math
\frac{C}{d}\,
\frac{\sup\{H(s):w_{\rm lo}Z_{\rm lo}/m\le s
                       \le w_{\rm hi}Z_{\rm hi}/m\}}{w_{\rm lo}m^2}.
```

If an endpoint is an integer, the actual pair there contributes zero.
Using either adjacent interval can only overcount. The checker takes
the maximum over cells and, in B2b, over all coprime $`2\le h<N`$.
The resulting bound already includes non-nearest frequencies below
$`q`$, so it replaces their estimate along with the level estimates.
`check_B2_residues` compares the two residues to direct enumeration
for the three indexing examples above.

## High levels and their tails

At the first high level $`k_2`$, `hl_cs_ge2` takes all four branch
bounds for `CONV` plus `SEMI` when $`a\ge2`$. For $`a=1`$ the
second list is empty and $`M\le3/E`$. The high tables use suffix
maxima through $`t=200`$, followed by the inverse-square tail and
the `SEMI` estimates above. A large finite upper argument in
`H_ub_iv` or `tH_ub_iv` already covers infinity if it reaches $`12`$.
Indeed on the last region each bound depends only on its lower endpoint.

At every later level $`i`$, apply cancellation in $`P`$ to both lists.
Each list contains at most one entry per positive multiplier
$`m`$ with $`r\ge m q_i`$, so together they cost at most

```math
\frac{2\zeta(3)U}{c\kappa^2 q_i^3}
=2C_0U\frac{M_{k_2}}{t_{k_2}^2}
 \left(\frac{q_{k_2}}{q_i}\right)^3.
```

Write $`F_0=0,F_1=1`$ for the initial Fibonacci values and
$`R=q_{k_2+1}/q_{k_2}`$. The recurrence gives
$`q_{k_2+1+j}/q_{k_2}\ge F_{j+1}R+F_j`$ and
$`M_{k_2}\le(R+1)/E_{k_2}`$. The function
$`(R+1)/(F_{j+1}R+F_j)^3`$ decreases for $`R\ge1`$.
Use $`R\ge2`$ for $`a\ge2`$ and $`R\ge1`$ otherwise.
The same identity based at $`k_1`$ controls all high levels in B2,
using $`q_{k_2}/q_{k_1}=a+x`$ and the decreasing ratio
$`(a+2)/(a+x_{\rm lo})^3`$. These are the two estimates compared
in `hi_levels_with_k1_cap_iv`.

For `REST` let $`L=s-1-k_2`$. A single high level has final digit
at least two. At larger depths the recurrence gives
$`E_{k_2+j}\ge F_{L-j+2}d`$ and
$`E_{k_2}/E_{k_2+j}\ge F_{j+1}`$, improved to $`F_{j+2}`$
at $`j=L`$. The forward denominator ratio is at least
$`F_{j+1}`$, improved to $`F_{j+2}`$ when $`R\ge2`$.
Multiplying bounds the growth of $`t`$. For $`a=1`$ one can use
$`E_{i-1}\ge\max(3d,E_i+d)`$, since this digit cannot be last.
`hi_rest_fib_duality_ub` uses these inequalities for $`L\le5`$
and for the first six levels when $`L\ge6`$. The rest have
$`t\ge F_{j+1}^2t_{k_2}`$.

For any lower bound $`t\ge T\ge100`$, sum the pair estimates
over $`v\ge1`$ by using

```math
\frac{2C(a+1)}{m a^2E}
\min\left\{\frac{H_*}{v^2},\frac{2(a+1)^2U}{m^2T^2}\right\}.
```

The integral of $`\min(H_*/x^2,K)`$ from zero to infinity is
$`2\sqrt{H_*K}`$. Also
$`((a+1)/a)^2\sum_{m=1}^a m^{-2}\le4`$, by checking $`a=1,2`$
and using $`(4/3)^2\zeta(2)<4`$ thereafter. This proves the first
bound in `single_hi_t_rest_iv`. For $`a\ge T/2`$ one can also
use the decreasing harmonic-weight bound at $`T/2`$. The checker
takes the larger of the two bounds. At $`j=11`$ the lower bound
$`T=144^2t_{k_2}`$ exceeds $`30000`$. Further lower bounds grow by
at least $`2.25`$ per step. The first estimate falls by at least
that factor. For the second the ratio is at most
$`(1+\log(2.25)/\log(T/2))/2.25<1/2`$.
This proves the final factor two in `rest_tail6_at_t_iv`.

The outputs `max_B1_d1`, `max_B1_d2`, `max_B2a`, `max_B2b` and
`max_CaseA` each include the other frequencies and the zero terms.
G1.4 adds the separate finite phase error to each exactly once.
