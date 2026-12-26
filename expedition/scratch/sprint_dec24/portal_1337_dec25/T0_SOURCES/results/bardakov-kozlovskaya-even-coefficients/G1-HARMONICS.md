# G1. How the Gaussian phase gives the bounds in the program

[The proposed proof](PROOF.md) is by Atharvsinh Jadav with the collaborators credited
in the [overview](README.md). OpenAI Codex supplied this derivation during
[review of PR #1105](https://github.com/1337isnot1337/solved-conjectures/pull/1105).
It identifies the inputs to [the minor-arc calculation](algebra/certify_G1_minor.py).
The approximation of the exact factors by the Gaussian factors is a separate
estimate, G1.3.

## The lattice and its endpoints

Write $`w=e^{i\phi}`$, $`\beta=\phi+j\pi`$ and index angles by
$`\eta=(c-2m)\pi/n`$. The small factors have $`0<m<c`$.
The Gaussian model extends the outer factors to all integers $`m<0`$
and $`m>c`$. Put $`b_m=\exp(-\kappa|m(1-m/c)|)`$.
For an inner factor use $`1-b_m e^{2\pi i jm/c-i\beta}`$, and for an
outer factor use $`1-b_m e^{-2\pi i jm/c+i\beta}`$. Neither endpoint
$`m=0,c`$ is in this product. They belong to $`B`$.

Take the imaginary parts of the logarithms expanded in $`b_m`$.
All these series are absolutely summable, since the two endpoints
are absent and the tails in $`m`$ decrease at least geometrically.
Pairing $`m`$ with $`c-m`$ removes the sine in the lattice frequency.
The midpoint, when present, occurs just once. Thus the model phase is

```math
\Phi^G=\sum_{r\ge1}\frac{\sin(r\beta)}r A_r,\qquad
A_r=\sum_{m\in\mathbb Z}\mathrm{sgn}(m(c-m))\,b_m^r\cos(2\pi rjm/c).
```

Set $`T=rc\kappa/2`$ and
$`f_T(v)=\mathrm{sgn}(1-v^2)e^{-T|1-v^2|/2}`$.
Then the signed weight is $`f_T(1-2m/c)`$. At a jump this function has
value zero, the average of the two limits. For nonnegative integers $`\nu`$ put

```math
D(T,\nu)=(-1)^\nu\int_{\mathbb R} f_T(v)\cos(\pi\nu v)\,dv .
```

Periodize $`f_T(1-2x/c)e^{2\pi i rjx/c}`$ with period one. On each
smooth piece the function and its first derivative have summable tails.
Fourier convergence at zero takes the mean at each jump, hence gives
exactly the sum with both endpoints deleted. The change $`v=1-2x/c`$
in the $`k`$th coefficient yields

```math
A_r=\frac c2\sum_{k\in\mathbb Z}D(T,|rj-kc|).
```

In particular the nearest frequency is $`D_r=c\,\mathrm{dist}(rj/c,\mathbb Z)`$.
Although $`d=\gcd(c,j)`$ divides it, the frequency in the integral is
$`D_r`$ itself. In a tie select just one of the nearest integers here
and count the other in the remaining sum.

## The exact expectation

Take $`\nu>0`$, $`x=\pi\nu`$, $`t=T/x`$, $`Z`$ standard normal and
$`u=\sqrt{t/x}\,Z`$. For the inner integral insert
$`e^{Tv^2/2}=\mathbb E e^{\sqrt T Zv}`$. At $`v=\pm1`$ the sines in
the antiderivative vanish. With $`a=\sqrt T Z`$ the integral, including
the sign $`(-1)^\nu`$, becomes

```math
e^{-T/2}\mathbb E\frac{a(e^a-e^{-a})}{a^2+x^2}
=\frac2x\mathbb E\frac{t+u}{(t+u)^2+1}.
```

The equality uses symmetry and the normal shift under multiplication
by $`e^{a-T/2}`$. For the two outer rays put $`|v|=1+y`$.
The factor $`(-1)^\nu`$ cancels the sign of the cosine at the endpoint.
Use $`e^{-Ty^2/2}=\mathbb E e^{i\sqrt T Zy}`$ and integrate against
$`e^{-Ty}`$. The quantity to subtract is

```math
2\int_0^\infty e^{-Ty-Ty^2/2}\cos(xy)\,dy
=\frac2x\mathbb E\frac{t}{t^2+(1+u)^2}.
```

The first interchange is dominated by a normal exponential moment and
the second by $`e^{-Ty}`$. Average the difference with its value at
$`-u`$. For $`a_0=1+t^2`$ write

```math
D_1=(a_0+u^2)^2-4t^2u^2,\qquad D_2=(a_0+u^2)^2-4u^2.
```

The two averaged fractions inside the expectations give

```math
\frac{t(a_0-u^2)}{D_1}-\frac{t(a_0+u^2)}{D_2}
=\frac{2tu^2\big((1+t^2)(t^2-3)-u^4\big)}{D_1D_2}.
```

Since $`xu^2=tZ^2`$, this is precisely the identity for
$`2\pi^2\nu^2D(T,\nu)`$ in [Section 4.1](REGIME2_DERIVATIONS.md).
The bound $`|F|\le14`$ there proves absolute convergence in $`k`$ for
each $`r`$.

## Quantities bounded by the checker

An upper envelope $`H_D(t)`$ for the absolute expectation at every
integer $`\nu\ge1`$ bounds each nonzero frequency contribution by

```math
\frac{c}{4\pi^2 r\nu^2}H_D\!\left(\frac{rc\kappa}{2\pi\nu}\right).
```

At a nearest nonzero frequency this is the input to the continued
fraction estimates. For the other frequencies write $`\nu=c|k+\delta|`$,
where $`|\delta|\le 1/2`$ and $`k\ne0`$. For each $`k\ge1`$ the two
distances lie in $`[k-1/2,k]`$ and $`[k,k+1/2]`$ in some order. This
gives the two terms in `G_kne0_ub_iv` with argument $`r\kappa`$ and
outside factor $`1/(4\pi^2cr)`$.

At $`\nu=0`$ one has $`r=q\ell`$ with $`q=c/d`$. With $`X=q^2\kappa`$,
the bound for all these terms is

```math
S_q(d,X)=\frac d2\sum_{\ell\ge1}\frac{|D(dX\ell/2,0)|}{\ell}.
```

This explains both the factor $`d/2`$ and the lower endpoint $`0.44`$
for $`T`$ in `S_q_ub_iv`. For the large-$`T`$ bounds set
$`s=T(1-|v|)`$ on the inside and $`s=T(|v|-1)`$ on the outside.
The cosines agree at each $`s\le T`$. Subtract first and bound the
remaining outer tail by $`\int_T^\infty e^{-s}\,ds`$. For every
$`\nu\ge0`$ this gives

```math
|D(T,\nu)|\le\frac{2}{T^2}\left(
\int_0^T e^{-s}\,2T\sinh(s^2/(2T))\,ds+Te^{-T}\right).
```

Multiplication by $`2\pi^2\nu^2`$ for $`\nu>0`$ gives the factor
$`4/t^2`$ used with the same integral in `I1_ub_iv`.
