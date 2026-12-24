# Where the two Sabra modes cancel

## Which quantity has a valuation?

In [`turbulence/model.js`, lines 11–21](../../turbulence/model.js#L11-L21)
the energy is $\sum |u_n|^2$. With $a=1$, $b=-1-c$,
$k_n=k_0\lambda^n$ and $X_n=k_n\Sigma_n$, the two constant flux
balances are

$$
2(X_{n+1}-cX_n)=\epsilon,\qquad
2c^{-n}(X_{n+1}-X_n)=\delta.
$$

Subtract after multiplying the second identity by $c^n$. This gives

$$
2(1-c)X_n=\epsilon-\delta c^n.
$$

For $c=-1/2$ this is the repository's $3k_n\Sigma_n$ law.
Here $\Sigma_n=\langle\mathrm{Im}\,T_{n-1}\rangle=-S_3(k_n)$
in the convention of [L’vov et al., equation 16](https://doi.org/10.1103/PhysRevE.58.1811).
The fluxes are constant. The varying quantity is the third-order
correlator they determine. We study its rational continuation for
$n\ge0$, $k_0>0$, $\lambda>1$ rational, and rational $\epsilon,\delta$.
The inertial-range hypothesis only applies where both balances hold.
For example, the physical boundary $T_{-1}=0$ would require
$\epsilon=\delta$ if the law were imposed there. Arbitrary amplitudes
at shell zero below refer to the algebraic continuation.

## The shell theorem

Write $v=v_2$ with $v(0)=+\infty$. For both amplitudes nonzero put
$A=v(\epsilon)$, $B=v(\delta)$, $h=v(k_0)$, $l=v(\lambda)$.
Factoring out $2^{-n}$ in the numerator leaves
$2^n\epsilon-(-1)^n\delta$. Its two terms have valuations $A+n$ and
$B$. Off equality the smaller one survives because exactly one
normalised summand is odd. Thus

$$
v(\Sigma_n)=\min(A+n,B)-(1+l)n-h,\qquad n\ne n_*=B-A.
$$

For dyadic spacing the early slope is $-1$, the eventual slope $-2$,
and the intercept on the latter branch is $B-h$. If $n_*<0$ that
branch covers every nonnegative shell. If $\delta=0$ only the first
line $A-ln-h$ remains. If $\epsilon=0$ only the second remains.
Both zero gives infinite order throughout.

**Every resonance.** A nonzero rational ratio $\epsilon/\delta$ has
one tie in the index set exactly when $v(\epsilon/\delta)\le0$.
At that shell put $R=2^{n_*}\epsilon/\delta$ and $s=(-1)^{n_*}$.
Both are units, hence

$$
v(\Sigma_{n_*})=B-(1+l)n_*-h+J,\qquad J=v(R-s)\ge1.
$$

For each finite $j\ge1$, the ratios giving jump exactly $j$ at shell
$N$ are precisely $2^{-N}((-1)^N+2^j u)$ with $v(u)=0$.
Infinite order occurs precisely for $\epsilon/\delta=(-1/2)^N$.
This proves necessity and sufficiency and allows arbitrarily deep
jumps. The two affine orders locate the tie. Their minimum alone loses
the unit difference. With equal nonzero amplitudes the only tie is
the zero at shell zero, so the late law already holds at shell one.

## Finite power sums at every order

Take $\lambda=2$ and define $M_{N,m}=\sum_{n=0}^N\Sigma_n^m$ for
$N\ge0$, $m\ge1$. These are powers of the rational correlations.
Higher statistical moments of the underlying velocities would require
additional data. For $\delta\ne0$ write

$$
s=(-1)^N,\qquad R=2^N\epsilon/\delta,\qquad
D=\delta/(3k_0\,4^N).
$$

Reversing the shell order gives
$\Sigma_{N-i}=D\,2^i(R-s(-2)^i)$, hence

$$
\frac{M_{N,m}}{D^m}=P_{N,m}(R)=
\sum_{j=0}^{m}\binom mj R^{m-j}(-s)^j G_N((-1)^j2^{m+j}),
\qquad G_N(z)=\frac{1-z^{N+1}}{1-z}.
$$

Every geometric factor is an odd integer because its constant term is
one and its ratio even. The two endpoint terms have binomial coefficient
one. If $v(R)\ne0$ exactly one endpoint has least order, so

$$
v(M_{N,m})=m[v(D)+\min(0,v(R))].
$$

This includes $R=0$ by retaining only $j=m$. If $\delta=0$ and
$\epsilon\ne0$, the last shell uniquely minimises the order and the
answer is $m(A-h-N)$. When both vanish the sum vanishes.

**First power.** Put $A_N=2^{N+1}-1$, $B_N=(1-(-4)^{N+1})/5$.
Then $M_{N,1}=D(A_NR-sB_N)$. Both coefficients are odd. The unique
zero ratio is $2^{-N}sB_N/A_N$. The exact excess at a tie is
$v(R-sB_N/A_N)$. Generally the ratio killing a prefix differs from
the one killing its final shell.

### The carry formula, including cancellation between columns

For $R=u/v_0$ in lowest terms with $v_0>0$, multiply $P$ by $v_0^m$.
Let $\alpha=v(u)$, $\beta=v(v_0)$, $u'=u/2^\alpha$, $v'=v_0/2^\beta$
for $u\ne0$. [Legendre's formula](https://arxiv.org/abs/1907.11902)
counts one factor for each multiple of each power of two,

$$
v(d!)=\sum_{i\ge1}\lfloor d/2^i\rfloor=d-s_2(d).
$$

The last equality follows by summing the contribution $2^i-1$ of each
set bit $i$. Subtract the three factorial orders to obtain
$e_j=s_2(j)+s_2(m-j)-s_2(m)$, the number of binary carries in
$j+(m-j)$, since each carry decreases the digit sum by one. This is
Kummer's binomial valuation. Place the odd signed integer

$$
a_j=\frac{\binom mj}{2^{e_j}}(u')^{m-j}(-s v')^j
G_N((-1)^j2^{m+j})
$$

in column $d_j=e_j+(m-j)\alpha+j\beta$. Let $b_i$ sum the entries
in column $i$. Start at the lowest occupied column with carry zero.
Add the carry to $b_i$. If odd, stop at $i$. Otherwise pass half the
signed total to column $i+1$, including any empty columns. Above the
last column take the valuation of the remaining carry, giving infinite
order if zero. Call the resulting first nonzero bit index $I$. Then

$$
v(M_{N,m})=m(v(D)-\beta)+I.
$$

Indeed $\sum_i 2^i b_i=v_0^mP_{N,m}$, and each pass preserves this
integer after discarding a zero bit. In the zero numerator case only
$j=m$ is needed. This gives a finite integer procedure even for an
exact zero. A minimum-only rule fails already for $N=1,m=2,R=1$.
The endpoint terms sum to $5+17=22$, of order one. The middle term
is $-14$, leaving $8$ of order three.

### A closed split at the resonant endpoint

For $N=0$ just take $m\,v(\Sigma_0)$. For $N\ge1$ and $v(R)=0$
write $R=s+2t$ with $v(t)\ge0$. Reversal now gives

$$
P_{N,m}=2^m F(t),\qquad
F(t)=t^m+(3s+2t)^m+
\sum_{i=2}^N 2^{(i-1)m}(s+2t-s(-2)^i)^m.
$$

* If $t$ is even, including $t=0$, only the second term is odd.
  The order of the prefix is $m(v(D)+1)$. The preceding shell survives
  even when the final shell vanishes.
* If $t$ is odd and $m$ even, the first two powers are each one
  modulo four and every other term vanishes modulo four. The order is
  exactly $m(v(D)+1)+1$.
* For odd $m$, $F$ has a unique root $\theta$ in the 2-adic integers.
  Modulo two the root must be odd. At any odd argument the derivative
  is odd, since every derivative after the first term carries a factor
  two. Thus among $t$ and $t+2^h$ above a root modulo $2^h$, exactly
  one lifts modulo $2^{h+1}$ for $h\ge1$. These compatible residues
  define $\theta$. The divided difference of $F$ at two odd arguments
  is odd, by factoring the power differences. Hence for odd $t$
  the order is $m(v(D)+1)+v(t-\theta)$, with equality to infinity
  exactly at the root. Each finite positive extra depth occurs for
  rational data by taking the failed lift at that bit.

The carry formula computes the answer without assuming this 2-adic
root is rational. The verifier compares the failed lifts directly
against sums of rational powers, including $m=1$.

## Why the prime changes, and when it does not

For any prime $p$ and rational $c\ne0,1$, compare $v_p(\epsilon)$ and
$v_p(\delta)+nv_p(c)$ for nonzero amplitudes. At a tie the extra term
is $v_p(\epsilon/(\delta c^n)-1)$, possibly zero at odd primes.
Subtract $v_p(2(1-c)k_0)+nv_p(\lambda)$ in either case. This also
covers rational spacing $\lambda=P/Q$ by subtracting
$n(v_p(P)-v_p(Q))$ for the spacing. A tie can recur when $v_p(c)=0$.

Take $\epsilon=\delta=k_0=1$, $n\ge1$.

| Spacing | $c$ | $v_2(\Sigma_n)$ | $v_3(\Sigma_n)$ |
|---|---|---|---|
| $2$ | $-1/2$ | $-2n$ | $v_3(n)$ |
| $3$ | $-1/2$ | $-n$ | $v_3(n)-n$ |
| $3/2$ | $-1/2$ | $0$ | $v_3(n)-n$ |
| $3$ | $-1/3$ | $v_2(n)-1$ | $1-2n$ |

For the first three rows $v_3((-2)^n-1)=1+v_3(n)$.
An exponent coprime to three preserves order by the geometric sum.
Cubing $1+3^h u$ with $h\ge1$ and $u$ a unit raises it by exactly
one by expansion. Similarly $v_2((-3)^n-1)=2+v_2(n)$, since an odd
power preserves the order and each squaring of a number equal to one
modulo four raises it by one. This proves the last row after dividing
by $2(1-c)=8/3$.

The full transfer to a prime $p$ takes $\lambda=p$, $c=-1/p$,
$b=-1+1/p$ so that $a/c=-p$ tracks the alternating wavenumber.
The numerator has order $-n$ and the denominator order
$n+v_p(2)-1$. Consequently $v_p(\Sigma_n)=1-v_p(2)-2n$.
Changing only spacing leaves the second invariant weighted by $(-2)^n$.
In particular, its interpretation as a wavenumber-weighted helicity
depends on the choice of coefficients.

## Five neighbouring tests

1. **Threshold.** Sample both sides of each tie, including indices
   near powers of two, exact zeros and a jump of 129 bits. Testing
   only small positive shells with equal fluxes misses the first slope.
2. **Orders and units.** Compare the lower envelope against the signed
   polynomial. The order-three example above identifies the missing
   column, and the odd-order lifts resolve it at arbitrary depth.
3. **Separate modes.** The shift filters $X_{n+1}-X_n$ and
   $X_{n+1}-cX_n$ kill one mode apiece. Deleting a single resonant
   shell leaves both modes at every subsequent index.
4. **Blind observation.** For equal unit fluxes,
   $\Sigma_1=1/(2k_0\lambda)$ for every $c\ne1$. At spacing three the
   second shell already distinguishes $c=-1/2$ and $-1/3$ by orders
   $-2$ and $-3$ at three.
5. **Poles and zeros.** A spacing denominator can cancel the slope,
   while a unit match can remove an entire shell. The identity with
   binomial carry arithmetic holds for powers of the correlation.
   Transferring these orders to measured intermittent fluctuations
   would require a separate map from observations to exact rationals.
