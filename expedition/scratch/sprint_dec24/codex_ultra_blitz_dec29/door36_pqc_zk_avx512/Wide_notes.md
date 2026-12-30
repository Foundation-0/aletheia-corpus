# Wide-field arithmetic in `wide.hpp`

All vector outputs are canonical. One vector contains eight independent residues, each stored in an unsigned 64-bit word. The public loops use lengths divisible by eight and disjoint arrays in coefficient-major order. The scalar reference reduces using unsigned integer remainder. It reduces each Goldilocks product before the next sum, so the largest scalar product is at most $(p-1)^2<2^{128}$ and the largest scalar update is at most $8(p-1)<2^{67}$. Mersenne scalar products are at most $(p-1)^2<2^{62}$ and updates at most $3p-1$.

## Goldilocks

Set $R=2^{32}$, $P=R^2-R+1$, $E=R-1$. Use the polynomial basis modulo $X^d-7$ for $d=2,3,4$. Direct exponentiation modulo $P$ gives $7^{(P-1)/2}=P-1$ and $7^{(P-1)/3}=P-R$. The first test excludes a square and the second excludes a cube, proving irreducibility for degrees two and three. In degree four, put $z^2=7$. The norm of $z$ from the quadratic extension is $-7$, a nonsquare since $P=1\pmod 4$. A square has square norm, so adjoining a square root of $z$ gives degree four.

For output $k$ compute
$$
c_k=\sum_{j=0}^k x_j y_{k-j}+7\sum_{j=k+1}^{d-1}x_j y_{k+d-j}.
$$
Variant 1 performs $d^2$ canonical field products, $d(d-1)$ modular sums and $d-1$ modular scalings by seven. Variant 3 uses Karatsuba, with cross term $(a+b)(c+d)-ac-bd$, on quadratics, on each of the three pairs for cubics and recursively on even/odd pairs for quartics. These use 3, 6 and 9 canonical field products. For quartics the even and odd factors are pairs in $z=X^2$ with $z^2=7$. Multiplication by $z$ maps $(u,v)$ to $(7v,u)$.

### Standard Solinas reduction and explicit carries

Write $x=x_0+Rx_1$ and $y=y_0+Ry_1$. With $[t]_R=t\bmod R$ define

* $a=x_0 y_0\le E^2$.
* $b=x_1 y_0+\lfloor a/R\rfloor\le R^2-R-1$.
* $c=x_0 y_1+[b]_R\le R^2-R$.
* $h=x_1 y_1+\lfloor b/R\rfloor+\lfloor c/R\rfloor=\lfloor xy/R^2\rfloor\le E^2$ and $l=[a]_R+R[c]_R<R^2$.

Thus $xy=l+hR^2\equiv l-\lfloor h/R\rfloor+E[h]_R$ because $R^2\equiv E$ and $R^3\equiv-1$. The difference of two words is computed with borrow. If $l<\lfloor h/R\rfloor$, the wrapped difference is reduced by $E$, replacing the added $R^2$ by $P$. This is nonnegative because the subtrahend is at most $R-1$. Canonical subtraction uses the same operation. Canonical addition takes the low word of the sum and adds $E$ modulo $R^2$ if carry occurred or the low word is at least $P$. This represents one subtraction of $P$. In every call the **mathematical** sum is below $2P$, including the noncanonical case where a full word is added to a value at most $E^2$, totaling at most $2P-2$. Scaling by seven doubles three times by a bit shift, folds the three high bits by multiplying by $E$ and subtracts the original input. Its first addition is bounded by $R^2-1+7E<2P$. These word operations explicitly encode carry/borrow using masks. A raw, unreduced 64-bit Goldilocks product does not fit a 64-bit lane.

### Delayed reduction using AVX-512 IFMA

Use $L=2^{52}$ and write $x=u+Lv$, $y=s+Lt$, where $0\le u,s<L$ and $0\le v,t\le4095$. Each product contributes three integers

$$
\ell=[us]_L,\qquad m=\lfloor us/L\rfloor+[ut]_L+[vs]_L,\qquad
h=\lfloor ut/L\rfloor+\lfloor vs/L\rfloor+vt.
$$

Their value is $\ell+Lm+L^2 h=xy$ exactly. Seven IFMA instructions accumulate these three numbers. First accumulate terms from the wrapped diagonal, then scale all three accumulators by seven via $(a\ll3)-a$, then add the unwrapped terms. Let $W=k+1+7(d-1-k)$ and $J=\max(W,8(d-1-k))$. The final bounds are $W$ times the per-product column below. The bound for **every partial sum and pre-subtraction shift** uses $J$ instead. This accounts for the larger factor eight, including the temporary value in the shift.

| Integer | Per-product upper bound | Bound with $W\le22$ | Bound with $J\le24$ | Whole high bits free, u64 |
|---|---:|---:|---:|---:|
| $\ell$ | $L-1$ | 99079191802150890 | 108086391056891880 | 7 |
| $m$ | $3(L-1)$ | 297237575406452670 | 324259173170675640 | 5 |
| $h$ | $4095^2+2\cdot4094$ | 369098686 | 402653112 | 35 |

The bounds are inclusive and conservatively independent. Here the bit margin for upper bound $U$ and $b$ available magnitude bits is $b-\operatorname{bitlength}(U)$, with fractional headroom $b-\log_2(U+1)$. To finish once per output, take $q=\lfloor m/2^{12}\rfloor$, $r=q-2^{16}=r_0+Rr_1$ with $0\le r_0<R$. We have $0\le q\le72567767433215$ (17 spare bits), $-65536\le r\le72567767367679$ and $-1\le r_1\le16895$. The code computes a signed shift on the two's-complement representation of $r$. Since $L^2\equiv -256$ and $R(R-1)\equiv-1$,

$$
\ell+Lm+L^2h\equiv
\underbrace{\ell+2^{48}-2^{16}-256h-r_0-r_1}_{v'}
+\underbrace{Rr_0+2^{52}[m]_{4096}}_{w}.
$$

Indeed, $qR^2\equiv q(R-1)\equiv Rr_0-r_0-r_1+2^{16}(R-1)$. The bias keeps $v'\ge281376192397314$. Its subtrahend $256h+r_0\le256\cdot369098686+E$ fits 37 bits. Each summand of $w$ fits one word. Its carry is at most one and contributes $E$ to $v'$. Including that correction, $v'\le99360671073763306$ (7 spare bits). Canonical addition of this value and the low word of $w$ finishes the product. There are $d^2$ bilinear products, $7d^2$ IFMA instructions, $3(d-1)$ shift/subtract pairs and $d$ final reductions. The 50%, 66⅔% and 75% savings for degrees 2, 3 and 4 count final reductions against schoolbook. The savings against Karatsuba are smaller. Degree one is a control and has no opportunity to delay across products.

## Mersenne31

Use $p=2^{31}-1$, $i^2=-1$, $Y^2=2+i$. The first extension is a field since $p=3\pmod4$. The norm of $2+i$ is $5$ and $5^{(p-1)/2}\equiv-1\pmod p$, so the second extension is also a field. The coefficient order is $1,i,Y,iY$. Define $F(t)=(t\mathbin{\&}p)+\lfloor t/2^{31}\rfloor$ for unsigned $t$. Then $F(t)\equiv t$ and $F((p-1)^2)$ need not be its maximum. An inclusive upper bound over $[0,U]$ is $p+\lfloor U/2^{31}\rfloor$.

Standard schoolbook and Karatsuba reduce a single product via $F$ and a conditional subtraction since $p+\lfloor (p-1)^2/2^{31}\rfloor<2p$. Modular sums and differences use inputs $a+b$ and $a+p-b$ in $[0,2p-1]$, then unsigned minimum of the word and its word-sized difference with $p$. If that difference wraps, the minimum selects the first word. Schoolbook and Karatsuba use 4 and 3 field products for quadratic elements and 16 and 9 for the tower.

For the delayed quadratic product $(a+bi)(e+fi)$ use the unsigned integers $ae+p(p-1)-bf$ and $af+be$. The intervals are $[p-1,9223372021822390278]$ and $[0,9223372019674906632]$ (one spare bit each). For the delayed tower product center all eight inputs to $[-B,B]$ where $B=(p-1)/2$ by masked subtraction. Signed 32×32 products then have magnitude at most $B^2$. For inputs $(a,b,c,d)$ and $(e,f,g,h)$ put $u=cg-dh$, $v=ch+dg$ and compute

$$
(ae-bf+2u-v,\;af+be+2v+u,\;ag+ce-bh-df,\;ah+cf+bg+de).
$$

Here $|u|,|v|\le2B^2$. Even the termwise bound $8B^2<2^{63}$ suffices. The tight maximum of $|2u-v|$ is $4B^2$ because $B(|2c-d|+|c+2d|)$ is separately convex in $c,d$ and equals $4B^2$ at every corner. The same argument holds for $2v+u$. Thus all signed partial sums are bounded by $6B^2=6917529014756179974$ (zero whole spare signed magnitude bits). The last two coordinates need only $4B^2$. Each of the four extrema is attainable in isolation. Adding the multiple $2^{32}p$ to each signed result gives an unsigned number in $[2305843017803628538,16140901047315988486]$ (zero whole spare bits), with the low-word sum implementing the signed-to-unsigned bias exactly.

In the quadratic case both accumulators are below $2p^2$. Hence a single fold is below $3p$ and two unsigned minima subtract $p$ up to twice. In the tower the bias requires two folds before one conditional subtraction. The two successive tower upper bounds are 9663676407 and 2147483651 (30 and 32 spare bits), and the latter is below $2p$. There is one final modular reduction per coordinate. Individual fold steps change from 4 to 2 for the quadratic and from 16 to 8 for the tower, excluding canonical sums and differences in the baselines.
