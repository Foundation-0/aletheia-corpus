# Exponential growth of the residue constructions

Both [structured families for Erdős problem #1100](STRUCTURED.md) have exponential base exactly the golden ratio $`\varphi=(1+\sqrt5)/2`$. If $`D_B(m)`$ counts their disjoint adjacencies with $`m`$ binary coordinates and the fixed extra multiples $`B`$, then

```math
D_B(m)=\Omega(\varphi^m/m),\qquad D_B(m)=O(m\varphi^m).
```

Here $`B`$ is either $`(1,2,4)`$ or $`(1,4,6,8)`$. Since each family adds a fixed number of extra coordinates, its exponential base per prime factor is also $`\varphi`$. The upper bound below also covers a more general class of weights.

## A bound from dyadic intervals

Let $`R=2^m`$ and take binary-coordinate weights $`q_iR-c2^i`$ for $`0\le i<m`$, with positive integers $`q_i`$ and an odd positive integer $`c`$. Assume all the weights are positive. Add any fixed list of positive multiples $`bR`$ whose coefficients have distinct subset sums. Let $`Q=\sum_iq_i+\sum_b b`$. The number of disjoint adjacencies is at most

```math
Q+5(Q+1)(c+1)^3(F_{m+2}-1).
```

We use $`F_0=0`$, $`F_1=1`$. In particular, if $`c`$ and $`Q`$ grow subexponentially in the total number of coordinates, this construction has upper exponential base at most $`\varphi`$.

Write each subset sum as $`\beta R+t`$ with $`0\le t<R`$. Its binary mask $`a`$ satisfies $`ca\equiv-t\pmod R`$. Oddness of $`c`$ makes $`a`$ unique for each $`t`$. Then $`\beta`$ determines the sum of the extra coefficients, so all complete subset sums are distinct. There are at most $`Q+1`$ occupied quotient blocks because all sums are between $`0`$ and $`QR`$. At most $`Q`$ adjacent pairs cross between blocks.

We use the following bound for shifts of binary masks. Let $`C_k(d)`$ count pairs of disjoint $`k`$-bit masks $`(x,x+d)`$, with both masks in $`[0,2^k)`$. For nonnegative offsets the low-bit split gives

```math
C_k(2d)=C_{k-1}(d),\qquad
C_k(2d+1)=C_{k-1}(d)+C_{k-1}(d+1).
```

In the even case both low bits must be zero. In the odd case either the first low bit is zero and there is no carry, or it is one and the carry increases the remaining offset by one. The initial adjacent count pair is $`(C_0(0),C_0(1))=(1,0)`$. Each step replaces one entry of an adjacent count pair by the sum of its entries. By induction the larger and smaller entries at depth $`k`$ are bounded by $`F_{k+1}`$ and $`F_k`$, respectively. Thus $`C_k(d)\le F_{k+1}`$ for every shift, including negative shifts by exchanging the masks. [The Fibonacci extremum for Stern’s sequence](https://cs.uwaterloo.ca/journals/JIS/VOL17/Lansing/lansing2.pdf)

Within one quotient block, consider a disjoint adjacency of residues $`t<t'`$. The smallest dyadic interval containing both has length $`L=2^j`$ with $`1\le j\le m`$. Its midpoint separates the two residues. At most one neighboring pair crosses any given midpoint within its interval.

Fix $`L`$. Write the interval as $`[uL,(u+1)L)`$, with residues $`t=uL+z`$ and $`t'=uL+z'`$. Write the two masks as $`ca=hR-t`$ and $`ca'=h'R-t'`$, where $`0\le h,h'\le c`$. The high-bit prefixes $`A=\lfloor a/L\rfloor`$ and $`A'=\lfloor a'/L\rfloor`$ are disjoint and each has $`m-j`$ bits. Their integer difference is within distance $`2`$ of $`(h'-h)R/(cL)`$. Indeed, $`(a'-a)/L`$ differs from that quantity by $`(z-z')/(cL)`$, with absolute value less than $`1/c`$, and taking floors changes the difference by less than $`1`$.

For each choice of $`h,h'`$ there are at most five possible shifts $`A'-A`$. At each shift the binary-mask bound gives at most $`F_{m-j+1}`$ disjoint prefix pairs. For fixed $`A,h`$, the identity $`t=hR-ca`$ gives

```math
hR/L-c(A+1) < t/L \le hR/L-cA.
```

The interval index $`u=\lfloor t/L\rfloor`$ therefore has at most $`c+1`$ possible values. It follows that at most $`5(c+1)^3F_{m-j+1}`$ intervals of length $`L`$ can contain the assigned midpoint of a disjoint adjacency. Summing over $`j`$ uses $`\sum_{j=1}^m F_{m-j+1}=F_{m+2}-1`$. Summing over quotient blocks and adding the edges between blocks proves the bound.

For the two families in the introduction, $`c=3`$ and $`Q=2m+\sum_b b`$, so the result is $`D_B(m)=O(m\varphi^m)`$.

## Consecutive residues give a matching exponential base

For an odd positive integer $`\ell`$, put $`U=2^\ell`$ and $`d_\ell=(U+1)/3`$. The binary-mask recurrence above gives

```math
\bigl(C_\ell(d_\ell-1),C_\ell(d_\ell)\bigr)=(F_\ell,F_{\ell+1}).
```

The initial pair at $`\ell=1`$ is $`(1,1)`$. The identity $`d_{\ell+2}=4d_\ell-1`$ and the two low-bit recurrences send any such pair $`(x,y)`$ to $`(x+y,x+2y)`$, so the equality follows by induction.

Partition the $`F_{\ell+1}`$ disjoint pairs $`(x,x+d_\ell)`$ by the difference in the number of one bits, which has at most $`2\ell+1`$ values. There are at least $`F_{\ell+1}^2/(2\ell+1)`$ ordered pairs of pairs in the same part, by Cauchy–Schwarz. For such a choice $`(x,x+d_\ell)`$ and $`(y,y+d_\ell)`$, form the two concatenated masks

```math
a_0=xU+y+d_\ell,\qquad a'_0=(x+d_\ell)U+y.
```

The halves are disjoint in each position. The two masks have the same number of one bits because the differences in the high and low halves cancel. Their difference is $`(U^2-1)/3`$.

Every $`m\ge2`$ is uniquely $`2\ell+s`$ with $`\ell`$ odd and $`0\le s\le3`$. Let $`v_s`$ be the entry of $`(0,1,1,5)`$ with index $`s`$, starting at zero. Extend the masks by setting $`a=a_0`$ and $`a'=a'_0+v_sU^2`$. The new high bits remain disjoint. With $`R=2^m`$ and $`K=(3v_s+1)/2^s`$, their difference satisfies

```math
3(a'-a)=KR-1.
```

Therefore the residue of $`a'`$ is one greater than the residue of $`a`$ modulo $`R`$. Discard the case where the residue of $`a`$ is $`R-1`$. At most one starting mask has that residue, and the concatenation determines both original pairs from the starting mask. For the remaining pairs, the residues are consecutive integers $`t,t+1`$. Writing $`3a=hR-t`$ gives $`3a'=(h+K)R-(t+1)`$.

To place these residues in the same quotient block, let $`j,j'`$ be their extra digits. In the two families, the block of a mask is $`2\,\mathrm{popcount}(a)+j-h`$. Hence we need $`j'-j=K-2\,\mathrm{popcount}(v_s)`$. The following choices have that difference and use disjoint subsets of the extra coordinates.

| $`s`$ | Required difference | $`(j,j')`$ for $`B=(1,2,4)`$ | $`(j,j')`$ for $`B=(1,4,6,8)`$ |
| ---: | ---: | ---: | ---: |
| 0 | 1 | $`(0,1)`$ | $`(0,1)`$ |
| 1 | 0 | $`(0,0)`$ | $`(0,0)`$ |
| 2 | −1 | $`(1,0)`$ | $`(1,0)`$ |
| 3 | −2 | $`(2,0)`$ | $`(6,4)`$ |

A quotient block contains at most one subset for each residue. Since these two residues are consecutive, the complete subsets are adjacent, and the binary and extra coordinates are disjoint. Different starting masks give different adjacencies. For both choices of $`B`$ this proves the explicit lower bound

```math
D_B(m)\ge \frac{F_{\ell+1}^2}{2\ell+1}-1,\qquad m=2\ell+s.
```

As $`2\ell`$ differs from $`m`$ by at most three, this is $`\Omega(\varphi^m/m)`$. In combination with the upper bound it gives $`\lim_{m\to\infty}D_B(m)^{1/m}=\varphi`$. The unrestricted maximum in Erdős #1100 remains open.
