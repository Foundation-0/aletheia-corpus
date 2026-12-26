# Composite parameters for the triangular pair

**Theorem.** Let $`p>1`$ be odd and $`n=(p^2-1)/8`$. A triangular $`D(n)`$-quadruple $`\{n,2n,c,d\}`$ cannot have **both** $`p^2\mid c`$ and $`p^2\mid d`$. In particular, if every prime divisor of $`p`$ is $`3`$ or $`5`$ modulo $`8`$, the pair has no extension to a quadruple. This includes even $`n`$ and allows arbitrarily many distinct inert factors.

Indeed, in the latter case $`T^2-2S^2=-p^2`$ forces each prime divisor of $`p`$ to divide both $`S,T`$ by quadratic nonresiduosity. Divide out its square and repeat with multiplicity. Thus $`p\mid S,T`$, and $`S^2=8nc+p^2`$ gives $`p^2\mid c`$ since $`8n=p^2-1`$. The same applies to $`d`$.

This is a written supplement to the [proof of Filipin–Fujita–Jurasić, Conjecture 1.3](PROOF.md), which treats prime parameters. For a parameter with split factors we exclude only extensions with the indicated divisibility. The [exact checker](check_inert.py) verifies the finite parts and numerical inequalities below. There is no Lean verification.

## Reduction and the exact common divisor

Assume both divisibilities, write $`c=p^2c'`$ and $`d=p^2d'`$ with $`c'<d'`$, and use the notation of the proof. The five square equations immediately give (1), since $`p^2\mid u^2`$ implies $`p\mid u`$. By the descent of Lemma 3.1,
$`B_l=nc'`$, $`B_j=nd'`$ for $`1\le l\lt j`$, where $`B_m=A_m/8=P_{2m}P_{2m+2}/8`$. In particular

```math
(Z')^2=8p^2c'd'+1.
```

For the four index gcds $`g_i`$ of Lemma 3.2 put $`S=\sum_i g_i`$. We have the exact identity

```math
n\mid G:=\gcd(B_l,B_j)=\frac{1}{32}\prod_{i=1}^4 P_{2g_i}
\lt \frac{\beta^S}{2048}.
\tag{9}
```

To see this, let $`U_r=P_{2r}/2`$. Then $`U_r,U_{r+1}`$ are coprime and $`\gcd(U_a,U_b)=U_{\gcd(a,b)}`$ by strong divisibility. A prime power in both $`2B_l=U_lU_{l+1}`$ and $`2B_j=U_jU_{j+1}`$ must lie in a unique factor on each side. Hence $`2G=\prod_i U_{g_i}`$. The strict bound follows from $`P_{2r}\lt\beta^r/(2\sqrt2)`$. Its constant is sharp over unrestricted index pairs. To see this, take four distinct large primes, one per cell of the two-by-two gcd array. By the Chinese remainder theorem choose $`l,l+1`$ divisible by their respective row products and $`j,j+1`$ by their column products, with $`j>l`$. Each $`g_i`$ is then large, so $`2048G/\beta^S=\prod_i(1-\beta^{-2g_i})`$ approaches one.

For $`l\le4`$, enumerate odd $`3\le p\le\sqrt{8B_l+1}`$ with $`n\mid B_l`$. Apply Corollary 5.2 exactly as in §6, comparing **squares** of the positive quantities in (4) and using $`A_j\lt q_{\rm low}(k_0)^2/(p^2M)`$. The checker enumerates every such $`j`$ with $`n\mid B_j`$ and rejects the displayed square in every case. The four counts of parameters are $`2,5,10,4`$, with $`154,135,196,98`$ admissible pairs respectively.

## Which part of the prime proof needs replacing?

Let $`l\ge5`$. Sections 4–5 and Lemma 7.1 apply unchanged, since they only require (1), the Pell identities and $`8n\lt p^2\le9n`$. In §7.2, Steps 3–6 exclude $`d'\ge1200n^3(c')^3`$. Step 2 uses only oddness of $`p`$ and the Pell coordinates in its parity test. In fact it excludes

```math
5 n^2(c')^2 \le d' \le 200000 n^2(c')^4.
```

At the new left endpoint the upper bound on $`J_1`$ is at most $`0.004144\sqrt5+4.2427/\sqrt5\lt2`$, and the right endpoint and convexity argument are unchanged. The intervening Zone 2 is impossible by §8, since (9) supplies the required bound even for even $`n`$. In fact the first comparison in §8 now gives $`\beta^S>1562.4\,\beta^{8l-2j+3}\gt\beta^{8l-2j+7}`$ since $`\beta\lt6`$. Hence $`S\ge8l-2j+8`$, excluding $`(6,21)`$ already at the exponent level.

It remains to exclude $`d'\lt5 n^2(c')^2`$. The prime proof takes a square root of unity modulo $`p`$ to be a sign. For composite $`p`$ the signs may differ among its factors. We use the squared congruence for separated indices and a second integer for consecutive indices.

## Separated indices

Put $`h=j-l\ge2`$. The small window gives $`B_j\lt5n B_l^2\le5 B_l^3`$, so $`j\le3l-1`$. Indeed $`B_{3l}/B_l^3>0.9999999\cdot4096/\beta^2>5`$ by the estimates of §8.

We first bound $`p/c'\lt180`$. For $`5\le l\lt25`$ the checker verifies $`(8G+1)G^2\lt180^2B_l^2`$ over this entire range of $`j`$. For $`l\ge25`$ we have $`S\le l+9`$. If all four gcds are proper divisors of their respective row indices, Case A of §8 gives this. Otherwise $`j+b=m(l+a)`$ with $`a,b\in\{0,1\}`$ and $`2\le m\le3`$. The other entry in that row is one. In the other row the gcds divide $`m`$ and one of $`m\pm1`$ by subtraction, giving $`S\le(l+1)+1+3+4`$. Thus

```math
\frac p{c'}=\frac{pn}{B_l}
\lt\frac{192\,\beta^{(25-l)/2}}{0.9999999\cdot2048^{3/2}}\lt1.
```

Use $`I_0`$ of Step 1. As $`4I_0^2\equiv (Z')^2\equiv1\pmod p`$ and $`I_0`$ is a positive integer, $`I_0/\sqrt p>1/2`$. Yet the error estimates in that step give

```math
\frac{I_0}{\sqrt p}
\lt\frac{0.250001\sqrt{8.00000001}}{64}\sqrt{\frac{5p}{c'}}
+\frac{12.000002}{\sqrt{128}}\frac{\sqrt p}{\beta^h},
```

using $`d'/c'>\beta^{2h}`$. The first term is below $`1/3`$. For $`h\ge3`$, $`g_1,g_4`$ are coprime divisors of $`h`$, so $`g_1+g_4\le h+1`$. Also $`g_2\le h+1`$ and $`g_3\le h-1`$. Thus $`S\le3h+1\le4h-2`$. By (9), $`\sqrt p/\beta^h\lt(9/2048)^{1/4}/\sqrt\beta`$, making the second term less than $`1/8`$. For $`h=2`$, $`g_1,g_4`$ are $`1,2`$ in some order, $`g_2\mid3`$, $`g_3=1`$. Hence $`G\le P_2^2P_4P_6/32=105`$, $`p\le29`$, $`p/c'\le29\cdot105/B_5\lt1`$, and both terms are below $`1/4`$. This contradicts the squared congruence.

## Consecutive indices

Suppose $`j=l+1`$ and set $`P=P_{2l+2}\ge13860`$, $`Q=Q_{2l+2}`$. Then $`Q^2=2P^2+1`$ and $`P_{2l}P_{2l+4}=(3P-2Q)(3P+2Q)=P^2-4`$. By (9), $`n\le G\le3P/2`$, since $`g_1=g_4=1`$, $`g_2\mid2`$ and $`g_3=l+1`$. Consequently $`p^2\le13P`$. Put

```math
L=pPQ-4nZ',\qquad D=L^2-16n^2,\qquad H=8L^2-81p^2.
```

The square equation gives $`(4nZ')^2=16n^2+2p^2P^2(P^2-4)`$. Thus $`L(pPQ+4nZ')=9p^2P^2-16n^2`$, whence $`0\lt L\lt9p/\sqrt2`$. Squaring $`2pPQL=9p^2P^2+D`$ yields

```math
H=\frac{14L^2-288n^2}{P^2}+\frac{D^2}{p^2P^4}.
\tag{10}
```

Now $`L^2\lt41p^2\le533P`$ and $`|D|\le\max(L^2,16n^2)\le36P^2`$. Thus $`-648\lt H\lt 14\cdot533/13860+36^2/9\lt145`$. But $`H`$ is odd and $`H\equiv8(4nZ')^2\equiv2\pmod p`$, so $`p\le |H-2|\lt650`$. This bounds $`n\lt53000`$. If $`l\ge8`$ then $`P\ge P_{18}=2744210`$. In (10) the absolute value is then bounded by

```math
\frac{14\cdot533}{P}+288\left(\frac{53000}{P}\right)^2
+\frac19\left(\frac{533}{P}+16\left(\frac{53000}{P}\right)^2\right)^2\lt1,
```

impossible for an odd integer. For $`l=5,6,7`$ the checker tests all odd $`3\le p\lt650`$ with $`n\mid G`$. There are respectively eight, two and three candidates, and none gives a square. This finishes the proof.
