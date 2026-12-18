# A growing multiple of the number of digits in the start

For a prime $`p`$ and an integer $`a\ge1`$ set $`g_p(a)=f(a,p)-v_p(a!)`$. It measures the extra divisibility obtained by adjoining distinct later factorials to $`a!`$. Use Haar probability $`\mu`$ on $`\mathbb Z_p`$ and put

```math
 K_p=\left\{x\in\mathbb Z_p:
   1+\sum_{i\ge1}e_iP_i(x)=0\text{ for some }e_i\in\{0,1\}\right\},
 \qquad b_p=\mu(K_p),\qquad P_i(x)=\prod_{u=1}^i(x+u).
```

The products satisfy $`v_p(P_i(x))\ge v_p(i!)`$, by counting multiples of each power of $`p`$ in the interval. Thus the series converge uniformly over all starts and words.

**Theorem.** For all sufficiently large primes $`p`$ take

```math
 H=\left\lfloor c_0\frac{\log p}{\log\log p}\right\rfloor,\qquad
 A_p=p^{H/3},\qquad h(Y)=\lfloor A_p\log_p Y\rfloor
```

with the absolute constant from [the row bound](fixed-start.md#1-covering-a-growing-number-of-digits). Then

```math
 \lim_{Y\to\infty}\frac1Y\#\{1\le a\le Y:g_p(a)\ge h(Y)\}
 =
 \lim_{Y\to\infty}\frac1Y\#\{1\le a\le Y:g_p(a)\ge h(a)\}
 = b_p.
```

Moreover $`1-b_p=p^{-1+o(1)}`$ as $`p\to\infty`$.

[Branch's result](https://github.com/oakplank/mathematics/blob/bfdb022fb08561b16a5567d5ee5c27f017890dfb/erdos/404/odd-prime-positive-measure.md#L73) gives density $`b_p`$ for any fixed additive increment to $`\lfloor\log_p a\rfloor`$, and a set of that density on which the excess tends to infinity, for every odd prime. Here $`p`$ must be sufficiently large. The multiplier $`A_p`$ grows faster than any fixed power of $`p`$. This result concerns varying starts. It does not produce a positive integer in $`K_p`$.

## 1. The upper bound and the use of translations

Let $`E_k`$ be the version of $`K_p`$ with equality required only modulo $`p^k`$. By uniform convergence these are unions of classes modulo $`p^k`$. For positive integers $`a`$, membership in $`E_k`$ is equivalent to $`g_p(a)\ge k`$, by dividing the factorial sum by $`a!`$. The sets decrease to $`K_p`$ by compactness of the space of words. Hence each upper limit in the theorem is at most $`\lim_k\mu(E_k)=b_p`$. Indeed, for fixed $`k`$ only finitely many early starts in the second count can fail the depth-$`k`$ test, and in the first count none fail once $`Y`$ is large.

Use $`W_k,W_\infty`$ and Haar probability $`\lambda`$ on $`p\mathbb Z_p`$ from the [tail estimate](tail-estimate.md). By (4) there, $`F=\{z\in p\mathbb Z_p:W_\infty(z)<1/2\}`$ has positive $`\lambda`$-measure. For almost every $`x\in\mathbb Z_p`$ some $`j\ge1`$ satisfies $`x+j\in F`$. Indeed, the union of the translates $`F-j`$ for $`j\ge1`$ has positive measure and is invariant modulo null sets under translation by one, since its translate by minus one is contained in it and has the same measure. Such a union has full measure. It has the same relative measure in every class modulo $`p^n`$ for each $`n`$, so is independent of every finite union of residue classes and hence of itself.

Outside the null set of negative integers, each $`P_j(x)`$ is nonzero. If $`x\in K_p`$, the prefix of a witnessing word then gives

```math
 1+\sum_{i=1}^{j-1}e_iP_i(x)\equiv0\bmod p^L,
 \qquad L=v_p(P_j(x)), \tag{6}
```

since all later terms are divisible by $`P_j(x)`$.

## 2. Passing to the integers

Fix $`\eta>0`$. By increasing finite bounds $`J,R`$, the set of $`x`$ admitting some $`j\le J`$ with $`j\ge1`$, $`x+j\in F`$, $`L\le R`$ and some prefix as in (6) has measure at least $`b_p-\eta`$. This follows from the preceding paragraph by continuity from below. Keep $`J,R`$ fixed.

Replace $`x+j\in F`$ by $`p\mid x+j`$ and $`W_D(x+j)<1/2`$ for a fixed integer $`D`$. This enlarges the set and makes it a finite union of residue classes. Its natural density on positive integers therefore equals its measure. By (5) of the tail estimate, we can take $`D`$ so large that the upper limiting fraction of $`a\le Y`$ satisfying

```math
 p\mid a+j,\qquad W_{h(Y)}(a+j)-W_D(a+j)\ge1/2
```

for any $`1\le j\le J`$ is at most $`\eta`$. Discard these starts. Every remaining start in the enlarged set has a suitable $`j`$ and prefix, with $`W_{h(Y)}(a+j)<1`$. The full tail at $`a+j`$ therefore covers every residue modulo $`p^{h(Y)}`$.

Write $`U`$ for the left side of (6) before reduction. Choose a tail representing $`-U/P_j(a)`$ to precision $`h(Y)`$, which is possible because this quotient is integral at $`p`$. The identity $`P_{j+i}(a)=P_j(a)P_i(a+j)`$ shows that appending its digits, starting at index $`j`$, cancels the prefix to the required precision. The digits used can be truncated to finitely many. This proves the first lower limit is at least $`b_p-2\eta`$. Since $`h(a)\le h(Y)`$ for $`a\le Y`$, the other lower limit is at least as large. Let $`\eta`$ tend to zero.

## 3. Estimating the limiting density

For $`1\le b\le p`$ define the possibly infinite number

```math
 \gamma_b=\max_{e_i\in\{0,1\}} v_p\left(1+\sum_{i=1}^{b-1} e_iP_i(-b)\right),
 \qquad v_p(0)=\infty .
```

With $`p^{-\infty}=0`$ we have

```math
 0\le 1-b_p-\frac1p\sum_{b=1}^p p^{-\gamma_b}
       \ll p^{-H}. \tag{7}
```

In fact, for uniform $`x\in\mathbb Z_p`$ the first $`b\ge1`$ with $`p\mid x+b`$ is uniform on $`1,\ldots,p`$. Conditional on $`b`$, the variable $`z=x+b`$ has law $`\lambda`$. Almost surely $`t=v_p(z)=v_p(P_b(x))`$ is finite. The prefix condition (6) at $`j=b`$ is equivalent to $`t\le\gamma_b`$ by substituting $`-b`$ for $`x`$ modulo $`p^t`$. The conditional probability of failure is $`p^{-\gamma_b}`$. Whenever it holds and $`W_\infty(z)<1`$, the full tail represents the needed quotient in $`\mathbb Z_p`$ exactly. Thus (4) of the tail estimate bounds the extra failure probability, proving (7).

For $`b\ge T+1`$ the [one-digit bound](fixed-start.md#1-covering-a-growing-number-of-digits) on the consecutive units $`P_1(-b),\ldots,P_{b-1}(-b)`$ gives $`\gamma_b\ge1`$. Also $`\gamma_1=0`$. Consequently

```math
 \frac1p\le 1-b_p\le\frac{T+1}{p}+O(p^{-H})=p^{-1+o(1)}.
```

One can enlarge the lower bound to $`\gg(\log p)/(p\log\log p)`$. For $`3\le b\le(\log p)/(2\log\log p)`$ every integer inside the valuation defining $`\gamma_b`$ is $`1`$ modulo $`b-1`$ and has absolute value at most $`3(b-1)!<p`$ for large $`p`$. Hence $`\gamma_b=0`$ throughout that range.
