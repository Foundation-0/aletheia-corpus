# Covering all residues in a typical factorial tail

The [fixed-start bound](fixed-start.md) uses a single row before each jump. This argument controls a tail containing many jumps, by averaging in its starting parameter. We prove a quantitative estimate strong enough to sample the parameter on ordinary integer intervals much shorter than the modulus.

The method builds on [Durfee's value and derivative tests, Section 12 of the alternate note](https://github.com/AstroCat93/erdos-404-research/blob/432021f5dd22008ad3982d08797e7d3fa1c62c26/note.md#L2289) and [Branch's estimates for individual Fourier levels](https://github.com/oakplank/mathematics/blob/bfdb022fb08561b16a5567d5ee5c27f017890dfb/erdos/404/odd-prime-positive-measure.md#1-an-estimate-for-one-frequency-level). The key steps here are to choose the law using the short-product theorem, to keep the remaining Fourier level when testing a prefix, and to iterate the resulting bound.

## 1. Two groups of positions

Let $`p`$ be a sufficiently large prime. Keep $`H=\lfloor c_0\log p/\log\log p\rfloor`$ from [the row bound](fixed-start.md#1-covering-a-growing-number-of-digits). Write $`v=v_p`$,

```math
 P_j(z)=\prod_{i=1}^j(z+i),\quad P_0=1,\qquad z\in p\mathbb Z_p .
```

Use Haar probability $`\lambda`$ on $`p\mathbb Z_p`$. The full tail consists of all sums $`\sum_{j\ge0} e_jP_j(z)`$ with $`e_j\in\{0,1\}`$. At precision $`k`$ we may stop before $`pk`$, since $`v(P_{pk}(z))\ge k`$.

Take two disjoint consecutive segments, each of length $`\lfloor p/3\rfloor`$, among the row positions $`0,\ldots,p-1`$. In either segment choose one binary word per residue modulo $`p^{2H}`$, using the weights $`P_i(-p)`$. This is possible by the row bound. For this group, take a uniform random word from that collection in each row of $`p`$ positions, independently from row to row, and set all other digits to zero. Thus the law is independent of $`z`$. The two groups have disjoint supports. We work with one at a time.

Put $`T_k(z)=\sum_{j<pk} e_jP_j(z)`$ with indices starting at zero. Write $`e_k^*(x)=\exp(2\pi i(x\bmod p^k)/p^k)`$ and set

```math
 D_k(z)=\sum_{t\in(\mathbb Z/p^k)^\times}
      \left|\mathbb E e_k^*(tT_k(z))\right|^2 .
```

For an independent copy $`\widetilde T_k`$, orthogonality at successive precisions gives

```math
 p^k\Pr(T_k(z)\equiv\widetilde T_k(z)\bmod p^k)
     =1+\sum_{i=1}^k D_i(z).
```

Use superscripts to distinguish the two groups and write

```math
 W_k(z)=\sum_{i=1}^k\big(D_i^{(1)}(z)+D_i^{(2)}(z)\big),\qquad
 W_\infty(z)=\lim_k W_k(z).
```

If $`W_k(z)<1`$ then each group has more than $`p^k/2`$ possible residues by Cauchy–Schwarz. Their sum fills the group, by intersecting one set with the target minus the other. Hence the full tail covers every residue at precision $`k`$. If $`W_\infty(z)<1`$, compactness of the binary digit space gives every target in $`\mathbb Z_p`$.

### Row valuations

Write

```math
 t_i=v(z+ip),\qquad V_j=v(P_{jp}(z))=\sum_{i=1}^j t_i,\qquad V_0=0 .
```

In row $`i`$ (positions $`(i-1)p,\ldots,ip-1`$) the normalized weights are $`P_u(s)`$, $`0\le u<p`$, with $`s=z+(i-1)p`$. Since $`s\equiv-p\bmod p^{t_i}`$ the normalized row sum is uniform modulo $`p^{\min(t_i,2H)}`$. In particular if $`t_i\le 2H`$ for $`1\le i\le k`$, then $`D_1=\cdots=D_k=0`$. For each level $`l\le k`$, take the row with $`V_{i-1}<l\le V_i`$. At a unit frequency of level $`l`$ that row alone makes the expected character zero.

## 2. A recursive estimate

For integers $`B\ge1`$ and $`k\ge1`$ let

```math
 G(k,B)=\{z\in p\mathbb Z_p:t_i\le B\ (1\le i\le k)\},
 \qquad I(k,B)=\int_{G(k,B)}D_k(z)\,d\lambda(z).
```

We claim, with an absolute implied constant,

```math
 I(k,B)\le
 p^{-k+8kp^{-H}+O((B+\log(2k))\log(2k))}. \tag{1}
```

Assume $`k>8(B+1)`$ and let $`r=\lfloor k/2\rfloor`$. On $`G(k,B)`$ choose the first $`j`$ with $`V_j\ge r+B`$ and put $`L=V_j`$. Then

```math
 r+B\le L\le r+2B,\qquad 1\le j\le L\lt k,\qquad m=k-L\le k/2.
```

Partition the domain by $`(j,L)`$. Each piece $`E`$ is invariant under translation by $`p^{k-r}w`$, since $`k-r>B`$ and the valuations up to $`B`$ are fixed by such a translation.

### Translation imposes a second constraint

In the squared modulus use the difference of two independent words. The prefix difference, consisting of the terms of indices less than $`jp`$, is a random integral polynomial $`A(z)`$. The remaining difference equals $`P_{jp}(z)U(z+jp)`$ with $`U`$ independent of the prefix. Modulo $`p^m`$ this $`U`$ has the same distribution as $`T_m-\widetilde T_m`$ at the shifted parameter, since $`m\le k-j`$.

The derivative of the remaining difference vanishes modulo $`p^r`$. Indeed $`P_{jp}`$ has valuation $`L`$ and its derivative has valuation at least $`L-B`$ by deleting one factor. In the integral over $`E`$, average over $`z\mapsto z+p^{k-r}w`$ for uniform $`w\bmod p^r`$. Taylor expansion through degree one is exact modulo $`p^k`$, and the average at any unit frequency forces $`p^r\mid A'(z)`$.

At a fixed $`z`$ in the translated integral, write $`P_{jp}(z)=p^L v_0`$ with $`v_0`$ a unit. Group frequencies $`t\bmod p^k`$ by their reduction $`u\bmod p^m`$. The tail contributes the nonnegative factor

```math
 \left|\mathbb E e_m^*(u v_0 T_m(z+jp))\right|^2.
```

The sum of the prefix characters over the $`p^L`$ lifts of $`u`$ is zero unless $`p^L\mid A(z)`$ and otherwise has modulus $`p^L`$. Independence, the triangle inequality and the permutation $`u\mapsto u v_0`$ of units therefore give

```math
 \int_E D_k(z)\,d\lambda(z)
 \le\int_E p^L
  \Pr(p^L\mid A(z),\ p^r\mid A'(z))
  D_m(z+jp)\,d\lambda(z). \tag{2}
```

The integral matters in (2). The derivative test was obtained by averaging on the entire invariant piece.

### Cost of the two constraints

Expose the two prefix words one row at a time. For row $`i\le j`$ put $`V=V_{i-1}`$ and $`s=z+(i-1)p`$. Compare any two successful completions of a given past. The difference of their prefix difference polynomials has the form

```math
 P_{(i-1)p}(z)Q(s).
```

We use the polynomial identity, with $`s=z+(i-1)p`$, before evaluation. The two constraints give

```math
 v(Q(s))\ge L-V,\qquad v(Q'(s))\ge r-V.
```

For the second bound, the derivative of the old product times $`Q(s)`$ has valuation at least $`V-B+L-V=L-B\ge r`$.

We always have $`L-V\ge t_i`$, hence $`Q(-p)\equiv0\bmod p^{t_i}`$. If $`V_i\le r`$ we have $`r-V\ge t_i`$ and $`L-V\ge t_i+B\ge2t_i`$, so Taylor expansion gives $`Q(-p)\equiv0\bmod p^{2t_i}`$. All terms from later rows vanish at the argument $`-p`$ because their normalized products contain the factor $`X+p`$.

Consequently the current row difference evaluated at $`-p`$ is prescribed modulo $`p^{t_i}`$, or modulo $`p^{2t_i}`$ when $`V_i\le r`$, up to a maximum usable precision $`2H`$. Its distribution before this test is uniform to that maximum precision. Multiplying these conditional bounds costs at most $`2(t_i-H)_+`$ digits per row compared with the uncapped count. Since $`\sum_{V_i\le r}t_i\ge r-B`$, we get

```math
 \Pr(p^L\mid A,\ p^r\mid A')\le
 p^{-L-r+B+2S},\qquad
 S=\sum_{i=1}^j(t_i-H)_+\le 2kp^{-H}+B .
```

Indeed $`t_i=1+v(z/p+i)`$. Counting multiples of $`p^h`$ for $`H\le h<B`$ among the first $`k`$ such factors gives at most $`k/p^h+1`$ at each power. This explains the loss $`S`$.

### Iteration

Under translation by $`jp`$, the piece $`E`$ maps inside $`G(m,B)`$ because $`j+m\le k`$. Use nonnegativity to enlarge the translated domain in (2). Summing over at most $`k^2`$ pieces and setting $`J(k,B)=p^k I(k,B)`$ gives

```math
 J(k,B)\le k^2 p^{5B+4kp^{-H}}
       \max_{1\le m\le k/2} J(m,B).
```

Here $`L-r\le2B`$. Below the cutoff $`k\le8(B+1)`$ use $`J(k,B)\le p^{2k}`$. In the iteration the sum of the successive precisions is at most $`2k`$, and the number of steps is $`O(\log(2k))`$. This proves (1).

## 3. Tail bounds on two parameter spaces

Put $`K=p^H`$. For $`k>K`$ choose $`B_k=\lceil6\log_p k\rceil`$. The union bound gives $`\lambda(G(k,B_k)^c)\le k p^{-B_k}\le k^{-5}`$. From (1), for all sufficiently large $`p`$ and uniformly over $`k>K`$,

```math
 I(k,B_k)\le p^{-(1-p^{-H/2})k}. \tag{3}
```

Indeed $`(\log(2k))^2/k`$ is decreasing in this range and at $`K`$ it is $`o(p^{-H/2})`$. For the first $`K`$ levels, the probability that any of the first $`K`$ row jumps exceeds $`2H`$ is at most $`Kp^{-2H}=p^{-H}`$. On the complement, $`W_K=0`$. Summing (3) for both groups and using Markov's inequality therefore yields

```math
 \lambda\{W_\infty\ge 1/2\}=O(p^{-H}). \tag{4}
```

We also need the following sampling estimate for **fixed** sufficiently large $`p`$. Set

```math
 A_p=p^{H/3},\qquad h(Y)=\lfloor A_p\log_p Y\rfloor .
```

For any fixed integer $`j\ge1`$ and any fixed $`\epsilon>0`$,

```math
 \lim_{D\to\infty}\limsup_{Y\to\infty}
 \frac1Y\#\{1\le a\le Y:p\mid a+j,
 \ W_{h(Y)}(a+j)-W_D(a+j)\ge\epsilon\}=0. \tag{5}
```

To prove this, take $`D>K`$ and write $`z=a+j`$. The fraction of all $`a`$ failing a valuation cutoff at some $`D<k\le h(Y)`$ with $`p\mid z`$ is at most

```math
 \sum_{k=D+1}^{h(Y)} k\big(p^{-B_k}+Y^{-1}\big)
 =O(D^{-4}+h(Y)^2/Y).
```

For each group and each $`k`$ the nonnegative function $`\mathbf{1}_{G(k,B_k)}D_k`$ is constant modulo $`p^k`$ since $`B_k+1\le k`$. Each class occurs at most $`Y/p^k+1`$ times. The normalized sum over the sampled integers of this function, restricted to $`p\mid z`$, is therefore at most $`(1+p^k/Y)I(k,B_k)`$. By (3) its sum over the relevant levels is at most

```math
 \sum_{k>D} p^{-(1-p^{-H/2})k}
   + \frac{h(Y)}{Y}p^{p^{-H/2}h(Y)}
 \le \sum_{k>D} p^{-(1-p^{-H/2})k}
   + h(Y)Y^{-1+p^{-H/6}}.
```

The second term tends to zero with $`Y`$ for fixed $`p`$, then the first tends to zero with $`D`$. Markov's inequality proves (5). The near-unit coefficient of $`k`$ in (3) is what allows the large multiplier $`A_p`$.
