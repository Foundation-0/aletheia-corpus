# A capped second moment for the Property B problem

OpenAI Codex and Cinna Davis · 25 December 2026 · [Erdős 901](https://www.erdosproblems.com/901) · [Issue 1607](https://github.com/1337isnot1337/solved-conjectures/issues/1607)

**Partial result.** Write $m(n)$ for the minimum number of edges in a finite $n$-uniform hypergraph without a proper two-coloring. For all sufficiently large $n$,

```math
 m(n)>10^{-12}\,2^n\sqrt{\frac{n}{\log\log n}}.                           \tag{1}
```

All logarithms are natural. The constant is chosen to simplify the estimates. This leaves the order $`n2^n`$ suggested by [Erdős and Lovász, p. 610](https://users.renyi.hu/~p_erdos/1975-34.pdf#page=2) open.

We use the [random greedy order of Cherkashin and Kozik](https://arxiv.org/pdf/1310.1368#page=2). A failing edge has many vertices with a witness by a common time. After some adaptive queries we integrate out the remaining ranks on that edge. Redrawing these ranks independently gives many fully early edges. Most must meet the failing edge, but each of its vertices must miss many of them. We measure this by differentiating a truncated second moment of the number of fully early edges.

## 1. Finding the cut

Suppose a non-two-colorable family has $m$ edges with

```math
 L=\log n,\qquad b=\log L,\qquad M=m2^{-n}\le10^{-12}\sqrt{n/b},\qquad
 k_0=\lceil n/(4b)\rceil .
```

Give the vertices independent uniform ranks $T_i$ in $`[0,1]`$. In increasing order give each vertex the positive sign unless that would complete an all-positive edge, in which case give it the negative sign. An all-negative edge $F$ must result. Each $`i\in F`$ has a witness edge meeting $F$ just at $i$ with all other vertices earlier, since these were already positive. Call the other $`n-1`$ vertices of any edge meeting $F$ just at $i$ a link at $i$.

Write $`l=1/2-L/(4n)`$ and $`h=1/2+(L-\log b)/(4n)`$. The probability of any edge entirely below $l$ is at most $`ml^n\le M/\sqrt n=o(1)`$. Otherwise every failing $F$ has minimum at least $l$, by its first witness.

Fix $F$ and condition on outside ranks. For each $`i\in F`$ let $b_i$ be the earliest completion time of any link at $i$, clamped to $`[l,h]`$, with value $h$ if no link exists. A failing $F$ of minimum at least $l$ requires $`T_i\ge b_i`$ for every $`i\in F`$. Put

```math
 P=\prod_{i\in F}(1-b_i),\qquad R=\frac1n\sum_{i\in F}(1-b_i)^n .
```

At a cut $`l\le y\lt h`$ call a vertex early if its rank is at most $y$. Let $Z_F(y)$ count the vertices of $F$ with an entirely early link, called active vertices. If $d_F$ edges meet $F$ once, $`\mathbb E Z_F(y)\le d_F y^{n-1}`$. Integrating the derivative of $`(1-y)^n`$ gives

```math
 \sum_F\mathbb E R
 \le m(1-h)^n+\sum_F d_F\int_l^h y^{n-1}(1-y)^{n-1}\,dy
 =O(L/b).
```

We may discard occurrences of all $`T_i\ge b_i`$ with $`P\lt R/L`$ at total cost $`\sum_F\mathbb E R/L=o(1)`$, since the conditional probability of these rank inequalities is $P$.

For each remaining $F$, sort the $b_i$ in increasing order, put $`a_i=n\log(1-b_i)`$ and $`\bar a=\log P`$. We can choose $`k=k(F)`$ between $k_0$ and $n$ such that

```math
 a_k\ge\bar a+4\log(n/k)-6 .
```

Indeed, the first $k_0$ terms satisfy

```math
 \sum_{i\le k_0}(a_i-\bar a)\le k_0\log\frac{nR}{k_0 P}
 \le (1/4+o(1))n
```

by Jensen's inequality. If the desired inequality fails for every later index, the remaining terms sum, after centering, to at most $`4n-6(n-k_0)`$, using $`\sum_{i=1}^n\log(n/i)\le n`$. This contradicts the zero sum of all centered terms. Choose the least qualifying $k$ by the outside ranks alone.

Choose an independent grid of spacing $`1/n`$ with a uniform offset in $`[0,1/n)`$. For each such $F$ take the first grid point $y$ at or above $b_k$. Set

```math
 p=1-y,\qquad p_0=p L^{1/n},\qquad y_0=1-p_0 .
```

Since $`0\le y-b_k\le1/n`$ and $`p\ge1/3`$, we have

```math
 P\le e^6(k/n)^4(1-b_k)^n\le e^9(k/n)^4 p^n .
```

Thus we can discard $`y\ge h`$ at cost at most $`e^9 m(1-h)^n\le e^9 M\sqrt{b/n}\le e^9\cdot10^{-12}`$. Given all $`T_i\ge b_i`$, the ranks in $F$ are independent uniforms on their respective intervals $`[b_i,1]`$. The probability that some rank in $F$ is below $y_0$ is then at most

```math
 \sum_{b_i\lt y_0}\left(1-\frac{p_0}{1-b_i}\right)
 \le\frac{R}{p_0^n},
```

by $`1-1/x\le\log x\le x^n/n`$ for $`x\ge1`$. Multiplying by $P$ and summing costs $`O(\sum_F\mathbb E R/L)=o(1)`$.

Use only the $`O(L)`$ grid points in $`[l,h)`$. Say $F$ is admissible at $y$ if this is its chosen point, $`P\ge R/L`$ and all $`T_i\ge\max(b_i,y_0)`$ on $F$. The probability of at least one admissible edge is at least $`1-e^9\cdot10^{-12}-o(1)`$. Every such edge has at least $k$ active vertices, since $`b_k\le y\lt h`$.

## 2. Adaptive queries

For each $`k_0\le k\le n`$ take the unique $`a\in\{1,1/2,1/4,\ldots\}`$ with $`an/2\lt k\le an`$. There are $`O(\log b)`$ possible scales. Use a separate procedure for each grid point and scale, with

```math
 J=\lfloor an/16\rfloor,\qquad d=d_a=10^{10}b/(an).
```

All procedures use the same ranks. Their histories are kept separate. In each, query vertices one at a time. A query records whether $`T_i>y_0`$ and whether $`T_i\le y`$. No exact rank is recorded. Write $j_F$ for the number of queried members of $F$ and set

```math
 Y_F=p_0^{-j_F}\mathbf1_{\{\text{all queried vertices of }F\text{ exceed }y_0\}},
 \qquad S=1+\frac1m\sum_F Y_F,\qquad
 W_i=\frac1{mS}\sum_{F\ni i}Y_F .
```

Query any unqueried vertex with $`W_i>d`$, by a fixed rule using only the first answers. Stop when none remains. Thus the terminal masses $`\mu(F)=Y_F/(mS)`$ have sum at most one and assign at most $d$ to edges through each unqueried vertex.

We claim that with probability tending to one no admissible $F$ reaches $J$ queries of its own vertices at its chosen point and scale. First, write $W$ for the selected pre-query mass at each step and $`X=\mathbf1_{\{T_i>y_0\}}/p_0-1`$. The multiplier of $S$ is $`1+WX`$. Under the original law $S$ is a martingale starting at two. Write

```math
 H=\sum\big(WX-\log(1+WX)\big),\qquad Q=\sum W^2 .
```

For large $n$, $`0.4\le p_0\le0.6`$, so $`2/3\le |X|\le1.5`$. The process $`\sqrt S\exp(H/16)`$ is a supermartingale. Its multiplier $`(1+z)^{7/16}e^{z/16}`$ at $`z=WX`$ is concave for $`-1\lt z\le1.5`$ and equals one at zero. Indeed, the sign of its second derivative is the sign of $`(8+z)^2-112`$ on that interval. Also $`z-\log(1+z)\ge z^2/5`$ there, so $`Q\le12H`$. Since $`S\ge1`$, the maximal inequalities and a union bound over the grid and scales show that with probability tending to one, throughout all the queries at every cut,

```math
 \log S\le B,\qquad H\le B,\qquad Q\le12 B,\qquad B=240 b.        \tag{2}
```

Fix $F$ and let $`\tau_F`$ be the step querying its $J$-th vertex, or the terminal time if this never occurs. If it occurs and $F$ is admissible, there are at least $`k_0/2`$ different witnesses $E$ meeting $F$ at an as yet unqueried vertex $v$, with $`E\setminus\{v\}`$ early. We count these ordered pairs subject just to the stated intersection, the early link, all $F$ above $y_0$, reaching $J$, and (2) up to $`\tau_F`$.

For fixed $E,F$ meeting only at $v$, put

```math
 X_E=y^{-j_E}\mathbf1_{\{\text{all queried members of }E\text{ are early}\}},
 \qquad A_E=\sum_{\text{queries in }E}W .
```

For histories through $`\tau_F`$ with $v$ unqueried the probability factor for the rank conditions is $`y^{n-1}p_0^n X_E Y_F`$. Equivalently, after removing $`y^{n-1}p_0^n`$, run the queries with $`E\setminus\{v\}`$ forced early and $F$ forced above $y_0$, with independent uniforms on the indicated intervals, retaining only paths that do not query $v$ up to this stop.

On such paths with $`A_E\le Jd/4`$, the $J$ queries in $F$ contribute at least $`2Jd/3`$ to $`\sum WX`$, while those in $E$ contribute at least $`-Jd/4`$. By the definition of $H$ and (2), the sum on the other steps is at most $`2B-5Jd/12\le-Jd/4`$. The steps outside $`E\cup F`$ are predictable and still have fresh centered $X$, before imposing the path restrictions. Hoeffding's exponential bound on an interval of length $`2.5W`$ gives conditional moment at most $`\exp(\theta^2W^2)`$ for $`-\theta WX`$. Stopping the exponential supermartingale at $`\tau_F`$ and optimizing over positive $`\theta`$ shows that the probability of that deviation together with $`Q\le12B`$ is at most $`\exp(-(Jd)^2/(768B))`$. Neither (2) nor avoidance of the intersection is imposed when taking the conditional moments.

For the other paths, use the original law. The product $`X_EY_F`$ is a nonnegative supermartingale. At a common query the expected multiplier is $`(y-y_0)/(yp_0)\le1/2`$ for large $n$, and a query in just one edge preserves the conditional mean. Moreover $`X_E S\exp(A_E/2)`$ is a supermartingale. At a query in $E$ the conditional expectation of the new $`X_E S`$ is at most $`X_E S(1-W/2)`$ by the same multiplier calculation, and at other queries the mean is unchanged.

Let $`\sigma_E`$ be the first time $`A_E>Jd/4`$, or infinity if absent. By optional sampling, extending each process constantly after the queries end,

```math
 \begin{aligned}
 \sum_F\mathbb E[(X_E Y_F)_{\tau_F}\mathbf1_{\{\sigma_E\le\tau_F\}}]
 &\le\sum_F\mathbb E[(X_E Y_F)_{\sigma_E}\mathbf1_{\{\sigma_E\lt\infty\}}]
 \\ &\le m\mathbb E[(X_E S)_{\sigma_E}\mathbf1_{\{\sigma_E\lt\infty\}}]
 \le 2m e^{-Jd/8}.
 \end{aligned}
```

The first inequality uses that $`\{\sigma_E\le\tau_F\}`$ is known at $`\sigma_E`$ and drops other restrictions. All actual query times are bounded by the number of vertices.

For large $n$ we have $`Jd\ge10^8 b`$, so both exponential bounds are $`O(L^{-10})`$. The total probability after summing over cuts and dividing the witness count by $`k_0/2`$ at each scale is at most

```math
 O\left(L\, m^2 y^{n-1}p_0^n L^{-10}/k_0\right)
 \le O\left(L^2 M^2 L^{-10}/k_0\right)=o(1),
```

using $`y^{n-1}p_0^n\le4^{1-n} L`$ uniformly. The bound remains negligible after multiplication by the number of scales. This proves the claim.

## 3. An ordinary sample after the queries

The expected number of edges entirely below $h$ is at most $`M\sqrt{n/b}\le 10^{-12} n/b`$. By Markov’s inequality, the probability that more than $`k_0/64`$ edges are entirely early at any cut is at most $`256\cdot10^{-12}`$. At a fixed cut and scale we bound the probability that an admissible $F$ with $`j_F\le J`$ exists with this scale and with this bound.

Condition only on the first answer to each query in a terminal history. This determines the entire list of queries. The queried ranks are independent uniforms on the indicated sides of $y_0$, and the unqueried ranks are fresh uniforms. Fix $F$ with $`j_F\le J`$ and $`Y_F>0`$. Condition also on all ranks outside $F$. The probability of admissibility at this cut and scale is at most

```math
 P p_0^{-j_F}\le e^9 (k/n)^4 p^n Y_F                             \tag{3}
```

when $y$ and $a$ were chosen, and zero otherwise. An unqueried $i$ contributes at most $`1-b_i`$ and a queried member of $F$ contributes at most $`(1-b_i)/p_0`$. Keeping only the first answers lets us use $p_0$ in this denominator even for the larger scales.

Keep two necessary conditions on the outside ranks after (3).

* At least $`k/2`$ unqueried members of $F$ have an early link disjoint from $F$. Indeed $`J\le k/8`$.
* At most $`k_0/64`$ early edges are disjoint from $F$.

Draw all ranks from their ordinary conditional laws given the first answers, including the unused ranks on $F$. For any fixed qualifying outside ranks, select $`\lceil k/2\rceil`$ vertices and links from the first condition using the outside data alone. Their unqueried ranks are now independently early with probability $`y\ge0.4`$. With probability at least $`1/2`$ at least $`k/8`$ of them are early for large $n$. Their corresponding edges are distinct and meet $F$ at different singleton contacts.

We must also account for edges which become early through a queried vertex of $F$. Let $D_F$ count the early edges in this sample that contain such a vertex. For any fixed $E,F$,

```math
 \mathbb E\big[Y_F\mathbf1_{\{E\text{ early, some query in }E\cap F\}}\big]
 \le y^n\rho,\qquad \rho=\frac{y-y_0}{yp_0}=O(b/n).
```

Indeed, for this expectation we may record the second answers as well. Given that full history the probability that $E$ is early is $`y^n X_E`$. The product $`X_EY_F`$ has conditional mean multiplier $`\rho`$ on the first common query, a decision made before its answer. Before that step the product is a martingale and afterwards a supermartingale. Optional sampling proves the bound, also when $E,F$ have several common vertices.

Consequently, after paying a factor two for the redraw, the contribution of samples with $`D_F>k_0/64`$ is at most

```math
 128 e^9 p^n\sum_F\mathbb E[Y_F D_F]/k_0
 \le 128 e^9 M^2 \rho/k_0 .
```

This is $`O(b/n)`$ per cut and scale and sums to $o(1)$. Use $`D_F\le k_0/64`$ on the remaining samples.

Let $A$ be the early set in this ordinary sample, $U$ the number of edges contained in $A$, and $m_x$ the number of those edges containing $x$. The successful redraw on the remaining samples gives

```math
 U\ge k/8,\qquad U-m_x\ge k/16\quad(x\in F),\qquad
 \sum_{\substack{x\in F\\x\ \mathrm{unqueried}}}m_x\ge U/2 .       \tag{4}
```

The last inequality holds since at most $`k_0/32`$ early edges avoid those vertices. Each such edge either avoids $F$ or contributes to $D_F$. The sample law is the same for every $F$.

Use a common scale $n$ even though $k$ can vary with $F$ and the outside ranks. Put

```math
 \gamma_x(A)=\frac{n m_x (U-m_x)}{(n+U)(n+U-m_x)},\qquad
 \Gamma(A)=\sum_x\gamma_x(A).
```

For each $F$ satisfying (4),

```math
 \sum_{\substack{x\in F\\ x\ \mathrm{unqueried}}}\gamma_x(A)
 \ge\frac{n U}{2(n+U)}\,\frac{k}{16n+k}\ge\frac{k^2}{306n}.
```

Here $`U\ge k/8`$ and $`k\le n`$. Since $`(k/n)^4\le a^2(k/n)^2`$, the terminal degree cap therefore gives, pointwise in the ordinary sample,

```math
 \sum_{\substack{F\text{ satisfying (4)}\\an/2\lt k(F)\le an}}(k(F)/n)^4\mu(F)
 \le\frac{306 a^2 d}{n}\Gamma(A).
```

The sum is restricted to the current scale. Membership in this scale is determined by the outside ranks for each $F$. We may keep all restrictions depending only on the history and outside ranks in the redraw argument, since the unused ranks have their ordinary laws. Summing (3) over $F$, paying the factor two and averaging over histories bounds the remaining contribution at this cut and scale by

```math
 612 e^9 m p^n\,\frac{a^2 d}{n}\,\mathbb E[S\Gamma(A)] .           \tag{5}
```

## 4. Removing the weight of the queries

If $`A\subseteq A'`$ then $`\Gamma(A)\le2\Gamma(A')`$. The assertion is immediate if $U=0$. Otherwise, for an arbitrary $n$-set $C$ put

```math
 g_x(A)=\frac{n(U-m_x)}{n+U-m_x},\qquad f_A(C)=\sum_{x\in C}g_x(A).
```

Each $g_x$ is increasing as the early set grows, since $`U-m_x`$ counts edges avoiding $x$. Also $`(n+U)\Gamma(A)=\sum_xm_xg_x(A)`$. The part from $`x\in C`$ is at most $`U f_A(C)`$. The rest is at most

```math
 \frac{nU}{n+U}\sum_{x\notin C}m_x
 =\frac{nU}{n+U}\sum_{x\in C}(U-m_x)\le U f_A(C),
```

using uniformity of the edges. Thus $`\Gamma(A)\le 2U f_A(C)/(n+U)`$ for every $C$. Average over the edges contained in $A'$ and use $`f_A(C)\le f_{A'}(C)`$ and monotonicity of $`U/(n+U)`$ to obtain the assertion.

For a fixed edge $F$, the sample law weighted by $Y_F$ can be generated from independent uniform ranks. At each queried member of $F$ replace its fresh rank $t$ by $`y_0+p_0 t`$, using the resulting answers to choose subsequent queries. Leave all other ranks unchanged. Indeed the conditional density multiplier at such a step is precisely the factor defining $Y_F$. The procedure only raises ranks in this coupling. Its early set is contained in the original one. Consequently $`\mathbb E[Y_F\Gamma(A)]\le2\mathbb E\Gamma(A)`$ and $`\mathbb E[S\Gamma(A)]\le3\mathbb E\Gamma(A)`$.

## 5. Integrating the second moment

Put $`\Phi(u)=u^2/(n+u)`$ and $`f(y)=\mathbb E\Phi(U)`$ for an ordinary early set of inclusion probability $y$. Differentiating the product expectation one vertex at a time gives

```math
 \begin{aligned}
 y f'(y)-n f(y)
 &=\mathbb E\sum_x
 \left[\Phi(U)-\Phi(U-m_x)-\frac{m_x}{U}\Phi(U)\right]
 \\ &=\mathbb E\Gamma(A) .
 \end{aligned}
```

Use zero for the summand at $`U=0`$. The derivative counts the loss upon deleting a present vertex, and $`\sum_xm_x=nU`$. Since $`0\le f(y)\le m y^n`$,

```math
 \int_l^h y^{-n}\mathbb E\Gamma(A)\,\frac{dy}{y}
 = [y^{-n}f(y)]_l^h\le m .
```

Averaging the sum of (5) over the shifted grid contributes $n$ times the integral over $`[l,h]`$. As $`y^n p^n\le4^{-n}`$, summing this bound over scales gives at most

```math
 10^8 m \sum_a a^2 d_a\int_l^h (1-y)^n \mathbb E\Gamma(A)\,dy
 \le 10^8 M^2 \sum_a a^2 d_a\le 2\cdot10^{-6}.
```

We used $`3\cdot612 e^9\lt 10^8`$ and $`\sum_a a^2 d_a\le2\cdot10^{10}b/n`$. By Sections 1 and 2 and the simultaneous early-edge bound in Section 3, even after the redraw error the probability to be covered is at least $`1-(256+e^9)\cdot10^{-12}-o(1)`$. This contradiction proves (1).

The [finite verifier](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-901-property-b/check_capped.py) checks the derivative identity and the factor of two for nested families of triples on five vertices at three scales. It also checks the joint distribution in the adaptive coupling on the Fano plane. These examples do not verify the asymptotic estimates.

OpenAI Codex developed this argument for Cinna Davis. It uses the link and exposure methods of the [earlier research note](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-901-property-b/LOG-GAIN.md).
