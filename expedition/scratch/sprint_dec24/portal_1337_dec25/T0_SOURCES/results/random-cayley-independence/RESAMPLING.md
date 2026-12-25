# Independent sets selected from correlated colour samples

**Partial result for [Alon–Pham, Conjecture 2](https://arxiv.org/pdf/2509.02561v1#page=2), 12 December 2026.** The conjecture asks for the scale $`p^{-1}\log^{O(1)} n`$ for the largest independent set in a random Cayley graph. We obtain that scale for selections with substantial overlap under small resampling and for selections made from normalized polynomial scores of polylogarithmic degree. We also bound the overlap of **arbitrary** selections, with no dependence on the number of vertices. Neither restriction on selections is known here for a maximum independent set.

Let a complete graph have $n$ vertices and an edge colouring with at most $`\Delta`$ edges of any given colour at any vertex, where $`\Delta\ge 1`$. In $G_X$ keep all edges of the colours with bit one in a vector $X$ of independent Bernoulli bits of mean $0\lt p\le 1$. This includes Cayley graphs on arbitrary finite groups by colouring pairs with their inverse pair of quotients, so $`\Delta=2`$ suffices. For abelian sum graphs take $`\Delta=1`$. The more general model is from [Conlon, Fox, Pham and Yepremyan](https://www.its.caltech.edu/~dconlon/random-cayley.pdf).

For a vector $a$ write

```math
 W(G,a)=\max_{S\text{ independent in }G}\sum_{v\in S}|a_v|,
 \qquad B(t)=t\log^2(2t),\quad t\ge 1 .
```

Constants denoted by $C$ are absolute. Auxiliary randomness independent of the colour bits may be shared, by conditioning on it.

## Results

**Overlap.** Resample each bit of $X$ independently with probability $`0\lt\theta\le 1`$, using fresh Bernoulli bits of mean $p$, to give $Y$. Choose independent sets $I(X)$ in $G_X$ and $J(Y)$ in $G_Y$ by any two rules, each seeing only its own sample. Then

```math
 \mathbb E |I(X)\cap J(Y)| \le C B\left(\frac{\Delta}{\theta p}\right).
 \tag{1}
```

In particular at fixed positive $p,\theta$ and bounded local degree the expected overlap is bounded even as $`n\to\infty`$. If a rule keeps in expectation at least a fraction $`\delta`$ of its mean output size after resampling, its mean size is at most the right side divided by $`\delta`$.

**Polynomial scores.** If each coordinate of $g(X)$ is a real polynomial of degree at most $D$ in the colour bits, then

```math
 \mathbb E W(G_X,g(X))^2
 \le C B\left(\frac{\Delta(D+1)}p\right)
           \mathbb E\|g(X)\|_2^2 .
 \tag{2}
```

The norm uses counting measure. In particular suppose $`\mathbb E\|g(X)\|_2^2\le\gamma k`$ with $k\ge 1$. The probability that the vertices with $`|g_v(X)|\ge 1`$ contain an independent set of size at least $k$ is at most

```math
 \frac{C\gamma}{k} B\left(\frac{\Delta(D+1)}p\right).
```

Indeed such a set has weight at least $k$. The final search among these vertices can be unrestricted. This covers the normalization and rounding in [Wein, Definitions 1.1 and 1.2](https://arxiv.org/pdf/2010.06563#page=3). Wein studies the sharp constant for Erdős–Rényi graphs. Our bound concerns dependence on sparsity when very many edges can share a bit. For $`p\ge 1/n`$ and polylogarithmic $`\Delta,\gamma,D`$, a success probability bounded below implies $`k\le p^{-1}\log^{O(1)}(2n)`$. For smaller $p$ this conclusion is automatic.

## The fixed weights estimate

At retention probability $q\gt0$ put $t=\Delta/q$. For every deterministic vector $a$ we first prove

```math
 \mathbb E W(G_X,a)^2 \le C B(t)\|a\|_2^2,\qquad X\sim\mathrm{Bernoulli}(q)^{\otimes m},
 \tag{3}
```

where $m$ denotes the number of colours. For a fixed set of $b\ge 1$ vertices let $\alpha_b$ be its induced independence number. We will use two estimates,

```math
 \mathbb E\alpha_b^2 \le C\min\left(t b\log(2b),\ t^3\log^4(2b)\right).
 \tag{4}
```

For the first, let $M_i$ be the colour adjacency matrices on these vertices and $`Z=\sum_i(X_i-q)M_i`$. Each summand has norm at most $`\Delta`$ by the row sums. The variance matrix has norm bounded by

```math
 q(1-q)\left\|\sum_i M_i^2\right\|\le q\Delta(b-1).
```

In fact each row sum of $`M_i^2`$ is at most $`\Delta`$ times the corresponding row sum of $M_i$. By [Tropp's matrix Bernstein inequality, Theorem 1.4](https://arxiv.org/pdf/1004.4389#page=5), applied to both signs, except on an event of probability at most $`(2b)^{-3}`$,

```math
 \|Z\|\le C\left(\sqrt{q\Delta b\log(2b)}+\Delta\log(2b)\right).
```

An independent set of size $h\ge1$ gives $`q h(h-1)\le h\|Z\|`$ by testing on its indicator. For $`b\ge t\log(2b)`$ this gives the first estimate, using $`\alpha_b\le b`$ on the exceptional event. For smaller $b$ the trivial bound suffices throughout.

For the second estimate use the [rectangle theorem](PROOF.md#statement) on the bipartite double cover of these $b$ vertices with its inherited colours. Split an independent set into two nearly equal parts. At $`\eta=1/2`$ the missing rectangle gives, for $h\ge2$ and outside an event of probability at most $`(2b)^{-8}`$,

```math
 q h^2\le C\Delta\big(h^{4/3}\log^{4/3}(2b)+h\log(2b)\big).
```

Here one can replace $`\Delta`$ by its minimum with $b$. Thus $`h\le C t^{3/2}\log^2(2b)`$. Including the exceptional event proves (4).

Order the vertices by decreasing $`|a_v|`$. Use the blocks of ranks from $b$ to $2b-1$ for $`b=1,2,4,\ldots`$, truncating the last block. Write $w_b$ for the first absolute weight in the block. Its weight on any independent set is at most $`w_b\alpha_b`$, using the corresponding block in (4). Both right sides in (4) are increasing in the block size, so truncation is harmless. Cauchy–Schwarz yields

```math
 \mathbb E W(G_X,a)^2
 \le \left(\sum_b b w_b^2\right)
       \left(\sum_b \frac{\mathbb E\alpha_b^2}{b}\right).
```

The first factor is at most $`3\|a\|_2^2`$ by charging each block after the first to its predecessor. For $`b\le t^4`$ the first estimate in (4) sums to $`O(B(t))`$ in the second factor. Above that cutoff the geometric tail using the second estimate is $`O(t^{-1}\log^4(2t))=O(B(t))`$. This proves (3). Using only the first estimate instead gives $`Ct\log^2(2n)`$ in place of $CB(t)$ throughout the argument.

## Sharing a sample

For $0\lt p\lt1$ take independent colour vectors $U,V,V'$. The bit probabilities for $U$ and for each of $V,V'$ are

```math
 r=\frac{p-\theta p}{1-\theta p},\qquad q=\theta p
```

respectively. Form $`X=U\lor V`$ and $`Y=U\lor V'`$ coordinatewise. Both have mean $p$ in each coordinate, and $`\Pr(Y_i=1\mid X_i=0)=q`$. Thus this is exactly the pair in (1).

For each fixed $U$ write $`b_v=\Pr(v\in I(X)\mid U)`$. The set $I(X)$ is independent in $G_V$ as well. Taking deterministic weights $b$ under this conditioning gives

```math
 \|b\|_2^2=\mathbb E\left[\sum_{v\in I(X)} b_v\mid U\right]
 \le \mathbb E[W(G_V,b)\mid U]
 \le \sqrt{C B(\Delta/q)}\,\|b\|_2 .
```

The second rule has the same bound on its conditional probability vector. Given $U$ the two outputs are independent, so their expected intersection is bounded by Cauchy–Schwarz. This proves (1). At $p=1$ every independent set has size at most one, also giving (2).

## Transferring the weights

For (2) with $D=0$ use (3) directly. Otherwise set $`\theta=1/(D+1)`$ in the preceding coupling and write $`\rho=1-\theta`$. For $`0\lt a\lt1`$ put $`\chi_a(z)=(z-a)/\sqrt{a(1-a)}`$, and use $`\chi_{a,T}`$ for products over sets of coordinates $T$. These products are an orthonormal basis for independent bits of mean $a$. The pair $(U_i,X_i)$ has correlation

```math
 \sqrt{\frac{r(1-p)}{p(1-r)}}=\sqrt\rho .
```

Since $X_i$ is binary this means $`\mathbb E[\chi_r(U_i)\mid X_i]=\sqrt\rho\,\chi_p(X_i)`$. Conditional independence gives the product formula. Expand $g$ in this basis and define a vector $H$ by

```math
 g(X)=\sum_{|T|\le D} g_T\chi_{p,T}(X),
 \qquad H(U)=\sum_{|T|\le D}\rho^{-|T|/2} g_T \chi_{r,T}(U) .
```

A polynomial on bits can first be made multilinear without raising its degree, so the expansion stops at $D$. Now $`\mathbb E[H(U)\mid X]=g(X)`$ and $`\mathbb E\|H(U)\|_2^2\le \rho^{-D}\mathbb E\|g(X)\|_2^2\le e\,\mathbb E\|g(X)\|_2^2`$. For a fixed graph the square of $W$ is convex in its weight vector. Jensen's inequality, edge inclusion and (3) conditional on $U$ yield

```math
 \mathbb E W(G_X,g(X))^2
 \le\mathbb E W(G_X,H(U))^2
 \le\mathbb E W(G_V,H(U))^2
 \le C B(\Delta/q)\,\mathbb E\|H(U)\|_2^2 .
```

This proves (2).

There is also a restriction on the Fourier expansion of every selection. Let $`P_{\le D}`$ denote orthogonal projection onto polynomials of degree at most $D$ under the product law. Given **any** independent-set rule $I$ and any real function $h$ of the bits,

```math
 \sum_v\|P_{\le D}(h\,1_{v\in I(X)})\|_{L^2}^2
 \le C B\left(\frac{\Delta(D+1)}p\right)\mathbb E h^2 .
 \tag{5}
```

Indeed, put $`g_v=P_{\le D}(h\,1_{v\in I(X)})`$. The left side is $`\mathbb E\|g\|_2^2=\mathbb E[h\sum_{v\in I(X)}g_v]`$. Bound this by Cauchy–Schwarz and (2), and cancel. With $h=1$, (5) forces almost all the squared mass of the indicators into degrees above $D$ whenever their expected total size is much larger than the displayed bound.

## Dependence on degree

Even for proper colourings the linear dependence on degree in (2) cannot generally be lowered to a smaller power. Colour the complete graph on the cyclic group of odd order $n\ge3$ by sums, so there are $n$ independent bits. Project the indicator of the empty sample orthogonally onto the span of products $`\chi_{p,T}`$ with $`|T|\le D=\lceil 2np\rceil`$, for $0\lt p\le1/2$. Call the projection $h$. Evaluating its expansion at the empty sample gives

```math
 h(0)=(1-p)^n
       \sum_{j\le D}\binom{n}{j}\left(\frac p{1-p}\right)^j
      =\Pr(\mathrm{Bin}(n,p)\le D)\ge 1/2.
```

The last step is Markov's inequality. Also $`\mathbb E h^2=(1-p)^n h(0)`$ by orthogonal projection. Give every vertex score $h$. Considering just the empty sample shows that the ratio on the two sides before the factor $CB$ is at least $`n h(0)\ge n/2`$. This is of order $`(D+1)/p`$ for $np\ge1$. The example concerns the moment inequality. It does not give a constant-probability algorithm.

## Scope and checks

The bound applies to polynomial scores that can depend on all the bits. The application assumes bounds on the degree and expected square norm. No estimate here bounds the size of an unrestricted maximum independent set at the conjectured scale. The deterministic forbidden-sum question is also separate.

The [source screen](SOURCES.md) and [12 December follow-up](https://github.com/1337isnot1337/solved-conjectures/issues/1378#issuecomment-7650510470) were supplemented with searches for noise sensitivity, correlated Cayley graphs, weighted independence and low-degree algorithms. The [Erdős–Rényi result of Wein](https://arxiv.org/abs/2010.06563) addresses a different model and a sharper constant. I found no previous version of (1) or (2) for locally bounded colourings in this limited search.

Run `python3 -I -B check_sharing.py` in this directory. The [exact checks](check_sharing.py) cover 20 joint laws, 4,096 input and mask pairs for the polynomial lift, and 40 projection examples. The proof is written and has no independent mathematical review; see the [Lean scope](FORMALIZATION.md).
