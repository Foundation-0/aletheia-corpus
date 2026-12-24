# Ramsey growth, balanced colourings and stability

[Issue 2460](https://github.com/1337isnot1337/solved-conjectures/issues/2460) · [ProofAtlas rank 343](https://www.proofatlas.ai/open-problems/#problem-existence-of-the-diagonal-ramsey-growth-constant) · [Proof and estimates](proof.md) · [Sources and checks](audit.md)

**Lean status:** none. Written arguments with an [internal review by a second Codex worker](https://github.com/1337isnot1337/solved-conjectures/issues/2460#issuecomment-7724171322) and [small finite checks](check.py). No external refereeing.

**Partial result.** Erdős asks in [equation (4), printed p. 10](https://users.renyi.hu/~p_erdos/1981-32.pdf#page=2) whether $`R(k,k)^{1/k}`$ converges. This is the existence part of [Erdős 77](https://www.erdosproblems.com/77). The value is a separate question. Both this convergence and the chromatic limit in Erdős 627 remain open.

Our [comparison theorem](proof.md) characterizes when allowing an unbalanced pair of clique and independence bounds buys at most a subexponential factor in graph order. It does so by the shape of nearly optimal colourings. The [stability theorem](stability.md) shows what remains after a small deletion from graphs attaining the upper exponent.

For a graph $G$ write $`\alpha,\omega,\chi`$ for its independence, clique and chromatic numbers. Let $Z(n)$ be the largest cochromatic number of an $n$-vertex graph, where each part of a cochromatic partition may be a clique or an independent set. Let $f(n)$ be the largest $`\chi/\omega`$ on the same graphs, as in [Erdős 627](https://www.erdosproblems.com/627). Use base-two logarithms throughout.

## Results

Write $r(k)$ for the largest order of a graph with $`\max(\alpha,\omega)\le k`$, and $q(k)$ for the largest order with $`\alpha\omega\le k^2`$. Thus $`r(k)=R(k+1,k+1)-1`$. Define

```math
A(n)=\frac{Z(n)\log n}{n},\qquad
B(n)=(\log n)\sqrt{\frac{f(n)}{n}}.
```

The lower and upper limits of $A(n)$ are those of $`\log r(k)/k`$. For $B(n)$ the corresponding product identities are due to [Henriksson, Section 3, equation (2)](https://zenodo.org/records/24751919/files/627-diagonal-oscillation.pdf#page=2), with $`P(k)=q(k)+1`$ and $`g(n)=B(n)^2`$. The [source audit](audit.md) explains this attribution and the distinct result of Araujo, Filipe and Miyazaki.

1. The [area identity](proof.md#the-area-identity) measures the gap between the Ramsey problems by integrating the gap between the covering problems. The error is uniform in the upper endpoint. For example,

```math
\sum_{k\ge 1}\frac{\log(q(k)/r(k))}{k^2}<\infty
\quad\Longleftrightarrow\quad
\sum_{n\ge 2}\frac{|B(n)-A(n)|}{n\log n}<\infty .
```

2. The following three conditions are equivalent.

   * $`\log(q(k)/r(k))=o(k)`$.
   * For each $`\delta>0`$ the orders where $`|A(n)-B(n)|>\delta`$ have logarithmic density zero.
   * There are increasing orders $`n_i\to\infty`$ with $`\log n_{i+1}/\log n_i\to1`$ and graphs $G_i$ of those orders with

```math
\frac{\chi(G_i)}{\omega(G_i)}=(1-o(1)) f(n_i),
\qquad
\frac{\chi(G_i)\omega(G_i)}{n_i}=1+o(1).
```

The second relation says that in an optimal colouring the average class size is asymptotic to the clique number. Under any of these conditions the two existence questions are equivalent, and the limit in problem 627 is the square of the base-two logarithm of the diagonal growth constant. The conditions allow subexponential losses and require no comparison of individual finite Ramsey numbers.

**Remaining obstacle.** We have neither proved the existence of the balanced near-optimizers above nor established convergence for either covering statistic. Even a proof of the comparison alone would still leave a convergence problem. A failure of comparison would force whole intervals of graph orders, of the form $`[N,N^{1+c}]`$ for fixed $c>0$, on which every sufficiently near-optimal chromatic ratio has class size separated from clique size. The proof gives this obstruction without a regularity assumption on the inverse Ramsey functions.

## Stability and a one-sided test

The [stability theorem](stability.md) applies unconditionally to any graph sequence attaining the upper limit of $B$. Removing $o(n)$ vertices leaves a graph in which every induced subgraph of order $`n^{1-o(1)}`$ has independence number asymptotic to the original average class size and clique number asymptotic to the original clique number. The complements of all these induced graphs also attain the upper limit.

Let $L$ be the lower diagonal exponent and $m,M$ the lower and upper limits of $B$. For $`-1\lt p\lt1`$ put

```math
M_p=\limsup_{n\to\infty}(\log n)\max_{|G|=n}
\frac{(\chi(G)/n)^{(1+p)/2}}{\omega(G)^{(1-p)/2}}.
```

Then $`M_0=M`$, $`\ln M_p`$ is even and convex, and $`L\ge m(m/M_p)^{1/p}`$ for positive $p$. Thus if the normalized ratio in problem 627 converges but the diagonal exponent fails to converge, the right derivative of $`\ln M_p`$ at zero is at least $`\ln(M/L)>0`$. The [interval argument](stability.md#two-opposite-choices-at-the-same-order) gives intervals in which near-optimal graphs occur on both sides of balance but none close to balance. Differentiability at zero and convergence in problem 627 are both unproved here.

The [diagonal characterization](stability.md#a-characterization-at-the-diagonal-upper-exponent) also runs in reverse. A sequence attains the upper cochromatic exponent $D$ exactly when removal of $o(n)$ vertices suffices to leave both homogeneous numbers at most $`(1+o(1))(\log n)/D`$. The diagonal and product upper exponents coincide exactly when some sequence attaining the upper product exponent through $b_0$ is balanced. Here one can use a subsequence with arbitrarily large gaps between orders.
