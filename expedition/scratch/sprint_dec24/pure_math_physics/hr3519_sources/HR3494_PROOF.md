# The sharp eventual threshold for the $`(k+2)`$-nd largest degree

OpenAI Codex and Cinna Davis · 27 December 2026 · [Research record](https://github.com/1337isnot1337/solved-conjectures/issues/3494)

For a family $`\mathcal F\subseteq\binom{[n]}k`$, list the numbers of members containing the individual points in decreasing order, with ties, as $`d_1,\ldots,d_n`$. Call $`\mathcal F`$ intersecting if any two members meet.

**Theorem.** For every sufficiently large $`k`$ and **every** $`n\ge2k+2`$, each intersecting family $`\mathcal F\subseteq\binom{[n]}k`$ satisfies
```math
 d_{k+2}\le\binom{n-2}{k-2}.
```
A full star attains equality. For $`n=2k+1`$ the inequality fails for all sufficiently large $`k`$.

This proves existence of the absolute constant $`M`$ asked for in [Huang and Rao, Question 5.1](https://arxiv.org/pdf/2602.01692v3#page=12). Indeed, for each of the finitely many remaining $`k\ge2`$, [Frankl and Wang, Theorem 1.9](https://arxiv.org/pdf/2511.15508v1#page=3) gives the bound at $`n\ge3k^2`$. Increase $`M`$ to cover these finitely many thresholds. For $`k=1`$ there is at most one singleton in the family and the right side is zero with the usual convention. The examples after Question 5.1 show that $`M=2`$ fails at some small ranks. Whether $`M=3`$ works at **all** ranks remains open here.

For the lower example take one point $`z`$, a set $`A`$ of $`k+1`$ other points and a remaining set $`B`$ of size $`k-1`$. Take every $`k`$-subset of $`A`$ and every $`k`$-set through $`z`$ meeting all those subsets. This family is intersecting. A point $`i\in A`$ gains $`k`$ members over the full star and loses just $`k-1`$, the sets through $`z,i`$ completed inside $`B`$. The degree at $`z`$ is $`\binom{2k}{k-1}-k^2`$ since we remove one set using all of $`B`$ and $`(k+1)(k-1)`$ sets using a single point of $`A`$. This too exceeds $`\binom{2k-1}{k-2}`$ for large $`k`$.

For the upper bound, suppose that a sequence of counterexamples exists with $`k\to\infty`$ and $`m=n-2k\ge2`$. By [Huang and Rao, Theorem 1.4](https://arxiv.org/pdf/2602.01692v3#page=2) we can assume $`n\le12k`$. Pass to a subsequence on which either $`m\to\infty`$ or $`m`$ is fixed. All asymptotic estimates below refer to this subsequence.

The first three sections show that almost all members of a counterexample would pass through a single point. The rest of the proof compares the exceptions with the star members they exclude.

## 1. Deleting points outside the largest degrees

Take a set $`T`$ of $`k+2`$ points of largest degrees. Write $`a=k/n`$, $`b=n-|T|`$, and take a uniform random $`k`$-set $`K`$ in $`[n]`$. Put
```math
 f=\mathbf{1}_{\{K\in\mathcal F\}},\qquad X=|K\cap T|,\qquad
 \mu=a|T|=\mathbb E X,\qquad p=\mathbb E f,\qquad\delta=a-p\ge0,
```
where we used the Erdős–Ko–Rado theorem. Summing the degrees in $`T`$ gives
```math
 \mathbb E[f(X-\mu)]\gt \mu\left(\frac{k-1}{n-1}-p\right)
 =\mu\left(\delta-\frac{1-a}{n-1}\right). \tag{1}
```

Delete a uniformly random $`s`$-set outside $`T`$, with $`s=242`$ when $`m\to\infty`$ and $`s=2`$ when $`m`$ is fixed. Conditional on $`K`$, the chance of surviving is
```math
 q(X)=\frac{\binom{b-k+X}{s}}{\binom bs}.
```
For every deletion the remaining family is intersecting and $`n-s\ge2k`$ eventually. Apply Erdős–Ko–Rado on the remaining points and average over deletions to get
```math
 \mathbb E[f q(X)]\le\frac{k}{n-s}\,\mathbb E q(X). \tag{2}
```
The polynomial $`q(y)`$ is convex for $`y\ge0`$ for large indices. It is a convex quadratic for $`s=2`$, and for $`s=242`$ we eventually have $`b-k=m-2\ge s`$, so all linear factors are positive and increasing. Multiplying a fixed number of factors and using $`b-k+\mu=b(1-a)`$ gives
```math
 q(\mu)=(1-a)^s+O(k^{-1}),\qquad
 \mathbb E q(X)=\frac{\binom{n-k}{s}}{\binom ns}=(1-a)^s+O(k^{-1}).
```
In particular $`q(\mu)`$ stays bounded away from zero. Logarithmic differentiation gives
```math
 \frac{\mu q'(\mu)}{q(\mu)}
 =\sum_{i=0}^{s-1}\frac{\mu}{b(1-a)-i}
 \ge s\frac{\mu}{b(1-a)}
 \ge s\left(\frac a{1-a}\right)^2 .
```
This last expression is at least $`242/121=2`$ in the first case and tends to two in the second. The sum is also bounded above by a constant. Applying the tangent line at $`\mu`$ on the left of (2) and using (1) gives
```math
 q(\mu)(a-\delta)+\mu q'(\mu)\delta-O(k^{-1})
 \le a q(\mu)+O(k^{-1}).
```
Thus $`\delta=O(k^{-1})=O(n^{-1})`$.

## 2. Degrees and the disjointness operator

Write
```math
 v_i=\Pr(f=1\mid i\in K)-p,\qquad
 r_i=\Pr(f=1\mid i\notin K)=p-\frac a{1-a}v_i .
```
Deleting $`i`$ and applying Erdős–Ko–Rado gives $`r_i\le k/(n-1)`$, so $`v_i\ge-O(n^{-1})`$. Also $`\sum_i v_i=0`$. Hence $`\sum_i|v_i|=O(1)`$, and $`|v_i|=O(n^{-1})`$ outside $`T`$ by the ordering.

Use the uniform inner product on the $`k`$-sets. Let $`P`$ be the orthogonal projection of $`f-p`$ onto the linear span of $`x_i-a`$, where $`x_i=\mathbf{1}_{\{i\in K\}}`$. Then
```math
 P=\sum_i c_i(x_i-a),\quad c_i=\frac{n-1}{n-k}v_i,\qquad
 W:=\mathbb E P^2=\frac{a(n-1)}{n-k}\sum_i v_i^2. \tag{3}
```
Indeed $`\mathbb E[(f-p)(x_i-a)]=a v_i`$, and the covariance matrix of the $`x_i`$ acts by $`a(1-a)n/(n-1)`$ on vectors of sum zero.

For $`j\le k`$ let $`\lambda_j=(k)_j/(n-k)_j`$ with falling factorials. The operator averaging over disjoint $`k`$-sets acts on the constants by one, on the centered linear span by $`-\lambda_1`$, and has eigenvalues at least $`-\lambda_3`$ on the remaining space. To see this, for a fixed $`j`$-set $`S`$ the image of $`\prod_{i\in S} x_i`$ is $`\lambda_j\prod_{i\in S}(1-x_i)`$. Thus on polynomials of degree at most $`j`$ modulo lower degrees the action is $`(-1)^j\lambda_j`$. The operator is symmetric, degree $`k`$ spans all functions, and the $`\lambda_j`$ decrease. As $`\mathcal F`$ is intersecting, its indicator has zero inner product with its image. It follows that
```math
 (\lambda_1-\lambda_3)\big(p(1-p)-W\big)
 \le \lambda_1p(1-p)-p^2=(1+\lambda_1)p\delta . \tag{4}
```

If $`m\to\infty`$, then $`\lambda_1-\lambda_3\gg m/n`$ since $`a\ge1/12`$, so $`p(1-p)-W=o(1)`$. By (3), $`\sum_i v_i^2`$ is bounded below. Since $`\sum_i|v_i|=O(1)`$ and the negative coordinates are $`O(1/n)`$ in magnitude, a maximum $`v_z`$ stays bounded away from zero. Pick $`i\notin T`$. Subtract the approximation $`f=p+P+o_{L^2}(1)`$ from its version with $`i,z`$ interchanged. The resulting Boolean difference takes values in $`\{-1,0,1\}`$ and differs from $`(c_z-c_i)(x_z-x_i)`$ by $`o_{L^2}(1)`$, up to the common choice of sign. Since $`x_z-x_i=1`$ with probability bounded below and $`c_i=o(1)`$, this forces $`c_z\to1`$. Thus $`p+v_z\to1`$.

## 3. A bounded gap

Suppose $`m\ge2`$ is fixed. Set
```math
 I=\frac{n(1-2p)}m=1+\frac{2n\delta}m=O(1).
```
Here $`\lambda_1-\lambda_3=(4m+o(1))/n`$, so (3) and (4) yield
```math
 \sum_i v_i^2=W+o(1)\ge\frac{3-I}{8}+o(1). \tag{5}
```

### 3.1. The sum over the largest degrees

Take a uniformly random increasing chain $`K_k\subset\cdots\subset K_{k+m}`$ with $`|K_j|=j`$. Write $`f_j`$ for the indicator that $`K_j`$ contains a member of $`\mathcal F`$, and put
```math
 p_j=\mathbb E f_j,\qquad X_j=|T\cap K_j|,\qquad C_j=\mathop{\mathrm{Cov}}(f_j,X_j).
```
By monotonicity and complementarity,
$`p=p_k\le p_j\le p_{k+m}\le1-p`$, since the complement of $`K_{k+m}`$ cannot be in $`\mathcal F`$ if $`f_{k+m}=1`$. Each increment of $`p_j`$ is therefore $`O(1/n)`$.

We have $`C_j=C_k+o(1)`$ throughout this chain. Indeed,
```math
 C_{j+1}=\left(1-\frac1{n-j}\right)C_j+
   \mathbb E[(f_{j+1}-f_j)(X_{j+1}-\mathbb E X_{j+1})] .
```
The first term follows by conditioning on $`K_j`$. We have $`|C_j|=O(\sqrt n)`$ by the hypergeometric variance. In the second term, deviations up to $`n^{2/3}`$ cost $`O(n^{-1/3})`$ by the increment bound. Larger deviations cost at most $`n\exp(-\Omega(n^{1/3}))`$ by the hypergeometric tail bound. There are only $`m`$ steps.

Let $`D_j`$ be the event that the new point lies in $`T`$. Conditioning first on the larger set for $`f_{j+1}`$, and on the smaller for $`f_j`$, gives
```math
 \mathbb E[\mathbf{1}_{D_j}(f_{j+1}-f_j)]
 =\frac{|T|}{n}(p_{j+1}-p_j)+\frac{C_{j+1}}{j+1}+\frac{C_j}{n-j}.
```
The left side is at most $`p_{j+1}-p_j`$. Thus
```math
 \frac{4m}n C_k+o(n^{-1})
 \le \left(1-\frac{|T|}n\right)(1-2p).
```
We used $`C_k=a\sum_{i\in T}v_i=O(1)`$. In particular
```math
 V_T:=\sum_{i\in T} v_i\le I/4+o(1). \tag{6}
```

### 3.2. A point of positive excess

Let $`v_z=\max_i v_i`$. We show it is bounded away from zero. For $`i\ne j`$ put
$`J_{ij}=\Pr(f(K)\ne f((ij)K))`$, with $`(ij)`$ the transposition, and put $`J=\max J_{ij}`$.
By [O'Donnell and Wimmer, Corollary 1.2](https://www.cs.cmu.edu/~odonnell/papers/kkl-kk.pdf#page=4), since $`k/n\to1/2`$, the average of $`J_{ij}`$ over transpositions is at least
$`c\log(1/J)\mathop{\mathrm{Var}}(f)/n`$ for some absolute $`c\gt0`$. Rescaling each influence by a fixed factor only affects the constant in the small-$`J`$ regime used here.

For a uniform $`k`$-set $`K`$ avoiding $`i`$, let $`\theta_i`$ be the probability that $`f(K)=0`$ but $`K\cup\{i\}`$ contains a member. The average of the $`\theta_i`$ is $`p_{k+1}-p=O(1/n)`$. In a change under the transposition, one endpoint avoids $`i`$. If the endpoint avoiding $`i`$ is absent and the other present, adding $`i`$ to the absent endpoint suffices. If the present endpoint avoids $`i`$, the corresponding argument adds $`j`$ to the absent one. Counting both endpoints of each changing pair gives
```math
 J_{ij}\le 2(\theta_i+\theta_j).
```
It follows that the average of $`J_{ij}`$ is $`O(1/n)`$. Since $`\mathop{\mathrm{Var}}(f)\to1/4`$, we have $`J=\Omega(1)`$. Finally
```math
 \theta_i\le 1-2r_i=1-2p+\frac{2a}{1-a}v_i .
```
In fact the complement of a uniform $`(k+1)`$-set containing $`i`$ is a uniform $`(k+m-1)`$-set avoiding $`i`$, which contains a member with probability at least $`r_i`$. The two sets cannot both contain members. Subtracting $`r_i`$ proves the bound. Hence $`v_z=\Omega(1)`$.

### 3.3. Concentrating the excess

For each $`i\in T`$ we have $`v_i\gt l=(k-1)/(n-1)-p`$. Here $`l=O(1/n)`$ and $`|T|l=(m(I-1)-1)/4+o(1)`$. We obtain
```math
 \begin{aligned}
 W&=\sum_{i\in T}v_i(v_i-l)+o(1)
 \\ &\le v_z(V_T-|T|l)+o(1)
 \\ &\le \frac{v_z}4\big(m+1-(m-1)I\big)+o(1)
 \\ &\le \frac{v_z}4(3-I)+o(1).
 \end{aligned} \tag{7}
```
The first line uses (3), the bound outside $`T`$ and $`V_T=O(1)`$. The last two lines use (6), $`I\ge1`$ and $`m\ge2`$. Since $`W\ge v_z^2+o(1)`$, (7) shows that $`3-I`$ is bounded away from zero. Comparing (7) with (5) gives $`v_z\ge1/2-o(1)`$. Thus $`p+v_z\to1`$ also when $`m`$ is fixed.

## 4. Exceptions and the star members they exclude

In each case choose a maximum-degree point $`z\in T`$. On the $`N=n-1=2k+m-1`$ points $`V=[n]\setminus\{z\}`$ put
```math
 A=T\setminus\{z\},\qquad B=V\setminus A,\qquad
 |A|=k+1,\quad |B|=k+m-2.
```
Let $`\mathcal G`$ consist of the members of $`\mathcal F`$ avoiding $`z`$, and let $`\mathcal H`$ consist of all $`(k-1)`$-sets in $`V`$ disjoint from some member of $`\mathcal G`$. Each $`L\in\mathcal H`$ means $`L\cup\{z\}`$ is absent from $`\mathcal F`$. For a family $`\mathcal C`$ in $`V`$ write $`d_{\mathcal C}(j)`$ for its degree at $`j`$ and $`D(\mathcal C)=\sum_{j\in A}d_{\mathcal C}(j)`$. Comparing each degree with that in the full star gives
```math
 d_{\mathcal G}(j)\gt d_{\mathcal H}(j)\quad(j\in A),\qquad
 0\lt g:=|\mathcal G|=o\left(\binom Nk\right). \tag{8}
```
Indeed the number of absent star members is $`(1-p-v_z)\binom{N}{k-1}=o(\binom Nk)`$, and Erdős–Ko–Rado bounds $`g`$ by this number.

We use this consequence of the [Lovász form of Kruskal–Katona](https://arxiv.org/pdf/1009.2375v2#page=1). If a family of $`w`$-sets has cardinality at most $`\binom{x}{w}`$ for real $`x\ge w`$, then the number of $`u`$-sets in its lower shadow, $`0\le u\lt w`$, is at least its cardinality times
```math
 \frac{\binom xu}{\binom xw}
 =\prod_{i=0}^{w-u-1}\frac{u+1+i}{x-w+1+i}. \tag{9}
```
Indeed for a nonempty family apply the theorem repeatedly at the real top parameter giving its actual size, and note that this ratio decreases with the parameter. For the empty family the bound is immediate.

## 5. The exceptions cannot be too sparse

Write $`w=k+m-2`$ and $`g=\binom{w+t-1}w`$ for $`t\ge1`$. Since $`g\le\binom Nk=\binom N{w+1}`$, we have $`t\le k+2`$ for large indices by $`\binom N{w+1}\le\binom Nw`$. For each $`j\in A`$, take complements in $`V\setminus\{j\}`$ of the members of $`\mathcal G`$ missing $`j`$. The resulting $`w`$-sets have a lower shadow at level $`k-2`$ in the link of $`j`$ in $`\mathcal H`$. By (8) and (9),
```math
 d_{\mathcal G}(j)\gt R(g-d_{\mathcal G}(j)),\qquad
 R=\prod_{i=0}^{m-1}\frac{k-1+i}{t+i}.
```
Let $`d=k+1-D(\mathcal G)/g`$ be the mean number of omitted points of $`A`$. Summing gives
```math
 1\le d\lt \frac{k+1}{1+R}. \tag{10}
```

We first show $`d=\Omega(k)`$. For a uniform random member of $`\mathcal G`$, the omitted points of $`A`$ and the selected points of $`B`$ have respective mean counts $`d`$ and $`d-1`$. By subadditivity of entropy on their individual indicators and concavity of binary entropy $`H`$ (natural logarithms),
```math
 \log g\le (k+1)H\left(\frac d{k+1}\right)
   + w H\left(\frac{d-1}w\right)=O(k^{1/4}d^{3/4}).
```
Here $`H(y)=O(y^{3/4})`$ on $`[0,1]`$ and $`w\le11k`$. On the other hand, for $`u=\min(k,\lfloor t-1\rfloor)`$ we have $`u\ge t-2`$ and $`g\ge\binom{w+u}w\ge 2^u`$ since $`w\ge u`$. Thus $`t=O(k^{1/4}d^{3/4})`$.

If $`d=o(k)`$ on a subsequence, then $`t=o(k)`$. All factors of $`R`$ exceed one there, and the first two give
```math
 R\ge\left(\frac{k-1}{t+1}\right)^2
   =\Omega\left((k/d)^{3/2}\right).
```
This contradicts $`R\lt(k+1)/d`$ from (10). Hence $`d=\Omega(k)`$ and $`R=O(1)`$. In particular $`t=\Omega(k)`$, again by the first two factors when $`t\lt k-1`$.

We claim that for some fixed $`\eta\gt0`$, the total number of $`k`$-sets and $`(k-1)`$-sets in $`V`$ with fewer than $`\eta k`$ points of $`A`$ is $`o(g)`$.

* If $`m`$ is fixed, $`g\ge2^u\ge\exp(c k)`$ for some $`c\gt0`$. Such a set uses at most $`\eta k`$ points of $`A`$ and omits at most $`\eta k+m`$ points of $`B`$. Both parts have size $`k+O(1)`$. By the binomial sum estimate, for fixed $`0\lt\eta\lt1/4`$ the count is at most $`\exp((2H(\eta)+o(1))k)`$. Take $`2H(\eta)\lt c`$.
* If $`m\to\infty`$, we have $`t=k+o(k)`$. Otherwise for some fixed $`0\lt\epsilon\lt1`$ along a subsequence $`t\le(1-\epsilon)k`$, whence every factor of $`R`$ is at least $`1+\epsilon/24`$ eventually. This contradicts $`R=O(1)`$. The top parameter $`w+t-1`$ is now $`N-o(k)`$, so $`g=\exp(-o(k))\binom Nk`$. Indeed decreasing the top parameter in $`\binom Nw\ge\binom Nk`$ by $`o(k)`$ integer steps loses at most a bounded factor per step, and we can round the real parameter down. A uniform set on either level contains on average at least $`k/13`$ points of $`A`$ for large $`k`$. The hypergeometric lower-tail bound with $`\eta=1/30`$ proves the claim in this case.

It follows that for some constant $`c_1\gt0`$,
```math
 D(\mathcal G)\ge c_1 k g,\qquad |\mathcal H|=O(g). \tag{11}
```
Indeed $`D(\mathcal H)\lt D(\mathcal G)\le kg`$, and all but $`o(g)`$ members of $`\mathcal H`$ contribute at least $`\eta k`$ each.

## 6. Counting omitted points in a larger layer

Let $`\mathcal U`$ be all $`(k+m-1)`$-sets in $`V`$ containing a member of $`\mathcal G`$. Every $`(k-1)`$-subset of the $`k`$-set $`V\setminus U`$ for $`U\in\mathcal U`$ belongs to $`\mathcal H`$. Counting these incidences gives
```math
 k|\mathcal U|\le(k+m)|\mathcal H|,\qquad |\mathcal U|=O(g).
```
Now count only the incidences in which we delete a point of $`B`$ from $`V\setminus U`$. For a given $`U`$, there are $`|B\setminus U|=|A\cap U|-1`$ choices. For given $`L\in\mathcal H`$, there are at most $`|B\setminus L|=|A\cap L|+m-1`$ possibilities to add such a point. Therefore
```math
 D(\mathcal U)-|\mathcal U|
 \le D(\mathcal H)+(m-1)|\mathcal H|,
 \qquad D(\mathcal U)-D(\mathcal G)\le O(mg). \tag{12}
```

The increase in incidences must actually be larger. Fix an arbitrary positive integer $`q`$. For each $`j\in A`$ take complements in $`V`$ of the members of $`\mathcal G`$ containing $`j`$. They are $`(k+m-1)`$-sets on $`V\setminus\{j\}`$. Their number is at most
```math
 g\le \binom{N-1-q}{k+m-1}
```
eventually by (8), since $`\binom N{k+m-1}=\binom Nk`$ and lowering the top parameter by $`q+1`$ costs only a fixed factor. Every $`k`$-set in their lower shadow has complement in $`V`$ belonging to $`\mathcal U`$ and containing $`j`$. Thus (9) gives
```math
 d_{\mathcal U}(j)
 \ge d_{\mathcal G}(j)\prod_{i=0}^{m-2}\frac{k+1+i}{k-q+i}
 \ge d_{\mathcal G}(j)\left(1+\frac{(q+1)(m-1)}{12k}\right).
```
Summing over $`j\in A`$ and applying (11) yields
```math
 D(\mathcal U)-D(\mathcal G)\ge\frac{c_1(q+1)(m-1)}{12}g .
```
This contradicts (12), whose implicit constant is independent of $`q`$. Here $`m-1\ge m/2`$ because $`m\ge2`$. This proves the theorem. ∎
