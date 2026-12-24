# A rectangle bound with linear dependence on the number of types up to logarithms

A type on a matrix is a real function of the row alone or of the column alone. A list of types covers the matrix if at every entry at least one of them gives its value. A rectangle is a nonempty set of rows times a nonempty set of columns.

**Theorem.** Suppose a nonempty finite real matrix $M$ of rank at most $r\ge 1$ is covered by $k\ge 1$ types. On some rectangle $M$ agrees everywhere with a single type, and the fraction retained on **each** side is at least

$$
2^{-C k(\sqrt r+\log^3(2kr))}
$$

for an absolute $C$. All logarithms here are to base two.

[Howe, Huffman, Kohlmeyer and Kruer](https://hexagonmath.org/pdf/2611.00766v1) introduced the rectangle argument for distinct distances. We use the halving estimate and the gap integral of [Eibl, Lemmas 2 and 3](https://github.com/friedrich-eibl/math/blob/45febcc0d7f1b361e62dc15ebd47e13b43fed078/erdos-1088/paper/Erdos1088.pdf). His Theorem 4 has $O(k^2\sqrt r)$ in the exponent.

Why pay for a gap again every time one extreme value is removed? If the types were fixed numbers, we could integrate across their gaps in the original coordinates, even as we change scale. For functions of either endpoint we can still do this. Order them once, keep a contiguous interval of this order, and evaluate them all at **one cell that survives the whole argument**. We only need this cell to count the steps. The choices made along the way work for every possible surviving cell.

## Preparing a round

Write

$$
R=r+2,\qquad \varepsilon=\frac1{8\sqrt R},\qquad
\delta=\frac{\varepsilon^2}{16},\qquad
\rho=\frac{\varepsilon}{100k}.
$$

The cost of a restriction is the larger of the two logarithms of inverse retained fractions. Costs add as upper bounds.

First sort the types by comparisons, retaining a rectangle on which each comparison holds throughout. A comparison on one index costs at most one. For opposite indices, split at a median of the row values. At least half the columns are on one weak side of the median, so retain those columns and the rows on the opposite weak side. Merge sort takes $O(k\log(2k))$ comparisons. Its output is weakly ordered everywhere on the final rectangle, since each merge preserves weak order for every cell still present. Write the types in this order as $\tau_1,\ldots,\tau_k$.

At the start of a round the covering list is a contiguous block $[l,u]$. Stop if $l=u$. We prepare a normalised matrix $A$ in $[0,2]$. During preparation we also control the mean of the **preceding** normalised matrix on the current rectangle, taking the zero matrix in the first round. Call this auxiliary matrix $B$.

We use the following averaging rule. Given at most $m$ disjoint rectangles missing at most a fraction $\rho$ of the cells, discard those of relative area less than $\rho/m$. The surviving union has relative area at least $1-2\rho$. Some surviving rectangle therefore has mean of $B$ at most the old mean plus $4\rho$, since $0\le B\le 2$. Its cost is at most $\log(m/\rho)$, since each side fraction is at least the area fraction.

**Normalisation.** Let $a=\tau_l$, $b=\tau_u$. We want a positive function $Q$ of one index with

$$
Q\le b-a\le 2Q.
$$

If the endpoints use the same index take $Q=b-a$. Otherwise suppose after transposition that $a_i\le b_j$. Choose $\max_i a_i\le t\le\min_j b_j$ and compare $t-a_i$ with $b_j-t$. For this comparison sort the $N$ rows by $t-a_i$ and divide them into consecutive blocks of size $\max(1,\lfloor\rho N\rfloor)$, allowing a shorter last block. In each block take the columns at or below its minimum and the columns at or above its maximum, assigning ties to just one part. The omitted columns have values strictly between the extremes. A given column is omitted in at most one block, and singleton blocks omit nothing. Thus the averaging rule applies with $m=O(1/\rho)$, and on the chosen rectangle we take the dominating function for $Q$.

In either case apply the rule to the two parts $Q=0$ and $Q>0$. On the zero part we are done. On the positive part set, entrywise,

$$
A=\frac{M-a}{Q},\qquad T_i=\frac{\tau_i-a}{Q}\quad(l\le i\le u).
$$

The rank of $A$ is at most $r+1$ and each $T_i$ has rank at most two because division scales rows or columns. We have $0=T_l\le T_i\le T_u\le 2$ and $T_u\ge 1$.

**Controlling the variation of the types.** We can restrict any one $T_i$ to oscillation at most $\delta/8$ in two uses of the averaging rule, each with $m$ polynomial in $R$. Indeed, for rank $s=1,2$, choose $s$ rows supporting a maximum absolute $s$ by $s$ minor. Every row is a combination of them with coefficients of modulus at most one by Cramer's rule. Partition columns by binning the entries of these $s$ rows in intervals of width $\delta/32$. In the chosen part every row oscillates by at most $\delta/16$. Partition rows by binning their minima in intervals of width $\delta/16$ and apply the rule again. Rank zero needs no restriction.

Apply this procedure to both endpoints of the index block. If their difference is everywhere less than $\delta/2$, every intermediate type already oscillates by at most $\delta$, by the order and the endpoint bounds. Otherwise the difference is everywhere at least $\delta/4$. Split the block into two consecutive halves, with sizes differing by at most one, and repeat in each, retaining all preceding restrictions. A singleton stops after its type is treated. This makes every $T_i$ oscillate by at most $\delta$. We will count the splits across rounds below.

There are at most $2k-1$ nodes of this binary tree in a round, so fewer than $8k+2$ uses of the averaging rule including normalisation. Finally trim both sides to the largest powers of two that fit, choosing subsets with no increase in the mean of $B$ by averaging over uniform choices. This costs at most one. In total the mean of $B$ has increased by at most $\varepsilon$.

## Halving and changing scale

Write $p,v$ for the mean and population variance of $A$ on the current rectangle. If a side is a singleton, choose a type matching at least $1/k$ of the other side and finish. Otherwise both side lengths are even.

A half retains half of each side. Put $\Delta=p-\min_H p(H)$ over all halves. We use [Eibl's Lemma 2](https://github.com/friedrich-eibl/math/blob/45febcc0d7f1b361e62dc15ebd47e13b43fed078/erdos-1088/paper/Erdos1088.tex) with $\operatorname{rank}(A-pJ)\le R$, where $J$ is the all-ones matrix. Each half has mean at most $p+3\Delta$ and variance at most $4v$. When $v>0$ there is a half $H_0$ satisfying

$$
\max_{H_0}|A_{ij}-p|\le 2\sqrt{Rv},\qquad
v(H_0)\le 96\pi\sqrt{Rv}\,\Delta.
$$

For an ordered list $w=(w_l,\ldots,w_u)$ of normalised type values at a cell of the prepared rectangle, put

$$
h_w(x)=\max_{l\le i<u}(x-w_i)_+(w_{i+1}-x)_+,\qquad
g_w(x)=\sqrt{\varepsilon^2+h_w(x)}
$$

where $y_+=\max(y,0)$. Thus $h_w$ is zero outside the interval of the list. Set $g_*(p)=\max_w g_w(p)$ over these cells.

While $v>\varepsilon^2$ and neither side is a singleton, set $c=2^{-128}$ and $z=cg_*(p)/\sqrt R$. If $\Delta\ge z$ take a minimum-mean half. Otherwise take $H_0$. Recompute the statistics on this half.

When $v\le\varepsilon^2$, take one last $H_0$ if $v>0$, keeping the whole rectangle if $v=0$. We always apply the singleton rule first. This last restriction increases the mean by at most $2\varepsilon$, by averaging squared deviations over a quarter of the cells. The entries now lie in an interval of width at most $4\sqrt R\,\varepsilon=1/2$.

Keep the index interval from the first to the last active type matching some entry there. It still covers. At each retained cell its normalised span is at most $1/2+2\delta<3/4$, because both new endpoints oscillate by at most $\delta$. The old span was at least one everywhere, so at least one type has gone. Start the next round on this rectangle with the original $M$ and the shorter list. There are at most $k$ rounds.

## How many restrictions did we make?

Choose any cell of the final rectangle. Write $v_i$ for the value of the original $\tau_i$ at this cell, and $Q_t$ for the positive normalising function of round $t$ evaluated there. Only rounds reaching the halving procedure are indexed. The span estimate gives

$$
Q_{t+1}\le \tfrac34 Q_t
$$

since the next normalising function is at most the new original span.

**The binary trees.** At each split some adjacent gap $v_{i+1}-v_i$ inside that node is at least $\delta Q_t/(4k)$. Charge the split to one such gap. A gap charged in round $t$ can be charged again in round $t+j$ only if

$$
\delta Q_t/(4k)\le 2Q_{t+j}\le 2(3/4)^j Q_t.
$$

In one round it can be charged at most once per tree depth. There are $O(k\log(2k)\log(2kR))$ splits in all, hence that many nodes up to an additive $O(k)$. Each node costs $O(\log(2kR))$, so preparation, sorting and final selection together cost $O(k\log^3(2kR))$.

**Progress within a round.** At the chosen cell take $w_i=(v_i-v_l)/Q_t$ for the active block and abbreviate $g=g_w$. Any two prepared lists differ entrywise by at most $\delta$. For $p\in[0,2]$ their heights $h_w(p)$ differ by at most $4\delta$, by the product formula. Also

$$
h_w(p)\le v+4\delta.
$$

Indeed every entry $Z$ lies within $\delta$ of one of the $w_i$. For any consecutive $a',b'$ of the list, $(Z-a')(Z-b')\ge-2\delta$, and taking expectations proves the estimate when $p$ is in that gap. It holds for every list. Consequently, while $v>\varepsilon^2$,

$$
g(p)\le g_*(p)\le 2g(p),\qquad g_*(p)\le 2\sqrt v.
$$

The function $g$ is $8\sqrt R$-Lipschitz since $h_w$ is $2$-Lipschitz and $g\ge\varepsilon$. Define

$$
F(p)=\sqrt R\int_0^p\frac{dx}{g(x)},\qquad
\Phi=F(p)+\frac c8\log(v/\varepsilon^2).
$$

On a minimum-mean step with $\Delta\ge z$, the interval $[p-z,p]$ has $g(x)\le 2g(p)$, so $F$ drops by at least $c/2$. The logarithmic term grows by at most $c/4$ if the loop continues.

On the other step the mean increases by at most $3z$. Over $[p,p+3z]$ we have $g(x)\ge g(p)/2$, so $F$ increases by at most $12c$. The new variance is at most

$$
96\pi\sqrt{Rv}\,\Delta\le 192\pi c v<2^{-118}v.
$$

Hence $\Phi$ drops by at least $c/4$ on either step if the loop continues. On the last loop step we only use that $F$ increases by at most $12c$, allowing variance zero. The initial logarithmic term when the loop runs is $O(\log(2R))$ and is nonnegative at each loop entrance. Writing $p_t^-,p_t^+$ for the means just before and just after the loop, **before** the last low-variance restriction, the number $N_t$ of loop steps satisfies

$$
(c/4)N_t\le F(p_t^-)-F(p_t^+)+O(\log(2R)).
$$

This also holds for an empty loop.

**Adding the integrals.** Let $h$ be the same gap function for the full list $v_1,\ldots,v_k$ in original coordinates. For each round define

$$
J_t(m)=\sqrt R\int_{v_1}^{\operatorname{clip}(m,v_1,v_k)}
\frac{dx}{\sqrt{(\varepsilon Q_t)^2+h(x)}},
\qquad m_t^\pm=v_l+Q_t p_t^\pm,
$$

where clipping restricts the argument to the indicated closed interval. Between $v_l$ and $v_u$ the change of variables $x=v_l+Q_t y$ gives precisely the integrand of $F$, since the active indices are consecutive. Each mapped mean is in $[v_l,v_u+\delta Q_t]$, by the oscillation bound. Both integrands in the original coordinates are bounded by $\sqrt R/(\varepsilon Q_t)$ where used. Thus

$$
F(p_t^-)-F(p_t^+)
\le J_t(m_t^-)-J_t(m_t^+)+O(\sqrt R).
$$

We need to account for the change of mean as well as the change of scale. After the last low-variance restriction and preparation of the next round, the old normalised mean increases by at most $3\varepsilon$ in total. On the new prepared rectangle, map an entry back using either round's affine map $y\mapsto v_l+Q_t y$ with its own block and scale. Choose an original type matching it in the new block. It belongs to both blocks, so the two mapped values differ from the same $v_i$ by at most $\delta Q_t$ and $\delta Q_{t+1}$ respectively. Averaging gives

$$
m_{t+1}^-\le m_t^++(3\varepsilon+2\delta)Q_t,
\qquad
J_t(m_{t+1}^-)-J_t(m_t^+)\le 4\sqrt R.
$$

Finally $J_{t+1}-J_t$ is nonnegative and nondecreasing in its argument because the scale decreased. Its maximum is at $v_k$. Therefore for $T$ rounds the sum of the integral drops is bounded by

$$
\begin{aligned}
\sum_{t=1}^T (J_t(m_t^-)-J_t(m_t^+))
&\le J_1(v_k)+4T\sqrt R+
\sum_{t<T}(J_{t+1}(v_k)-J_t(v_k))\\
&= J_T(v_k)+4T\sqrt R\\
&\le \pi(k-1)\sqrt R+4T\sqrt R .
\end{aligned}
$$

The last inequality integrates $1/\sqrt{(x-a)(b-x)}$ over each positive gap $(a,b)$, giving $\pi$ regardless of width. If there are no such rounds the loop cost is zero.

The loop halvings thus cost $O(k\sqrt R)$ altogether, including the $O(k\log(2R))$ terms, and the last low-variance restrictions cost at most $k$. Together with preparation this proves the theorem.
