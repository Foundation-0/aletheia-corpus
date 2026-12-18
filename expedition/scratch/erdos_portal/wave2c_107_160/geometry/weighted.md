# An explicit capacity for the circular cluster bound

**Proposition.** In the [arbitrary-slope theorem of the Cinna Davis project](https://github.com/1337isnot1337/solved-conjectures/blob/394c5374087e9a33b3a3d2524955c0327978faab/results/erdos-szekeres-ordered-cluster-profiles/ARBITRARY-SLOPES.md)
one can take every integer $s\ge 2^{22}$. This is a sufficient cutoff. The argument does not establish the least one.

More precisely, set $T(i)=\sum_{v<i,\ v\ge0}\binom{s-1}{v}$ and $B=2^{s-1}$.
Take a planar set in general position with at most $s$ points in convex position. Partition it into consecutive, horizontally separated blocks, with distinct abscissae and orientations of triples meeting multiple blocks determined by their ordered block indices. Suppose the representatives are in convex position. In each block with maximum cap and cup lengths $a,b$ require the size to be at most

$$
F(a,b)=\begin{cases}
\binom{a+b-2}{a-1}&a+b\le s,\\
T(a)+T(b)-B&a+b>s.
\end{cases}
$$

Then the entire set has at most $B$ points. The second local inequality is a hypothesis. The argument gives no decomposition for arbitrary planar sets.

## Inputs from the circular argument

I use §§1–3 of the linked proof and replace the limiting comparison in §4. In its circular model each ordinary centre splits the other centres in cyclic order starting just after itself into an initial and a final interval with weights $a,b$. Its mass is $F(a,b)$. An anchor has just one side of weight $h$ and mass $T(h)$. In every selected subset, each centre can contribute one or the weight of a side containing all other selected centres. Simultaneous contributions sum to at most $s$. The mixed orientations allow this expansion because the designated cap or cup has all other selected blocks on its supporting side.

By §§1–2 it suffices to consider $t$ ordinary centres with weights $l_i\le h_i$, deficits $d_i=s-l_i-h_i\ge0$, and anchors of weights at most $H=\lfloor s/2\rfloor+2$. The sum of anchor weights is at most $s-t$. For any integer cap $C$ on the anchor weights with $2C\ge s-t$, the anchor mass is at most
$T(C)+T(s-t-C)$, taking $T$ to be zero at nonpositive indices.
Indeed moving one unit from a smaller weight to a larger one below the cap never decreases this sum of masses, by symmetry and unimodality of row $s-1$.

## Averaging the deficit count

Put $M=\lfloor s/2\rfloor$, $q=s-2M$, $u=\lfloor\sqrt s\rfloor$, so $u\ge2048$. Equation (2) of §3 gives for all integers $j,D\ge0$,

$$
N_j(D)=\#\{i:d_i\le D,\ M-l_i\le j\}\le\min(t,2j+20D+12).
$$

Here the distance to $s/2$ in that equation is $j+q/2$. Near the middle of a binomial row, increasing the deficit by one reduces the mass by at least a fixed fraction. We can therefore average the bound over all deficit cutoffs. Take $p=17/32$ and give the nonnegative integer $D$ probability $(1-p)p^D$, so $\mathbb E D=17/15$. The averaged count is

$$
W_j=\mathbb E N_j(D)=\sum_{M-l_i\le j}p^{d_i}\le\min(t,2j+35),
$$

since $12+20(17/15)<35$. We use $K=36$, so $K+6<u/48$.

## A single row of Pascal's triangle

Write $R_j=\binom{s-2}{M-1-j}$, extended by zero beyond its support, and $P=R_0$. While $R_j>0$ the fractional drop is

$$
z_j=1-R_{j+1}/R_j=\frac{1+q+2j}{M+q+j}.
$$

It increases with $j$. For $0\le j\le 2u$,
$19(2j+1)/(10s)\le z_j\le4(j+1)/s$.
Thus for $0\le r\le 2u$,

$$
\exp\left(-\frac{2r(r+1)}{s(1-8/u)}\right)\le R_r/P
\le \exp(-19r^2/(10s)),
$$

by $-z/(1-z)\le\log(1-z)\le-z$. In particular
$R_{\lfloor u/4\rfloor+2}>3P/4$, $R_u>P/9$, and $R_{\lfloor11u/16\rfloor}>P/3$.
For the first bound use $R_r/P\ge1-\sum_{j<r}z_j$. For the other two the positive magnitudes of the lower exponents are at most $21/10$ and $1$, respectively, with $e<11/4$ and $e^{1/10}\le10/9$.

If $a\ge7u/5$ is integral, then

$$
T(M-a)=\sum_{j\ge a}(R_j+R_{j+1})\le uP/80.
$$

Indeed at $r=\lceil7u/5\rceil$ we have $z_r\ge5/u$ and $R_r\le e^{-7/2}P<P/32$ (the exponential series for $e^{7/2}$ through degree 7 sums to $66007/2048$). Sum the resulting geometric series.

Let $S$ be the ordinary mass. Every ordinary centre costs at most $R_{M-l_i}$. If $l_i-1\ge15s/32$, the better estimate

$$
\binom{s-2-d_i}{l_i-1}\le p^{d_i}R_{M-l_i}
$$

follows because removing one row at a time multiplies the coefficient by $1-(l_i-1)/n\le p$ at row $n\le s-2$.
The other centres have $j=M-l_i\ge s/32-2\ge s/33$. Throughout the support of the row, $z_v\ge(2v+1)/s$, so $R_j\le Pe^{-j^2/s}\le Pe^{-s/33^2}\le P/s$, the last step by $e^x\ge x^3/6$ and $s^2\ge6\cdot33^6$. Their total mass is at most $P$. Consequently

$$
S\le P+\sum_{j\ge0}W_j(R_j-R_{j+1})
\le KP+2\sum_{0\le j<\lceil t/2\rceil}R_j .
$$

The last step uses $W_j\le35+2\min(j+1,\lceil t/2\rceil)$. Also $2\sum_{j\ge0}R_j\le B/2+P$ by symmetry.

## When the number of ordinary centres is small

With cap $H$ the budget left from $B$ after paying the anchors is at least

$$
T(s-H)-T(s-H-t)\ge 2\sum_{j=3}^{t+2}R_j
$$

by Pascal's identity and monotonicity. Indeed the $r$-th term from the top, starting at $r=0$, is $R_{2-q+r}+R_{3-q+r}$. If $t\le u/4$ this covers $S\le tP$.
If $u/4<t<3u/2$, compare the last sum to the upper bound for $S$. Losing the first three terms costs at most $6P$. The indices from $\lceil t/2\rceil$ to $\min(t+2,u)$ include at least $u/8-2$ terms, each greater than $P/9$. Since $2(u/8-2)/9>K+6$, the budget suffices.

## When there are at least $3u/2$ ordinary centres

Put $L=\lceil u/16\rceil$. If all anchors have weight at most $M-L$, use this as cap. We have $2(M-L)\ge s-t$, with $t-q-L\ge7u/5$. The second term in the anchor bound therefore costs at most $uP/80$ by the tail estimate. The first costs at most $B/2-LP$, since $T(M)\le B/2$ and the last $L$ summands each exceed $P$. Adding $S\le B/2+(K+1)P$ suffices.

Otherwise fix an anchor of weight $h>M-L$. With cap $H$ the anchors cost at most $B/2+4P+uP/80$. To recover the difference, consider just the interval

$$
A=\lceil u/2\rceil\le j\le J=\lfloor11u/16\rfloor-3.
$$

Here $W_j\le j+u/4$. To see this, fix any $D\ge0$. From the centres counted by $N_j(D)$ discard those counted by $N_{L+D}(D)$, at most $2L+22D+12$ of them. At every remaining counted centre the larger weight $s-l_i-d_i$ exceeds both $s-h$ and $s/2$. Its side toward the anchor must therefore have weight $l_i$. By simultaneous expansion with the anchor that side contains at most $s-h-l_i\le j+L+1<t/2$ other ordinary centres.

List all ordinary centres clockwise from the anchor. Each remaining counted centre therefore lies at one end of the list with its anchor side including the interval back to that end. If none remain the count already holds. If only one end is occupied the farthest retained centre sees all others retained there on its anchor side. If both ends are occupied, take the farthest retained centre at each end. One must see the other on its anchor side, as otherwise their two larger weights could be taken together. That side runs through the anchor and contains every other retained centre. This is the two-end argument of §4. Restoring the discarded centres gives $N_j(D)\le j+3L+22D+14$. Averaging yields $W_j\le j+3L+39\le j+u/4$.

In the summation by parts for $S$ this saves at least $u/4$ in the coefficient of every drop from $A$ to $J$, compared with the untruncated majorant $2j+35$. Moreover

$$
R_A-R_{J+1}
\ge \frac P3\frac{19((J+1)^2-A^2)}{10s}
\ge \frac{2P}{15},
$$

using $u\ge2048$, $J+1\ge11u/16-3$, $A\le u/2+1$ and $s<(u+1)^2$.
Thus $S\le B/2+(K+1)P-uP/30$. The two masses sum to at most $B$ since $K+5<u/48=u/30-u/80$. This completes the effective comparison.

The accompanying [arithmetic check](weighted.py) tests the rational inequalities at $1/u=1/2048$, where the error bounds used here are largest. The proof of the counting and comparison steps is in the text.
