from pathlib import Path
p=Path('transversals-v2.md')
s=p.read_text().replace('K(p)^3','K(p)^2')
s=s[:s.index('For $e=p$ enclose')]+r'''### Fewer holes in the column

For $e=p$ enclose the successful hits in an interval of $pM$ sites. Of the $M$ positions in their common column at most $h$ are missing. Call missing positions in this column holes. We need the following local estimate since even a small fixed proportion of holes can overwhelm the divisor bound.

In any interval of $pb$ sites with $a$ holes among the $b$ column positions, there are at most $E+a+1$ off-column hits. Indeed at least $p-2-b$ ordinary blocks lie outside and $b-a$ column positions inside are selected. Suppose $a>4(E+1)$ and $16a<b$. Trim $8ap$ sites from each end and let $a'$ count the remaining holes. Then

$$
a'\le\frac{2}{3}(E+a+1)<\frac56a.
$$

To prove this, number the original column positions $z_i=z_0+ip$, $0\le i<b$. Choose $d$ uniformly from $1,\ldots,8a$. For any surviving hole $z_i$ both $z_{i-d}$ and $z_{i+d}$ exist. The probability that both are selected is at least $3/4$, since at most $2a$ choices are spoiled by other holes. For fixed $d$, call a surviving hole isolated if both neighbours are selected. The two progressions $z_i\pm jd$, $0\le j<p$, force two different off-column hits strictly between these neighbours. Here $d<p$, so only $z_i$ lies in the column. Progressions for different isolated holes are disjoint. An intersection for indices $i$ and $l$ requires $d\mid(i-l)p$, hence $d\mid i-l$. Isolation excludes $|i-l|=d$, and a separation of at least $2d$ puts the corresponding open intervals apart. Thus twice the number of isolated holes is at most $E+a+1$. Taking expectations proves the estimate.

We will have $h\le M/200$. Repeat this trimming while $a>4(E+1)$. The total loss in column positions is bounded by $16h\sum_{j\ge0}(5/6)^j=96h<M/2$, so each step fits. We obtain an interval with $b\ge M/2$ column positions and at most $4(E+1)$ holes.

If the column is incomplete globally, pick a hole $z$ within this interval if possible. Otherwise extend on one side to the first missing column position $z$ on that side. Writing $b'$ for the new column count, the length is at most $pb'$ since each added position costs at most $p$ sites. At most $4(E+1)$ holes remain. The exterior block count as before bounds the number of off-column hits by $5(E+1)$.

For each $1\le d\le M/2$, the interval contains at least $pd$ sites, hence at least $p$ in the residue of $z$ modulo $d$. Take $p$ consecutive sites of this residue including $z$. Once more the only term in the chosen column modulo $p$ is $z$. The product of distances from $z$ to the off-column hits therefore gives a contradiction whenever

$$
\Lambda(M/2)\ge p^{10(E+1)}.
$$

### Parameters

In both settings take

$$
E=\left\lfloor\frac{n}{2^{22}K^2}\right\rfloor,\qquad
M=\text{largest power of two at most }\frac{n}{2^{14} K}.
$$

For $K\ge256$, $D\le16K$, $Q\le25K$ and $n>2^{K-1}>2^{63} K^9$. The last inequality holds at $256$ and persists since $(1+1/K)^9<2$. Therefore

$$
M>\frac{n}{2^{15}K^2}>4D n^{2/3},\qquad M\ge200K.
$$

Using $M>n/(2^{15}K)$ gives $E/M<1/(128 K)$. Since $J\le K$ and $n/(n-1)\le16/15$,

$$
\frac{F}{n-1}\le80\left(2^{-22}+2^{-14}\right)<\frac1{200}.
$$

Hence $h\le M/200$ and $M-h>E+2$. We also have $10(E+1)K\le M/2-1$, giving the required divisor inequality by $\Lambda(M/2)\ge2^{M/2-1}$. On the square, the contradiction to $|H|\le n-1+E$ yields $\tau_n(n^2)\ge n+E$. On the prime rectangle the surviving column is complete and the counting argument above applies.
'''
Path('transversals-v3.md').write_text(s)
