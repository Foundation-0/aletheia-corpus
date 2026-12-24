# Three distances with an arbitrary gap

*Joint work with Cinna Davis, building on [Haralambis’s three-difference theorem](https://github.com/1337isnot1337/solved-conjectures/blob/dadaaae8c4a91f953740c790566281c5850c27d4/results/haralambis-three-differences/PROOF.md) and the [gap five and seven classification](https://github.com/1337isnot1337/solved-conjectures/blob/dadaaae8c4a91f953740c790566281c5850c27d4/results/distance-graph-densities/CLASSIFICATION.md) at `dadaaae8c`.*

At gap seven the smallest winding gives the right density from $k=3$ onwards, yet the formula within that winding changes again at $41$. How far apart can these two phenomena be? Even the question of how many windings one needs has two very different answers, depending on parity.

## The winding formula

Write $\mu(D)$ for the supremum of upper asymptotic densities of a set of integers avoiding the positive differences in $D$. For $k,s\ge1$ put

```math
E=1-2\mu(\{1,k,k+s\}),\qquad w_0=s\bmod2 .
```

By the three-difference theorem, the density is the maximum over $t$ of the least of the distances of $t,kt,(k+s)t$ to the nearest integer. The repeated case $k=1$ also follows from the two-distance formula, or just alternating sites for even $s$ and the odd cycle of length $s+2$ for odd $s$.

For each winding $w=w_0,w_0+2,\ldots$, let

```math
F_w(u)=\max\left\{\frac u{k+1},\frac{u+w}{k+s+1},
                     \frac{\lvert su-kw\rvert}{2k+s}\right\}.
```

Take the nearest members on either side of $(k-1)w/(s+2)$ in the progression $u\equiv k-1\pmod2$, discarding negative values. If the centre is admissible it alone suffices. Denote the minimum available value of $F_w$ by $e_w$. Then

```math
\boxed{E=\min_{w\le(s+2)e_{w_0}}e_w.}
```

Indeed we can take $0\le t\le1/2$. Putting $x=1-2t$, a loss of at most $e$ means

```math
0\le x\le e,\qquad \lvert kx-u\rvert\le e,\qquad \lvert (k+s)x-u-w\rvert\le e
```

for integers $u\equiv k-1$ and $w\equiv s$ modulo two. Greedy colouring in increasing order on every finite interval needs at most four colours. Padding a largest class by $k+s$ zeros and repeating gives $\mu\ge1/4$ in the limit. Hence $E\le1/2$, both target integers are nonnegative and $w\ge sx-2E\ge-1$. Equality at $-1$ would force $x=0$ and both targets zero, which is impossible. Also $w\le(s+2)e$.

The three closed intervals in $x$ intersect exactly when they intersect in pairs. This gives precisely $e\ge F_w(u)$. The decreasing line $(kw-su)/(2k+s)$ first meets the larger of the two increasing fractions at $u=(k-1)w/(s+2)$, with value $w/(s+2)$. Beyond this point the maximum is nondecreasing. This proves the formula. For a maximizing rotation take

```math
x=\max\{0,(u-E)/k,(u+w-E)/(k+s)\},\qquad t=(1-x)/2 .
```

## The exact last exception

Call $k$ exceptional if $E\lt e_{w_0}$. A tie still gives the true density at the smallest winding. Write $K(s)$ for the largest exception, with zero for an empty set. Then

| Gap | $K(s)$ |
|---|---|
| $s=2m$ | $\max(0,m(m-(m\bmod2))-2)$ |
| $s=1,3,5$ | $0$ |
| $s=6a+1\ge7$ | $s(a-1)+2$ |
| $s=6a+3$ or $6a+5$, $a\ge1$ | $sa-2$ |

### Every exception at an even gap

Odd $k$ gives zero loss. For even $k$, $e_0=m/(k+m)$, attained at $u=1$. Every other winding costs at least $1/(m+1)$, so $k\ge m^2$ suffices. If $m\ge3$ is odd, already $k\ge m(m-1)$ suffices. Windings at least four cost at least $2/(m+1)$. At winding two, $u\le m-2$ gives

```math
(k-mu)/(k+m)\ge m/(k+m),
```

and $u\ge m$ gives $(u+2)/(k+2m+1)\ge m/(k+m)$. These exhaust odd $u$. The case $m=1$ has no exception.

In fact the full list is

```math
k=2mj+r,\qquad 0\le j\lt\lfloor m/2\rfloor,\qquad r=2,4,\ldots,2m-2 .
```

Thus there are $(m-1)\lfloor m/2\rfloor$ exceptions. At $2m\mid k$ the determinant term for any even winding is at least $m/(k+m)$ since $u$ is odd. In the remaining range below the cutoff put $u=2j+1\le m-1$ and $w=2$. Then $\lvert mu-k\rvert=\lvert m-r\rvert\lt m$. The other two strict margins after clearing denominators are

```math
\begin{aligned}
m(k+1)-u(k+m)&=m(u-1)(m-u-1)+(m-u)r,
\\ m(k+2m+1)-(u+2)(k+m)&=(m-u-2)k+m(2m-u-1).
\end{aligned}
```

The first is positive, and the second is positive even when $u=m-1$, where it becomes $m^2-k$. Winding two therefore detects every strict exception, although a later winding can lower the loss further.

### Odd gaps

For $s\ge13$ and $k>K(s)$ we have $k\ge s$ and $10k\ge s(s-3)$ by the table. Take the allowed $u$ nearest $k/s$, so $d=\lvert k-su\rvert\le s$. The first two terms of $F_1(u)$ are at most $3/(s+2)$, using $u\le k/s+1$. The third is at most $5/(s+2)$. A strict improvement therefore requires $w=3$ and

```math
F_3(v)\lt d/(2k+s).
```

If $s\mid k$, every odd winding has determinant of magnitude at least $s$, by parity. Otherwise write $k=sj+r$ with $0\lt r\lt s$. Then $j\ge1$, and $d$ is odd with $d\le s-2$.

If $r$ is odd, $u=j$ and $d=r$. Since $v-3u$ is even, $\lvert 3k-sv\rvert\lt d$ forces $v=3j+2$ and $d>s/2$. The second fraction of $F_3$ forces

```math
d>6j+10-\frac{(3j+5)(s+2)}{k+s+1}>6j+6 .
```

The subtracted term is less than four since $k>s(j+1/2)$. Thus $6j+7\le s-2$, and $k\le s(j+1)-2$.
If $r$ is even, $u=j+1$ and $d=s-r$. Now $v=3j+1$ and $d>s/2$. The first fraction gives

```math
d>6j+2+\frac{(3j+1)(s-2)}{k+1}>6j+3 .
```

Thus $6j+5\le s-2$, and $k\le s(j+1)-6j-5$.

The odd-remainder bound increases with $j\le\lfloor(s-9)/6\rfloor$ and the even-remainder bound increases with $j\le\lfloor(s-7)/6\rfloor$. Substituting the two endpoints gives the displayed cutoff on taking the larger bound, contradicting $k>K(s)$.

At $k=K(s)>0$ the minimum determinant at winding one has magnitude $s-2$. At winding three use $v=3a-2$ in class one and $v=3a-1$ in classes three and five. The new determinant has magnitude $\lvert s-6\rvert$. For $b=a-2$ the two remaining margins

```math
(s-2)(k+1)-v(2k+s),\qquad
(s-2)(k+s+1)-(v+3)(2k+s)
```

are respectively $(4,12b+18)$, $(12b+22,4)$ and $(12b^2+70b+90,12b^2+70b+102)$, all positive even at $a=1$.

For completeness, the small odd cases have the following complete exceptional sets.

| $s$ | Exceptional $k$ |
|---|---|
| $1,3,5$ | none |
| $7$ | $2$ |
| $9$ | $2,4,7$ |
| $11$ | $2,4,7,9$ |

For each row one can evaluate the two adjacent integers for winding one and then each odd winding through the integer part of $(s+2)e_1$. Comparing by cross multiplication gives the listed sets for $1\le k\le s^2+1$. For larger $k$, taking $u$ nearest $k/s$ again bounds the first two terms by $3/(s+2)$, and $s/(2k+s)\le3/(s+2)$.

In particular $k=2,s=7$ changes the density from the restricted $3/11$ to $3/10$. For $k\equiv5\pmod9$ with $k\ge14$, take $u=(k+13)/9$ at winding one. The determinant term is at most the first fraction, since $\lvert 91-2k\rvert(k+1)\le(k+13)(2k+7)$. These are the adjacent candidates since $(k-1)/9=u-14/9$. For the lower neighbour $u-2$ the determinant term is $(2k+35)/(9(2k+7))$, at least both increasing fractions at $u$. Thus the density is the smaller of

```math
\frac{4k-2}{9(k+1)},\qquad \frac{4k+25}{9(k+8)} .
```

The two expressions coincide at $41$, and the second gives $25/58$ at $50$, recovering the corrected branch of the classification from the winding formula alone.

## An arbitrarily late unique minimiser

For any odd $q\ge5$ let $k=4q+1$ and $s=qk+2$. The unique minimising pair is

```math
(u,w)=(2,2q+1),\qquad E=\frac{k-4}{2k+s}.
```

Indeed $u$ is even and $w$ odd. At $u=0$ the determinant has magnitude at least $k$. At $u\ge4$ even the first fraction exceeds $k/(2k+s)$ since $4(2k+s)>k(k+1)$. For $u=2$ the determinant is $4+(2q-w)k$, and only the stated $w$ brings its magnitude below $k$. At that pair the two remaining margins against $k-4$ are

```math
\begin{aligned}
(k-4)(k+1)-2(2k+s)&=8q^2-22q-14,
\\ (k-4)(k+s+1)-(2q+3)(2k+s)&=8q^3-22q^2-34q-24 .
\end{aligned}
```

Both are positive for $q\ge5$. In particular no fixed number of odd windings suffices for all gaps, while at even gaps winding two always suffices to detect an exception.

## Checks

[`check.py`](check.py) uses only exact integers and fractions.

- For $1\le s\le40$ and every $k$ below $\max(126,K(s)+6)$, 6,483 pairs, the winding formula equals a direct maximisation of the three distances over every pair-sum denominator, and each exceptional set ends at $K(s)$. The 66 triples with $k+s\le12$ also receive an independent upper bound and attainment from a potential on the graph of admissible windows.
- At every even gap through 40 the exceptional set is exactly the displayed list.
- For odd $s$ through 1001 the cleared margins at $K(s)$ are the displayed polynomials, the exception at $K(s)$ is strict, and the samples $K(s)+1,K(s)+2,K(s)+s,s^2,s^2+1$ have no exception.
- The gap-seven branch at $k\equiv5\pmod9$ is replayed for $14\le k\lt2000$.
- For $q=5,7,9,11,13$ the late minimiser is the only admissible pair attaining $E$.

These are finite checks of the written argument, not a proof of it.
