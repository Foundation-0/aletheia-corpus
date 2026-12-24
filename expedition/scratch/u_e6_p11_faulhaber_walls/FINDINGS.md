# Signed binomial sums and the first two losses
Let $x=np^r$, $S_r=\sum_{k=0}^x\binom{x}{k}a^{x-k}\binom{2k}{k}\binom{mx+sk}{sk}$ with generalized binomials.
For backshift $L$, set $D_j=1-p^jL$, $Z_K=(\prod_{j=3}^K D_j)(1-L)S$, $B=(K+1)r-\binom{K-1}{2}$.
Unless specified, $a=-4$. Pairs give valuation and leading unit modulo $p$. Null denotes zero at working precision.
## Linear filters
For $s=1,2$, use $m=0,\pm1,\pm2,\pm3,6,-1-p^2$, $n=1,2$, $K-1\le r\le K+1$ capped at depths 11,9,10 for $p=5,7,11$.
At $p=11$, $K=9$ has zero drops in 108 tests against $10r-28$. At $K=10$, 68 of 72 drop from $11r-36$ to $11r-37$.
For $m=-122,n=1$, both steps give 62 vs 63 at $r=9$ and 73 vs 74 at $r=10$, with units 5 and 1 respectively by step.
Signed terms $Z_9(9),-11^{10}Z_9(8)$ and sum at $s=2,n=1$ give the following regimes.
- A, $m=-3$ gives $(62,7)+(63,7)\to(62,7)$. B, $m=-122$ gives $(62,2)+(62,10)\to(62,1)$.
- C, $m=-2$ gives $(63,8)+(62,7)\to(62,7)$. The tie at $m=2$ lifts via $(62,10)+(62,1)\to(63,2)$.
At $p=13$, $n=1,m=0,-170$, both steps meet $12r-45$ or better at $K=11,r=10,11$. All four give $13r-56=87$ vs 88 at $K=12,r=11$.
Each tested step and depth gives $\delta_p(K)=\max(B-v_p(Z_K))=\lfloor(K+1)/p\rfloor$ on these grids.
- $\delta_5(3..10)=(0,1,1,1,1,1,2,2)$. At $s=n=1,r=K-1$, take $m=(0,0,-1,-2,0,0,0,-1)$ for orders $(7,11,17,24,32,41,50,61)$.
- $\delta_7(3..8)=(0,0,0,1,1,1)$. Likewise $m=(-1,0,0,0,-1,2)$ gives $(7,12,18,24,32,41)$.
## Central-binomial limit
Write $C(x)=\binom{2x}{x}$, $T(x)=C(px)/C(x)$. Through $p^2$ the computed lower hulls of $\log T$ and $T$ for all four primes are
$(3,3),(p,p-1),(p^2,p^2-2)$ and $(0,0),(p^2,p^2-p-1)$ respectively.
At 5 the square of the degree-5 log term divided by $2!$ gives order 8 at degree 10, first surviving as the leading allowed degree at $K=9$. Degree 9 has order 9 in $T$.
For $m=0,n=1$, $S_r=-C(5^r)=-C_\infty G(5^r)$ with $\log G=-\sum_{i\ge0}\log T(5^i x)$ and $C_\infty\equiv2\pmod5$.
Degree $d>K$ contributes order $\sum_{j=3}^K j+d(r-K+1)+v_5(G_d)$. The exponential gives $v_5(G_d)\ge d-v_5(d!)\ge3d/4$ by the set-partition bound, hence at least 20 for $d\ge26$.
The floor lower bound holds here for $3\le K\le22,r\ge K-1$ by the coefficient minima. Orders at 24 and 25 are 21 and $5\cdot4-v_5(5!)=19$.
Thus degree 25 uniquely wins at $K=23,r=22$ with $(292,2)$ vs naive 297 and floor 293, deficit 5 vs 4. At $K=24,r=23$ it gives $(316,3)$ vs floor 317.
## Trace filters and other weights
Apply $\prod_{t}\prod_{j=1}^K(1-tp^jL+p^{2j+1}L^2)$ to $Z_K$, using traces for $s=3,4,6$ of $(0,-2,0)$ at 5 and $(-4,0,\{ -4,4\})$ at 7.
With $h$ traces, $n=1$, $r=(2h+1)K-2$ through $(2h+1)K$, the maximum loss against $B-hK^2$ is zero for $2\le K<p-1$ and one at $K=p-1$ for each step.
At $m=-1$ the respective $(r,\mathrm{order},\mathrm{base})$ are $(11,35,36),(10,30,31),(10,30,31)$ and $(16,65,66),(16,65,66),(28,113,114)$.
Other weights break the triangular scale. At $K=p-1,r=p-2..p,s=1,2,n=1$, minima over $m=0,\pm1,\pm2$ are $2r$ for $a=-1,-2,-3$, $r$ for $a=2$, and $2r-1$ at 5 or $r$ at 7 for $a=1$.
For $a=-2,m=0$ the sum vanishes by odd symmetry. All grid maxima and minima describe only the tested parameters.
