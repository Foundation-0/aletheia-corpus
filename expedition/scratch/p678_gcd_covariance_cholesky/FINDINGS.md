# P678 · Complete-period GCD covariance
For the TruncatedSieveFlux kernel, take indices $2\le i,d\le N$, $S=\mathrm{diag}(i)$ and $L_{id}=[d\mid i]$.
Möbius inversion gives $J_s(d)=\sum_{e\mid d}\mu(d/e)e^s=d^s\prod_{p\mid d}(1-p^{-s})$ by squarefree expansion.
For $s=1,2,3$, summing over common divisors recovers $\gcd(i,j)^s$. Removing $J_s(1)=1$ gives $LD_sL^\top$ with $D_s=\mathrm{diag}(J_s(d))$.
Write $D=D_2$. The factor $p^{2a-2}(p^2-1)$ for each exact prime power $p^a$ gives $J_2(d)\ge3$ for $d>1$.
$L$ is unit lower triangular. Its inverse $M_{di}=[i\mid d]\mu(d/i)$ survives truncation since $i\mid e\mid d$ implies $e\ge i\ge2$ and the interval sum is $[d=i]$.
Thus $G=LDL^\top$, $K=S^{-1}GS^{-1}/12$ are positive definite and $\det G=\prod_{d=2}^N J_2(d)$, $\det K=\det G/(12^{N-1}(N!)^2)$.
$P=K^{-1}=12SM^\top D^{-1}MS$ has $P_{ab}=12ab\sum_{a\mid m,\,b\mid m,\,m\le N}\mu(m/a)\mu(m/b)/J_2(m)$.
Restoring index 1 appends a zero mode. Rank is $N-1$, kernel $\langle e_1\rangle$. Padding $P$ with zeros gives the Moore–Penrose inverse only.

## Sharp coordinate bound
For rational sieve weights let $y_d=\sum_{d\mid i}x_i/i$. Then $12x^\top Kx=\sum J_2(d)y_d^2$ and $x_r/r=\sum M_{dr}y_d$.
Weighted Cauchy–Schwarz yields $(x^\top Kx)P_{rr}\ge x_r^2$. At $x_r=1$ the unique minimizer is $Pe_r/P_{rr}$.
The minimum $m_N(r)=1/(12r^2\sum_{k\le N/r}\mu(k)^2/J_2(kr))$ bounds P678 Möbius variance for every included squarefree $r>1$ by sign symmetry.
It drops precisely at $N=kr$ with squarefree $k$ after initialization. The product $\prod_{j=2}^d(1-j^{-2})=(d+1)/(2d)$ gives $J_2(d)>d^2/2$.
The omitted sum after $h=\lfloor N/r\rfloor$ lies in $(0,2/(r^2h))$ by telescoping. Hence $m_N(r)>m_\infty(r)>1/48$ using $\sum k^{-2}<2$.
For squarefree $k$, each $p\mid k$ multiplies $J_2(r)$ by $p^2$ if $p\mid r$, else $p^2-1$. Thus $m_\infty(r)=1/(12\zeta(2)\prod_{p\mid r}(1+p^{-2}))$.
There is no uniform eigenvalue floor. Take $x_{2d}=\mu(d)$ for divisors of the product of the first $t$ odd primes, zero elsewhere, with $N$ twice that product.
Dropping the subtracted square bounds the Rayleigh quotient by $\prod_p(1-1/p)/12$ over those primes (each binary factor has diagonal 1 and off-diagonal $1/p$).
This tends to zero since the reciprocal product dominates the odd harmonic sum through the last prime.

## Subtracting c
On the full block $c>1$ immediately fails at index 1. On the truncated block $M\mathbf1=-\mu$, so $T=\mathbf1^\top G^{-1}\mathbf1=\sum_{d=2}^N\mu(d)^2/J_2(d)$.
For $G_c=G-(c-1)\mathbf1\mathbf1^\top$, the determinant ratio is $1-(c-1)T$. Cauchy–Schwarz in $G$ gives positivity below $c_*=1+1/T$.
At equality $G^{-1}\mathbf1$ spans the kernel and above it gives negative energy. For $N=2..12$ the thresholds in order are
$4,35/11,35/11,3,37/13,25/9,25/9,25/9,227/83,1141/421,1141/421$.
The same Euler product at $r=1$ gives $T\uparrow\zeta(2)-1<1$. Thus even $c=2$ always survives truncation.

Python checks all blocks through 20, Jordan products and selected Schur tails through 4096. Lean proves generic integer atom positivity and signed Cauchy–Schwarz, checks incidence and Gram at 10, both determinants through 6, a dual column at 6 and a negative witness at 3. The limiting arguments are analytic.
