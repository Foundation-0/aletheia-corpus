# A plateau for progression-free sets around the prime rectangle

Write $\tau_n(N)$ for the minimum size of a subset of $[1,N]$ meeting every length-$n$ arithmetic progression of positive difference. Taking complements gives $r_n(N)=N-\tau_n(N)$.

**Theorem.** There is an absolute $c>0$ such that for all sufficiently large primes $p$, with $m=p(p-1)$ and $E=\lfloor cp/(\log p)^{14}\rfloor$, the following hold.

* For every integer $0\le s\le p$, any transversal of $[1,m+s]$ with at most $p-1+E$ points contains a complete residue class modulo $p$ in that interval.
* For $0\le s\le E+1$,

$$
\tau_p(m+s)=p-1+s,\qquad r_p(m+s)=(p-1)^2.
$$

* For $1\le s\le E$, the number of minimum transversals is $(p-s)p^s+s p^{s-1}$. At $s=0$ the number is $p$.

The same proof gives, for all sufficiently large **integers** $n$,

$$
\tau_n(n^2)\ge n+\Omega\left(\frac{n}{(\log n)^{13}}\right).
$$

The two estimates come from following a selected point through residue classes modulo successive powers of two. Each binary digit either leaves the point in place or moves it to its immediate successor in the current class. On a long run the successor map is injective and the next scale has the same normalised gap. Counting failed paths one digit at a time gives a densely occupied arithmetic progression. The square has room to test every possible gap directly. On the shorter rectangle one gap survives, and divisibility then forces the entire column.

## Dependencies and scope

[Maran, Reddy, Sharma and Tripathi](https://web.iitd.ac.in/~atripath/publications/mixed_van_der_Waerden.pdf) give the mixed van der Waerden lower bound and the prime cases with $p$ and $p+1$ colours. [Donahue](https://github.com/0thernes/erdos142-mrst-all-prime/blob/bc1decf57c303804575d6f3299f13d32f3135555/paper/main.tex) treats the $p+2$ case, including complete-class rigidity for $p\ge29$, $s\le3$ and budget $p+1$, and counts through $s=2$. The elementary criterion below adapts his singleton blocks and divisor obstruction. It sacrifices the small prime cutoff to allow variable excess.

For the asymptotic bounds we use the local affine rigidity of [Korsky, Lemmas 2.1 and 2.2, version 2](https://arxiv.org/pdf/2606.01780v2). His Theorem 1.1 gives $\tau_n(n^2)\ge n+n^{1-\varepsilon}$ for each fixed $\varepsilon>0$ and sufficiently large $n$. We give the dyadic path argument in full. The resulting inverse power of a logarithm still leaves open his proposed asymptotic $\tau_n(n^2)\sim 2n$. Here the progression length grows with the interval. [Erdős problem 142](https://www.erdosproblems.com/142) asks for an asymptotic formula at fixed progression length.

## A finite test for the prime rectangle

Let $p$ be prime, $0\le E\le p-2$ an integer, $L=\lfloor(p-1)/(E+1)\rfloor$, $w=L-1$ and $\Lambda(t)=\operatorname{lcm}(1,\ldots,t)$. The three prime conclusions hold whenever

$$
w>E,\qquad (w-E)^2>4(p-1),\qquad
\Lambda(L)\ge p^{2(E+1)}.
$$

Examples are $(p,E,L)=(173,3,43)$ and $(1009,7,126)$. This criterion is independent of all asymptotic inputs.

**Proof.** Suppose $H$ meets every $p$-term progression on $[1,m+s]$ and $|H|\le p-1+E$. The first $p-1$ ordinary blocks of $p$ consecutive integers each require one hit. At most $E$ blocks have more, so the remaining blocks include a run of at least $\lceil(p-1-E)/(E+1)\rceil=L$ consecutive singletons.

Write their selected sites as $x_i=(a+i)p+r_i$, $1\le r_i\le p$, $0\le i<L$. The offsets are nonincreasing because a gap exceeding $p$ leaves $p$ consecutive sites unhit. Every $d$ consecutive blocks of the run, $1\le d\le L$, contain one hit of each residue modulo $d$. Indeed, the $dp$ sites split into $d$ disjoint progressions of length $p$ and step $d$, each of which needs a hit. Sliding this window by one block gives $x_i\equiv x_{i+d}\pmod d$. Consequently

$$
j-i\mid r_i-r_j,\qquad
j-i\mid \delta_i-\delta_j,\qquad \delta_i=r_i-r_{i+1}
$$

wherever the indicated terms exist and $i<j$.

If $r_i=r_{i+1}$ and the offsets are nonconstant, put $V=r_0-r_{L-1}>0$. When the repeated value equals either endpoint, monotonicity gives a repeated pair there. Both $L-1$ and $L-2$ then divide $V$, so $V\ge (L-1)(L-2)$. Otherwise $r_0-r_i$ is divisible by $i$ and $i+1$, and $r_{i+1}-r_{L-1}$ by $L-2-i$ and $L-1-i$. The coprimality of consecutive integers gives

$$
V\ge i(i+1)+(L-2-i)(L-1-i)\ge L(L-2)/2.
$$

Both alternatives contradict $V\le p-1$ since $w^2>4(p-1)$.

Suppose instead all drops are positive. Fix $j$ minimising $\delta_j$ and set $g=p-\delta_j$. We have $g>1$ since $w\ge2$ and $w\delta_j\le p-1$. If $g\le L$, two neighbours at distance $g$ collide modulo $g$ in a window of $g$ run blocks containing both. Thus $L<g\le p-1$. Enclose the run in $g$ consecutive ordinary blocks among the first $p-1$. They contain at most $g+E$ hits by the other ordinary blocks and must hit all $g$ residues. Each adjacent gap equal to $g$ repeats a previously hit residue at a different right endpoint, so there are at most $E$ minimal drops. Each other drop exceeds the minimum by at least $|i-j|$. At most two indices realise each positive distance, giving

$$
p-1\ge\sum_i\delta_i\ge(w-E)^2/4,
$$

again a contradiction. Hence all offsets coincide, say with $u$.

If a site of class $u$ is missing, choose the first such site $z$ in a direction from the run where one exists. Use the blocks from the far end of the run through the block of $z$, allowing the last partial block at the top. At most $E+1$ hits there are off the class, because all ordinary blocks except possibly the block of $z$ in this segment already have a class hit, and all other ordinary blocks still require one hit each. For each $1\le d\le L$ take the $p$-term progression starting at $z$ of step $d$ towards the run. It fits since there are at least $Lp$ sites in that direction. As $d<p$ and $p$ is prime, its sole site in class $u$ is $z$. Thus $d$ divides some distance from $z$ to an off-class hit in this segment. Their product is a multiple of $\Lambda(L)$ and is strictly less than $p^{2(E+1)}$, which is impossible. This proves rigidity.

## Consequences of rigidity

For $0\le s\le p-1$ a progression in $[1,m+s]$ has step at most $p$. A complete column modulo $p$ hits every step smaller than $p$. The progressions of step $p$ are exactly the $s$ columns of size $p$. A transversal containing a complete column must therefore have at least $p-1+s$ points, attained by selecting that column and one point from every other column of size $p$. For $s\le E+1$, any smaller transversal would be within the rigidity budget. For $s\le E$, equality itself lies within budget and there is room for only one complete column since $p-1+E<2(p-1)$. The $p-s$ short columns give $p^s$ choices each and each tall column gives $p^{s-1}$ choices when $s>0$. This proves the count including the separate case $s=0$.

In the notation of Maran et al., the mixed threshold is the first $N$ with $\tau_p(N)\ge r$ since the other $r-1$ colours can each be used at most once. Hence $w_2(p;r)=(p-1)^2+r$ for $p\le r\le p+E$.

## Dyadic paths

Work on $n(n-1)\le N\le n^2$ with $H$ a transversal for length $n$ and $|H|\le n-1+E$. Fix $d\ge1$. Within each residue class modulo $d$, list the sites in increasing order, partitioning them into blocks of $n$ and a terminal remainder. In the coordinate along this list, a run is a maximal string of consecutive full blocks with one hit each.

There are more than $n-1-d$ full blocks in total, since the remainders occupy fewer than $nd$ sites. Reserving one hit per full block leaves at most $E+d$ hits. Thus at most $E+d$ blocks are nonsingletons, at most $2(E+d)$ hits lie in those blocks or the remainders, and there are at most $E+2d$ runs.

For sufficiently large $n$ choose $Q\ge4$ so every run of length at least $Q$ is affine in the list coordinate. Korsky's Lemma 2.2 permits $Q=\lceil C K^{12}\rceil$ with $K=\lceil\log_2 n\rceil$ and an absolute $C\ge1$. To check applicability on these shorter intervals, append every site in $[N+1,n^2]$ to $H$. This meets all length-$n$ progressions in the square. Earlier full blocks are unchanged and a run can only extend. The local proof of Lemma 2.2 uses only offsets in $[0,n-1]$, the gap bound and the complete residue property within a run. Both latter properties follow in the list coordinate by the window argument above, with actual progression differences $d$ and $qd$ for a window of $q$ blocks. In particular the step in original sites on a long run is $de$ where $1\le e\le n$ and $e$ is odd by the two-block window.

Call a hit usable at level $d$ if it belongs to a run of length at least $Q$ and has at least three successors left in that run. The number excluded is at most

$$
2(E+d)+(Q-1)(E+2d)\le3Q(E+d).
$$

Indeed a short run loses at most $Q-1$ points and a long run loses its last three.

Take $M=2^J\le n-1$ with $J\ge1$. Fix an integer $0\le k<M$. Starting at a hit $x$, process the bits of $k$ from low to high. At level $d=2^j$, require that the current hit be usable. Stay there for bit zero, and for bit one take the next hit in the run. For each fixed bit this is a partial injection on $H$. The successor is taken within disjoint runs.

If the current gap is $de$ and the output of this bit is $y$, the next two hits in the same list after $y$ are $y+de,y+2de$. Thus the next hit in the class of $y$ modulo $2d$ is exactly $y+2de$, because $e$ is odd. If $y$ passes the next usability test, its new normalised gap must again be $e$. In particular every successful path from $x$ ends at $x+ke(x)$, with $e(x)$ determined by the starting run alone.

Every prefix of the path is injective on the starts still under consideration. For each fixed $k$, the number of failed starts is therefore at most

$$
D=3Q\sum_{j=0}^{J-1}(E+2^j)=3Q(JE+M-1).
$$

Averaging the number of failures over $|H|\ge n-1$ starting points gives a single start with at least $M-h$ distinct hits of the form $x+ke$, where

$$
h=\max\left(1,\left\lfloor\frac{MD}{n-1}\right\rfloor\right).
$$

We use this only when $M-h>E+2$.

### The surviving gap

Suppose $ne\le N$. Enclose the successful hits in an interval of $ne$ sites within $[1,N]$, possible because their span is at most $(M-1)e$. All $e$ residues modulo $e$ must be hit there, each containing an entire length-$n$ progression. At least $M-h$ hits lie in one residue. The two exterior intervals contain at least $n-2-e$ disjoint ordinary blocks in total by rounding their lengths down separately. This forces

$$
|H|\ge(M-h)+(e-1)+(n-2-e)>n-1+E.
$$

On the square this covers every $e$. On the prime rectangle only $e=n=p$ remains.

For $e=p$ enclose the successful hits in an interval of $pM$ sites. Of its $M$ positions in their common class, at most $h$ are missing. If the class is incomplete globally, pick a missing position $z$ within the interval if possible. Otherwise extend the interval on one side to the first missing position $z$ on that side. Write $b$ for the number of class positions in the resulting interval. Its length is at most $pb$ since each added class position costs at most $p$ sites. At least $b-h$ class positions are hit since $h\ge1$. There are at least $p-2-b$ ordinary blocks outside, giving at most $E+h+1$ off-class hits inside.

For each $1\le d\le M$, the interval contains at least $pd$ sites, hence at least $p$ in the residue of $z$ modulo $d$. Take $p$ consecutive sites of this residue including $z$. Once more the only term in the chosen column modulo $p$ is $z$. The product of distances from $z$ to the off-class hits therefore gives a contradiction whenever

$$
\Lambda(M)\ge p^{2(E+h+1)}.
$$

### Parameters

Set $T=1$ on the square and $T=K$ for the prime rigidity assertion. Choose

$$
E\le\frac{n-1}{65536 Q K T},\qquad
M=\text{largest power of two at most }\frac{n-1}{256 Q T}.
$$

For sufficiently large $n$, $M\ge64T$ and $J\le K$. Then $E/M<1/(128T)$ and

$$
\frac{D}{n-1}\le \frac{3}{T}\left(\frac1{65536}+\frac1{256}\right)<\frac1{64T}.
$$

Hence $h\le M/(64T)$ and $M-h>E+2$. When $T=K$ we also have $2(E+h+1)K\le M-1$, giving the required divisor inequality by $\Lambda(M)\ge2^{M-1}$.

For completeness, take nonnegative $a,b$ as equal as possible with $a+b=M-1$. Multiplying the integral of $x^a(1-x)^b$ from zero to one by $\Lambda(M)$ gives a positive integer by expansion. Integration by parts evaluates the integral as $1/(M\binom{M-1}{a})$. The largest binomial coefficient in that row is at least the row average, proving the bound.

Taking the integer part of the displayed budget proves both asymptotic estimates. The size threshold in these estimates depends on the affine rigidity lemma. The finite test above has no unknown constants.
