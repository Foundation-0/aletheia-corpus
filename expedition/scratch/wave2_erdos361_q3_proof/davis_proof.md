# Forbidden subset sums at the integer cutoffs

Write $F(N,t)$ for the maximum size of a set of positive integers at most $N$ with no subset summing to $t$. A subset uses each element at most once. Write $q=q(t)$ for the least positive integer which does not divide $t$. All variables denoting set sizes, targets or endpoints of discrete intervals are integers unless indicated otherwise.

## 1. Exact results

**Theorem 1.** Fix an integer $k\ge2$. Take either convention

- $`N=\lceil t/k\rceil-1`$ (strict), with $b=1$, or
- $`N=\lfloor t/k\rfloor`$ (inclusive), with $b=0$.

For all sufficiently large $t$, if $q\le k$ then

```math
F(N,t)=\lfloor N/q\rfloor+q-2.
```

If $q>k$ then $k$ divides $t$ and

```math
F(N,t)=N-\left\lfloor\frac{t-\binom{k+1}{2}}{k+1}\right\rfloor+k-2+b.
```

For $k=1$ the answer in both conventions is $`\lfloor t/2\rfloor`$, by pairing $x$ with $t-x$, retaining the possible midpoint and excluding $t$. The strict convention is the one in [Erdős and Graham, printed p. 59](https://mathweb.ucsd.edu/~ronspubs/80_11_number_theory.pdf#page=55).

We give a stronger local formula. Put

```math
r=k+1,\qquad z=t-kN,\qquad D=\left\lfloor\frac{t-\binom r2}{r}\right\rfloor,\qquad
T_e=\binom{e+1}{2}\quad(e\ge0).
```

Define the **interval value**

```math
I=N-D+L,\qquad
L=\begin{cases}
k-1+\lfloor(z-1)/k\rfloor & z\le k,
\\ \max\{e\ge0:T_e\lt z+\binom k2\} & z>k .
\end{cases}
```

Whenever $`\gcd(d,t)=1`$, let $U_d$ be the integers of $[1,N]$ congruent to $-t$ modulo $d$. Let $B_d$ be the largest number of final elements of $U_d$ that may be selected so that **every** sum of $d-1$ distinct selected elements exceeds $t$. This is an elementary cutoff. For a selection of size at least $d-1$ it suffices to test its $d-1$ smallest elements. Write $`M_d=\lfloor N/d\rfloor+B_d`$.

**Theorem 2.** For each fixed integer $k\ge2$ there are constants $`\epsilon_k>0`$ and $N_k$ such that for $N\ge N_k$ and $`|t/N-k|<\epsilon_k`$ the following gives $F(N,t)$.

- If $q\le k$, use the first formula in Theorem 1.
- If $q>k$, take the maximum of the following applicable values.

| Value | Condition |
| --- | --- |
| $I$ | Always |
| $`\lfloor N/r\rfloor+r-2`$ | $r$ does not divide $t$ |
| $M_r$ | $`\gcd(r,t)=1`$ |
| $M_{r+1}$ | $`\gcd(r+1,t)=1`$ |

The two theorems give no numerical thresholds. The formula at $q\le k$ follows from [the uniform exact theorem, Theorem 1](https://github.com/1337isnot1337/solved-conjectures/blob/bb85c957b5aed5b8ac713c5df6b057b7c2a65bef/research/erdos-361/PROOF.md) since $t/N$ is bounded and stays above $q-1$ by a fixed positive margin. Our task here is the second case. All integers through $k$ now divide $t$.

It suffices to prove Theorem 2 eventually along **every** sequence with $N$ tending to infinity and $t/N$ tending to $k$. Otherwise one could choose a failure with $N\ge j$ and $`|t/N-k|<1/j`$ for every positive integer $j$. All asymptotic estimates through Section 6 refer to such sequences. Passing to subsequences to analyze a putative sequence of failures is allowed.

## 2. Constructions

The integer $L$ is the maximum of $e-h$ over nonnegative integers $e,h$ satisfying

```math
T_e\lt kh+\binom k2+z. \tag{1}
```

Indeed, writing $\ell=e-h$, this is

```math
k\ell+(e-k)(e-k+1)/2\lt z+k(k-1).
```

For $\ell\le k$ the quadratic term has minimum zero at $e=k$. For $\ell>k$ its minimum occurs at $e=\ell$. This gives exactly the two cases displayed above. The maximizing pair can be chosen with $e,h=o(N)$, since $z=o(N)$.

Take $[1,e]$ together with $[D+1,N-h]$. The smallest $r$ distinct terms of the second interval have sum greater than $t$. At most $k$ terms from there, even with the whole first interval, give at most $`k(N-h)-\binom k2+T_e<t`$. Thus $I$ is attainable.

If $r$ does not divide $t$, write $a$ for its residue in $[1,r-1]$. Take all multiples of $r$ and add $a-1$ numbers of residue $1$ and $r-1-a$ of residue $-1$. Their subset sums omit $a$ modulo $r$.

For either applicable $M_d$, take all multiples of $d$ and the last $B_d$ terms of $U_d$. A sum congruent to $t$ must use at least $d-1$ terms of $U_d$, which already give too large a sum.

In particular the maximum is at least $N/r-o(N)$.

## 3. The three limiting shapes

For a modulus $d$ let $P_d$ be all positive multiples of $d$ up to $N$. Say that two sets are close if their symmetric difference has size $o(N)$.

**Rigidity lemma.** Suppose $A\subseteq[1,N]$ avoids $t$ and $`|A|\ge N/r-o(N)`$, with $q>k$ and $t/N\to k$. Along a subsequence, $A$ is close to one of these sets.

1. The interval $`(t/r,N]`$.
2. $P_r$, with $r$ not dividing $t$.
3. $`P_d\cup (U_d\cap(t/r,N])`$, with $d=r+1$ and $`\gcd(d,t)=1`$.

Here and below one can fix the residues of $t$ modulo any bounded list of moduli along the subsequence.

**Two elementary observations.** If all but $o(N)$ terms of a progression of fixed difference $d$ with endpoints $aN+o(N),bN+o(N)$ are present, $a<b$, then for fixed $j\ge2$ every target of the correct residue whose ratio to $N$ tends to a point of $`(ja,jb)`$ is a sum of $j$ distinct present terms. Choose $j-2$ terms within $o(N)$ of the mean target per term. This is possible since only $o(N)$ positions are missing. For the remaining pair there are linearly many choices of the first summand for which the partner lies in the progression. The holes, previously used terms and equality of the pair discard only $o(N)$ choices. Consequently, a set close to $P_d$ can supply any positive multiple of $d$ with a finite positive limiting ratio to $N$ by taking $j$ large enough. This also holds if we use only the multiples in a larger set containing almost all of $P_d$.

Next we can delete $o(N)$ elements from $A$ leaving $A'$ whose additive semigroup, even allowing repetitions, misses $t$. We recall the midpoint transfer used by [Alon](https://doi.org/10.1016/0022-314X(87)90061-8) and [Matijasevick](https://arxiv.org/abs/2611.17205v1). For fixed large $H$ discard elements below $t/H$ and those which are midpoints of fewer than $2H+1$ unordered pairs of distinct members of $A$. The latter set spans at most $2HN$ three-term progressions. Its size is $o_H(N)$ by the supersaturation form of Roth's theorem. Alternatively, sample each point of this set with fixed probability $p$, delete one point per surviving progression and apply Roth's theorem to get a size bound of $`2Hp^2N+o_{H,p}(N)`$ on the original set, then let $p$ tend to zero. A representation from the retained set uses at most $H$ terms. Whenever a value occurs at least twice, replace **two** of its copies by a pair about it disjoint from all current values. Such a pair is available because pairs about one midpoint are disjoint and there are at most $H$ current values. The sum is unchanged, and the number of distinct entries increases. Only an original retained term can still repeat. Iteration gives the forbidden distinct sum in $A$. Taking $H$ to infinity sufficiently slowly makes both deletions together $o(N)$.

**Tightness of multiple addition.** Let $S$ be the additive monoid generated by $A'$ intersected with $[0,N]$. Thus $0\in S$, and $S$ is closed under addition up to $N$. Put

```math
m=|S|-1,\qquad g=\gcd(S),\qquad B=S/g,\qquad X=\max B.
```

We have $`N/r-o(N)\le m\le X\le N/g`$, so $g\le r$ eventually. If $g=r$, $A'$ is close to $P_r$ and so is $A$. Divisibility of $t$ by $r$ would contradict the first observation. Hence this gives shape 2.

Pass to a subsequence with $g<r$ fixed. Then $g$ divides $t$. Put $y=t/g$. The monoid generated by $B$ misses $y$, and hence misses at least $(y+1)/2$ integers from $[0,y]$ by reflection about $y/2$. Take $J=2r^2$ so $JX\ge y$ eventually. Write $jB$ for the sums of $j$ elements with repetitions, $`0B=\{0\}`$. By [Lev's multiple addition theorem, Theorem 1](https://doi.org/10.1006/jnth.1996.0065), since $B$ has gcd one and endpoints $0,X$,

```math
|jB|-|(j-1)B|\ \ge\ \min\{X,j(m-1)+1\}.
```

This includes $j=1$ by direct count. Writing $u_+=\max(u,0)$ we get

```math
\frac{y+1}{2}
\le JX+1-|JB|
\le\sum_{j=1}^{J}\big(X-j(m-1)-1\big)_+ .
\tag{2}
```

Multiply by $g/N$. The left tends to $k/2$. The right is bounded above by

```math
\sum_{j=1}^{J}(1-jg/r)_++o(1)
\le \sum_{j=1}^{r-1}(1-j/r)+o(1)=k/2+o(1).
```

The second inequality loses a positive constant for $g>1$, already at $j=1$. Thus $g=1$. The first summand likewise forces $X/N\to1$ and $m/N\to1/r$. In particular $A$ is close to $S$. Each increment in (2) exceeds its lower bound by just $o(N)$ since the total slack is $o(N)$. For $j=2$, $X>2m-1$ eventually as $r\ge3$, so

```math
|2S|=3m+b',\qquad 0\le b'=o(N).
```

**From two progressions to three possibilities.** Apply [Jin's small-doubling theorem](https://doi.org/10.1016/j.aim.2007.06.002) to $S$ of size $m+1$. An arithmetic progression of length at most $2m+1+2b'$ cannot contain it. Indeed its difference would have to be one by the gcd and the presence of zero, whereas $X/N\to1$. Thus $S$ lies in two progressions of a common positive difference $d$, of combined length at most $m+1+b'$. The progressions in Jin's conclusion are disjoint. Trim both to the spans of the points of $S$ they contain. Both are used, since one progression is impossible. There are $o(N)$ holes overall. One progression has linearly many points, so $d$ is bounded. Fix $d$ on a subsequence and take limits of the endpoints divided by $N$. Denote the progression containing zero by $J_0$ and the other by $J_1$.

If $d=1$ and $J_0$ contains another point of $S$, its least positive such point is $o(N)$ because of the hole bound. Its multiples up to $N$ belong to $S$. Hence the gap between the two intervals and the uncovered tail are both $o(N)$, impossible for combined length $N/r+o(N)$. Thus $J_0$ is the singleton zero, giving shape 1 from the length and maximum.

Suppose $d>1$. Write $u$ for the residue of $J_1$. It is a unit modulo $d$ by the gcd of $S$. If $J_0$ is a singleton, $J_1$ runs from $aN+o(N)$ to $N+o(N)$ with $a=1-d/r$. Choose $j\in[r,r+d-1]$ with $ju\equiv t\bmod d$. Then

```math
ja\le(r+d-1)(1-d/r)=k-d(d-1)/r\lt k\lt j .
```

The first observation represents $t$ from $S$, impossible since all of $S$ is in the monoid avoiding $t$.

Otherwise the smallest positive point of $S$ in $J_0$ is $x=o(N)$. Its multiples force $J_0$ up to $N-o(N)$, and adding multiples of $x$ to $\min J_1$ forces $J_1$ up to $N-o(N)$ too. Write $\min J_1=aN+o(N)$. The combined length now gives $a=2-d/r$, so $r\le d\le2r$. Choose $j\in[0,d-1]$ with $ju\equiv t\bmod d$. If $ja<k$, use $j$ copies of $\min J_1$ in the monoid and fill the positive remainder by the almost complete progression of multiples of $d$. Thus

```math
k\le ja\le(d-1)(2-d/r)=k-(d-r)(d-r-1)/r\le k.
```

Hence $d=r$ or $d=r+1$, and $j=d-1$ so $u\equiv-t\bmod d$. In the first case $a=1$, giving shape 2. In the second $a=k/r$, giving shape 3. This proves the lemma.

## 4. Exact counting for the interval

We use a restricted-sum observation. Let $x_1<\cdots<x_m\le v$ be positive integers, $m\ge j\ge2$. If

```math
s\ge j(v-m)+T_j,\qquad s-\sum_{i=1}^{j-1}x_i\le v,
\tag{3}
```

then $s$ is the sum of $j$ distinct entries. In fact $x_i\le v-m+i$, so the sum of the first $j$ entries is at most $s$. Fix the first $j-2$ entries. The required pair sum $w$ satisfies

```math
w\ge 2(v-m)+2j-1,\qquad x_{j-1}+x_j\le w,\qquad w-x_{j-1}\le v.
```

In $[x_{j-1},v]$ the distinct pairs with sum $w$ are disjoint, numbering $`\lfloor(w-2x_{j-1}+1)/2\rfloor`$. Avoiding them leaves room for at most $`v+1-\lfloor(w+1)/2\rfloor\le m-j+1`$ entries. There are $m-j+2$ left, proving (3).

Assume shape 1. Use the split points

```math
u=\left\lfloor kN/(2r)\right\rfloor,\qquad
v=\left\lfloor (1+k/r)N/2\right\rfloor .
```

Every member of $E=A\cap[1,u]$ is $o(N)$, uniformly, and the least member above $u$ is $t/r+o(N)$. Indeed if a member had limiting ratio $\beta$ strictly between $0$ and $k/r$, division by $N$ would put the remaining target strictly between $k^2/r$ and $k$. The first observation in Section 3 supplies $k$ distinct terms in the dense upper interval, a contradiction. This excludes all intermediate limit points by subsequence extraction. Closeness also puts each fixed number of the smallest elements above $u$ at $t/r+o(N)$.

There are at most $v-D$ members in $(u,v]$. Otherwise their count $m$ satisfies

```math
r(v-m)+T_r\le r(D-1)+T_r=rD+\binom r2\le t.
```

The second condition of (3) holds as well, since after subtracting the smallest $r-1$ terms the remainder is $t/r+o(N)<v$. This would represent $t$.

Write $h$ for the number of holes of $A$ in $(v,N]$, so $h=o(N)$. Reflect its present terms by $x\mapsto N+1-x$ into $[1,N-v]$. By (3), every $s=o(N)$ with $s\ge kh+T_k$ is a sum of $k$ distinct reflected terms.

We claim the pair $e=|E|,h$ satisfies (1). If it fails then the sum of $E$ is at least $`T_e\ge kh+\binom k2+z`$. Choose a shortest prefix of $E$ in increasing order whose sum $p$ reaches $`kh+\binom k2+z`$, allowing the empty prefix if the threshold is nonpositive. Since the threshold and every term are $o(N)$, $p=o(N)$. Now

```math
s=k(N+1)-t+p=k-z+p\ge kh+T_k.
```

Reflect the representing $k$ entries back. Together with the chosen prefix they sum to $t$, impossible. Thus

```math
|A|\le e+v-D+N-v-h\le I .
```

## 5. Exact counting for the two modular shapes

Here is a common counting device. Suppose $A$ uses only multiples of $d$ and members of $U_d$, where $`\gcd(t,d)=1`$. Suppose also that every sum of $d-1$ distinct chosen members of $U_d$ that is at most $t$ differs from $t$ by at most $N$. Then $|A|\le M_d$.

To see this, let $x_1<\cdots<x_e$ be the chosen members of $U_d$. If $e>B_d$, fix $x_1,\ldots,x_{d-2}$ and choose the last term successively from $x_{d-1}$ through $x_{d-2+e-B_d}$. All $e-B_d$ sums are at most $t$. In fact, the largest of them is bounded term by term by the sum of the $d-1$ smallest members of the last $B_d+1$ terms of $U_d$ (there are at least $B_d-d+2$ selected terms after the variable last term). This latter sum is at most $t$ by maximality. Each difference from $t$ must be a **missing positive multiple** of $d$ in $[1,N]$, as zero or an available multiple would give a representation. Their distinctness proves the bound. If $e\le B_d$ the bound is immediate.

**Shape 2.** Here $q=r$. Call the nonmultiples of $r$ in $A$ exceptions. No list of at most $r-2$ exceptions can have sum congruent to $t$. Its remaining target would be at least $N-o(N)$ and hence representable using distinct multiples of $r$ by Section 3. This and similar uses of that observation follow by taking a convergent subsequence of the normalized remainders if there were infinitely many failures.

If there are at most $r-2$ exceptions we have the bound from the second row of the table. Otherwise take any $r-1$ of them. Their subset sums must hit the target residue. Indeed every nonzero subgroup modulo $r$ contains this residue, since for each proper divisor of $r$ that divisor divides $t$. Starting from zero, adding the option of each successive exception strictly increases the set of residue sums until it hits the target, as invariance under a nonzero translation would already contain its subgroup.

Only the full list can hit the target. In any ordering the partial sums including zero are distinct, since a repeated value would allow a shorter representation. They visit all residues. Swapping two adjacent terms changes at most one partial sum, so it must leave that sum unchanged. All terms therefore have a common residue $u$, a unit since their partial sums exhaust the group. Thus $t\equiv(r-1)u\equiv-u\bmod r$. As the choice of list was arbitrary, all exceptions belong to $U_r$. Any $r-1$ of them summing to at most $t$ must leave a remainder at most $N$, since a larger remainder could be supplied by the dense multiples. The counting device gives $|A|\le M_r$.

**Shape 3.** Here $d=r+1$, and $u=-t\bmod d$ is a unit. Suppose there were an element of another nonzero residue $wu$ where $2\le w\le d-1$. Use it with $j=d-1-w\le r-2$ distinct members of residue $u$ at $t/r+o(N)$, available by closeness. The remaining target is a multiple of $d$ and is at least

```math
t-N-(r-2)t/r-o(N)=(2k/r-1)N-o(N).
```

This has a positive linear margin, so we can complete the sum by the dense multiples, a contradiction. Also every member of residue $u$ is at least $t/r-o(N)$. Otherwise, along a subsequence, take one below $t/r$ by a fixed positive fraction of $N$, then $r-1$ others at $t/r+o(N)$. Again complete by multiples. Thus every sum of $r$ such members that is at most $t$ leaves at most $o(N)$, and the counting device applies.

We have bounded the size of an extremizer in every possible shape. A sequence violating Theorem 2 would, by the constructions and the rigidity lemma, have a subsequence of one of these shapes, contradicting its bound. This proves Theorem 2.

## 6. Evaluation at the original cutoffs

Suppose $q>k$. Thus $t=k(N+b)$, $z=kb$, where $b=1$ or $0$ as in Theorem 1. Now $L=k-2+b$. If $M_r$ applies then $B_r=k-1$ for large $N$, since even the largest $k$ distinct integers up to $N$ sum to less than $t$. Both rows involving $r$ are bounded by $N/r+k-1$. The interval value satisfies

```math
I\ge N/r+k/2-kb/r+k-2+b\ge N/r+k-1.
```

If $M_{r+1}$ applies then $k\ge3$ since otherwise $2$ divides both $t$ and $4$. Put $d=r+1$. If the first term of the selected tail is $x$, then

```math
rx+d\binom r2>t,\qquad
B_d\le(N-x)/d+1.
```

Indeed $B_d\ge r$ for large $N$ since $t/r$ stays a positive fraction of $N$ below $N$. Hence

```math
M_d< (2N-t/r)/d+k/2+1\le N/r+k/2+1\le I .
```

Thus the interval value always suffices, proving Theorem 1.

## 7. A fixed least nondivisor need not give a limit

For $`0<c<1`$ let $`f_c(t)=F(\lfloor ct\rfloor,t)`$. By Theorem 2, in a neighborhood of each $1/k$ with integer $k\ge2$ the limit points of $f_c(t)/t$ form a finite set. Indeed, along each residue class modulo $`\mathop{\mathrm{lcm}}(1,\ldots,k+2)`$ the applicable rows are constant (including the first formula when $q\le k$). With $N=\lfloor ct\rfloor$, the limiting values of those rows after division by $t$ are respectively

```math
\begin{aligned}
&c/q &&(q\le k),
\\ &\min(c-1/r,\ 1/k-1/r) &&(I),
\\ &c/r &&(\text{multiples with }r-2\text{ exceptions}),
\\ &\big(c+\max(0,c-1/(d-1))\big)/d &&(M_d).
\end{aligned}
```

For $I$ use the two cases of $L$ and the fact that the positive square-root contribution is $o(t)$. For $M_d$ the boundary of the admissible tail, when it has at least $d-1$ terms, is fixed to within $O_k(1)$ of $t/(d-1)$ by summing a progression. Equivalently $`B_d=\max(0,N-t/(d-1))/d+O_k(1)`$. This follows also by testing whether the least tail member exceeds $`t/(d-1)-d(d-2)/2`$. Take the maximum over the rows applicable to each residue class. Every class occurs infinitely often.

**Corollary 3.** There is a $\delta>0$ such that for every fixed $`1/3<c<1/3+\delta`$, among targets $t\equiv6\bmod12$ one has

```math
\begin{aligned}
f_c(t)/t&\longrightarrow c/4 &&(5\mid t),
\\ f_c(t)/t&\longrightarrow (2c-1/4)/5 &&(5\nmid t).
\end{aligned}
```

Indeed $q=4$. Take $k=3$ in Theorem 2. The limiting interval value $1/12$ is smaller than $c/4$. The row $M_4$ is unavailable, while $M_5$ is available exactly when $5$ does not divide $t$. Its advantage over $c/4$ is $(3c-1)/20>0$. Both subsequences are infinite, for example $t\equiv30$ and $6$ modulo $60$, respectively.

This gives a negative answer in general to [Matijasevick, Problem 9.1](https://arxiv.org/pdf/2611.17205v1#page=15). Shrinking $\delta$ if necessary, these $c$ satisfy $`4\min(c,1-c)>1`$, so $`4\notin Q(c)`$ as required there. It does not classify convergence for all $c$ and $q$, or prove finiteness of the limit set for arbitrary $c$ in Problem 9.3.


## 8. A sharp bound between consecutive integer ratios

The same method also treats whole intervals on certain arithmetic classes. Here fix $k\ge3$, take $N\to\infty$ and suppose

```math
t/N\to x\in(k-1,k),\qquad q>k,\qquad \rho=\frac{2k-x}{k(k+1)} .
```

**Theorem 4.** We have $`\limsup F(N,t)/N\le\rho`$. Along any such sequence with $`\gcd(k+1,t)>1`$ the inequality is strict. If $`\gcd(k+1,t)=1`$ then eventually

```math
F(N,t)=M_{k+1}.
```

The estimate is thus exact throughout the intervening open interval when the least nondivisor is the prime $k+1$. When $q\le k$ the earlier uniform exact theorem already applies for this $x$.

**Proof.** Suppose on a subsequence that an avoiding set $A$ has at least $`(\rho-o(1))N`$ members. Repeat the transfer and reflection argument of Section 3. Now $`1/(k+1)<\rho<1/k`$, so $g\le k$ and $g$ divides $t$. In (2) we obtain

```math
x/2\le \sum_{j=1}^{J}(1-jg\rho)_+
\le\sum_{j=1}^k(1-j\rho)=x/2 .
```

As before $g=1$, $X/N\to1$, $m/N\to\rho$ and $`|2S|=3m+o(N)`$ with nonnegative surplus. This proves the upper bound and reduces equality to the same two progressions because $2\rho<1$.

We give the changes in their analysis. If $J_0$ contains just zero, $J_1$ has lower endpoint $`(1-d\rho)N+o(N)`$, also when $d=1$. Choose a number of terms $j\in[k,k+d-1]$ giving the required residue. We have

```math
j(1-d\rho)\le (k+d-1)(1-d\rho)\le k(1-\rho)\lt x\lt j.
```

In fact the change in the middle expression when $d$ increases by one is $1-(k+2d)\rho<0$, and the last strict lower-end inequality is equivalent to $x>k-1$. The dense progression would represent $t$. If $d=1$ and $J_0$ contains a positive term, the small-multiple argument of Section 3 again gives an impossibility.

Otherwise $d>1$ and both progressions extend to $N-o(N)$. With $a=2-d\rho$ and $j\in[0,d-1]$ chosen as in Section 3 we must have

```math
x\le ja\le(d-1)(2-d\rho).
```

The last expression has successive difference $2(1-d\rho)$, hence its unique maximum over positive integers occurs at $d=k+1$. That maximum is $x$. Thus $j=d-1$ and $u\equiv-t\bmod d$ is a unit. This proves the strict assertion, since a subsequence approaching the bound with nonunit targets is impossible.

For unit targets the $M_{k+1}$ construction has size $`(\rho+o(1))N`$, and an extremizer must therefore be close along a subsequence to the multiples of $d$ together with the terms of residue $u$ above $t/k$. Apply the shape 3 argument of Section 5 with $k$ terms of residue $u$ required. An element of any other nonzero residue needs at most $k-2$ such partners and leaves at least $`(2x/k-1)N-o(N)`$, a positive linear margin. All terms of residue $u$ are at least $t/k-o(N)$ by the same completion argument. The counting device proves the desired bound $M_{k+1}$. This rules out any sequence of failures and finishes the proof.


## 9. When the linear range constant is sharp

Write $`\theta_q`$ for the infimum in [Matijasevick, Proposition 3.1](https://arxiv.org/pdf/2611.17205v1#page=7). It uses a fixed $s$ with least nondivisor $q$, the target $t=sT$ and the density hypothesis $`|A|\ge N/q+\varepsilon T`$, with $T$ sufficiently large depending on $s,\varepsilon$. The range requirement is $t\ge\theta N$. In particular $q$ need not be the least nondivisor of $t$ here.

**Corollary 5.** The upper bound $\theta_q\le q-1$ is sharp if and only if $q$ or $q+1$ is prime.

The upper bound and the prime cases are prior work. See [Song et al.](https://doi.org/10.5281/zenodo.24368074) and the [Omega inverse-range note](https://github.com/the-omega-institute/trureturing/blob/dev/Library/ArithUnits/matijasevick2026forbiddensubsets.md). For clarity, for $q\ge4$ and a prime $d$ in $`\{q,q+1\}`$ the mixed example uses $`s=\mathop{\mathrm{lcm}}(1,\ldots,q-1)`$, $T$ not divisible by $d$, and the multiples of $d$ together with the class $-t$ above $t/(d-1)$. For fixed ratios $t/N$ just below $q-1$ its limiting density exceeds $1/q$, since $`(d-1)(2-d/q)=q-1`$. This excludes every smaller constant. The cases $q=2,3$ are in the original proposition.

Suppose now that both numbers are composite. Take $k=q-1$ in Theorem 2, so every integer through $k$ divides $t$. The two mixed rows are impossible because each modulus has a prime factor at most $k$. From the formula for $L$, uniformly in the stated neighborhood,

```math
I\le N/q+O_q(\sqrt N).
```

Indeed for $z\ge0$ the term $-z/q$ in $N-D$ is nonpositive and the surplus is $O_q(1+\sqrt z)$. For $z<0$ the net coefficient of $z$ is $1/k-1/q>0$. Thus throughout this neighborhood $F(N,t)\le N/q+o(N)$.

For completeness, the same upper estimate holds on any compact range of ratios above $q-1$ for targets divisible by every integer through $q-1$. Otherwise take a subsequence of avoiding sets exceeding $N/q$ by a positive proportion. The transfer in Section 3 works with any fixed upper bound on $t/N$. Now $g<q$ so $g$ divides $t$. Take $J$ sufficiently large for $JX\ge t/g$. After multiplication by $g/N$, the right side of (2) is at most $`\sum_{j\ge1}(1-j/q)_++o(1)=(q-1)/2+o(1)`$, impossible.

Choose $`0<\gamma<\min(1,\epsilon_k)`$. For $t\ge(q-1-\gamma)N$ the density hypothesis implies $N\ge\varepsilon T$ and $N=O_s(T)$, so the two estimates apply. Discard elements below $\varepsilon T/2$. The remaining size still exceeds $N/q$ by at least $\varepsilon T/2$, hence the remaining set represents $t$. Every such representation uses at most $2s/\varepsilon$ distinct terms, which also meets the summand bound in the original theorem. This proves $`\theta_q\le q-1-\gamma`$. The [companion proof](RANGE.md) determines the smaller constants as well.
