# Seven summands reduce to five in Erdős #866

**Partial result on an open problem.** [Issue #1364](https://github.com/1337isnot1337/solved-conjectures/issues/1364) · [Problem statement](https://www.erdosproblems.com/866) · [Sources and scope](sources.md)

For seven distinct integer summands, all sufficiently large extremal sets contain even numbers from only one class modulo four. This still holds within $N^\theta$ elements of maximum size for any fixed $0\lt\theta\lt1/48$. At the maximum, only a bounded number of odd numbers can be absent. The proof reduces the problem to five pairwise averages. The sharp growth order is unknown.

[Integer stability proof](rigidity.md) · [Verification and scope](REVIEW.md) · [Finite checks](verify.py). Written proof, no Lean formalization.

## Definitions and results

Let $D$ be either the integers or the positive integers. Write $T_k(N)$ for the least $t$ such that every subset of $[1,2N]$ of size at least $N+t$ contains every pairwise sum of some $k$ distinct members of $D$. The summands need not belong to the subset. The same choice of $D$ is used throughout. These thresholds are respectively van Doorn's $g_k$ and $h_k$.

Write $F_s(n)$ for the largest size of a set $B$ in $[1,n]$ for which there are no distinct $x_1,\ldots,x_s$ in $D$ satisfying

```math
x_i+x_j\in 2\cdot B \quad (i\lt j),\qquad
2\cdot B=\{2b:b\in B\}.
```

Thus $B$ forbids a set with all its pairwise averages in $B$. The dilation in this definition matters.

[Koch, Theorems 2 and 3](https://doi.org/10.5281/zenodo.24543678) already gives the comparison up to a factor of two for integer summands, the integer upper exponent $7/8$ at seven, and the lower exponent $2/3$. See the [source comparison](sources.md) for precise scope and credit.

**Reduction.** For either choice of $D$, with $n=\lceil N/2\rceil$,

```math
 F_5(n)+1 \le T_7(N) \le F_5(n)+O(\log(2N)).
```

In particular the best excess over half is attained, up to an additive logarithm, by taking every odd number and a single class of even numbers modulo four. The reduction preserves any leading constant at a power scale, with the indicated change of argument. For integer summands, the [rigidity argument](rigidity.md) improves the error to $O(1)$ and rules out any even element in the other residue class for large $N$. The argument below also gives the general comparison

```math
 F_s(\lceil N/2\rceil)+1 \le T_{s+2}(N) \le F_s(N)+O_s(1)
 \qquad (s\ge4).
```

## 1. The construction and the extension by two summands

For the lower bound take an extremal $B$ on $[1,\lceil N/2\rceil]$ and set

```math
 A=\{1,3,\ldots,2N-1\}\cup\{4b-2:b\in B\}.
```

Among three even summands two would agree modulo four, giving a sum divisible by four. Hence at least $s$ of any $s+2$ summands would be odd. Writing them as $2x_i-1$ gives $x_i+x_j\in 2\cdot B$, a contradiction. Positivity is preserved when required.

Conversely suppose $A$ has no such $s+2$ summands. Set

```math
 E=\{e:2e\in A\},\qquad
 M=\{1,3,\ldots,2N-1\}\setminus A,\qquad m=|M|.
```

Then $|A|-N=|E|-m$. Let $L=8s(m+1)$ and put $E^\circ=E\cap[L+1,N-L]$. The set $E^\circ$ has no $s$ distinct summands with all pairwise sums in $2\cdot E^\circ$. Indeed, suppose $b_1\lt\cdots\lt b_s$ are such summands. They have the same parity. Put

```math
 d=(b_2+b_{s-1})/2\in E^\circ.
```

The two indices are different since $s\ge4$. As $b_2\le d\le b_{s-1}$, for every $i$ we have

```math
 2L+2\le b_1+b_2\le b_i+d\le b_{s-1}+b_s\le 2N-2L.
```

Adjoin $d-u,d+u$ for $1\le u\le L$, choosing the parity of $u$ to give the two new summands parity opposite to that of the old ones. Both are positive, distinct and have sum $2d\in A$. The cross sums are odd and in range. At most $2sm$ of the $L/2$ possible choices are excluded by $M$. This proves the assertion.

We will use a cube estimate to bound the discarded endpoints. A cube of dimension $j$ in $S$ consists of the numbers

```math
 c+\sum_{i\in I}v_i,\qquad I\subseteq[1,j],
```

all in $S$, with distinct positive integral directions $v_i$. The subset sums need not all be different. A cube of dimension $k-1$ in $E$ would supply the $k=s+2$ distinct positive summands $c,c+2v_1,\ldots,c+2v_{k-1}$. Hence $E$ contains no such cube.

**Interval estimate.** A subset of an interval of $H$ consecutive integers containing no $j$-cube with all directions outside a fixed finite forbidden set $P$ has size

```math
 O_{j,|P|}\big(H^{1-2^{1-j}}\big).
```

For $j=1$ subtract the least element from all the others. For larger $j$, among $r$ elements there are at least $\binom r2-|P|r$ pairs with permitted positive difference. For a fixed permitted difference $v$ the lower endpoints have no $(j-1)$-cube avoiding $`P\cup\{v\}`$, since adjoining $v$ would complete a cube. Sum the inductive bound over at most $H$ differences and solve the quadratic inequality.

Applying this separately to the two end intervals gives

```math
 |E\setminus E^\circ|\ll_k (m+1)^{1-2^{2-k}}.
```

Consequently $|A|-N\le F_s(N)+O_s(1)$, since subtracting $m$ absorbs any fixed multiple of this sublinear power up to a constant. This proves the general comparison. In particular $T_7(N)\ll N^{7/8}$ by the interval estimate with $j=4$.

## 2. Counting sums into sets without cubes

The second step controls how many sums the missing odds can obstruct. For finite integer sets define

```math
 I(S;X,Y)=\#\{(x,y)\in X\times Y:x+y\in S\}.
```

If $S$ contains no $j$-cube avoiding $P$ as above, then

```math
 I(S;X,Y)\ll_{j,|P|} \sqrt{|S||X|}\,|Y|^{1-2^{-j}}. \tag{1}
```

For $j=1$ use $|S|\le 1+|P|$ and $I\le |S|\min(|X|,|Y|)$. For the induction write $U_h=U\cap(U-h)$ for any set $U$. Cauchy–Schwarz in $y$, expanding the square and grouping the two choices of $x$ by their difference $h$, gives

```math
 I^2\le |Y|\sum_{h\in\mathbb Z} I(S_h;X_h,Y).
```

For $h=0$ or $|h|\in P$ each term is at most $I$. For every other $h$, the set $S_h$ contains no $(j-1)$-cube avoiding $`P\cup\{|h|\}`$. A cube there and its translate by $h$ would make the forbidden $j$-cube, starting from the lower copy. Apply induction and use

```math
 \sum_h\sqrt{|S_h||X_h|}\le
 \sqrt{\sum_h|S_h|\sum_h|X_h|}=|S||X|.
```

We obtain $I^2\ll |Y|I+|S||X||Y|^{2-2^{1-j}}$. If the first term dominates, combine $I\ll |Y|$ with $I\le |S||X|$. Otherwise take square roots. This proves (1).

## 3. Forcing one parity to be sparse

Now take $s=5$. Split $E$ into its two parity classes $E_a$, with $`a\in\{0,1\}`$. We show that either

```math
 |E|\ll \sqrt{N}
 \quad\text{or}\quad
 \min_a |E_a|\le m/2+O(\log(2N)). \tag{2}
```

Use intervals $J=[p,q]$ partitioning $[1,N]$ such that

```math
 J^*=[2p-q,2q-p]\subseteq[1,N].
```

There are $O(\log(2N))$ intervals, their enlargements have bounded overlap and $\sum_J\sqrt{|J|}\ll\sqrt{N}$. For clarity, on the left half $[1,\lceil N/2\rceil]$ take the dyadic blocks $[2^i,2^{i+1}-1]$ truncated to this half, splitting each at $2^i+\lfloor 2^i/2\rfloor$ into the terms before and from this point. Omit empty intervals. Reflect the same partition of $[1,\lfloor N/2\rfloor]$ by $x\mapsto N+1-x$ for the right half. The width $q-p$ is at most $p/2$ on the left, so the enlargements there lie between $2^{i-1}$ and $3\cdot2^i$ and stay in $[1,N]$. The reflected statement handles the right. The square-root sum is a geometric series.

**A quartet from one class.** If the larger class $E_a$ has size greater than a sufficiently large constant times $\sqrt N$, some $E_a\cap J$ has more than $C\sqrt{|J|}$ elements, for an absolute $C$ as large as needed. Three different unordered pairs of distinct elements have the same sum $P_0$, since there are at most $2|J|$ possible sums. Such pairs are automatically disjoint. Write them as $e_i,P_0-e_i$ for $i=1,2,3$. Set

```math
 b_1=e_1+e_2+e_3-P_0,\qquad b_{i+1}=2e_i-b_1\quad(1\le i\le3).
```

Their six pairwise sums are precisely twice the six entries. These four integers are distinct, since all six sums are distinct. Each is a sum of two entries minus a third, by the three pairwise sums involving any triple. Thus each lies in $`J^*`$ and has parity $a$.

**A triple from the other class.** Fix the quartet. For any interval $K$ of the partition, set $S=E_{1-a}\cap K$ and $r=|S|$. Any ordered triple of distinct $u,v,w\in S$ produces three distinct integers

```math
 u+v-w,\qquad u+w-v,\qquad v+w-u
```

in $`K^*`$ of parity $1-a$. Their three internal sums are in $A$. Each cross sum with the quartet is odd and in $[1,2N]$, so at least one must lie in $M$. Define

```math
 M_{i,K}=M\cap(b_i+K^*),\qquad m_K=\sum_{i=1}^4 |M_{i,K}|.
```

For fixed $w$ the number of pairs $u,v$ with $b_i+u+v-w\in M$ is at most

```math
 I(S;M_{i,K}-b_i+w,-S)
 \ll |M_{i,K}|^{1/2}r^{3/2-1/64},
```

by (1) with $j=6$ and $P$ empty. Indeed, the pair gives the representation $u=(b_i+u+v-w)-b_i+w-v$. Summing over $w$, the three possible minus signs and the four members of the quartet yields

```math
 r(r-1)(r-2)\ll m_K^{1/2}r^{5/2-1/64}.
```

For $r\ge3$ this gives $r\ll m_K^{32/33}$. For any fixed $\eta>0$ it follows in all cases that $r\le\eta m_K+O_\eta(1)$. The bounded overlap of the enlarged intervals gives $\sum_K m_K\le C_0m$ with an absolute constant $C_0$. Taking $\eta=1/(2C_0)$ proves (2).

## 4. Compression and conclusion

In the second case of (2) let $E_a$ be the larger class. The set

```math
 B=\{(e+a)/2:e\in E_a\cap E^\circ\}
```

lies in $[1,\lceil N/2\rceil]$ and has size at most $F_5(\lceil N/2\rceil)$. Otherwise five summands $x_i$ for $2\cdot B$ would give five summands $2x_i-a$ for $2\cdot E^\circ$, which Section 1 excludes. Positive inputs still give positive outputs. Therefore

```math
 |A|-N \le F_5(\lceil N/2\rceil)+O((m+1)^{31/32})-m/2+O(\log(2N)).
```

The middle two terms are bounded above by an absolute constant. For the first case of (2), use [Koch, Theorem 3](https://doi.org/10.5281/zenodo.24543678), or the [later cubic-field construction of mnn31](https://github.com/google-deepmind/formal-conjectures/pull/9000) giving $T_7(N)\gg N^{2/3}$ for both choices of $D$. An extremal $A$ has $|A|-N=T_7(N)-1$, so for large $N$ it cannot be in the first case. Increasing the constant handles smaller $N$.

This finishes the reduction. The proof also shows that an extremal $A$ misses only $O(\log(2N))$ odd numbers and contains only $O(\log(2N))$ even numbers in the minority residue class modulo four. Indeed, the lower bound and the last inequality force $m/2\le O((m+1)^{31/32})+O(\log(2N))$, and then (2) applies.
