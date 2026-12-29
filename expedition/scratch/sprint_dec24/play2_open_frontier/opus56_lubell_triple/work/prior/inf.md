# The sharp Lubell bound for induced-$(2+1)$-free families

**Question.** This is the strong conjecture, numbered **Conjecture 1.5**, of Yuan Si, [*Lubell Bounds and the Poset Ramsey Number of $(A\subsetneq B)\parallel C$*, arXiv:2612.37543v1, p. 5](https://arxiv.org/pdf/2612.37543v1#page=5) (22 December 2026). The source proves the weaker general upper bound $1+1/(n+2)$ and already establishes the exact values for $n=4,5,6$ in [Appendix A, Lemma A.1](https://arxiv.org/html/2612.37543v1#A1). The unresolved range is $n\ge7$. We give a uniform paper proof of the sharp value for every $n\ge4$, including an equality classification; the small numerical maxima are credited to the source.

Call $\mathcal F\subseteq 2^{[n]}$ legal if neither $\varnothing$ nor $[n]$ belongs to it and there are no three sets $A,B,C$ in it with $A\subsetneq B$ and $C$ incomparable by inclusion with each of $A,B$. Its Lubell value is
\[
\lambda_n(\mathcal F)=\sum_{X\in\mathcal F}\binom n{|X|}^{-1}.
\]

**Theorem.** For each $n\ge4$,
\[
\max_{\mathcal F\text{ legal}}\lambda_n(\mathcal F)
=1+\binom n2^{-1}.
\]

## 1. Antichain blocks

On $\mathcal F$, declare two sets equivalent if equal or incomparable. This is an equivalence relation: the only nontrivial transitivity case would consist of one set incomparable with two distinct comparable sets, which is forbidden. Its classes are antichains. Two different classes are completely comparable in a uniform direction: if $A<B$ for representatives from two classes, every other member $A'$ of the first class must satisfy $A'<B$, because $B<A'$ would make $A<A'$. Likewise $A'<B'$ for every member $B'$ of the second class; the opposite direction would make $B'<B$. Consequently the classes are linearly ordered, and every element of a class is a proper subset of every element of a later class.

For each **nonsingleton** antichain class $\mathcal A$ put
\[
 I=\bigcap\mathcal A,\qquad U=\bigcup\mathcal A,\quad
 a=|I|,\quad b=|U|,\quad m=b-a.
\]
Each class member lies strictly between $I$ and $U$; hence $m\ge2$. The intervals $[a,b]$ belonging to distinct nonsingleton classes have pairwise disjoint interiors: for an earlier and a later class the earlier union is contained in the later intersection. If a singleton class belongs to an earlier or later class position, its size lies at or outside the appropriate interval endpoint. Thus no singleton class has size in the open interior of any nonsingleton interval.

Subtract $I$ from all members of $\mathcal A$ to obtain an antichain on the $m$ elements of $U\setminus I$. The usual LYM inequality on these elements gives
\[
 \sum_{X\in\mathcal A}\binom m{|X|-a}^{-1}\le1.
\]
In particular its contribution to the original Lubell value is at most
\[
 W(a,b)=\max_{1\le j\le m-1}\frac{\binom m j}{\binom n{a+j}}.
\tag{1}
\]

Add all the endpoints $0,n$ and fill gaps between the nonsingleton intervals by unit intervals. This gives a partition of the rank interval $[0,n]$ into consecutive segments of positive integral lengths. The nonsingleton intervals are exactly the segments of length at least two; define $W(a,a+1)=0$ on inserted unit segments. If $r$ is a boundary between consecutive segments with $0<r<n$, allow an extra contribution $w(r)=1/\binom nr$. Every singleton class has its rank at such a boundary, and every such rank has at most one singleton: distinct singleton classes are comparable and therefore have different sizes. In particular, when two intervals meet, allow only **one** boundary charge, regardless of whether its corresponding singleton actually belongs to the family. We have the upper bound
\[
\lambda_n(\mathcal F)
\le\sum_{\text{segments }[a,b]} W(a,b)
 +\sum_{\text{internal boundaries }r}w(r).
\tag{2}
\]

## 2. Bounds for individual segments

A single segment of length $n$ contributes at most $1$ by (1), so assume there are at least two segments. First consider the initial or terminal segment of length $m\ge2$. For the initial segment, $a=0$ and
\[
\frac{\binom mj}{\binom nj}
=\frac mn\frac{m-1}{n-1}\cdots\frac{m-j+1}{n-j+1}\le\frac mn .
\]
The terminal case follows by complementation, replacing $j$ by $m-j$. A unit segment at either endpoint contributes zero.

Assume now that $n\ge5$ and $[a,b]$ is an **intermediate** segment of length $m\ge2$, so that $1\le a\le n-m-1$. We claim the stronger bound
\[
W(a,b)\le \frac{m}{2n}.
\tag{3}
\]
If $m=2$, then $j=1$ is the only candidate; $2\le a+1\le n-2$, so
\[
 \frac{2}{\binom n{a+1}}\le\frac{4}{n(n-1)}\le\frac{1}{n}=\frac{m}{2n}.
\]
For $m\ge3$, hold $j$ fixed. By unimodality of the binomial coefficients, the minimum of $\binom n{a+j}$ over $1\le a\le n-m-1$ occurs at one of the two extreme values of $a$. The latter extreme is converted to the former by replacing $j$ by $m-j$, because $\binom n{n-m-1+j}=\binom n{m+1-j}$. It therefore suffices to bound $\binom mj/\binom n{j+1}$ for $1\le j\le m-1$. As $n-1\ge m+1$,
\[
 \frac{\binom mj}{\binom n{j+1}}
 =\frac{j+1}{n}\frac{\binom mj}{\binom{n-1}j}
 \le\frac{(j+1)(m+1-j)}{n(m+1)}
 \le\frac{m}{2n}.
\]
For the last inequality, if $m=3$ either permissible integer $j$ gives numerator $6=m(m+1)/2$. If $m\ge4$, AM–GM gives
\[
 (j+1)(m+1-j)\le\frac{(m+2)^2}{4}
 \le\frac{m(m+1)}{2},
\]
where the second inequality is equivalent to $m^2-2m-4\ge0$. This proves (3).

For any right boundary $b\in\{1,\dots,n-1\}$, $w(b)\le1/n$. Hence for an intermediate segment of length $m\ge2$,
\[
W(a,b)+w(b)\le m/(2n)+1/n\le m/n.
\tag{4}
\]
For an intermediate unit segment the left side in (4) is just $w(b)\le1/n=m/n$. Thus (4) holds for every intermediate segment.

## 3. Paying for the boundaries

Let the first and last segment lengths be $p$ and $q$. By (4) every intermediate segment pays for itself and the boundary at its right endpoint, within its length divided by $n$. The first and last segments pay for themselves within their respective lengths divided by $n$. The only internal boundary not yet paid for is the one just after the first segment, at rank $p$. This is true also in the case of just two segments.

* If $p\ge2$ and $q\ge2$, then $2\le p\le n-2$, so $w(p)\le1/\binom n2$. Summing the length budgets, which total $n/n=1$, and adding this extra boundary proves the theorem's upper bound.
* If $p=1$, the first segment contributed zero, so its unused $1/n$ budget covers its own right boundary. The bound is at most $1$.
* If $p\ge2$ and $q=1$, the last segment contributed zero, so its unused $1/n$ budget covers the remaining boundary (indeed $w(p)\le1/n$). Again the bound is at most $1$.

This exhausts all partitions for $n\ge5$.

For $n=4$, the source's proved weak inequality already gives the required upper bound $1+1/(4+2)=1+1/\binom42$. Alternatively, the only intermediate segment of length at least two is $[1,3]$ with two unit end segments; its contribution in (2) is at most $2/6+1/4+1/4=5/6$. For all other segment partitions the same argument using (4) for intermediate units works unchanged.

## 4. Attaining the bound

Let $D=\{1,2\}\subset[n]$. Take
\[
\mathcal F_*=\{\{1\},\{2\}\}\ \cup\ \{D\}\ \cup\ \{[n]\setminus\{i\}: i\in[n]\setminus D\}.
\]
The first two members form an antichain, followed by the singleton $D$, followed by an antichain of $n-2$ sets of size $n-1$. All members of an earlier class are proper subsets of all members of a later class, since $n\ge4$; this structure has no forbidden triple. Neither forbidden endpoint occurs. The two antichains contribute $2/n$ and $(n-2)/n$, respectively, and the middle singleton contributes $1/\binom n2$. Thus the upper bound is attained. $\square$

## 5. Equality cases

The same inequalities classify all maximizers, up to permutation of $[n]$ and complementation: they are precisely $\mathcal F_*$. Indeed, any partition yielding the value greater than $1$ must have both endpoint segments of length at least two. If there were an intermediate segment, its right endpoint $b$ would satisfy $2\le b\le n-2$, so $w(b)<1/n$ and (4) would be strict. The separately treated exceptional partition at $n=4$ is also strict. Thus there are just two segments, of lengths $p,q\ge2$ and $p+q=n$. Equality requires $p=2$ or $p=n-2$, precisely the equality cases of $\binom np\ge\binom n2$ on this range. The first segment has $a=0$ and $m=p<n$, so its only maximizing rank in (1) is $j=1$; the analogous terminal rank is $n-1$. Equality of the LYM estimate then requires the first segment to contain every singleton in its $p$-element union $D$, and the last segment to contain every set $[n]\setminus\{i\}$ with $i\notin D$. The middle boundary must be occupied by a singleton class; comparability forces this member to be exactly $D$. Thus these are the displayed family and, for $p=n-2$, its complement after relabelling.

**Status.** Complete written proof of Conjecture 1.5 as formulated in arXiv:2612.37543v1 (the smaller $n$ are outside its stated domain). No Lean verification or independent expert review. No earlier solution was found in the repository, indexed World Research State papers/answers, or targeted searches of public mathematical preprints and problem discussions as checked 2026-12-27; that limited search does not certify priority.
