# Why the two finite checks work

18 December 2026 · The two PRs treat finite questions. The counts and the matching argument below are reproducible. I found no basis for claiming first discovery or a sharp five-dimensional maximum.

## L0 · Which progression is being excluded?

A nonzero step in a group of exponent four can have order two. The smallest counterexample is $S=\{0,2\}$ in dimension one with $(a,d)=(0,2)$. It has just one nonempty fiber. The test for distinct parity classes accepts it, while a ban on all nonzero steps rejects $(0,2,0,2)$. No singleton can have two different terms. The independent check finds six failed equivalences over all 16 subsets, and zero with $2d\ne0$. The Lean predicate already tests all six inequalities.

[Elsholtz and Pach, Lemma 5.2 and Theorem 3.5](https://arxiv.org/pdf/1903.08266) give the fiber criterion and the dimension-four value 128. The contribution here uses the existing compatibility bound on selected fibers. [Karam’s preprint](https://arxiv.org/abs/2612.27199) reports asymptotic exponential decay, a separate question.

## L1 · Why can a rank estimate about hyperplanes control arbitrary fibers?

Write $N=2^n$, $L=\max\{j\le n+1:j\text{ odd}\}$, $B_p=\mathbb F_2^n\setminus(D(F_p)\cup\{0\})$. If the prescription $v_p(b)=1$ on $B_p$ is inconsistent, some odd subset sums to zero. Otherwise it respects all linear relations. The shortest odd dependence contains no shorter dependence of either parity, since one could delete an even one. Its length $\ell$ is at most $L$ and its partial sums form a simple cycle. Every translate meets the fiber in at most $(\ell-1)/2$ points, each fiber point being counted $\ell$ times. Thus $\lvert F_p\rvert\le N(L-1)/(2L)$.

Above this threshold choose a separating form, arbitrary nonzero if $B_p$ is empty. For each pair of such fibers one misses the parity difference, so their forms satisfy the rank theorem. At most $\min(N,(n+1)^2)$ fibers can exceed the threshold. At most one exceeds $N/2$, as it would realize all differences. Summing yields
\[
\frac{|S|}{4^n}\le\frac12-\frac1{2L}+\frac{\min(N,(n+1)^2)}{2LN}+\frac1{2N}.
\]
This gives $33/64,55/112,839/1792$ in dimensions five through seven. At five the rank term cancels the cycle saving, giving 528, even weaker than the 512 from slicing by dimension four. Testing seven catches the mistake of taking $L=n+1$ indiscriminately.

## L2 · Why does the fifth coordinate still allow a small search?

A missing triangle restricts each coset of its span to one point, and a five-circuit gives the Clebsch bound of five per sixteen. The two resulting caps in dimension five are 8 and 10. At size 11 a fiber therefore has a normal. Call those indices heavy.

In dimension four impose $v_q(q)=1$. Compatibility forbids $v_p(q)=v_q(p)=1$. Any twelve distinct nonzero indices omit a triple, dependent or independent, hence the two searches in the patch. Both fail. An independent graph has 120 vertices $(q,v_q)$. A basis of the kernel together with $q$ makes the vertices transitive. Among 76,856 maximal cliques containing one fixed vertex the largest size is 11, attained 616 times.

* If an exceptional fiber exceeds 16, translate it to index zero. The other heavy indices satisfy the imposed condition. Restrict to each of 31 linear hyperplanes. Each nonzero point occurs 15 times, giving at most $\lfloor31\cdot11/15\rfloor=22$ such indices and at most $32+22\cdot16+9\cdot10=474$ points.
* Otherwise the affine hyperplanes $p+\ker v_p$ at heavy indices are distinct. The other heavy indices in each satisfy the imposed condition relative to $p$. Thus each hyperplane contains four or more light indices. At most five light indices would require at least $27\binom43=108$ incidences with light triples, while each triple lies in seven hyperplanes, giving at most $7\binom53=70$. Six or more light indices give $26\cdot16+6\cdot10=476$.

The bound 476 implies density at most $119/256$ in every dimension at least five by slicing into cosets of a fixed five-coordinate subgroup. A sharp value would also require a matching construction. No transfer to integer intervals follows from this slicing.

## L3 · What does the merit-factor lift measure?

With the exact column order from [Sloane’s library](https://neilsloane.com/hadamard/), $E=\sum_{k=1}^{15}C_k^2$ and $\mathrm{MF}=128/E$. The squared coefficient norm of $P^2$ is $256+2E$ by Parseval. This independently recovers the normalized fourth moment $1+E/128$. The $31/15$ gain compares the best rows in two fixed orderings. Any desired row can be obtained by column signs alone. Consequently an optimum over entire equivalence classes would lose the comparison. The multiplicities of unordered row products modulo sign distinguish the five classes independently of their labels.

The unrestricted 65,536 sign words have minimum energy 24 with 32 minimizers and minimum peak sidelobe 2 with 80 minimizers. Rudin–Shapiro gives energy 40 at length 16. The best of the five displayed matrices gives 88. These are degree-15 comparisons of fourth moments. [The current statement of Erdős 1150](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/1150.lean) records the asymptotic question as disproved.

## L4 · Why does a matching solve the weighted problem?

[Wu’s prior result](https://github.com/KenWuqianghao/kenwu-lab/blob/colt-hadamard-boosting-gap-v1/results/colt-hadamard-boosting-gap/NUMBERS.md) gives the Had.16.3 optimum and the Sylvester comparison. Here is a counting derivation for every normalized real order-16 Hadamard matrix. Delete the positive row and restrict to six columns. Let a side mean the columns of either sign in one row. A constant restriction forces peak one. Otherwise let $t,p,b$ count splits of types 1–5, 2–4, 3–3. Orthogonality gives
\[
36+16t+4p=96,\qquad p=15-4t,\qquad b=3t,\qquad 0\le t\le3.
\]
Two different rows agree on each specified pair of signs in exactly four columns, so the $t$ singleton columns are distinct. Give each weight two and the others one. Every side has mass at least two out of $6+t$. For the reverse inequality use each singleton side twice and match the remaining columns to a second copy of themselves along two-element sides. The $6+t$ chosen sides cover each column twice, so one side has mass at most $2/(6+t)$ for any probability weights. The optimum absolute peak is $(2+t)/(6+t)$. The game value is its negative.

**Why the matching exists.** Orient each row so the minority is negative. In the multigraph of two-element sides let $d_i$ be the degree of column $i$, and $s_i$ its singleton indicator. The column equations $H_S^\top H_S\mathbf1=16\mathbf1$ give $d_i=5-t-2s_i$. Delete the singleton columns.

- For $t=0$ the graph is regular of degree five. For $t=3$ the deleted vertices were isolated and the rest are regular of degree two. In either case the bipartite double cover has a perfect matching by counting edges out of each subset.
- For $t=1$ the remaining five vertices have nine edges. Between two of them with multiplicity $m$, the pair rows separate them $8-2m$ times. Since eight separations are required and only three balanced rows remain, $m\le1$. The resulting graph is a complete graph missing one edge, with a spanning cycle.
- For $t=2$ the remaining four vertices have at least five edges and maximum degree three. If no two edges were disjoint, every edge would belong to one star or triangle. A star has at most three edges and a triangle at most four, even with multiplicity. Double a disjoint pair to get the cover.

## L5 · Why do the distributions persist after renormalization?

There are $15\cdot2\binom86=840$ constant restrictions. Pair balance makes these disjoint and excludes simultaneous singleton rows. For the nonconstant restrictions let $N_t$ count those with $t$ singleton rows. Counting one oriented majority and then a pair of majorities gives
\[
\sum N_t=7168,\qquad \sum tN_t=15\cdot2\binom85\cdot8=13440,\qquad
\sum\binom t2N_t=\binom{15}2\cdot4\cdot4^2=6720.
\]
Indeed two majorities must take their common four and one from each mixed cell. Writing $q=N_3$ gives $(448-q,3q,6720-3q,q)$. Twice $N_0$ counts the sign vectors $x$ with all entries of $Hx$ of magnitude four. Choose the sign with sum four, so the six minus positions split every other row 2–4. This count survives signed row and column permutations and any choice of normalized row. The independent count is $896,384,128,0,0$ in catalogue order. All 80 normalizations agree.

For Sylvester the nonconstant rows are the nontrivial binary characters. The same 448 six-sets give perfect binary autocorrelation. A six-minus word with support $D$ has autocorrelation $-8+4|D\cap(D+k)|$. Changing the group law to addition modulo 16 leaves zero qualifying sets. The [existing circulant obstruction](https://github.com/Foundation-0/math0/pull/102) and the upstream theorem concern circulant matrices only. Ordinary binary Hadamard matrices of order 16 certainly exist.
