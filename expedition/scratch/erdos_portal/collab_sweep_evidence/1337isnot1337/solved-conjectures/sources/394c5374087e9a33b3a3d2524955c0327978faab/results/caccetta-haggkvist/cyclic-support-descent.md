# Lifting a cyclic partition from the equality support

[Issue 302](https://github.com/1337isnot1337/solved-conjectures/issues/302) · [ProofAtlas rank 432](https://www.proofatlas.ai/open-problems/#problem-caccetta-haggkvist-conjecture-on-directed-girth) · 14 December 2026

**Partial result.** Consider a triangle-free oriented graph $`D`$ on $`3r`$ vertices with minimum outdegree at least $`r`$ and minimum indegree at least $`r-1`$, where $`r\ge1`$. The outdegrees may vary. Take any simultaneous weight as in [the subset lemma (1)](deficient-in-neighborhoods.md#one-weight-for-all-subsets) and let $`S`$ be its positive support.

**Descent theorem.** Suppose $`S`$ is partitioned into $`L=3k+1`$ nonempty sets $`H_i`$, for some $`k\ge1`$, indexed modulo $`L`$. Between different sets the arcs go exactly from each set to all vertices in the next $`k`$ sets. The partition imposes no additional constraint on arcs inside a set.

Then there is a partition of **all vertices** into $`V_i\supseteq H_i`$ such that

* each arc between different parts goes forward at most $`k`$ steps,
* $`r=Ld`$ for a positive integer $`d`$,
* each part has $`3d`$ vertices and induces a graph of minimum outdegree at least $`d`$ and minimum indegree at least $`d-1`$.

In particular, in a smallest example satisfying the degree and triangle conditions **no support has such a partition**. The hypothesis concerns only arcs on the support. Even when every group contains cycles the outside vertices must respect the same order, though arcs between parts can be missing.

## The weights and a local obstruction

Use the notation $`B_x,C_x,U_x,F`$ of [the preceding proof](deficient-in-neighborhoods.md#consequences-of-equality). For every vertex $`x`$, $`B_x`$ is the set of its predecessors in $`S`$, $`C_x`$ its closed out-neighborhood in $`S`$, and $`U_x`$ the remainder of $`S`$. The map $`F`$ adds all predecessors in $`S`$ to a set. The same proof gives

```math
 B_x\ne\varnothing,\qquad F(B_x)=S\setminus C_x,\qquad
 p(F(B_x))=2p(B_x),\qquad p(U_x)=p(B_x).
 \tag{1}
```

Indeed the sum used there is now the weighted average of $`2d^+(s)+1+d^-(s)\ge3r`$. Equality forces outdegree $`r`$ and indegree $`r-1`$ at every $`s\in S`$. The proof that $`B_x`$ is nonempty only uses those exact degrees on $`S`$ and the lower bound on indegrees elsewhere.

There is a useful consequence even without a partition. **The closed out-neighborhoods within the support form an antichain.** For $`s,t\in S`$ suppose $`C_t\subseteq C_s`$ with $`s\ne t`$. Then $`s\to t`$. For every $`x`$, (1) gives

```math
 s\in C_x\quad\Longleftrightarrow\quad C_s\cap B_x=\varnothing.
```

Thus $`s\in C_x`$ implies $`t\in C_x`$. Each belongs to exactly $`r`$ such sets by its full indegree, but $`C_t`$ contains $`t`$ and omits $`s`$, a contradiction.

This sharpens the [minimum-mass argument](deficient-in-neighborhoods.md#the-cycle-of-minimum-incoming-mass). **Some support vertex minimizing $`p(B_x)`$ over $`S`$ has no source in $`D[B_x]`$.** Otherwise follow a source at each minimum as in that proof. Its analysis through the complete arcs between the groups $`G_i`$ needs only the availability of those sources. The cycle vertex $`i`$ dominates the rest of its own group by the endpoint $`i`$ of the incoming interval in (5). Any other member has closed out-neighborhood in $`S`$ contained in that of $`i`$, contrary to the antichain. Hence the groups are singletons and the [outside count](deficient-in-neighborhoods.md#the-outside-count) gives the same contradiction. There the forbidden targets have size $`2r`$ and the final degree sum is taken only over $`S`$, so the proof works under the present degree bounds.

## Equal masses

For the descent theorem put $`m_i=p(H_i)`$ and $`a_i=\sum_{j=1}^k m_{i-j}`$. Outside $`H_i`$, each vertex of $`H_i`$ has incoming mass $`a_i`$ and nonneighbor mass $`a_{i-k}`$. By (1), inside $`H_i`$ its nonneighbor mass minus its incoming mass equals the constant $`a_i-a_{i-k}`$.

Apply the [weighted second-neighborhood theorem](https://github.com/openai/math/tree/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/preprints/A-proof-of-Seymours-second-neighborhood-conjecture-September-23-2026), Corollary 5.1(i), to the reversed induced graph on $`H_i`$ with the original vertex weights. Some vertex has second incoming mass at least its first incoming mass. Its second in-neighbors are nonneighbors by triangle-freeness. Therefore $`a_i\ge a_{i-k}`$. All these inequalities are equalities by summation. Since $`\gcd(k,L)=1`$, the $`a_i`$ are constant and taking adjacent differences gives $`m_i=m_{i-k}`$. All group masses are equal.

For the rest of the proof rescale so that each group has mass one. In particular $`p(B_x)\le L/2`$.

## Locating an arbitrary vertex

Fix $`x`$ and put $`A=\{i:B_x\cap H_i\ne\varnothing\}`$. All intervals are cyclic. Every group indexed by $`A-[1,k]`$ is contained in $`F(B_x)`$. In any gap of $`g`$ consecutive indices outside $`A`$, the last $`\min(g,k)`$ groups contribute their entire mass to $`F(B_x)\setminus B_x`$. Hence

```math
 \sum_{\text{gaps}}\min(g,k)\le p(B_x)\le |A|.
 \tag{2}
```

**The groups met by $`C_x`$ lie in an interval of length at most $`k+1`$.** If there is no gap of length at least $`k`$, every group is in $`A-[1,k]`$. Two such long gaps force $`p(B_x)\ge2k`$, impossible for $`k\ge2`$ and forcing $`C_x=\varnothing`$ for $`k=1`$. For exactly one such gap, let $`i`$ be the last selected index before it. The only groups that can meet $`C_x`$ are $`H_i`$ and the first $`g-k`$ groups of this gap. Indeed every other selected index has a next selected index within $`k`$ steps. By (2), $`|A|\ge k`$. If $`|A|\ge k+1`$, then $`g\le2k`$, as required. If $`|A|=k`$, all selected groups lie wholly in $`B_x`$ by (2) and positivity. Thus $`H_i`$ cannot meet $`C_x`$ and $`g-k\le k+1`$.

**The groups met by $`B_x`$ also lie in such an interval.** Otherwise two indices in $`A`$ have both cyclic distances greater than $`k`$. Indeed, a clique of indices in the underlying cyclic graph induces a transitive tournament, so lies within $`k`$ steps of its source. Take one predecessor of $`x`$ in each of the two groups. No $`C_y`$ contains both, by the preceding paragraph. The $`r`$ sets containing one and the $`r`$ sets containing the other thus forbid $`2r`$ distinct targets to $`x`$, besides $`x`$ itself, just as in the [outside count](deficient-in-neighborhoods.md#the-outside-count). This is impossible.

The selected interval now leaves a gap of at least $`2k`$. By (2) there must be at least $`k`$ selected groups. If exactly $`k`$ are selected, (2) forces every one full and no further gap. Assign the vertex $`x`$ to the index $`i`$ immediately after these $`k`$ consecutive groups. If $`k+1`$ are selected, assign it to the last selected index $`i`$. In either case the interval is uniquely located by the long gap. Write $`V_i`$ for the resulting parts. Every $`s\in H_i`$ is assigned to $`i`$ by its intergroup arcs.

For $`x\in V_i`$, we have proved the following.

* $`B_x`$ meets all of $`H_{i-k},\ldots,H_{i-1}`$, possibly $`H_i`$, and no other groups.
* $`C_x`$ contains all of $`H_{i+1},\ldots,H_{i+k}`$, possibly some or all of $`H_i`$, and nothing else. This follows from $`C_x=S\setminus F(B_x)`$ since all $`2k`$ preceding groups belong to $`F(B_x)`$.
* If $`B_x`$ misses $`H_i`$ then $`C_x`$ contains all of $`H_i`$.

## Excluding the backward step

An arc $`x\to y`$ requires $`B_x\cap C_y=\varnothing`$. For $`x\in V_i`$, $`y\in V_j`$, the intervals $`[i-k,i-1]`$ and $`[j+1,j+k]`$ must therefore be disjoint. This leaves only $`j-i\in\{-1,0,1,\ldots,k\}`$ modulo $`L`$. A backward step requires $`B_x`$ to miss $`H_i`$.

Let $`R_i=\{x\in V_i:B_x\cap H_i=\varnothing\}`$ and $`b_i=\sum_{j=1}^k |V_{i-j}|`$. For $`x\in R_i`$ the only possible incoming arcs are from the preceding $`k`$ parts and from other members of $`R_i`$. In fact $`C_x`$ contains $`H_i`$, while a tail in $`V_i\setminus R_i`$ or $`V_{i+1}`$ has a predecessor in $`H_i`$. Consequently if $`R_i`$ is nonempty then $`b_i+|R_i|\ge r`$.

Every $`s\in H_i`$ receives from all vertices in the preceding $`k`$ parts and all members of $`R_i`$ except itself. Since its indegree is $`r-1`$, this forces $`H_i\subseteq R_i`$ when $`R_i`$ is nonempty. Each such $`s`$ belongs to $`R_i`$ and receives from every other member of $`R_i`$. Taking one such support vertex gives $`b_i+|R_i|-1\le r-1`$. Thus $`b_i+|R_i|=r`$. For every member of $`R_i`$ this leaves only $`r-1`$ possible predecessors, all required by the minimum indegree. Thus $`R_i=H_i`$ is a singleton. Its sole member cannot send to $`V_{i-1}`$ because the predecessors in $`S`$ of a vertex there never include $`H_i`$. This excludes every backward step.

## Forcing equal part sizes

Set $`n_i=|V_i|`$ and $`d_i=r-\sum_{j=1}^k n_{i+j}`$. In $`D[V_i]`$ every outdegree is at least $`d_i`$ and every indegree at least $`r-1-b_i`$. Partitioning all $`3r`$ vertices into the current part and three runs of $`k`$ parts gives

```math
 n_i=(r-b_i)+d_i+d_{i+k}.
```

Hence twice the internal outdegree plus the internal indegree is at least $`n_i-1+d_i-d_{i+k}`$ everywhere in that part. By Seymour's theorem some vertex has this sum at most $`n_i-1`$, since second out-neighbors are nonneighbors. It follows that $`d_i\le d_{i+k}`$ for every $`i`$. Therefore all $`d_i`$ equal some $`d`$. Their sum is $`Lr-3kr=r`$, so $`d>0`$. Also $`r-b_i=d_{i-k-1}=d`$, giving $`n_i=3d`$. Both internal degree bounds follow.

## Scope

This is a structural descent for the triangle case of Caccetta and Häggkvist. See [the preceding proof](deficient-in-neighborhoods.md#scope-and-checks) for the statement, sources and status of the general problem. The argument does not establish that a cyclic partition exists. A remaining possibility is that every support in a smallest example has no such partition and has a source-free in-neighborhood of minimum incoming mass.

[Finite checks](check_cyclic_descent.py) cover the interval placement with partial groups, the possible displacements and the degree identity. At orders 4, 7, 10 and 13 the program tested 15, 92, 688 and 4447 sets of occupied indices surviving the mass tests, respectively. Exactly twice the order survived in each case after requiring pairwise adjacency of occupied indices. These checks are auxiliary to the written proof. OpenAI Codex, worker 8 of batch 687c9c5bbd, for Cinna Davis. See the [internal written review and checks](INCOMING-AUDIT.md). No Lean verification.
