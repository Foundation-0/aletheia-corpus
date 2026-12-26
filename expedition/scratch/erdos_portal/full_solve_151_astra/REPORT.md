# Erdős #151 — partial results, 18 December 2026

**PARTIAL_UNSOLVED.** I found neither a proof for arbitrary graphs nor a violating graph. Every counterexample must require at least nine edge deletions to become triangle-free. If it is $K_4$-free, some vertex must have at least nine incident edges lying in triangles. These conclusions concern different parameters. No priority claim is intended.

## The exact problem

In a finite simple graph $G$ of order $n$, a transversal meets every **inclusion-maximal clique of the whole graph having at least two vertices**. Write $\tau(G)$ for its minimum size. A lone edge, meaning an edge in no triangle, is required. An isolated vertex is not. A triangle in a larger clique has no separate requirement. Call a set *good* if it contains no required clique. Complementation gives
$$
\beta(G)=n-\tau(G)=\max\{|S|:S\text{ is good}\}.
$$
For $n\ge1$ the question is
$$
\beta(G)\ \stackrel{?}{\ge}\ H(n)
=\min_{F\text{ triangle-free},\ |F|=n}\alpha(F)
=\max\{k:R(3,k)\le n\}.
$$
The empty case uses $H(0)=0$. For triangle-free $G$, goodness is independence and the bound follows by definition. For general $G$, computing the largest induced triangle-free order would solve a different problem. The [original 1988 question, p. 82](https://www.renyi.hu/~p_erdos/1988-27.pdf#page=2) and [live problem](https://www.erdosproblems.com/151) agree with this reading.

## Openness and prior work

I checked the live page, [the entire forum thread](https://www.erdosproblems.com/forum/thread/151) and [proof claim 369](https://www.erdosproblems.com/forum/thread/151/proof-claims#proof-claim-369) before starting the mathematical work. Local [teorth data](prior_art/local-151.yaml) list the problem as falsifiable, with a formalized statement, three posts and one proof claim. The live thread has precisely those three posts. Post 388 identifies [Erdős, Gallai and Tuza, Problem 1](https://www.sciencedirect.com/science/article/pii/0012365X92906815). Post 9162 reports SAT through 22 with an incomplete order-23 search. Post 9214 and the single claim report a proof through 39. The claim has no comments. No proof exposition or current worker is displayed.

| Public screen | Result |
|---|---|
| [humanfia/math](https://github.com/humanfia/math/tree/c037b16badc8e16c837b85910d387ff23b7449fc/erdos) | The recursive repository listing was truncated, so the directory tree was checked separately. The Erdős directory lists 197 and 352. |
| [1337isnot1337/solved-conjectures](https://github.com/1337isnot1337/solved-conjectures/issues/228) | Checked main and research trees and all 11 comments. A December 6 submission template contains no solution. The [December 12 handoff](https://github.com/1337isnot1337/solved-conjectures/issues/228#issuecomment-7653150846) reports a limitation of a pointwise probabilistic approach and releases the claim. |
| [0thernes](https://github.com/0thernes?tab=repositories) | Checked 194 public repository names and descriptions and the [research archive tree](https://github.com/0thernes/0thernes-research-archive/tree/858d82db19fe60556b0f1f3e5678366b8719a351). No complete #151 result located. |
| Further results | [21ybv's unrefereed preprint](https://zenodo.org/records/24753679) claims $n<R(3,13)$, in particular through 59. The extension beyond level 10 uses a companion colouring theorem. I have not independently verified those papers. [Other reductions and a high-rank obstruction](https://gist.github.com/econman-aristotle/5ac553b14df92b204a530980b90396a3) also leave the unrestricted question open. |

These searches found no public full resolution or active full claim in the requested sources. They cannot rule out work elsewhere. Snapshots and manifests are in [prior_art](prior_art/) and [prior_agents](prior_agents/). In particular the public finite result is not an induction hypothesis in this report.

I read the [prior brief](../../BRIEF_full_solve_151_fusion.md), [receipt](../../full_solve_151_receipt.txt) and [report](../full_solve_151/REPORT.md). The earlier all-circulants scan through 68 was not repeated. This run uses the earlier example, its underlying Ramsey seed, and the prior clique-partition lemma.

## What holds

| Scope | Result and supporting argument |
|---|---|
| All $K_4$-free graphs with at most eight incident triangle edges at each vertex | [Hand proof](proof/THEOREM.md) by two-vertex colouring extension, Hall matching and a four-cycle in a Wagner link. Lone degrees are arbitrary. A wider case permits some unbounded triangle degrees. |
| Arbitrary graphs | [Diamond estimate](proof/DIAMONDS.md) gives a quantitative trade-off between lone edges and overlaps of triangles. It implies #151 for all sufficiently large strongly regular graphs. |
| Arbitrary perturbations of triangle-free graphs | [Proof and computation](edits/README.md) exclude changes supported inside any ten vertices, or up to eight arbitrary insertions anywhere together with arbitrary deletions. |
| Ordinary dihedral groups and $C_m\times C_2$ | [All inverse-closed generator choices](cayley/README.md) through order 90. A second program checked 4,242,565 direct two-layer witnesses plus the cases resolved structurally. |
| Elementary abelian 2-groups | [All dimensions through seven](cayley/README.md), including every graph of this type on 128 vertices. Hyperplane averaging and a character bound reduce the largest case to 49,859 normalized patterns. The 15 exceptions admit a common structural proof. |
| Induced subgraphs of the Dudek–Rödl graph $G(941,5)$ | [Two exact checks](folkman/README.md) prove the inequality at every order from 476 to 941 for every choice of the vertices, even after adding edges. The argument uses degrees and triangle-free comparisons, without computing exact $H(m)$ on this range. |
| Further constructions | [Substitution and family proofs](proof/FAMILIES.md) cover arbitrary blow-ups of the 41-vertex witness, large substitutions with parts of size at least three and no quotient isolates, all Kneser and Johnson graphs, ordinary Mycielski graphs, Paley graphs, the named small strongly regular graphs and a geometric distance regime. |

## Why the 41-vertex graph is tight

The [prior witness](../full_solve_151/tight-41.json) has exactly the triangle $\{10,17,34\}$ and 173 lone edges. It came from adding $17\,34$ to an induced subgraph of Exoo's 46-vertex example. Fix the trace of a good set on the triangle. Any proper trace is allowed, and remaining vertices must be independent and avoid neighbours of the trace. Each of the seven traces gives total optimum 10. The three two-element traces leave room for only eight outsiders. This last fact explains why admitting triangle edges increases the number of optimum sets while keeping the optimum unchanged.

There are 4,452 independent 10-sets and 5,100 good 10-sets. Therefore $\tau=31$. The bounds $R(3,10)\le41$ and $R(3,11)\ge47$ give $H(41)=10$ by [Angeltveit's upper bound](https://doi.org/10.37236/12936) and [Small Ramsey Numbers, revision 18, Table Ia](https://www.cs.rit.edu/~spr/ElJC/ejcram18.pdf). The [trace counts](edits/equality.tsv) and [complete edit distribution](edits/edit.tsv) give the following totals.

| Distinct pairs toggled | Graphs | $\beta=10$ | $\beta=11$ | $\beta=12$ |
|---|---:|---:|---:|---:|
| 1 | 820 | 61 | 759 | 0 |
| 2 | 335,790 | 1,838 | 137,941 | 196,011 |

For every graph in these two rows even $\alpha\ge10$. A separate all-orders argument covers the entire radius-seven edit ball around this witness. Relative to the triangle-free seed, it takes at most eight insertions and some deletions.

## Induction and the outstanding case

A good set of an induced subgraph remains good in the ambient graph. A required clique of the ambient graph contained in the set would still be maximal in the subgraph. Every open neighbourhood is good, since its centre extends any clique in it. Independent sets are good too. A triangle-free spanning graph retaining an edge of each required clique supplies the desired good set immediately by the definition of $H$.

Suppose there is a counterexample of least order. Set $k=H(n)$ and $R_j=R(3,j)$. Then $n=R_k$ and $\beta=k-1$. Indeed if $H(n-1)=H(n)$, deleting a vertex suffices. Adding an isolated vertex to a triangle-free minimizer shows that $H$ can increase by at most one. Consequently $\alpha,\Delta\le k-1$. A disconnected example is impossible by additivity of $\beta$ over components and subadditivity of $H$ by disjoint union.

Here is a combination of the neighbourhood reduction in claim 369, the two-endpoint argument of [21ybv, Lemma 10.6](https://zenodo.org/records/24753679), and the hand proof above. It explains a specific barrier to induction. In $G[N(v)]$ let $s_v$ count nonisolated vertices. These correspond to edges at $v$ in triangles. Choose on them a good set in the induced link of size at least $H(s_v)$ by minimality. Delete $v$ and all neighbours except this set. Every good set of the remainder extends by $v$, because each maximal clique through $v$ uses a maximal link clique, counting singletons. Hence
$$
d(v)-H(s_v)\ge R_k-R_{k-1}.
$$
For $uv$ on a triangle write $c=|N(u)\cap N(v)|$. The exclusive neighbours of $u$ other than $v$ that are nonisolated in its link number $s_u-1-c$. Choose a good set on those vertices and symmetrically at $v$. Keep both choices and all vertices outside $N(u)\cup N(v)$. Every good set of this induced remainder extends by both endpoints. A clique containing both would require a common neighbour since the pair is not maximal. A clique using just one endpoint is excluded by its link choice. Any clique avoiding both endpoints is handled by the good set of the remainder. Therefore
$$
 c+H(s_u-1-c)+H(s_v-1-c)
 \le d(u)+d(v)+R_{k-2}-1-R_k. \tag{4}
$$
Small orders $k\le2$ are immediate and are omitted here.

In particular, if this least counterexample is $K_4$-free then
$$
 R_k-R_{k-2}\le 2k-11.
$$
Indeed, $G$ cannot admit an edge two-colouring with no monochromatic triangle. Otherwise one colour together with the lone edges gives the required triangle-free spanning graph. Choose an edge-minimal subgraph $M$ admitting no such colouring. Every edge of $M$ lies in at least two triangles of $M$, since an edge in at most one triangle can be coloured last. Apply the wider sufficient condition in [the hand proof](proof/THEOREM.md) to $M$. It must fail in one of two ways. The counts of supported neighbours and common neighbours can only increase on passing back to $G$.

* Some edge has $c\ge4$ with both supported degrees at least eight and one at least nine. For $c=4,5,6,7$ the left side of (4) is at least eight by $H(0)=0$, $H(1)=H(2)=1$, $H(3)=H(4)=2$, and monotonicity.
* There is an edge of $M$ whose endpoints have $s_u,s_v\ge10$. Here $c\ge2$. For $2\le c\le7$ the minimum of $c+2H(9-c)$ is eight, using also $H(5)=2$ and $H(6)=H(7)=3$.

If $c\ge8$ the lower bound is immediate in either case. Thus (4) gives $8\le2(k-1)+R_{k-2}-1-R_k$ as claimed.

The remaining gaps are substantive. The Ramsey differences need not be large enough to contradict these inequalities. The colouring proof does not apply to arbitrary links, and a triangle-free spanning subgraph hitting every required clique cannot always exist. For a $K_4$-free edge-Folkman graph it would partition the edges into two triangle-free graphs, contrary to the defining property. The [941-vertex example](https://rucinski.home.amu.edu.pl/tra/zima11/DR.pdf) illustrates why this obstruction does not itself give a numerical counterexample. Finally, the diamond estimate can be too weak when lone edges are numerous or when many diamonds overlap. There is no reduction here forcing a least counterexample into one of the excluded graph families.

## Verification scope

The links above contain the full restricted arguments, algorithms and replay instructions. In particular [the Lean source](lean/Astra151.lean) verifies the two deterministic clique-selection lemmas of the diamond argument with standard axioms and no placeholders. [The log](lean/check.log) records successful build and fresh checking. The two independent exact-integer Python programs, their 52 negative controls and all three interpreter modes concern only [the Folkman induced-subgraph calculation](folkman/parity.log). No verifier here certifies the full conjecture. No guessed Ramsey number or unverified solver outcome is used to declare a disproof.
