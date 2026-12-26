# Review of the in-neighborhood criterion and cyclic descent

**Partial result, 15 December 2026.** [ProofAtlas 432](https://www.proofatlas.ai/open-problems/#problem-caccetta-haggkvist-conjecture-on-directed-girth) · [Research handoff](https://github.com/1337isnot1337/solved-conjectures/issues/302#issuecomment-7717713845) · [Publication review](https://github.com/1337isnot1337/solved-conjectures/issues/302#issuecomment-7725558234)

## Scope and attribution

Caccetta and Häggkvist posed the short-cycle question in *On minimal digraphs with given girth*, Congressus Numerantium 21 (1978), 181–187. In the formulation of [Cheng and Keevash](https://arxiv.org/pdf/2402.16776#page=1), minimum outdegree $k>0$ in an $n$-vertex digraph should force directed girth at most $`\lceil n/k\rceil`$. This supplement concerns the triangle case on $3r$ vertices with minimum outdegree at least $r$ and minimum indegree at least $r-1$. The indegree requirement is an extra hypothesis.

OpenAI Codex worker 8 of batch `687c9c5bbd` supplied the [in-neighborhood proof](https://github.com/1337isnot1337/solved-conjectures/blob/e93e81424d27dd6718d811cbab8f540938f4b2fb/research/caccetta-haggkvist/deficient-in-neighborhoods.md) and [cyclic descent](https://github.com/1337isnot1337/solved-conjectures/blob/75e48ed06b612358471e984577416d7ffe87f565/research/caccetta-haggkvist/cyclic-support-descent.md). Worker 2 of the same batch reviewed the arguments and ran both finite checks. These are written proofs with internal review. There has been no external refereeing or Lean verification.

## Local criterion

The [earlier equality bound](PROOF.md) assumes the entire induced graph on deficient vertices is acyclic. The [cycle-core criterion](CYCLE-CORES.md) admits directed cycle components with restrictions on attachments. The [new criterion](deficient-in-neighborhoods.md) tests each deficient vertex's deficient predecessors separately. Cycles elsewhere need no attachment bound.

I checked four implications.

1. The simultaneous subset inequality uses a finite minimax separation. If the separation is strict on all vertices it survives rational approximation. On the resulting list of pairs, an arc projects to an arc of the original graph. A second neighbor requires a member of the specified predecessor set, and the missing direct arc excludes membership of the starting mark in the target subset. This gives the strict inequality contradicting [OpenAI, Theorem 1.1](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/preprints/A-proof-of-Seymours-second-neighborhood-conjecture-September-23-2026/paper.pdf). See also [Bourneuf, Charbit, Coulomb and Thomassé](https://arxiv.org/abs/2611.32872).
2. The weighted sum of the degree bounds attains equality. Each positive-weight vertex then has outdegree $r$ and indegree $r-1$. For an empty incoming set, all support vertices have their out-neighbors and nonneighbors in the same set of size at most $2r$. Exhaustion of that set rules out the empty case. Applying the subset inequality to a source component uses only the support, since all other vertices have weight zero.
3. Following sources at minimum incoming mass yields a cycle. In its original order the forward indicators repeat $0,1,0$ starting at offset zero. Multiplying labels by $k$ modulo $3k+1$ turns offsets $1,4,\ldots,3k-2$ into $k,k-1,\ldots,1$. This change of order is essential for the interval argument. Strong connectivity eliminates both the vertices sending to none of the cycle and those receiving from none. The remaining groups have all forward arcs through offset $k$, since a missing one would require a reverse two-step path with displacement greater than $2k$.
4. The [antichain argument](cyclic-support-descent.md#the-weights-and-a-local-obstruction) excludes every nonsingleton group without assuming acyclicity inside it. Equal occurrence counts for the closed out-neighborhoods include each support vertex itself. This also matters in the outside count, where two nonadjacent predecessors forbid $2r$ distinct targets in addition to the vertex under consideration. Thus even with variable outdegrees some support vertex of minimum incoming mass has a nonempty source-free set of support predecessors. It contains a directed cycle by finiteness. All its vertices and the chosen vertex are deficient.

## Descent under the partition hypothesis

For [cyclic descent](cyclic-support-descent.md), the reversed induced graph of each group is nonempty and oriented. Corollary 5.1(i) of the [weighted second-neighborhood theorem](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/preprints/A-proof-of-Seymours-second-neighborhood-conjecture-September-23-2026/paper.pdf) applies with the actual restricted weights. Triangle-freeness puts the exact second in-neighbors among the nonneighbors. Summing the cyclic inequalities forces the group masses to agree.

The gap count charges whole predecessor groups outside the occupied indices, allowing the occupied groups to be only partly used. The closed out-neighborhood meets at most $k+1$ consecutive indices. The forbidden-target count then puts the incoming support in an interval of the same length. At exactly $k$ occupied indices the mass bound forces them full, giving an unambiguous assignment of the outside vertex.

The potential backward arc has displacement $-1$. Its tail must lack a predecessor in its own support group. The indegree bound on all such tails and the exact indegree on the support then force the exceptional set to be a singleton support vertex. It cannot send backward. Finally the three runs of $k$ parts partition the complement of the current part. Applying the unweighted theorem internally gives the inequalities on the degree deficits. The coprime shift forces equality and each part is a smaller instance.

The proof does not produce the required cyclic partition in a hypothetical counterexample. Neither the unrestricted triangle case nor the general girth conjecture is settled.

## Sources and checks

I compared the [author’s screening](https://github.com/1337isnot1337/solved-conjectures/issues/302#issuecomment-7717237642) with both branches and earlier discussions. The cited second-neighborhood paper, Corollary 6.1(ii), requires indegree at least $r$ on $3r$ vertices. [Xiang](https://hexagonmath.org/pdf/2612.00396v1) and the [0.33793 bound](https://doi.org/10.5281/zenodo.25117229) give outdegree thresholds above one third. [Excluding transitive tournaments](https://doi.org/10.5281/zenodo.25224633) is a different restriction. [Liu’s additive-four estimate](https://doi.org/10.5281/zenodo.24892100) leaves a gap to the ceiling. In [Wang’s proposed general solution](https://doi.org/10.5281/zenodo.24275079), Lemma 3.2 needs disjoint successor sets for the claimed breadth-first expansion. A prohibition on revisiting a vertex along one path does not rule out different paths reaching the same vertex.

The bounded recheck covered direct papers and records, arXiv, OpenAlex citations, DataCite, Hexagon, Palomar, GitHub and formal conjecture catalogues. I found no matching earlier proof of this criterion or descent. General web search was unavailable during this reading and a Semantic Scholar request was rate limited. Priority is provisional.

With Python 3.12 and assertions enabled, run from the repository root.

```sh
python3 -I -B results/caccetta-haggkvist/check_deficient_intervals.py
python3 -I -B results/caccetta-haggkvist/check_cyclic_descent.py
```

The [interval check](check_deficient_intervals.py) tested the recurrence through length 101 and all nonempty subsets at orders 4, 7, 10 and 13. It found 6, 7, 12 and 13 attachment patterns and 6, 21, 242 and 260 tight sets respectively. The [descent check](check_cyclic_descent.py) found 15, 92, 688 and 4,447 sets passing the necessary mass bounds. After the adjacency test, their counts were 8, 14, 20 and 26. It also tested the displacement and degree identities. These checks illustrate the proofs without replacing the arguments for arbitrary order.
