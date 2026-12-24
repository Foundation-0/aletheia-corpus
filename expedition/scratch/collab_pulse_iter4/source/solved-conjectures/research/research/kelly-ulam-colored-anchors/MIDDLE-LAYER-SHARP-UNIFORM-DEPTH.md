# Kelly–Ulam: shortest cycle and depth two suffice simultaneously

**2026-12-16. Restricted research result, issue #1643.** For the even and odd middle-layer pairs with distinct nonnegative port loads and arbitrary common marker padding, a connected unicyclic homomorphism source distinguishes the two graphs with cycle length g=h+1 and pendant-tree depth two. Both parameters are optimal among unicyclic sources. Ordinary joint-multiset 2-WL distinguishes within two rounds of the labeled threshold for all these loads. This removes the degree-gap assumptions in the earlier depth-two and two-round-window conclusions.

## 1. States have their own degree, even when marker degrees collide with ports

In the bare core of order b, a port-clique vertex has degree

    d = 13+8 binom(t−1,h−1).

Indeed it sees five clique mates, eight marker vertices, and both sets of four state clones on each support containing its port. A state clone has degree

    a = 11+6h+4h(t−h)+4c,

where c=1 in the even case and c=h+1 in the odd case. The terms come from its own clique and the marker, the ports in its support, exchange supports and closing-edge supports, respectively. Each adjacent support supplies exactly four neighbors. These quantities do not change when leaves are added at port or marker representatives.

For the families in question t≥8 and h=floor(t/2)≥4. One has a≤t²+5t+15 since h(t−h)≤t²/4, 6h≤3t and c≤t/2+1. Also binom(t−1,h−1)≥binom(t−1,3) by the increase of binomial coefficients up to the middle. Using t−1,t−2≥3t/4 and t−3≥5 gives d≥13+(15/4)t²>t²+5t+15. Thus 1<a<d<b−1, the last inequality following because a port is not universally adjacent in the core. Every nonstate vertex has degree 1, at least d in a port clique, or at least b−1 in the marker clique. In particular degree a recognizes the state vertices uniformly. Unlike degree a, individual port degrees can still coincide with marker degrees.

## 2. Subtract the constant marker contribution

Label each positive-load port by its load j. For a state vertex v, let C_j(v) count its neighbors of degree d+j. Such a neighbor can be precisely the unique designated representative with load j, or a vertex of the marker clique. All states are adjacent to all eight marker vertices. Let m_j count the marker vertices with degree d+j: their degrees are b−1 with multiplicity seven and b−1+q for the designated marker, where q is its load. This count includes all eight at one degree if q=0. For state vertices the difference C_j(v)−m_j is exactly the bit specifying whether the support contains port j. No states, unmodified ports or appended leaves can contribute at degree d+j. A zero load is not used in this test: if it occurs, the unique missing coordinate is recovered from the uniform cardinality h, as in the [earlier depth-three argument](MIDDLE-LAYER-UNIFORM-HOM-WITNESS.md#1-recognize-positive-ports-without-a-degree-gap).

To recognize a specified full support S, multiply the degree-a indicator by the product of C_j−m_j for positive labels in S and 1−C_j+m_j for positive labels outside S. This product is zero off the state vertices, so it places no requirements on the shifted factors there. On the states it is precisely the indicator of S.

## 3. Both optimal parameters, and two-round overhead for ordinary 2-WL

Choose a polynomial of the degree that detects each required degree on the finite degree set of the two hosts. The rooted-tree expansion is as in the [previous proof](MIDDLE-LAYER-UNIFORM-HOM-WITNESS.md#2-turn-the-recognition-into-an-unweighted-homomorphism-witness): a degree polynomial is a linear combination of depth-one rooted-star counts, and taking its neighbor sum adds one edge and one level. This represents C_j by trees of depth at most two. Subtracting a constant and multiplying these tests with the degree-a indicator do not increase depth, since multiplication glues trees at their roots. Hence every support indicator uses trees of depth at most two.

Use these indicators on the positions of the shortest negative support cycle of length g. The sign-matching count is 2·4^g in one host and zero in the other. Expanding the indicators gives a linear combination of ordinary homomorphism counts from connected unicyclic graphs with cycle length exactly g and attachment depth at most two. Some term distinguishes the hosts. No smaller cycle can distinguish by the [source pullback criterion](MIDDLE-LAYER-HOM-CHORDALITY.md), and no depth-one attachment family can distinguish by the [pointwise walk-diagonal lemma](MIDDLE-LAYER-HOM-DEPTH.md). Thus the two minima are attained simultaneously, for all the distinct nonnegative loads. This does not identify a minimum number of source vertices.

For unlabeled 2-WL, within two rounds each pair color gives adjacency, endpoint degrees and the two histograms of neighbor degrees. These are precisely the data defining the degree-a indicator and all the C_j above. The two complementary paths in the shortest negative support cycle then distinguish in another ceil(log₂ g)−1 rounds, by the [pair-product proof](MIDDLE-LAYER-WL-ROUNDS.md#3-two-paths-give-the-exact-enriched-upper-bound). The enriched lower bound applies without a degree gap, so the ordinary first distinguishing round lies between ceil(log₂ g)−1 and ceil(log₂ g)+1 for every such pair.

## Attribution and audit

[Lovász Meets Weisfeiler and Leman](https://arxiv.org/abs/1802.08876) supplies the general context; [Ivanov](https://arxiv.org/abs/2608.11930v1) supplies the preceding parity/common-card mechanism. The refinement here uses the explicit degree structure of these selectors, not an assertion about arbitrary graphs. Direct written audit covered state and port degree counts, marker degree collisions, zero loads and the simultaneous lower bounds. No independent review, formal verification or priority claim. The general Kelly–Ulam conjecture remains open.
