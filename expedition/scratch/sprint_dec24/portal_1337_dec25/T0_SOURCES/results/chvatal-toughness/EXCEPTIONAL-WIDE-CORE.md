# Exceptional path covers over a wide spanning-linkage core

15 December 2026. Scoped sufficient conditions toward [Chvátal's toughness conjecture #390](https://github.com/1337isnot1337/solved-conjectures/issues/390), not a solution of the general conjecture. Written self-audit and bounded replay, without independent review, Lean verification, or priority claim.

Use [Shan's terminology](https://arxiv.org/html/2611.12519v1#S2.SS1): Hamilton p-linked means that every p prescribed pairs of distinct terminals can be joined by pairwise disjoint paths that together span the graph. For p=1 this is Hamilton-connectedness. Write π(H) for the minimum number of disjoint paths covering a graph H, with isolated vertices allowed and π(empty)=0.

**Theorem.** Let Z be an arbitrary set of k vertices in a t-tough graph G and let H=G−Z. Suppose H is an independent blow-up scaffold with some cross edges missing, with at least two quotient vertices, minimum fibre width m, and at most d missing neighbors per clone into **each adjacent fibre**. The missing-degree bound is not global. Fix p≥1 and put
```math
s_* = \min\{k,\pi(G[Z])+2p\},\qquad q=m-2(p+s_*-1).
```
If q≥10d+4 and
```math
t\ge\frac{k}{2}+\max\left\{p+1,\frac{2m}{q-1}\right\},
```
then G is Hamilton p-linked. For any particular prescribed pairs, s_* can be replaced by the actual minimum path-cover size of the exceptional set after excluding the prescribed terminals. The first bound on t pays for arbitrary real ports; the second pays for the spanning linkage in H. No assumptions on edges within Z or between Z and H are made other than those implied by overall toughness.

## Pay for the physical ports

Fix 2p distinct terminals and call their set T. First reserve all terminals in H and assign to each terminal in Z a different physical neighbor in H, avoiding the core terminals and all other port choices. Each z∈Z has at least 2p+3 neighbors in H under the given t bound. If z has a nonneighbor in G, deleting N_G(z) leaves z isolated and a second vertex, so its degree is at least 2t; at most k−1 neighbors are in Z. If z is universal it sees all of H, whose order is at least 2m and thus at least 2p+3 by the width hypothesis. Greedy assignment therefore works. The resulting reserved set R of core terminals and terminal ports has exactly 2p members.

Find any minimum path cover of G[Z−T], with s paths. Endpoints of different paths in this cover are nonadjacent: an edge between endpoints would allow concatenating the two paths and contradict minimality. Request two core ports per path, one at either end, or two different neighbors of the same vertex for a singleton path.

Consider any nonempty set of port requests. Write U for the actual exceptional endpoints involved and j for the number of cover paths involved. The number of selected requests is at most 2j and |U| is at least j, even with repeated demands at singleton paths. If j=1, the one or two requests have enough available neighbors after deleting R, by the same degree bound above. For j≥2 remove N_H(U) together with Z−U. No surviving core vertex sees U, and no different cover paths have adjacent endpoints in U. Hence at least j components survive. Toughness gives
```math
|N_H(U)|\ge t j-k+|U|\ge (t+1)j-k.
```
Deleting the reserved set reduces this count by at most 2p. Since (t−1)j≥k+2p for j≥2 under the theorem's t bound, at least 2j candidate neighbors remain, enough for the selected requests. Hall's theorem supplies simultaneous distinct physical ports. This uses nonadjacency of endpoints of different minimum-cover paths, not independence of the whole exceptional set.

## Stitch by paired spanning linkage

For the desired route from each prescribed start to its prescribed end, replace each exceptional terminal by its assigned (first or last) core port. Between these ends, insert all s exceptional cover paths in any order on a single designated route, each as the segment consisting of its first port, its original path vertices, and its last port. The other desired routes have no exceptional detours. This specifies exactly p+s core pairs: a route with h inserted paths needs h+1 core connectors. Every core endpoint is distinct, by construction. A paired spanning linkage of H for those pairs, concatenated with the exception segments and any terminal edges, realizes the original prescribed pairing and spans all of G.

It remains to justify that the core has such a linkage. Deleting k vertices from a t-tough graph leaves toughness at least t−k/2: a separating cut S in H with c≥2 components gives |S|+k≥t c. The complete scaffold of H has at least that toughness. By removing the prescribed exceptional terminals from a minimum cover of G[Z], each vertex deletion can increase the number of nonempty path pieces by at most one; hence s≤π(G[Z])+2p and also s≤k. Thus s≤s_* and the effective remaining width m−2(p+s−1) is at least q. Apply the [per-interface spanning linkage theorem](FIBRE-CONNECTIVITY-RETENTION.md) to H for p+s pairs. It gives the required linkage because its toughness threshold for the scaffold is at most 2m/(q−1). This does not use a monotonicity assumption about Hamilton p-linkedness.

The stitching step also works on any core already known to be Hamilton (p+s)-linked, with **any supplied cover of the nonterminal exceptions**, if its repeated endpoint-port demands and the exceptional terminal demands have a joint distinct assignment away from the original core terminals. In this version, an arbitrarily large exceptional set can use few core routes if it has few long covering paths. Minimum-cover nonadjacency is needed only for the automatic Hall guarantee above.

## Scope and prior art

[Shan, arXiv:2611.12519v1, Section 2](https://arxiv.org/html/2611.12519v1) assembles spanning linkages of robust expander clusters in the dense nearly regular regime. The repository's [separator attachments](SEPARATOR-ATTACHMENTS.md) also represent exterior paths by matched physical ports under different core hypotheses. Here the port Hall inequality comes from a minimum cover of an arbitrary exceptional set and the core condition comes from a wide, incomplete-join scaffold. No priority claim is made.

One cannot automatically assign two ports to every exceptional vertex at arbitrary t without using paths in Z. For two cliques with no edges between them, joined to a clique S of size 2k−1, take one of the former cliques to be Z of size k≥2. The toughness is (2k−1)/2, yet every exception shares the same 2k−1 possible core ports; two distinct ports per singleton are impossible. The graph is Hamiltonian by treating Z as one path. This obstruction is to the all-singleton assignment, not to the theorem or the conjecture. [Replay](check_exceptional_wide_core.js) verifies the paired port logic and physical stitching on bounded fixtures.
