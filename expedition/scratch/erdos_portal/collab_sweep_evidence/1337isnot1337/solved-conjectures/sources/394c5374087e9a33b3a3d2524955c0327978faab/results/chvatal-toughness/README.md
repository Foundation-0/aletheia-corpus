# Chvátal’s toughness conjecture

**Status:** Partial result on an open problem.

**Lean status:** none.

**Unranked partial result; the conjecture remains open.** For the stated composition of rooted graphs, weighted cuts in the assembly graph exactly characterize toughness. Independently, Euler degrees constrained by terminal path covers exactly characterize Hamiltonicity. The criteria yield a local sufficient condition for non-Hamiltonian examples, but the proof does not produce examples of unbounded toughness.

[Proof, prior-art receipt and scope](PROOF.md) · [Replay](check_port_substitution.py) · [Tracking issue #390](https://github.com/1337isnot1337/solved-conjectures/issues/390)

The [Hall padding theorem](HALL-PADDING.md) gives a separate exact extension test for a specified skeletal walk. It excludes an identical-block obstruction over a 2-tough skeleton whenever a terminal cover with at least three paths exists, or when both one and two paths are feasible.

The [exact split-family walks](EXACT-SPLIT-WALKS.md) classify all exact visit counts in Chvátal’s split construction and give a lower obstruction approaching 5/4 for exact two-visit walks. The Hamiltonicity case recovers Chvátal’s prior obstruction.

The [subcubic tree completion theorem](TUTTE-PADDING.md) gives an exact two-visit walk in every 3-tough graph, as well as all higher visit counts under the stated toughness ratio. It resolves the singleton-two port spectrum over 3-tough skeletons, not Hamiltonicity of those skeletons.

The [prescribed single-visit extension](PRESCRIBED-SINGLE-VISITS.md) allows any chosen set of at most t vertices to be visited once in a t-tough graph, for t at least three, with exactly two visits elsewhere.

The [integral separator theorem](SEPARATOR-ATTACHMENTS.md) allocates distinct ports and stitches Hamilton paths under its local hypotheses. The [rotation–matching theorem](ROTATION-MATCHING-CLOSURE.md) gives Hamiltonicity under an explicit toughness bound when a clique has a low-chromatic complement. The [nonclique core extension](NONCLIQUE-CORES.md) allows a matching-preserving degree-sum or connectivity certificate and gives Hamilton paths with prescribed core ends. These are not the unrestricted conjecture.

[Independent cuts](INDEPENDENT-CUT-HYPERTREES.md) give deletion-resilient hypertree packings and an exact Euler lifting criterion for uniformly attached cliques. [Tight cuts](TIGHT-CUT-SUPPRESSION.md) characterize one-vertex toughness repair and exhibit an unbounded repair cost on Hamiltonian graphs.

[Outerplanar support](OUTERPLANAR-SUPPORT.md) shows that 1-toughness suffices for Hamiltonicity in the uniformly attached clique model when the support is outerplanar, with no minimum clique-size requirement.

[Bounded quotient trees](BOUNDED-QUOTIENT-TREES.md) handle arbitrary support when labels see at most two components. [Bounded-rank lifting](BOUNDED-RANK.md) allows any fixed rank at an explicit toughness threshold and constant minimum clique order.

[Pruned expander cores](PRUNED-EXPANDER-CORE.md) give a non-partition Hamiltonicity criterion and a unique-geodesic obstruction to preserving excluded terminals. [Clique-boundary compression](CLIQUE-BOUNDARY-COMPRESSION.md) reduces joined tough counterexamples under an explicit routing budget; a [sharp-order pair-budget obstruction](PAIR-BUDGET-BARRIER.md) limits arbitrary prescribed pairings.

[Dense receivers](DENSE-RECEIVERS.md) preserve prescribed actual port pairs in nonclique components. [Universal-core capacity](UNIVERSAL-CORE.md) gives a rank-free sufficient theorem when universally seen cliques can pool enough capacity.

[Simultaneous sparse cores](SIMULTANEOUS-SPARSE-CORES.md) preserve toughness under local torso contraction; the lift charges virtual visits to independence of the real boundary.

[Flexible excursions](FLEXIBLE-EXCURSION-ROUTING.md) replace the logarithmic visit budget by a linear one when the exterior order may change. [Matched expander blocks](MATCHED-EXPANDER-BLOCKS.md) separate quotient port packing from receiver routing.

[Separator signature circuits](SEPARATOR-SIGNATURE-CIRCUITS.md) gives an exact Euler realization and conditional connected-reserve theorems for complete interfaces.

Written self-audit, 645 exact cut comparisons and 5,921 residual-degree comparisons; no independent mathematical review, Lean verification, or priority claim.

[Arbitrary two-pole protections](SEPARATOR-THETA-HOST.md) cannot span a failed terminal quotient under the width bound in the balanced complete-interface model. No length bound on the channels, no independent review, and no resolution of the general conjecture.

[Two-owner bundles](SEPARATOR-TWO-OWNER-BUNDLES.md) distinguish fixing one quota matching from moving both. [Slot decomposition](SEPARATOR-SLOT-DECOMPOSITION.md) gives exact common-boundary and common-label splices and no width bound for laminar eligibility. These are written partial results, not independently reviewed.

[Universal-label full width](SEPARATOR-UNIVERSAL-HUB-FULL-WIDTH.md) allows arbitrary quotas at q≤2t+1. The companion [fan criteria](SEPARATOR-UNIVERSAL-HUB.md) give exact prescribed-star cut tests in the same complete-interface model. These are written partial results, not independently reviewed.

[Connected-core fans](SEPARATOR-CONNECTED-CORE-FANS.md) allow nonuniversal slots using a preconnected core and origin-compatible return slots. The bound counts only outside labels. This is a written partial theorem, not independently reviewed.

[Core return repair](SEPARATOR-CORE-REPAIR.md) allows heterogeneous return eligibility by balancing each color through reserved core slots. This is a written partial theorem, not independently reviewed.

[Joint direct routing](SEPARATOR-CORE-DIRECT-JOINT.md) characterizes when direct sources and heterogeneous returns can be chosen together while sharing core slot capacity. This is a written partial theorem, not independently reviewed.

[Ordered core passages](SEPARATOR-CORE-ORDERED-PASSAGE.md) give exact flow tests for fixed-order passage and identify an NP-completeness barrier to choosing the order. This is a written partial theorem, not independently reviewed.

[Inward branching](SEPARATOR-CORE-BRANCHING.md) gives exact branch-preserving cuts that allow cyclic outside repairs. This is a written partial theorem, not independently reviewed.

[Full-width low-excess separator theorem](SEPARATOR-FIVE-RESERVE-EXCESS.md) raises the incidence-excess limit from 4t−1 to 5t−1 for t≥4 in the balanced complete-interface model. Flexible split-seat matching and the terminal-part analysis are consolidated here. No independent review or unrestricted resolution.

[Six-reserve separator theorem](SEPARATOR-SIX-RESERVE-FULL-CLOSURE.md): for integer t≥12, width q≤2t+1 and incidence excess D≤6t−1, a connected even assignment exists in the balanced complete-interface model without any terminal-size restriction. The model assumptions remain essential to this proof. [Audit](SIX-RESERVE-AUDIT.md): no independent review or Lean.

[Mixed-shore Hamiltonicity and prescribed ends](MIXED-CLIQUE-SEPARATOR-SHORES.md) apply at a clique separator with complete interfaces, allowing chordal and induced-2K2-free shores to mix. [Fractional Hamilton paths with prescribed ends](FRACTIONAL-PRESCRIBED-PATHS.md) exist in every 2-tough graph of order at least three by the cited chordal theorem and the fractional transfer. The proof gives fractional feasibility. [Audit and scope](ENDPOINT-TRANSFERS-AUDIT.md).

[Recursive complete-interface stitching](RECURSIVE-CLIQUE-SEPARATOR-SHORES.md) gives Hamiltonicity at toughness two for graphs of order at least three in the recursive class, at any finite decomposition depth. It uses the same cited chordal and induced-2K2-free inputs and does not assert such separators in arbitrary tough graphs.

[Incomplete root interfaces](INCOMPLETE-MIXED-SHORE-INTERFACES.md): toughness 2+d suffices when each shore vertex misses at most d vertices of its own root boundary, with the stated local path-cover charge. The unrestricted conjecture remains open.

[Incomplete interfaces at every level](INCOMPLETE-INTERFACES-BRANCHING-RANK.md): for positive branching rank r, toughness 3d+3+(2d+1)(r−1) suffices in the stated recursive class. Depth alone imposes no penalty. The [internal review](ENDPOINT-TRANSFERS-AUDIT.md#review-and-order-restriction) covers these five endpoint and stitching arguments. The full conjecture remains open.

[Leaf sponsorship](LEAF-SUPPORTED-INCOMPLETE-INTERFACES.md) removes depth and branching-rank dependence under explicit conditions. [Nonclique sponsored separators](LEAF-SPONSORED-NONCLIQUE-SEPARATORS.md) also allow missing edges within the separator, with a matching-preserving closure and a branch-proportional missing-degree corollary. Written partial results only, not independently reviewed.

[Prescribed forests in spanning 2-factors](LINEAR-FOREST-TWO-FACTOR-EXTENSION.md) need no structural separator hypothesis, but the factor need not be connected. [Laminar factor transfer](LAMINAR-TWO-FACTOR-TRANSFER.md) gives the exact weighted cut test and explains why a strictly fractional subtour vector need not be a mixture of actual 2-factors. The general transfer and connectedness remain open here. Written self-audit only.

[Bypass reserves for prescribed factors](BYPASS-RESERVE-FACTOR-EXTENSION.md) allow arbitrarily large prescriptions under a bounded internal path-load hypothesis, and yield explicit removal-toughness bounds. There is no assertion of connectedness or a universal bypass certificate. Written self-audit only.

[Sharp 2/3 subtour cap](SHARP-SUBTOUR-FACTOR-CAP.md): every larger uniform cap permits a strictly positive subtour vector outside the 2-factor hull on arbitrarily large complete graphs. This is a vector obstruction to a proof route, not a graph counterexample.

[Simultaneous matching prescriptions](COLOR-AWARE-BYPASS-RESERVES.md) use colored bypass resilience to include and exclude matchings in the same spanning 2-factor at toughness 16 under a disjoint-interior bypass hypothesis. Written partial theorem, no independent review or general resolution.

[Triangle-free spanning 2-factors at toughness 20](TOUGH-TRIANGLE-FREE-TWO-FACTOR.md) need no structural graph assumption; the factor need not be connected. [Capped-subtour transfer](CAPPED-SUBTOUR-TRIANGLE-FREE-FACTOR.md) gives another sufficient condition on nonuniform weights. Both use Hartvigsen's tri-blossom criterion; written self-audit only.

[Alternating factor quotients](ALTERNATING-CYCLE-FACTOR-COMPONENTS.md) bound the number of components in a minimum-component factor and bound its induced-square components. The proof uses the bridge of a unique perfect matching and preserves a given lower bound on cycle length. No full resolution or independent review.

[Exact square-splice batches](SQUARE-SPLICE-BATCH-OBSTRUCTION.md) are optimized by a perfect matching in the parity quotient. A triangle-free construction of unbounded toughness rules out a universal one-batch square-elimination rule, not square-free factors or Hamiltonicity themselves. Written self-audit only.

[Private-cycle bypasses](PRIVATE-CYCLE-BYPASS-GIRTH-FACTORS.md) give spanning factors of prescribed minimum cycle length when local short-cycle incidence is bounded. In particular bounded four-cycle incidence gives a 2-connected spanning factor of degrees two or three at the stated toughness, not a Hamilton cycle. Written self-audit only.

[Independent-fibre Hamiltonicity](INDEPENDENT-FIBRE-HAMILTON.md) proves Hamiltonicity and Hamilton-connectedness under a toughness bound for independent blow-ups with every fibre of size at least two. It also separates Hamiltonicity from bounded-degree deletion of all squares. Written self-audit only.

[Simplicial singleton lifts](SIMPLICIAL-SINGLETON-LIFTS.md) allow arbitrarily many independent unit fibres with clique neighborhoods in the quotient of a 4-tough blow-up. The proof gives Hamilton cycles and prescribed-endpoint spanning paths, with an explicit limit of the all-leaves tree strategy. Written self-audit only.

[Paired fibre linkage](PAIRED-FIBRE-LINKAGE.md) gives disjoint spanning paths between prescribed terminal pairs under width and toughness bounds, including bounded missing joins and a separator obstruction. Written self-audit only.

[Per-interface robustness](FIBRE-CONNECTIVITY-RETENTION.md) gives a quantitative vertex-connectivity retention bound after induced path deletion and a sparse-support spanning linkage theorem with per-interface, rather than per-clone global, missing-edge budgets. Written self-audit only.

[Mixed-module toughness](MIXED-MODULE-TOUGHNESS.md) establishes spanning cycles and prescribed-endpoint paths for complete substitutions of path-admissible modules mixed with modules of a fixed minimum independence ratio. Written self-audit only.

[Exceptional wide cores](EXCEPTIONAL-WIDE-CORE.md) use Hall's theorem on minimum-cover endpoints to absorb an arbitrary exceptional set into prescribed spanning paths under stated bounds. [Distributed path absorption](DISTRIBUTED-PATH-ABSORPTION.md) handles unboundedly many supplied detours by same-fibre block contraction, or arbitrary cross-fibre ports by two-colour Euler splicing with complete joins. Written self-audit only.

[Oriented blue capacity](ORIENTED-BLUE-CAPACITY.md) handles sparse prescribed cross-fibre ports even with incomplete joins, by directing marks into bounded receiving capacities and splicing into a reserved backbone. It also supports a designated detour path within prescribed spanning linkage. Written self-audit only.

[Saturated interface repair](SATURATED-INTERFACE-REPAIR.md) repairs missing joins with a high-multiplicity directed routing certificate, admits scarce types under a separate endpoint reserve and connected support condition, and constructs unoriented quotas from scaffold toughness and width. Written self-audit only; neither certificate is guaranteed in arbitrary tough graphs. [Spectral pairing extension](SPECTRAL-PAIRING-EXTENSION.md) proves the same pairing property under sparse upper mixing and a relative minimum degree bound, including a four-cycle-free class without thick joins.
