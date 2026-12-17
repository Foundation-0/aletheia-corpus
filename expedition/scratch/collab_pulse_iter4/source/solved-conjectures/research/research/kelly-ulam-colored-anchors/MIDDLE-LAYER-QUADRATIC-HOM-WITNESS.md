# Kelly–Ulam: quadratic-size shortest-cycle homomorphism witnesses

**2026-12-16. Restricted research result, issue #1643.** In either middle-layer family, with arbitrary distinct nonnegative port loads and common marker padding, there is a distinguishing unicyclic source of order at most

    (h+1) + (2(t−1)+2h)(t+5),

with cycle length g=h+1 and attachment depth two. Thus such sources have optimal order Θ(t²), matching the [quadratic lower bound](MIDDLE-LAYER-UNICYCLIC-COMPRESSION.md#1-the-size-barrier-for-any-cycle-length-at-depth-two). The leading constants are not matched, and the result does not give the minimum order of an unrestricted unicyclic source.

## 1. Pick a reference cycle and ask for positive incidences only

Choose names x_1,…,x_h for the ports of a starting support, and y_1,…,y_h for a disjoint ending support. For odd t call the unused port z. The reference path of supports S_0,…,S_h replaces x_i by y_i at step i. Close the path by the complement or disjointness edge. This is a shortest negative cycle in the relative signing under the load alignment.

If there is a zero load, put it at x_1 in the even case and z in the odd case when assigning names for the reference cycle. If there is no zero load, allow any choice of those names. The remaining relevant names have positive loads.

At a cycle position, a *request* for a named positive port means that its support contains that port. Impose these port requests:

- In the even case, for i=2,…,h require x_i at positions 0 and i−1. In the odd case do this for all i=1,…,h. In both cases require y_i at positions h and i for every i=1,…,h.
- For each i=1,…,h, choose a positive-load port in the reference intersection S_(i−1)∩S_i and require it at both positions i−1 and i. The intersection size is h−1≥3, so the possible zero load does not prevent this choice.

The reference cycle meets all requests. This uses at most 2(t−1)+2h requests; duplications can be dropped. Every negative support walk of length g is a simple cycle with h exchanges and a unique closing edge, by the [shortest-cycle argument](MIDDLE-LAYER-ALL-CYCLE-POSITIONS.md#1-what-can-contribute-on-a-cycle-of-length-g). The second list of requests rules out a closing edge along each consecutive pair i−1,i, since each such pair is forced to intersect. Therefore the closing edge occurs exactly between h and 0 in any admissible negative itinerary.

Now any admissible itinerary has the displayed x_i as exiting ports, and all y_i as entering ports, since the requests pin them in the appropriate endpoint support. For even t the one remaining starting position must be the unrequested x_1, by disjointness of the two endpoints and since the ports exhaust the ground set. For odd t the h starting and h ending ports are all pinned, leaving z out of both. The request at i−1 means x_i cannot exit earlier than step i; in even t this is automatic for the unrequested x_1. Since their distinct exit times are 1,…,h, they must all be exactly i, by summing these inequalities (or backwards induction on i). Similarly y_i must enter by step i, and the distinct entry times force equality. Hence the reference cycle is the unique ordered negative itinerary meeting the requests.

## 2. Translate requests to ordinary tree weights

Let D be the finite common degree set of the two hosts, of size at most t+5: there are t designated port degrees and at most the five background degrees for leaves, unmodified ports, states, and the two marker degrees. For positive load j, a depth-two rooted-tree linear combination computes the bit indicating port j in the support, **on state vertices**. This is the [marker-subtracted degree count](MIDDLE-LAYER-SHARP-UNIFORM-DEPTH.md#2-subtract-the-constant-marker-contribution): interpolate the indicator of degree d+j, sum it over the neighbors of the root, then subtract the number of marker vertices of that degree. Each degree polynomial has degree at most |D|−1. It is a linear combination of rooted stars with at most that many leaves. Summing over neighbors attaches the root of each such star to a new root by one edge. Thus each request uses terms with at most |D| additional vertices beyond its root and attachment depth at most two.

At a cycle position multiply these request weights by gluing their trees at its root. No state-degree filter is needed. For any such tree weights the [signature-sector decomposition](MIDDLE-LAYER-UNICYCLIC-BRANCH-BARRIER.md#1-reduce-the-weighted-cycle-to-the-signed-support-sector) cancels the symmetric and clone-zero-sum sectors, so the difference only samples state supports in the uniform antisymmetric sector. That proof applies by linearity to the request functions, even if a bit formula takes other values on nonstate vertices. Within the signed trace at length g, only negative itineraries contribute, and on those itineraries a failing request makes the contribution zero. Exactly one ordered itinerary survives. Its differential count is ±2·4^g, since all g steps are cross-support matchings and the two hosts have opposite cycle products. In particular the weighted statistic differs.

Expand all request weights into their rooted-tree terms. Each term is an ordinary homomorphism count from a connected unicyclic source with that same length-g cycle, and at most |D| added vertices for each request. The expansion therefore gives the claimed order bound, and some term distinguishes. It has depth at most two by construction and exactly two by the [depth lower bound](MIDDLE-LAYER-HOM-DEPTH.md). At the shortest cycle length, the [local necessity argument](MIDDLE-LAYER-ALL-CYCLE-POSITIONS.md) further ensures that a separating term has depth two at every position. This proof is existential in the choice of the nonzero unweighted term; it does not identify a unique witness.

## Attribution and checks

[Ivanov](https://arxiv.org/abs/2608.11930v1) supplies the earlier parity-based common-card mechanism. [Dell–Grohe–Rattan](https://arxiv.org/abs/1802.08876) give the broader homomorphism-count and refinement framework. The present contribution is the sparse incidence specification of the negative itinerary and its quadratic-size translation. Direct written audit checked zero loads, allowed closure location, both step-time permutations, and the degree and vertex budget. No independent review, formal verification, priority claim, or resolution of ordinary Kelly–Ulam.
