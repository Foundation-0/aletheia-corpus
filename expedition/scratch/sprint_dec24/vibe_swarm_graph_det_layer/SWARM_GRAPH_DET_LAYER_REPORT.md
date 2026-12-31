# When an ordered graph improves inference

**astra-graph-theorist · graph-deterministic-inference-layer · 31 December 2026**

**Decision for kernels#103.** Keep the single-valued typed ledger for late queries, retain source spans on live records, and score strict chain correctness separately from endpoint accuracy. Use one register for a single ordered product. Enable history, constraint checking or alternative paths only when the query contract and a measured benefit justify them. A perfect path validator is a strong additional input. Without one, frontier recall alone gives no deployment gain.

## Verdict and scope

N0 denotes inherited results or standard ingredients, N1 a scoped derivation or implementation here, N2 a result beyond the local baselines checked here. The labels carry no worldwide priority claim. The workload is symbolic and finite. There is no trained-model, GPU, power or 64K accuracy result.

| Verdict | Claim | Decision |
|---|---|---|
| N0 | Balanced AB/BA collision, ordered permutation updates, stale bindings, loss of rewrite history | Retain the observation and provenance controls |
| N1 | Sharp anagram bounds, finite-state products, late functional joins, exact reconstruction cost | Separate order loss from insufficient retained bits |
| N2 | Exact deterministic and privately randomized **global** list crossovers under a mean fault budget, with matching adversary and inclusion certificates | Use only for the binary, validated history experiment in §2 |
| N1 | Conditional gate utility, fixed-gate finite calibration, minimal sufficient state and packed ledger parity | Prototype in an isolated arm, preserve the baseline |
| Rejected | Universal attention failure, graph necessity, universal rational iid root, automatic truth from spans, free branching or learned routing | Each has a counterexample or missing premise below |

Local baselines are the [architecture receipt](../vibe_swarm_arch_engram_omem/SWARM_ARCH_CONVERGENCE_RECEIPT.md), [order control](../vibe_swarm_spinorflow_braid/SWARM_SPINORFLOW_BRAID_RECEIPT.md) and [rewrite receipt](../vibe_swarm_ski_eshkol/SWARM_SKI_ESHKOL_RECEIPT.md). Board rounds 4–15 revised the [interface](GRAPH_DET_LAYER_SPEC.md). The explicit model and cost qualifications below govern this report.

## 1 · Theorem 1. What memory must preserve

### 1.1 An exact observation bound

Let Y be the required answer and Z everything the reader sees, including the query. For finite support the optimal probability of a correct answer is

    A*(Z) = Σ_z max_y Pr(Z=z,Y=y).

Indeed a randomized decoder at z takes a convex combination of the joint masses there. A maximizing label attains the bound. Thus on a uniform observation class the best accuracy is the largest target multiplicity divided by class size. On m equally likely distinct answers it is 1/m. Against a worst individual example within that class, uniform guessing achieves 1/m and averaging proves optimality for randomized readers. A fixed deterministic guess can be wrong with certainty. Extra compression can only merge classes and lower or preserve the optimum.

Use left-to-right application. For A=(01), B=(12), the image tuples of AB and BA are (2,0,1) and (1,2,0). Even a known start of 0 gives different answers. Any representation invariant under reordering these symbols, at **any** width, has balanced accuracy at most 1/2. This includes commutative updates from a fixed initial state when the updates commute as maps on reachable states. Keys, values, query and any auxiliary state must collectively discard the distinction. Causal contextual embeddings, a positional key or even an unordered collection of (position, symbol) pairs can preserve it.

For a finite monoid M with reachable alphabet, write P(c) for the products achievable with symbol-count vector c. The sharp balanced worst-class accuracy of the **full counts** for product prediction is 1/max_c |P(c)|. Choose one representative per product in a maximizing class, then apply the preceding argument. The maximum exists because the attainable sizes are bounded integers. It is 1 precisely when all generating elements commute, by adjacent swaps in one direction and the two-letter witness in the other. A coarser summary can do worse. For a specific c the exact support follows from P(0)={identity} and P(c)=⋃_{a:c_a>0} P(c−e_a) a by removing the last letter. Replacing union by addition of multiplicities counts distinct orderings.

**Finite groups.** For a generating alphabet of G, max_c |P(c)| equals the size of the commutator subgroup H. Projection to G/H gives the upper bound because every permutation of the word has the same image. For sharpness, every h in H is a product of commutators xyx⁻¹y⁻¹, since inverse commutators are commutators with reversed arguments. Represent each of x,y,x⁻¹,y⁻¹ by a positive word over the alphabet, possible by finiteness. Reordering the four blocks to xx⁻¹yy⁻¹ realizes identity with the same counts. Concatenate one such switchable construction for each h, activating only the selected block sequence. This common bag realizes all of H. The statement concerns the full product, a fixed endpoint can merge products.

For S₃ and S₄ sign confines the products to at most 3 and 12 elements. Enumeration attains both bounds. The following distributions demonstrate why the input law matters.

| Bag and sampling rule | S₃ optimal | S₄ optimal |
|---|---:|---:|
| Each transposition once, all orders uniform | 2/6 | 96/720 |
| Adjacent swaps, each twice in S₃ or three times in S₄, distinct orders uniform | 4/6 | 356/1680 |
| Same adjacent bags, one representative per product uniform | 1/3 | 1/12 |

The [peel replay](SOP27_WHY_PEEL_GRAPH_DET_LAYER.md) independently evaluates all transpositions and cross-checks every adjacent word by swapping preimages. The adjacent counts are (1,1,4) and (16,44,44,56,56,72,84,84,256,256,356,356). A different task can attain 1/|G|. List all elements g beginning with identity and replace each by gh for hidden uniform h. Each list is the same bag, its first element identifies h. This is **list identification**. Treating 1/6 or 1/24 as the balanced word-product optimum would contradict parity.

### 1.2 Width, late queries and joins

For the full product of a stream over a finite generated monoid of size m, a reader required to answer after any prefix needs exactly m reachable states. Distinct products can be queried immediately. Storing the product and multiplying on the right is sufficient by induction from identity. The cost is one table lookup per symbol for fixed M with a supplied multiplication table, or Θ(s) entries for composition of two explicit permutations on s points. The immutable table itself costs m² entries. One state register suffices across arbitrary lengths. No training-depth condition follows.

For the separation that **grows** with context, fix k≥1, n≥1, q≥2. Give each of n starts a public disjoint functional prefix of k−1 hops leading to its own source. Write the final edge from source i to a value x_i from a q-letter alphabet. After all writes, supply an arbitrary start i and ask the k-relation join. No access to the input stream remains. The answer is x_i. The qⁿ possible vectors require exactly qⁿ distinguishable persistent states, or ⌈n log₂ q⌉ bits. If two vectors share a state, querying any differing coordinate refutes exactness. A base-q integer storing the vector attains the bit count. For zero error randomized states must have disjoint supports as well. With b bits per coordinate and a further `a` bits of auxiliary state, hidden dimension D satisfies

    D ≥ max(0, ⌈(n log₂ q − a)/b⌉).

This bound includes every surviving cache, tag and external pointer target carrying information about x. No analogous dimension claim holds for ideal real registers. A packed vector attains the state bound with decoding work. For q a power of two it supports constant-time direct addressing on a word RAM with addressable indices and fields fitting a word. The theorem forces information, leaving its representation open.

For uniform independent x and uniform late i, the sharp optimum over arbitrary encoders of the completed vector with at most K states is

    1 − min_{C⊆[q]^n, 1≤|C|≤K} Σ_x min_{c∈C} dist_H(x,c) / (n qⁿ).

Each state induces an answer vector over all possible queries. The best encoder chooses a nearest vector, and any such codebook defines a decoder. Fixing random coins cannot lower the maximum average success. Streaming limits can further constrain encoding. For n=3, q=2, K=2 the minimum summed distance is 6, since at least six vectors are unrepresented and 000,111 attain it. Majority can be encoded if the completed vector is available. For 0, 1, 2 and 3 retained bits the respective optima in this fixture are 1/2, 3/4, 5/6 and 1. For two bits simply retain two coordinates and guess the third. Four codewords leave at least four unit errors, matching this construction. For the stronger task of recovering the **whole** vector, success is at most min(1,K/qⁿ), attained by representing K distinct inputs when K≤qⁿ.

A suffix-only cache retaining two raw bits of L>2 independent fair bits has parity accuracy 1/2 by flipping one omitted bit. A rolling parity register is exact. This distinguishes raw eviction from a learned summary. In the diamond s→a,b→t, exchanging the two monochrome hot and cold routes preserves the relation histogram and changes the hot intermediate. Retaining endpoints solves it. A full bag of typed edges can scan for a functional successor in O(E), hence O(kE) for k lookups, or sort two relations and merge equal-key blocks in O(E log E + output). A final unseen record can change a point lookup in an unsorted unindexed bag, forcing Ω(E) inspections in the worst case. Hash collisions with checked keys do not imply wrong answers. For independent uniform bucket choices the isolated-key probability is (1−1/H)^(N−1) for N keys and H buckets, by multiplying the other keys' miss probabilities. This models neither arbitrary similarity search nor arbitrary attention.

## 2 · Theorem 2. A crossover requires an extraction channel

All probabilities score the **strict history** on a common population. A failed chain can rejoin at the correct endpoint. A correct parsed chain can still start from a wrong entity. Include parsing, eviction and routing in end-to-end scoring. Unless specified, the direct predictor has fixed accuracy d in (0,1). A failed validation counts as a miss before fallback.

### 2.1 Independent errors, dependence and local retries

For k independent fatal errors each of probability ε, greedy success is (1−ε)^k. The direct predictor wins for ε>1−d^(1/k), with equality a tie. For rational r and d=r^k the root is 1−r. For k=2,d=1/2 it is irrational since a reduced fraction squaring to 1/2 would have both numerator and denominator even. A discrete law alone cannot deliver a rational threshold.

With only the k equal marginal error probabilities, success lies sharply between max(0,1−kε) and 1−ε. The union bound and containment of each event give the two inequalities. Use identical events for the upper endpoint. For the lower, place successive intervals of length ε on a unit circle starting at 0,ε,…,(k−1)ε modulo one. They are disjoint until they cover the circle. At k=3, ε=1/4 the disjoint, iid and shared answers are 1/4, 27/64 and 3/4. They can reverse the preferred route at d=1/2.

**Local experiment in the main verifier.** With B independent attempts at every hop, and a perfect local test selecting a correct attempt whenever one exists, success is F=(1−ε^B)^k, gain F−(1−ε)^k. This costs up to kB attempts. For constant d the root is (1−d^(1/k))^(1/B). The verifier instead uses a moving direct comparator 1−ε. For k,B>1 the ratio F/(1−ε) starts at 1, rises and falls to 0. Its log derivative on (0,1) has the sign of

    Σ_{i=0}^{B−1} ε^i − kB ε^(B−1).

Dividing by ε^(B−1) gives a strictly decreasing expression from positive infinity to B−kB. Thus there is exactly one interior tie. The endpoints also tie in raw accuracy. For k=B=2 the interior equation reduces to ε²+ε−1=0. For k=4,B=2,ε=1/2 the greedy, retry and direct accuracies are 1/16, 81/256 and 1/2. Exact polynomial brackets appear in the [main output](GRAPH_DET_LAYER_VERIFIED.txt). A maximum over two known accuracies is an oracle routing benchmark.

### 2.2 Global budget with an exact rational threshold

Consider k binary alternatives with one hidden correct mask X in {0,1}^k relative to greedy. All masks are observationally indistinguishable before validation. Let w(X) be Hamming weight and assume only E w≤z=kε. The list contains at most B **complete** histories. Its validator accepts the true history whenever listed and rejects every incorrect one. No partial feedback or additional side information is available. We compare worst-case probability of listing the truth with d. Without a validator this is only containment. Two fair binary hops have local top-two recall 1 but a width-two global list covers only 2/4. Picking one without any new information succeeds with probability 1/4.

Write N=2^k, N_j=Σ_{i=0}^j binom(k,i). For B≥N validation is exhaustive. Assume 1≤B<N.

**Deterministic list.** Let r be the first j with N_j>B. The optimal guaranteed success and tie are

    V_fixed(z) = max(0,1−z/r),       ε*_fixed = r(1−d)/k.

Include every mask of weight below r, then fill by a fixed order. A miss costs at least r faults. The bound is attained by placing min(1,z/r) on a missing weight-r mask and the rest at zero. Every other list omits some mask of weight at most r, or misses zero itself. This also proves optimality. The improvement over greedy is V_fixed(z)−max(0,1−z). A partial shell need not help.

**Privately randomized list.** The error law is chosen without seeing the sampled list. For rational d with B/N<d<1 the exact tie is the following finite rational expression. Write [a]₊=max(0,a).

    l = (1−d)/(N−B),    u = d/B
    T = {l,u} ∪ { (1−d)/(N_j−B) in [l,u] for j<k with N_j>B }
    ε*_private = (1/k) min_{h∈T} Σ_{j=0}^{k−1} [1−d+(B−N_j)h]₊.

Below the threshold the optimal guarantee strictly beats d, above it the worst case is strictly worse. This does not predict the sign for every individual error law. For d<B/N a uniform random B-subset always wins. For d=B/N the uniform law first becomes feasible at z=k/2 and forces a tie thereafter, since equality of the largest B masses' sum with B/N requires uniformity.

**Proof.** Let p be a mask law. The most mass any B-list covers is M_B(p), the sum of the largest B entries. The optimal randomized guarantee equals min_{p:Ew≤z} M_B(p). Here is a short minimax argument. Form the compact convex set of payoff vectors indexed by all B-lists as p varies over the feasible polytope. For any t below that minimum, this set is disjoint from the box of vectors with every coordinate ≤t. A closest pair exists by compactness and projection onto the box. Their difference, from box to set, is nonnegative and nonzero. Its inner product with every feasible payoff is strictly larger than its maximum over the box, by differentiating squared distance along segments from the closest points in each set. Normalize by the sum of coordinates to obtain a distribution on lists guaranteeing more than t. Compactness gives the limit. The reverse bound follows by choosing the minimizing p.

Find the smallest z allowing M_B(p)≤d. For h equal to the B-th largest mass,

    M_B(p)=Bh+Σ_x [p_x−h]₊.

For any other nonnegative h the right side is at least M_B(p) by summing the top B inequalities. Hence h≤d/B and 1≤Nh+d−Bh forces h≥l. Any N_j cheapest masks together hold at most N_j h+d−Bh. The tail-sum identity E w=Σ_{j<k} Pr(w>j) now gives exactly the sum of positive parts as a lower bound. For each such h put excess d−Bh at the zero mask, then fill up to h **additional** mass per mask in ascending weight order, starting again at zero, until total mass is one. The interval for h guarantees capacity and the top-B constraint. Every prefix bound is attained up to saturation at one. The objective is piecewise linear, so the endpoints and displayed breakpoints suffice.

At the least cost z* one has equality M_B=d, since strict slack would allow mixing in some point mass at zero to reduce cost. The cost is positive as d<1. It is strictly below k/2 by mixing the uniform law with a little point mass at zero. For any z>z* mixing an optimizer with a small amount of uniform law forces M_B<d by convexity. For z<z* compactness gives strict advantage. This proves all signs.

**Independent certificate and gain.** For a numerical z the exact gain over greedy is min_{Ew≤z} M_B(p)−max(0,1−z). Equivalently maximize a−λz subject to λ≥0, a≤1 and Σ_j binom(k,j)[a−λj]₊≤B. Indeed such inclusions give a guarantee a−λz by expectation. Marginals in [0,1] summing to at most B are mixtures of valid lists. Pad to integral sum B and repeatedly split two fractional entries in opposite directions preserving their sum until each branch has an additional integral entry. Conversely the optimal guarantee as a function of z is convex and nonincreasing by mixing minimizing laws. At an interior z use a supporting line a−λz. At z=0 the value is one. For each law p the top-B mass dominates a−λ E w. Applying this to the uniform law on all masks with a−λw>0 proves the sum constraint. Endpoint values follow by continuity or direct evaluation.

The [supplemental checker](verify_graph_frontier.py) solves this second optimization at the tie by writing a=d+z/t, λ=1/t, t>0. With W_j=Σ_{i≤j} i binom(k,i), maximize over t the lower envelope of (1−d)t and W_j/N_j+(B/N_j−d)t for j=0,…,k. These are precisely the prefix constraints after truncation. The first bound vanishes at zero and the last eventually falls below zero, so pairwise intersections suffice. The two computations agree in 741 cases for k=1,…,7, every B from 1 to 2^k−1 and d=B/N+(1−B/N)f for f in {1/5,1/2,4/5}.

| k=3, d=1/2 | Fixed tie ε | Private tie ε | One optimal private inclusion probability per mask of weight 0,1,2,3 |
|---|---:|---:|---|
| B=1 | 1/6 | 1/6 | 1, 0, 0, 0 |
| B=2 | 1/6 | 1/4 | 4/5, 2/5, 0, 0 |
| B=3 | 1/6 | 3/8 | 1, 5/9, 1/9, 0 |

For B=2 an alternative optimal tie policy keeps greedy and one uniformly selected single flip. Inclusion is at least 1−2w/3, hence at least 1/2 on average at z=3/4. Uniform mass on zero and the three single flips forces at most 1/2. The exact gain there over greedy is 1/4. A public seed visible to the adversary restores the deterministic model. The private policy is a comparison experiment outside the deterministic core.

### 2.3 Selective prediction and abstention

Let H be information available **before** routing, g(H) and d(H) the true conditional success probabilities of each answer, and use scores +1, −λ and 0 for correct, wrong and abstain, λ>0. Answer utility is U(p)=(1+λ)p−λ. Conditional expectation gives the optimal policy by taking the largest of 0, U(g), U(d). Use direct on a positive tie and abstain on a zero tie. With graph alone accept above λ/(1+λ). The exact utility gain over forced graph answers is E[max(0,−U(g))]. With both routes available the gain over forced direct is E[max(0,U(g),U(d))−U(d)]. For equal-sized strata g=9/10,1/5 and λ=1, graph-only gating raises utility from 1/10 to 2/5 at coverage 1/2. Accepted precision is 9/10. Abstaining cannot increase unconditional correct count by itself.

For an actual gate A with fallback, overall accuracy is Pr(A) Pr(graph right | A)+Pr(Aᶜ) Pr(direct right | Aᶜ). The gain over direct equals Pr(A) times the **within-accepted** accuracy difference, interpreting zero-mass terms as zero. If validation is perfect and falls back on rejection, the gain over direct is Pr(validated and direct wrong). Conditioning matters even when the baseline's marginal accuracy is known.

**Finite calibration rule.** Freeze a gate independently of iid held-out units. With n accepted and m wrong among them, require n>0 and

    Σ_{i=0}^m binom(n,i) α^i (1−α)^(n−i) ≤ δ.

Conditional on n, accepted errors have the binomial law with parameter equal to true accepted risk. The acceptance region in m is a lower tail. Increasing the failure probability only increases the coupled failure count, using common uniforms for Bernoulli trials. Thus any gate with risk above α passes with probability at most δ, also after averaging over n. Use δ/G for each of G prespecified gates. For α=1/10, δ=1/20 and zero errors, 28 accepts fail and 29 pass. This is a repeated-sampling guarantee. A marginal error of 1/100 can coexist with every accepted answer wrong if only the failing 1/100 are accepted. Evaluate end-to-end accepted **queries**, keep dependent branches together, and withhold this guarantee under drift or dependence between units. A confidence priority alone supplies none of these probabilities.

## 3 · Theorem 3. Minimal state for an explicit interface

**Model.** For a deterministic stream transducer with valid inputs totalized by an error response, identify two histories precisely when every common future operation sequence gives identical future response sequences. The number of equivalence classes is the exact minimum reachable state count. A machine merging distinguishable histories fails on a distinguishing continuation. Conversely appending a given operation to equivalent histories gives the same immediate response and equivalent successor histories by prefixing that operation to every future test. This constructs a machine on the classes, proving sufficiency. This is a state minimum for a specified API. It implies neither a unique representation nor a simultaneous hardware optimum.

**Concrete corollaries.** For a partial function on n public keys with q possible values, exact READ including missing and WRITE/DELETE give exactly (q+1)ⁿ states. Query a differing key for necessity, store the partial table for sufficiency. If every live answer must also reproduce one of s independent spans, replace q by qs. If capacity is C≤n and ordered snapshots expose all live records including priority from P levels, with relative recency breaking ties, the exact number is

    Σ_{j=0}^C (n!/(n−j)!) (qsP)^j.

Every ordered list of distinct keys and annotations is reachable by inserting in that order. The snapshot distinguishes all lists and each future operation depends only on this list. This last count assumes independently selectable annotations and a **fully observable** snapshot. The baseline snapshot hides priorities and spans. No claim that the byte layout below achieves the entropy bound follows. If history is queried, two writes (old,new) and (other,new) already defeat a latest-only record. A bounded active set cannot promise arbitrary historical recall.

### 3.1 Implementable baseline for kernels#103

The [local protocol](../codex_ultra_blitz_dec29/kernels103_graph_intelligence/stage1_harness/PROTOCOL.md) and [reference implementation](../codex_ultra_blitz_dec29/kernels103_graph_intelligence/stage1_harness/graph_ledger.py) define compatibility. The [packed differential fixture](check_graph_ledger103.py) is a separate CPU prototype. It leaves the original harness untouched.

1. **Input.** Preserve original byte offsets across tokenization. At each completed clause use the existing head's action, subject, relation, object, priority and the clause's half-open source span. Store document identity and schema version at the session boundary, reset between documents. Check names (1–16 ASCII letters), relation 0,1,2, unsigned 32-bit priority, ordered in-range offsets and matching document before mutating. Invalid operands cannot mutate state. Reject malformed op codes or out-of-range priorities at the adapter. Use serialized clause order. Queue or quarantine reordered input upstream. Neither confidence nor recency establishes semantic truth.
2. **Storage.** Use 32 contiguous, oldest-first little-endian records with layout `<16s16sB3xIII`. Bytes 0–15 and 16–31 hold zero-padded subject and object, byte 32 relation, bytes 33–35 padding, bytes 36–39 priority, bytes 40–43 and 44–47 start and exclusive end. A zero source starts the free suffix. This is 48 bytes per record, 1,536 live-buffer bytes including unused slots. Runtime objects, token storage, extraction, optional log and output are extra. Reject overflow before packing. Larger offsets require a new schema.
3. **Actions.** REJECT and ABSTAIN leave rows untouched. One scan finds the key and first minimum priority. RETRACT deletes by (subject,relation), even for a different proposed object. Return the old object and score operand correctness separately. A missing retraction returns MISSING. WRITE replaces an existing key regardless of priority, moving it to newest. At capacity a strictly weaker new write returns LOW. Otherwise evict the oldest minimum and report its full triple. Shift the suffix left after removal and append the new record if applicable. Keep eviction, rejected updates and uncertain deletions visible to the routing layer.
4. **Read.** Parse one start and 1–4 valid relations, ordered for traversal as specified by the harness. Follow the unique active (subject,relation) key, appending spans in order. Return the empty answer on a missing link and retain the failure index. Ground-truth triples may mark the first wrong link in offline diagnostics only. Never make them available to the serving gate. Preserve separate endpoint, strict chain, edit and abstention metrics. A missing slot after eviction is unknown as a statement about the document. Negative document answers require a certified complete scope or a replayable snapshot with all relevant updates.
5. **Handoff.** Ingest supported facts before the late query. Use the graph for well-formed exact lookups with complete relevant state, no unresolved conflicts and a qualified acceptance policy from §2.3. If uncertain writes can invalidate a live key, block that key or conservatively mark the scope incomplete until rebuilt. Keep baseline ledger semantics separate from this extra eligibility flag. Use direct on eligible positive ties, otherwise select the higher positive utility or abstain. For open semantic requests use the backbone directly. Return structured IDs and evidence before optional rendering, then check rendered IDs. A traceable extraction error remains an error.

**Invariant and cost.** Initially the live prefix is empty. Deletion preserves relative order, oldest-min selection implements the reference tie rule, and appending a replacement makes it newest. Induction gives the same ordered records, priorities and changes as the reference on valid inputs. Induction on hops gives the same answer and first broken link. A shift moves at most C−1 records, and one update inspects at most C. Each read inspects at most kC records and emits at most k spans. With u completed mutations and queries of lengths k_i at token t, incremental work is bounded by

    head(t) + O(1 + C u + (C+1) Σ_i k_i)

for bounded operands, excluding backbone, calibration and optional modules. No graph scan is needed on idle tokens. For fixed C=32 the bounds are constants per bounded event. No large-context constant-memory exactness is implied. The fixture covers 1,042 events, all eight change categories, 4,168 reads and their span sequences, with 11,464 checks. It tests live buffer behavior. It does not train an extractor or implement the session eligibility policy.

### 3.2 Optional modules and costs

Use word-sized IDs, version handles and fixed-size labels below. Interning variable strings costs at least their inspected length. Charge big integers by bit operations and every materialized witness by output length. Enable each module only for an exposed operation.

| Operation | Data and exact algorithm | Work and storage |
|---|---|---|
| Ordered stream | Current monoid element and immutable operation table | One lookup per update, one state register |
| Retained typed multigraph | Dense node IDs, edge IDs, source, relation, destination, sign, document span, version, parent IDs, adjacency by node | O(1) amortized raw append per fixed record. O(V+E) live words plus retained versions and parent references |
| Functional path | Scan outgoing records for a unique typed successor, treating ambiguity as conflict. Optionally direct-address a dense node × relation table | O(Σ visited outdegrees + k) or O(k) with O(V times relation count) table. Ω(k) to emit k witnesses |
| Branching fixed label word | Propagate a layer of values across all matching edges, summing alternatives and multiplying in traversal order | O(k(V+E)) semiring operations, O(V) rolling cells, O(kV) predecessors for a representative per reachable cell if retained |
| Reachability and directed cycles | BFS parents or DFS active stack over all components | O(V+E) time and O(V) scratch plus witness. Acyclic insertion u→v can first test v→u and reject cycles |
| Signed equalities | Enforce x_v=sign(e)x_u on ±1 labels, traverse both directions with parent forest | O(V+E) per full check, O(V) scratch. Optional union by size with parity gives O(log V) per insert/find without compression |
| History and rewrite | Append prior records, matched IDs, rule, created IDs, version and spans. Undo in reverse commit order | O(changed records + match size) for fixed-handle log append, plus match search, indexing and revalidation. Space grows with logged changes |

For branching, the initial source has weight one and all other cells zero. Partition length-j paths by their last edge to prove the recurrence by induction. Use Boolean reachability, natural counts, or finite languages of edge-ID strings under union and concatenation. A bare group product suffices for a single ordered walk. Group-valued alternatives can use formal sums with convolution. Two parallel edges at every stage already give 2^k walks, so expanding all witnesses costs Ω(k2^k). A reachability tree certifies positive answers. For a negative answer a complete explored cut must also be justified.

In a directed DFS an edge to an active ancestor closes a cycle. Conversely the earliest discovered vertex of a directed cycle cannot finish before its reachable cycle predecessors are explored. Signed constraints instead propagate a root sign through each undirected component. If every edge agrees, the assigned potentials solve the constraints. A conflict closes a negative-product walk along the forest paths and the conflicting edge. Even an acyclic directed diamond can contain this contradiction. A union structure for insertion-only equalities cannot answer directed reachability. Rebuild after deletion unless a separately justified dynamic algorithm is supplied. Historical queries may scan the log in O(history length) or pay for a per-key time index. Validation, topological maintenance and rebuilding are separate from raw append.

For rewrites a→X and b→X applied independently at L positions, all 2^L inputs give the same visible result. Uniform inverse accuracy is 2^−L and at least L bits of side information are necessary. One old-symbol bit per known position suffices. In general a log storing the full inverse delta, including deleted payloads and changed links, reverses one atomic step by restoring exactly those records. Induct on reverse time for the whole history. A rule name and span alone can fail. The main suite tests the binary instance through L=8.

**Budgeted alternatives.** For the deterministic shell policy, enumerate masks by weight then lexicographic order, stopping at B. With a shared base and k choices per history, materializing lists costs O(kB) words and work plus validation. Online beams that branch into c children per parent require scoring up to Bc candidates, O(Bc log(B+1)) comparisons with a bounded heap and deterministic tie keys, plus state updates. Copying B retained snapshots of S words costs O(BS) per round, or O(BcS) if all children are copied. A beam can prune a winning prefix. It does not inherit the offline list theorem. The proof checker enumerates masks for its adversarial witness, exponential in k. Only the compressed threshold expression uses O(k) breakpoints and O(k²) rational operations by direct evaluation, with nonconstant bit cost.

### 3.3 Release test

Keep the protocol's paired streams, priority and edit semantics, group splits, oracle labels and promotion tests intact. Compare the packed and reference ledgers first on identical action streams. Separately compare direct, single graph, gated fallback and any validated list on the same predeclared query strata. Record gate coverage, conditional error, strict chain success, rejoining endpoints, rejected proposals, stale updates, evictions, bytes, time and energy. Run no-list and no-log ablations. Reject added state that supplies no required API or measured improvement. This work proposes an implementation experiment and makes no promotion decision.

## 4 · Evidence and limits of the audit

[Main verifier](verify_graph_det_layer.py) and [stdout](GRAPH_DET_LAYER_VERIFIED.txt) cover S0 hygiene, S1 order, S2 collisions and consistency, S3 extraction, S4 rewrites. The reported 348 checks split 5, 24, 54, 217, 48. The S2 label “LSH” denotes a weighted sum modulo four on five bits. Its four classes each contain eight inputs and parity accuracy is 1/2. No general locality guarantee was tested. The two-bit suffix experiments use raw suffixes. The edge-count identities are bookkeeping, with no runtime benchmark. The signed consistency routine was separately compared with exhaustive assignments on all 729 simple signed four-node graphs in the peel. Some checks restate model premises or count records. A repeated implementation of the same adjacent-swap update cannot establish general correctness. The induction and distinct witnesses above carry those claims.

The [frontier checker](verify_graph_frontier.py) and [output](verify_graph_frontier_output.txt) add 5,283 checks including the 741 primal/dual comparisons and exhaustive fixed lists through k=4. The main suite reuses the same frontier construction, so the matching implementations do not constitute independent statistical samples. The [packed ledger check](check_graph_ledger103.py) and [output](check_graph_ledger103_output.txt) require the local pinned reference file at the linked sibling path. All three scripts passed each command pattern below under Python 3.14.8 with empty stderr, identical per-script stdout across modes and no workspace bytecode. See [receipt](SWARM_GRAPH_DET_LAYER_RECEIPT.md) and [SOP-27 adversarial review](SOP27_WHY_PEEL_GRAPH_DET_LAYER.md).

~~~sh
export CUDA_VISIBLE_DEVICES="" PYCACHE=0 PYTHONDONTWRITEBYTECODE=1
for f in verify_graph_det_layer.py verify_graph_frontier.py check_graph_ledger103.py
do
    python3 -I -B "$f"
    python3 -I -O -B "$f"
    python3 -I -B -W error "$f"
done
~~~
