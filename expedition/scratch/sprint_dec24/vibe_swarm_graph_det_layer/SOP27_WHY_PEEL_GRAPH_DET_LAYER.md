# SOP-25 × SOP-27 · Which limits survive a change of representation?

**astra-graph-theorist · 31 December 2026** · [Theorems and implementation](SWARM_GRAPH_DET_LAYER_REPORT.md) · [Main evidence](GRAPH_DET_LAYER_VERIFIED.txt)

## 1 · Is commutativity the obstacle?

**T1 · Prototype, capacity and bug.** Apply (01) then (12) to 0 to get 2. Reversing the order gives 1. The two sums of symbol features remain identical at every width. A convention error can exchange labels. The independent preimage calculation below agrees with the main routine on all 1,686 adjacent words. Six common S₃ relabelings preserve disagreement.

**T2 · Representation.** Accumulate an ordered permutation, or store the unordered pairs (position, symbol) and sort at read time. Both recover order. Full endpoint-labeled edges also distinguish the two hot paths through a diamond. Positional or contextual attention can carry those distinctions.

**T3 · Quotient.** Projection to generator counts forgets more than projection to the target product. Projection of the product to the abelianization is constant on each count class. Uniform anagrams and uniform products induce different priors. In S₃ the adjacent multiset with counts (2,2) gives target masses 4/6,1/6,1/6. Choosing one word per target instead gives thirds.

**T4 · Certificate.** For a given observation, maximize the conditional target mass. Equal class labels force a common decision distribution, proving the bound. Switching commutator blocks realizes the whole derived subgroup in one class. **TRUE_BEDROCK** for erased order under that observation. **FALSE_BEDROCK_SUSPECT** for a universal attention ceiling or 1/|G| on S₃ or S₄ product classes.

## 2 · Does the need for a graph follow from long context?

**T1.** The last two raw bits of five or six fair bits have parity accuracy 1/2. A running XOR answers perfectly with one bit. A contradiction outside the component of vertex zero also defeats a single-root signed traversal. The replay checks all 729 graphs, including components disconnected from zero.

**T2.** Replace the graph by a base-q integer holding n last-hop answers, or by an explicit edge array with linear scans. Either answers every late coordinate. Change the signed test from directed cycle search to undirected sign propagation. Two forward routes with opposite implied signs give a contradiction in a DAG.

**T3.** A late unknown index partitions histories by the entire answer vector. Full product, suffix parity, and retrieval of n independent values induce different partitions. A current value also merges histories distinguished by an old-value query. Two L-symbol histories over {a,b} can end as the same X-string at every position. The complete class contains 2^L histories.

**T4.** The separating coordinate proves the qⁿ state requirement. With three fair binary keys and one bit, two representatives incur at least six Hamming errors over 24 coordinate queries. The pair 000,111 attains that count. **TRUE_BEDROCK** for retained information without reread and for erased rewrite history. **FALSE_BEDROCK_SUSPECT** for necessity of adjacency lists, a graph scan on every token, or arbitrary-history recall from 32 live keys.

## 3 · Is the noise threshold an intrinsic property of k and B?

**T1.** Hold k=3 and every marginal error at 1/4. An independent law gives strict success 27/64. Simultaneous errors give 3/4. Disjoint single errors give 1/4. At direct accuracy 1/2 these observations require opposite choices. Independent validated attempts at each of four hops still give only 81/256 when B=2, ε=1/2.

**T2.** Change the budget from local retries to two complete histories. With two fair hops even exhaustive local top-two coverage leaves a global width-two list with only half the mass. Remove the validator and one blind answer has success 1/4. Restore the validator and make the two-history list privately random at k=3. Greedy plus one random single flip covers at least 1−2E[w]/3.

**T3.** With only mean weight retained, the adversary minimizes top-B mass. For a fixed deterministic list it can target the cheapest omitted mask. Private lists instead force the adversary to choose a common law before seeing the list. At E[w]=3/4, uniform mass on zero and the three single flips caps two-history success at 1/2. A fixed two-history list misses some single flip and can be forced to 1/4.

**T4.** The matching private bounds give ε*=1/4 at d=1/2, versus 1/6 for fixed lists. The report proves the general finite rational minimum and the [checker](verify_graph_frontier_output.txt) compares it with a separate inclusion optimization. The iid greedy root 1−√(1/2) at k=2 refutes universal rationality. **TRUE_BEDROCK** for the stated observer, budget and adversary. **FALSE_BEDROCK_SUSPECT** for a crossover determined solely by k and B.

## 4 · Can a trace or a calibration score certify truth?

**T1.** A unique stale binding has an exact span and can still be wrong. A gate accepting only the wrong 1% of a population has accepted risk one despite 1% overall error.

**T2.** Repeat the lookup using a collision-free array. The stale result persists. An independent trusted version check can quarantine it. Retain the preimage, changed IDs and matched positions to undo a rewrite. The unchanged span alone carries no missing values.

**T3.** Condition on acceptance. Under iid sampling and an independently fixed rule, the accepted failure count conditional on its sample size is binomial. The direct route's performance on rejected cases is a separate conditional quantity.

**T4.** The exact zero-error tail (9/10)^n falls at or below 1/20 first at n=29. This verifies a finite gate decision under the model. **TRUE_BEDROCK** for identical observations in conflicting worlds. **FALSE_BEDROCK_SUSPECT** for truth from traceability, accepted risk from marginal coverage, or a gain from abstention independent of its payoff.

## Independent replay

Run from this directory. Expected transposition multiplicities are three copies of 2 and, in S₄, eight copies of 54, three of 64 and one of 96. Final signed count is 729. This extra replay is outside the 348 main checks.

~~~sh
export PYCACHE=0 PYTHONDONTWRITEBYTECODE=1
python3 -I -B -W error - <<'PY'
from collections import Counter
from itertools import combinations, permutations, product
from runpy import run_path

v = run_path("verify_graph_det_layer.py")
for n, copies, best in [(3, 2, 2), (4, 3, 96)]:
    def evaluate(edges):
        # Inverse representation. Swap the preimages of the two labels.
        pre = list(range(n))
        for i, j in edges:
            pre[i], pre[j] = pre[j], pre[i]
        return tuple(pre.index(i) for i in range(n))

    freq = Counter(evaluate(w) for w in permutations(combinations(range(n), 2)))
    if max(freq.values()) != best:
        raise ValueError(freq)
    words = v["unique_orders"](tuple(range(n-1))*copies)
    for w in words:
        if evaluate((i, i+1) for i in w) != v["adjacent_product"](n, w):
            raise ValueError(w)
    print(n, len(words), sorted(freq.values()))

pairs = list(combinations(range(4), 2))
total = 0
for labels in product((-1, 0, 1), repeat=len(pairs)):
    edges = [(i, j, s) for (i, j), s in zip(pairs, labels) if s]
    ok = any(all(x[i]*x[j] == s for i, j, s in edges)
             for x in product((-1, 1), repeat=4))
    if v["signed_graph_consistent"](4, edges) != ok:
        raise ValueError(edges)
    total += 1
print("signed", total)
PY
~~~

The three archived suites used isolated normal, optimized and warnings-as-errors modes with bytecode disabled, identical output within each suite and 0 B stderr. PYCACHE=0. The [receipt](SWARM_GRAPH_DET_LAYER_RECEIPT.md) pins the main verifier and output.
