# SOP-27 Why-Peel · M2ML-10 · Which reservation buys which guarantee?

BEDROCK_MARKER: YES

Work backwards from a dispatcher able to explain a rejection. Given a fixed permutation and service contract it should return a violated path, the head that cannot fit, or a schedule meeting the deadline. A test ending with a lower mean time cannot give that certificate.

## L0 to L5

| Level | Why is this the relevant question? | Operation and obstruction |
|---|---|---|
| L0 | Why separate the pools? | Colocation can charge interference. With no penalty, a fixed split wastes decode capacity before the first handoff and loses on every finite positive batch. |
| L1 | Why can a throughput balance miss the last decode? | The last job follows a path through work already in service. The maximum of the aggregate loads forgets pipeline fill, drain and the two interface positions. |
| L2 | Why does a faster link sometimes fail to change the answer? | Every path has a compute intercept. If one already reaches the deadline, even zero wire cost cannot give strict improvement. Token gaps can independently make the intersection empty. |
| L3 | Why does a transfer queue change the set of paths? | A reservation lasts until decode departure. Forced releases create zero-time precedences from earlier departures to later reservations. These can take the critical path back through prefill. |
| L4 | Why is one release index sufficient? | FIFO makes the freed jobs a prefix. Positive integer weights make its sum increasing. The first prefix removing the deficit dominates all earlier release times. Reordering just one stage destroys that prefix. |
| L5 | Why are deadline and progress thresholds exact? | A legal time is an upper bound on every source path in a finite acyclic precedence order. A path survives iff every required interval exceeds the usable capacity, equivalently its smallest label exceeds it. Independent atomic weights and monotone prefix subtraction are the entire storage assumption. |

The algebra at L5 gives both directions. If a path is late and survives, the deadline fails. If no late path survives, assigning each vertex its longest surviving prefix gives a feasible schedule provided each individual item fits. All witnesses and boundary cases appear in [the derivations](pd_disagg_tropical_kv/THEORY.md).

## Laws 2, 3, 4 and 5

**Steelman and repair.** The [source portal](https://github.com/mit-han-lab/EvolvingInfra/tree/5312a6809652c7562b36ffdcb36546f6ddf030c1) is a dynamic architecture with role switching and shared cache. Preserve its useful question of when isolation pays. Vary the interference penalty, give the separated arm complete foreknowledge and solve both discrete and continuous allocations. Also give the baseline the clean serial bound. Finite bandwidth, imbalance and an unfavourable token tail survive those repairs. A failure in this permutation shop cannot falsify a trace measurement or the stronger strategy of choosing colocation on demand.

**Adversarial evidence.** [Predetermined synthetic design](pd_disagg_tropical_kv/PLAN.md) and [all results](pd_disagg_tropical_kv/certificate.json). 20 held-out seeds, no training. FALSIFIED unconditional dominance, unconditional outer Johnson even under the small-transfer hypothesis, a permanent-deadlock test based only on current free space, and the two aggregate split prescriptions as finite makespan laws. The repaired augmented Johnson rule is sufficient under either one-sided bound in the unblocked shop. A separate clock implementation replays 100,800 candidates. Source mutation tests require the specific failure under optimisation. Initial guard sweep killed 23/26 because a valid zero-pin test was missing and a positive capacity check followed from the positive-item guard. Added that boundary witness and removed the redundant predicate. Final sweep of admission guards killed 24/24. This coverage number is scoped to admission. The study adds 18 targeted mutations across modules, 14 rejected malformed requests and independent integer checks of all continuous supports.

**Novelty ceiling.** N0 includes [Johnson sequencing](https://ideas.repec.org/a/wly/navlog/v1y1954i1p61-68.html), [blocking flow shops](https://research.utwente.nl/en/publications/flow-shop-problems-with-intermediate-buffers/), [paged allocation](https://arxiv.org/abs/2309.06180), [bandwidth-aware placement](https://www.usenix.org/conference/osdi24/presentation/zhong-yinmin), max-plus path expansion and one-dimensional interval intersection. N1 here means the scoped composition of weighted suffix cuts, exact deadline capacities, joint path budgets and a two-path split witness. No global priority claim. All evidence is local mathematical argument, finite CPU tests or hosted replay. Live latency, trace reproduction, adversarial online scheduling and machine-checked proofs remain outside scope.

**Bare operators.** A precedence DAG carries additive nonnegative times and threshold-labelled optional edges. Max takes competing paths, addition extends them, minimum takes the weakest edge in each threshold chain. Replacing token units or rescaling all time units preserves the order tests when every rate and deadline is transformed consistently. Page rounding does not commute with addition across separately allocated requests. Replacing an upper envelope with its aggregate-load floor does not commute with minimisation. The earlier capped-simplex analysis supplies the admission inequality and the earlier upper-hull work supplies active-path reasoning. A reset horizon for a finite controller supplies no bound on these waiting times.

## Neighbor excavation

* **U-1 · Production lines.** Replace KV weights with pallet volumes. FIFO departure preserves the same interval labels. A job unloading out of order falsifies the single-prefix reduction. Test against a resident-set simulator.
* **U-2 · Network calculus.** For a finite deterministic burst, intersect each path's bandwidth half-line with per-packet deadlines. Shared variable-rate links break additive service times. Test two schedules with equal mean bandwidth and a blackout covering only the critical transfer.
* **U-3 · Compiler memory planning.** With serial producer and in-order consumer, compare peak live bytes with minimum bytes preserving the critical path. The three-job example separates these quantities. Aliasing and reuse require a union of live blocks.
* **U-4 · Convex resource allocation.** A single split needs at most two active paths. For three adjustable pools the simplex has dimension two and a stationary certificate can need three gradients. Test affine independence before trying to use the pair algorithm.
* **U-5 · Online cache management.** A fixed growth bound converts future demand into a binary weighted admission decision. Unknown growth can strand two active jobs each needing one last page before release. A potential next test reserves completion headroom for one decoder and charges retries explicitly.

The second question raised by the no-wait counterexample is [which blocking edges can safely be ignored](SOP27_WHY_PEEL_M2ML10_PD_DISAGG_TROPICAL_KV_D2.md).
