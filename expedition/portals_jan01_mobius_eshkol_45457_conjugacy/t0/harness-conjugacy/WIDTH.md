# Internal generation and minimum width

The reference software Lisp machine $T$ has a single generating value. With three live value slots, a fixed loop starting from that value can present every request, execute every successful call and replace its own controller on every cycle. No machine universal on readable data can meet this specification with fewer slots.

A pair of synchronized copies of $T$ reaches both minima and is not isomorphic to $T$. The result identifies an optimal cost for this interface. It does not single out one architecture. The [recovery test](RECOVERY.md) separates these machines and yields a unique minimum up to isomorphism.

## What is being measured?

The [machine signature](HarnessLisp/Unmarked.lean) has values, snapshots, an initial snapshot and a deterministic partial call relation $R(s,p,x,y,t)$. A call runs value $p$ on value $x$ at snapshot $s$, returns value $y$ and leaves snapshot $t$. Any value can occupy any of the three value positions. No instruction names, primitive codes, data constructors or evaluator are marked in the signature.

**Generation.** Start with the initial snapshot and a family of seed values. Whenever the current sets contain $s,p,x$ and a call returns, include both $y$ and $t$. The [generation property](HarnessLisp/WidthGeneration.lean) says every such closed pair of sets contains all values and snapshots. It permits reusing past results in any order. The least number of seeds measures how much must be supplied initially.

**Width.** A [schedule](HarnessLisp/Width.lean) has one current snapshot and $k$ value slots. Initially every slot contains the same seed. The only operation calls the value in one slot on the value in another and writes the answer to a slot, updating the snapshot. Any of the three addresses may coincide. A finite list of these instructions repeats forever. The list contains addresses only. The environment supplies no new values, target requests or per-step choices.

Each cycle has two observation points and one final call.

1. At the first point, the current snapshot and the two designated slots must, over all cycles, present every triple $(s,p,x)$, even when that call has no result.
2. At the second point, the same two slots hold a request that the final instruction executes. Every successful call must occur here at least once. The two requests in a cycle may differ. By determinism, [`Schedule.exact_call`](HarnessLisp/Width.lean) recovers the entire call graph, including the result and next snapshot.
3. The program called first in each cycle must have different behavior from the first program of every other cycle. Two programs have the same behavior when their graphs agree on every snapshot and argument. Merely changing the spelling of a program cannot meet this requirement.

Self-modification here means replacement of the running controller value. The instruction list and the underlying call relation stay fixed. There is no bound on the size of a value, the size of a snapshot, the work inside a call or the time until a particular request occurs. This is an enumeration task, with no promise of serving a chosen request on demand.

Both properties survive simultaneous bijective renaming of values and snapshots preserving calls and the initial snapshot. See `Generates.map`, `Width.invariant` and `Width.minimum_iff`. Each pair of values in a product counts as one product value. The measure is sensitive to the call interface and does not price the representation behind it.

## Which machines compete?

[`Width.Universal`](HarnessLisp/WidthClass.lean) uses a surjective reading of values as finite binary trees. Each [first-order partial recursive circuit](HarnessLisp/Flow.lean) must have some program that realizes its exact input-output relation under this reading on every snapshot. The reading can identify multiple values and calls can change the snapshot. The benchmark fixes a data domain and a class of computations. It imposes no tree operations on machine values and names no machine primitive.

The lower bound applies to this whole class. The witnesses also satisfy `Width.Candidate`, which additionally asks for reflection, an inspectable extensible image, serial composition, and internal programs witnessing installation, composition with live code and execution on stored data. These extra capabilities are existential. Neither the cost nor its lower bound depends on them.

## Why three?

**Lower bound.** A fixed pair of slots must present unequal values, so their addresses differ. Partial universality supplies a program $d$ with no result even on itself. Presenting $(s,d,d)$ with only two slots leaves no possible next call. The proof needs only the ability to present each request and then make one successful step, even in unrelated frames. See [`Width.lower`](HarnessLisp/Width.lean) and [`Width.obstruction`](HarnessLisp/WidthClass.lean).

**A second lower bound for the reference.** Drop all unsuccessful requests, the common seed, the fixed schedule and the requirement of self-modification. Allow arbitrary finite sequences of calls between observations. Two distinct identity programs in $T$ can still trap a two-slot execution. When they occupy both slots, every call returns an existing value and leaves the snapshot unchanged. The same pair must be observable at two different snapshots, an impossibility. See [`Width.visits_lower`](HarnessLisp/WidthVisits.lean) and [`Width.relaxed`](HarnessLisp/WidthMinimum.lean).

**Upper bound.** The [construction](HarnessLisp/WidthCycle.lean) uses exactly nine outer calls per cycle. Repeat this four-call block twice.

```text
r1 <- r0(r0)
r0 <- r1(r1)
r2 <- r1(r1)
r1 <- r1(r1)
```

The [controller](HarnessLisp/WidthDriver.lean) returns a helper and writes a packet containing the next controller, argument, program and requested snapshot. Three self-applications of the helper extract the first three items, leaving the requested snapshot in place. The slots now hold the successor controller, program and argument in that order.

The first block presents an arbitrary request. The second prepares a verified successful request. The ninth call `r2 <- r1(r2)` executes it. The controller in `r0` survives and can start the next cycle from any resulting snapshot. Distinct indices give distinct successor codes. Controllers with the same behavior would produce the same successor, so their behavior actually changes.

The [request enumerator](HarnessLisp/WidthRequests.lean) ranges over candidate inputs, outputs and [finite computation witnesses](HarnessLisp/FlowCertificate.lean). An invalid witness selects a known successful fallback call. Every success has some accepting witness. A failed check at one depth says nothing about divergence.

## What the minima tell us

| Machine | Minimum seeds | Minimum width | Main proof |
| --- | ---: | ---: | --- |
| Reference $T$ | 1 | 3 | [`generator`, `least`](HarnessLisp/WidthMinimum.lean) |
| Synchronous product $T$ × $T$ | 1 | 3 | [`product_upper`](HarnessLisp/WidthProduct.lean), [`tie`](HarnessLisp/WidthMinimum.lean) |
| Eventually constant sequences of copies of $T$ | No finite family | No finite width | [`Infinite.counterexample`](HarnessLisp/WidthInfinite.lean) |

Every feasible schedule generates the system from its seed. Zero seeds cannot start a call in a system with a nonempty value sort. The substantive part of the generation result is that one seed suffices. Furthermore, [`Generates.hom_ext`](HarnessLisp/WidthGeneration.lean) shows that two homomorphisms agreeing on a generating family agree everywhere. This gives uniqueness of an extension whenever it exists.

The synchronized pair has [rectangular success domains](HarnessLisp/Product.lean), unlike the reference. It fails the [coverage condition](HarnessLisp/UniversalHarness.lean) under every numbering. In the countable sequence example, every snapshot can be installed by an externally supplied call. Yet two coordinate projections agree on any given finite seed family far enough along the constant tails. They disagree on other values, ruling out finite generation.

Among complete harnesses, [`complete_minimum` and `equal_cost`](HarnessLisp/WidthMinimum.lean) apply the earlier isomorphism theorem. Every isomorphism-invariant cost is constant there. A strict engineering comparison would need additional observations, such as bytes stored, work per call or operations crossing a trust boundary.

## Verification

Run `make check` at the repository root. [The declaration audit](scripts/Audit.lean) follows the proof dependencies of the generator, sharp bound, relaxed bound and both examples to exclude the earlier matching proof and the unary reduction. [The import audit](scripts/audit.py) keeps the reference evaluator out of the cost and benchmark definitions.
