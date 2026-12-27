# Why-peel: SMAT and OpenStriker, round 2

Future-back question: suppose a public lab accepts checkable results faster than people can re-read them. What must each acceptance preserve? Five walls follow. Each has four passes: T1 prototype and capacity, T2 basis and metric, T3 dual and inversion, T4 certified bedrock with scope and falsifier.

Labels: **PROVED** (argument given here), **CHECKED** (exhaustive over the stated finite set), **OPEN**. Counts come from `deliverable/*/results/*.default.json`.

## Wall 1. SMAT span and dependencies: more workers need not finish sooner

Why does progress stall? Finished parts wait for others. Why wait? Their inputs do not exist yet. Why not reorder? The required order is a property of the task graph and no scheduler changes it.

- **T1.** Fix the graph and costs and vary only the worker count P. Control: the same jobs with all edges removed.
- **T2.** Work W and longest path L are separate units. Four unit jobs in a chain and four independent ones both have W = 4, but L = 4 and L = 1. Counting agents or messages measures neither.
- **T3.** Drop the fixed graph. An interface of cost h with independent parts t_i changes the ideal time from sum t_i to h + max t_i. It helps iff h + max t_i < sum t_i. An undeclared edge breaks correctness (Wall 2) and a surplus edge only lengthens L, so the two errors are not symmetric.
- **T4, PROVED.** For a fixed graph with nonnegative durations and P unit-speed workers, T >= max(W/P, L). Busy time gives W <= PT, and jobs on a path cannot overlap. A greedy schedule never idles a worker while a job is ready, so idle periods run along one path and T <= W/P + (1 - 1/P)L.
- **Scope.** That fixed graph, no preemption cost, no communication cost. **Falsifier:** a valid schedule below the lower bound.
- **OPEN.** Whether SMAT's measured gains come from graph rewriting, selection among tries or staffing. Its code was not public at the round 1 snapshot, and nothing here ran it.

## Wall 2. SMAT stale decisions: clean notes do not make current decisions

Why can a decision be stale when no search returns old notes? The worker already holds a copy. Why does that matter? The decision uses the copy and not the board. Why not wait? A worker without new messages sees the same history whether or not an edit occurred.

- **T1.** Two claims, three keys, two judges, one writer. Trusting cached verdicts gives 1,355,904 false accepts at commit, spread over 1,179,264 of 4,790,016 orders. Comparing revisions at commit gives 0. CHECKED.
- **T2.** Values are a lossy coordinate: after delete and recreate the value can match while the revision does not. Comparing values gave 1,026,432 accepts on replaced evidence and **0 false ones**. So when a verdict depends only on values, revisions protect provenance and not truth. They protect truth when the counter would otherwise be reused: resetting it on delete gave 570,240 false accepts.
- **T3.** Invert the question from "is my copy fresh?" to "what may change without affecting me?" That needs the dependency set. A trusted declaration that hides one key gave 338,976 false accepts. Comparing it with an independently derived set refuses all 4,790,016 selective commits of that claim and falls back to full replay with 0 false accepts.
- **T4, PROVED.** Assume (i) every write and delete strictly raises the key's revision, also across recreation, (ii) comparison and commit are indivisible, (iii) the declared set contains every key the verdict depends on, (iv) the checker is a deterministic function of those values. Then a positive commit implies the claim holds at commit. Equal revisions mean no write in between, hence equal values, hence the same verdict.
- **Each of (i) to (iii) is needed, CHECKED.** Reset counters 570,240 false accepts, ignored shared key 373,824, hidden key 338,976, check and commit as two steps 6 of 42 orders.
- **The second judge adds no truth here.** Checking one judge's revisions gave 183,744 stale accepts and 0 false ones, because both judges run the same correct checker. The second approval has value only if the judges can err differently, which this model does not test.
- **Scope.** The proof covers any number of keys and writes. The enumeration covers one writer with one or two events. No crash, partition or multi-host behavior. **Falsifier:** an accepted commit with a dependency written between a read and the commit.

**Cost, stated exactly.** With initial calls a, k later writes and relevant fraction r, full replay costs a(1 + k) and selective costs a(1 + rk), so the saving is (1 - r)k/(1 + k). At r = 1/2 it is 25% at k = 1 and approaches 50%.

| Measure at r = 1/2 | Saving | 25% gate |
|---|---|---|
| Recheck calls only, interleaving model | 50.00% | pass |
| All calls, 70 traces of 8 writes | 44.44% | pass |
| All calls, interleaving model with one writer operation | 23.99% | **miss** |

The miss is structural. With one writer operation some reads happen after the write, so full replay repeats each claim 0.92 times on average instead of once. Selective checking pays only when evidence keeps changing after approval.

## Wall 3. OpenStriker fiber erasure: replay cannot recover a lost distinction

Why did two replays accept a wrong decimal? Both checked the same decoded value. Why did exact arithmetic not help? The digit was gone before `Fraction` ran. Why do the checks after it not notice? They see only the decoder's output.

- **T1.** 96 altered encodings of one valid certificate. The original verifier accepts 74, the round 1 patch 26, the strict reader 0. CHECKED on Python 3.12 to 3.14.
- **T2.** Those 74 are not 74 false theorems. 16 are values changed by rounding and 9 are duplicate keys with conflicting values. Those 25 erase information. The other 49 are 7 identical duplicates and 42 loose spellings of the right value.
- **T3.** Instead of asking which inputs to ban, ask which spellings may share one value. Allowed here: whitespace, key order, string escapes, unreduced fractions, and -0. Anything else is refused.
- **T4, PROVED.** For a decoder E and required predicate R, a checker V with R = V(E(input)) exists iff R is constant on each fiber of E. Necessity is substitution. For sufficiency let V take the common value. More computation after E cannot help.
- **What round 1 missed.** (a) Duplicate keys are a second erasure, 16 of 16 accepted after its patch. (b) E was not a function of the bytes alone: `"1_1/2"` is accepted from Python 3.11 and `"1/ 2"` from 3.12, so one file gets different verdicts.
- **Scope.** Rejecting decimals is sufficient and not necessary. Passing the literal text to `Fraction` would also be faithful. **Falsifier:** two accepted files that decode alike and differ in a number under the grammar.

## Wall 4. OpenStriker statement drift: a correct proof of another problem

Why can a valid certificate be the wrong answer? The file supplies both the problem and the proof. Why does a stricter parser not help? The other problem is encoded perfectly. Why not let the file name its target? The author of the file controls that name too.

- **T1.** 32 valid programs with shifted objectives. Without binding, 32 of 32 pass. With binding, 32 of 32 are `BINDING_MISMATCH` against the original statement and 32 of 32 `ACCEPT` against their own. CHECKED.
- **T2.** Row order is a coordinate and not content. All 120 permutations pass when rows, weights and manifest move together. Moving rows without weights leaves 2 valid cases, because two dual weights are equal, and 118 rejections. These 118 cannot survive as slack solutions: the row sums of A are 2, so the entries of A'y always total 31 = sum of c, and any mismatch must push one entry below its cost.
- **T3.** Read the statement first and the witness second. Then the roles are clear: the statement can be wrong but not forged, the witness can be forged but not change the statement.
- **T4, PROVED.** `ACCEPT` implies max { c.x : Ax <= b, x >= 0 } = bound for the pinned data. For feasible z, c.z <= y.Az <= y.b = bound = c.x. The data equal the pinned data by entrywise comparison, given that SHA-256 has no known collision for the manifest.
- **Self-peel.** The binding is only as good as the channel for the pin. If the witness author also supplies manifest and pin, the check reduces to the unbound case, which is what the 32 matching manifests show.
- **OPEN.** Whether the manifest says what the paper says. `units` and labels are compared as text. **Falsifier:** an accepted witness whose A, b, c or bound differs from the pinned statement.

**Odd-cycle radius, PROVED and re-derived by another route.** For odd n and y_i = (1/2) sum_j (-1)^j c_(i+j), the all-half vector is the unique optimum iff every y_i > 0.

- If y > 0, complementary slackness makes every vertex constraint tight, and that system is nonsingular on an odd cycle.
- If some y_i <= 0, the matching that misses vertex i scores sum(y) - y_i, at least as much as the all-half vector.
- The set y > 0 is an open convex cone, so a sup-norm ball lies inside iff its corners do. Each row of the map has absolute sum n/2, which gives radius 2 min(y)/n when y > 0.

For the released weights this is 3/5. Enumerating all 12 vertices of the polytope, without using y, gives: at 59/100 all 32 corners unique, at 3/5 31 unique and one exact tie with M_1, at 61/100 that corner loses by 1/40. The hypothesis y > 0 is needed: of 2,457 weight vectors in {1,2,3}^n for n = 3, 5, 7, it fails for 2,056, and all-half is not the unique optimum in any of them.

## Wall 5. Enclosures: two recipes that looked like bedrock

Why did "exact" recipes give wrong bounds? The arithmetic was exact and the inequality was false. Why was that hard to see? The recipes hold on the usual test inputs, nonnegative intervals and positive t. Why does a mutation suite miss it? It alters certificates and not the domain of a lemma.

- **T1.** 93,636 interval pairs at four scales. The same-endpoint rule fails on 19,376, 19,202, 16,771 and 12,096 of 23,409 at scales 1, 3, 16 and 2^80, and on 0 of 2,025 nonnegative pairs at each. Four corners never fail. CHECKED.
- **T2.** Width and containment are different metrics. The failing rule returns narrow, plausible intervals.
- **T3.** Turn the lemma around and ask for which inputs it is false. For t < 0 every term of log(1 + t) is negative, so consecutive partial sums sit on one side. The alternating bracket fails in 384 of 384 negative cells and 0 of 384 positive ones.
- **T4, PROVED.** A product is linear in each factor, so its extremes over a box are at corners. Floor and ceiling by a positive base then round outward. For |t| < 1 the tail is at most sum_(j>N) |t|^j/(N+1) = |t|^(N+1)/((N+1)(1-|t|)).
- **Round 1 correction.** Its 792 "series" cases covered only log, and its reference was the same formula at order 80. Now 792 log and 792 exp cells are tested against references from different series (atanh, and an eighth-argument power), with 0 misses.
- **Scope.** Independent operands and base > 0. A negative base silently reverses rounding, so it is refused. Correlated operands such as x times x stay enclosed but loose. Not checked: whether any published certificate used the old recipes. **Falsifier:** a product or logarithm outside its returned bracket.

## Recursive check: what survives

Each wall is the same event. A step forgets something, and a later step assumes it is still there: the decoder forgets digits, the certificate forgets whose problem it is, a cached verdict forgets time, a declaration forgets a dependency, a recipe forgets its hypothesis.

| Claimed bedrock | Peeled again | Status |
|---|---|---|
| Exact arithmetic | Only after a faithful decoder | survives with the grammar |
| Strict decoder | Says nothing about which problem | survives, insufficient alone |
| Pinned statement | Needs a trusted channel, and a correct manifest | survives conditionally |
| Revision check | Needs a complete dependency set and an indivisible commit | survives with (i) to (iv) |
| Two approvals | No added truth when both run the same checker | **suspect** as evidence of correctness |
| Two implementations agree (20,852 decisions, 0 differences) | One author wrote both and the format | **suspect** for shared misreadings |
| 25% saving | Holds for repeated writes, 23.99% with one | conditional |

The remaining unknown is common error across statement, verifier and reviewer. More replays cannot measure it. That takes a reviewer who starts from the paper and writes a separate manifest, and none did so here.
