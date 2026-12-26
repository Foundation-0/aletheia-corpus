# LPI-335 · EIM-1 adversarial verdict · KG-335D

24 December 2026 · Astra · local CPU · $0.00 cloud spend

**Advance the shifted-key induction experiment. Retire the claim that the coding root predicts speculative throughput.** The Stage-1 JSON replays byte for byte. Two inferences fail even on paper. The two-level coding threshold depends on the fraction of active lines, and the scheduler changes the time at which work can be issued. The wall-clock and model-quality gates remain open.

| Architecture | Stage-2 decision | Evidence and next gate |
|---|---|---|
| HalfShift-Pointer-KV | **PROMOTE** to matched ablation | The shifted pointer solves the unique-successor test across all three seeds. Isolate pointer, layout, taps, precision and latency before adoption. |
| TBR-8 | **MODIFY** | Keep the occupancy codec and optional ready-set batching. Drop the mandatory eight-tick barrier. Compare with a continuous, phase-aware queue under identical latency constraints. |
| VarnSpec | **KILL** the root allocator | Keep CrystalSpec's reach-probability search with measured costs. Literal channel capacity cannot certify a tokens/ms win. |
| Syndrome-Mux | **KILL** the free multiplexing claim | Separate an explicit integrity experiment from lossy tagged quantization. Neither has a measured PPL or bandwidth pass. |

**Evidence boundary.** I audited §§3–6 of [the excavation](EIM1_PORTAL_EXCAVATION.md), the [certificate](KG335_STAGE1_VERDICT.json), [Stage-1 probe](probe_kg335_eim1_temporal_register.py) and [W4 interface](phase1_modal_crystalspec/w4_manifold_drafter.py). I also checked the raw raster, the sibling [weighted tree solver](phase1_modal_crystalspec/weighted_tree_stopping_exact.py) and the public sampler. The [new probe](eim1_astra_probe/probe_kg335d_halfshift_varnspec.py) stores exact counts, fractions, per-seed losses and selected trees in [KG335D_RESULTS.json](eim1_astra_probe/KG335D_RESULTS.json). A synthetic trace replay and a cost-ratio sweep cannot establish H200 latency, energy, Qwen acceptance, training significance or C4 perplexity.

## A · KG-335A survives as accounting, with a false crossover

**T1 · Reproduce the payload.** On the extracted 129 × 20 raster there are 20,640 binary slots, 1,038 occupied slots, 102 active rows and 696 nonzero bytes. For known geometry and no framing, the line flags, row maps and raw payload cost 129 + 2,040 + 5,568 = **7,737 bits**. Using three bits for weight minus one and a fixed-length combinatorial rank within weight costs **6,867 bits**. I independently encoded and decoded the latter to the original grid with zero unused bits. The two rates are 7.4538 and 6.6156 bits/event. Weight four costs ten payload bits, so ranking can lose even before metadata. The raw clock and packed bytes both cost 20,640 bits. Separate fixed-width time and column fields cost 11 + 5 bits per event. Ratios against these specific baselines survive.

**T2 · Change representation and null.** A joint slot index takes 15 bits. With the event count known, a subset rank needs only 5,931 bits, the ceiling of log₂ binom(20640,1038), at the expense of indexing and decoding. The supposed 8× token gain counts glyphs. UTF-8 Braille costs three bytes per glyph and actual tokenizer splits were never counted. The 860/29 ratio even omits metadata symbols. One aligned byte intersection is constant work. A whole-trace overlap scan, rank lookup in compressed rows without offsets, and decoding a stream are different operations.

The seeded uniform shuffle preserves geometry and total count only. Both encoders win 100/100, with raw skip mean 9,687.36, minimum 9,493 and a 20.13% relative saving. Holding each row's event count fixed gives mean **8,466.76**, minimum **8,321**, again 100/100 for raw skip. That saving drops to **8.62%**. Neither null preserves stream marginals, dependencies and per-stream bursts together. The number is a property of the chosen null.

**T3 · Exact replacement.** Let T count rows, C columns, a the active-row fraction and q the empty-cell fraction. The encoded rate per cell is

\[
1/C+a+8(1-q),\qquad \text{strict saving}\iff q>(a+1/C)/8.
\]

On this trace the threshold conditional on a is about 10.51%. The claimed 13.125% is sufficient, exact when all rows are active, and fails as a necessary condition. One empty row and seven fully occupied rows at C=20 give q=12.5% and **1,268 < 1,280** bits. Stage 1 reports below crossover. The dense seeded negative control still loses 23,253 to 20,640. For weight ranking replace the final term by the sum of actual payload lengths divided by TC. Alignment, side indexes and queue state must be charged separately.

**T4 · Bound.** The 5.7194 bits/event figure is the iid Bernoulli entropy per expected event at the fitted density. It bounds expected lossless code length under that source, not the length of this realization or every process with those marginals. Correlation can lower entropy rate. The ratio 1.157 is descriptive. The raster describes occupancy after placement. It does not carry original burst times, message content or a causal graph. Higher adjacency among three bit orders is evidence for an ordering, not identification from timestamps.

## B · KG-335B measures tile counts

**T1 · Reconstruct the barriers.** With M=16, lockstep pays 1,032 × 2 = 2,064 tiles. Dynamic issues separately at every tick. At most nine streams coincide, hence 534 tiles. In window i write w_ic for each stream's event count. The Stage-1 rule uses

\[
W=\sum_i\sum_{r\ge1}\left\lceil |\{c:w_{ic}\ge r\}|/16\right\rceil=256.
\]

It exchanges subtick barriers for an implicit pool of eight ticks and barriers between ordinal rounds. **8.0625× = (2,064/534) × (534/256)**. The first factor removes idle work and padding. The second, 2.08594×, buys freedom to combine releases. A list of jobs gives identical counts. The byte representation contributes no proven reduction over the same batching policy. Round barriers can themselves waste capacity.

**T2 · Fairer comparisons.** In an offline window with independent unit-time chains all released together, the minimum wave count is

\[
b_i=\max\{\max_c w_{ic},\lceil \sum_c w_{ic}/16\rceil\}.
\]

Both terms are lower bounds. Assign each chain consecutively around a cyclic list of b_i bins, continuing where the last chain ended. No chain repeats a bin, loads differ by at most one, and sorting each chain's assigned bins restores its order. Here the sum of minima is **256**. With no window boundaries and all events ready as chains from time zero the same bound gives **134**, set by the busiest column. These are different relaxations. With 16 streams of length one and one stream of length two, ordinal rounds need three waves while the optimum is two. A serial chain ties dynamic at 1× under this cost model. The supplied serial control contains 1,032 events, six fewer than the real trace.

The nominal 25.34% is occupied M rows divided by padded rows. It is not measured Tensor Core utilization. The 94.97% silent logical slots are already absent in a queue of actual requests. Waiting retains old KV unless explicitly evicted. Skipping a real pause token can change hidden states, positions and the distribution. A 5-to-2 beat copy schedule requires reorderable operations on independent buffers, with sufficient simultaneous issue and bandwidth.

**T3 · Release-aware countertest.** Each occupied bit releases one atomic step at tick × gap. Every wave respects release and per-stream FIFO with at most one head per stream. Tick preserves subtick batches. Window waits through tick 7 of each row. Online takes the oldest up to 16 ready stream heads immediately. Split also restricts the wave to the oldest head's phase. No future arrivals are visible to the latter two. All policies finish the same 1,038 jobs. Mixed jobs model independent prefill chunks and decodes, not complete user sessions.

Wave duration is 4 plus the maximum KV bucket (0 for fixed, otherwise 1, 2, 4 or 8 by stream), plus 20 for any prefill and an optional 40 for a mixed wave under stress. A step is prefill when (tick + 7 × zero-based stream) mod 17 is zero in mixed/stress cases. These are deliberately synthetic time units. Each cell gives **waves / finish time / p99 decode response from release**.

| Workload and gap | Tick | Window | Online | Split |
|---|---:|---:|---:|---:|
| Fixed, 1 | 534 / 2136 / 1093 | 256 / 1195 / 188 | 204 / 1036 / 53 | 204 / 1036 / 53 |
| Fixed, 64 | 534 / 65796 / 4 | 256 / 65992 / 452 | 534 / 65796 / 4 | 534 / 65796 / 4 |
| KV, 1 | 534 / 4745 / 3679 | 256 / 2569 / 1528 | 147 / 1532 / 554 | 147 / 1532 / 554 |
| Mixed, 8 | 534 / 8291 / 442 | 256 / 8292 / 160 | 419 / 8252 / 140 | 438 / 8250 / 104 |
| Stress, 1 | 534 / 7665 / 6539 | 256 / 5469 / 4367 | 135 / 3940 / 2892 | 168 / 2052 / 1006 |

For fixed gap 64 the window saves busy time (2,136 → 1,024) while worsening both completion and response. For stress gap 1 more phase-separated waves almost halve online makespan. No fixed fraction of 2.09× survives a change of workload. See [Sarathi-Serve](https://www.usenix.org/conference/osdi24/presentation/agrawal) for a real chunked-prefill comparator.

**T4 · Exact regime within a specified server.** For equal useful output on a serial wave engine write makespan as idle time I plus scheduling overhead H plus L per wave plus residual durations R summed over waves. For legal plans A (baseline) and B (batched), B wins on makespan exactly when

\[
L(W_A-W_B) > (I_B-I_A)+(H_B-H_A)+(R_B-R_A).
\]

Any per-request deadline or p99 constraint must also pass. With identical fixed wave cost and no idle gap, 278 avoided launches buy 278 wave durations against tick. With heterogeneous busy times alone, 256 waves win against 534 exactly when the mean duration ratio is below 534/256. Two different releases with no slack cannot share an issue instant. For concurrent engines compute the resource-constrained finish times instead of summing overlapping durations. The dependency longest path is a lower bound, with capacity, readiness and bandwidth additional constraints. A window that batches a tool answer with the request producing it can violate causality outright. Landauer's erasure limit for unknown information is no timing or energy estimate for skipping a cache entry.

**FIFO obstruction.** Stage 1 uses a software list with tail flush. The 334 synthetic arrivals yield 113 OR drops, zero FIFO drops, mean delay 143/334 and maximum two. They are unrelated to the unknown pre-placement arrivals behind the 1,038 dots. With arrivals before service, departures through t equal cumulative arrivals minus backlog Q_t starting empty. For nonempty arrivals the last new job waits Q_(t−1)+A_t−1. A burst of n waits up to n−1. Two consecutive triples leave backlog four. One occupancy bit per departure suffices, one bit of queue state does not. Counts require enough storage and a drain period. Arrivals (2,0) and (1,1) have identical departures, so timestamps need side information.

**Next gate.** Replay real release traces, cross-stream dependencies, cancellations, paged KV lengths and chunk durations. Compare the same scheduler using lists versus masks, then change scheduling alone. Require superior useful tokens/s at matched TTFT, inter-token p99, memory and output equivalence against continuous batching. No GPU promotion on padded row counts alone.

## C · KG-335C is true for coding. VarnSpec fails as a universal allocator

### T1 · Exact theorem and scope

For positive letter costs 1 and k, let ρ > 1 solve ρ⁻¹ + ρ⁻ᵏ = 1 and set g_i = ρ^(−c_i). The left side decreases strictly from two to zero. For any letter law u, expanding the base-two divergence gives

\[
H(u)=\mathbb E_u[c]\log_2\rho-D_2(u\Vert g).
\]

Thus the maximum bits per additive cost for freely selectable noiseless letters is log₂ρ, uniquely at g. Uniform letters achieve 2/(1+k) and lose strictly for every k>1. This also proves ρ^(k+1)>4. The certificate's rational brackets for k=2,3,4 pass. The displayed 4.136%, 10.293%, 16.239% are rounded coding gains. Its log display uses the lower endpoint despite a midpoint comment. Nearest rounding is not directed rounding. The exact inequality survives. The five negative controls cover malformed raster/vow inputs and a count change, not serving, tree optimality or all mutations. Stage 1 never parses or counts Daughter tensors in main, and the golden string, vow and schedule models are embedded fixtures.

For a prefix-free leaf code with word costs C_i, the product measure g gives disjoint cylinders of mass ρ^(−C_i). Put Z equal to their sum, at most one, and normalize them into h. For message probabilities p,

\[
\mathbb E_p[C]\log_2\rho=H(p)+D_2(p\Vert h)-\log_2 Z.
\]

Equality to the entropy bound requires a complete code with matching leaf masses. This describes the unequal-letter-cost prefix coding problem. A finite code for arbitrary p still needs a discrete tree optimization. Ordinary Huffman merging assumes equal letter costs. For a complete binary code with equiprobable leaves, splitting a leaf at cost C adds C+1+k to the sum of leaf costs. Repeatedly splitting a cheapest leaf is optimal because internal costs increase along paths and a fixed number of splits is required. With unequal message probabilities the change depends on assigned mass. None of these results assigns one token branch to a draft and another to a verify. Both operations commonly occur on the same successful cycle.

### T2 · The exact speculative objective

Fix a context and a prefix-closed candidate set S containing the empty root. Assume a single verified path with disjoint sibling outcomes, one guaranteed token per cycle, and no truncation at EOS. Let R_v be the unconditional probability that the accepted path reaches v, including every preceding acceptance. Set R_root=1. If including other nodes leaves these probabilities unchanged, linearity of expectation gives

\[
\tau(S)=1+\sum_{v\in S\setminus\{\epsilon\}}R_v,
\qquad {\cal R}=\mathbb E[\tau]/\mathbb E[T].
\]

Each accepted draft contributes exactly its indicator. Remove the one for draft-only reward. For greedy matching a fixed reference, the indicators are prefix matches. For exact target path coverage with conditional probabilities p, R is the path product. For a single proposal from q accepted by the usual likelihood-ratio test, the joint mass of proposing and accepting y is min(p_y,q_y), and total acceptance is one minus total variation. See [Leviathan et al.](https://proceedings.mlr.press/v202/leviathan23a.html). Multiple proposals with replacement, residual resampling, or sibling-dependent policies can change R when S changes. One then needs verifier-conditioned transitions or a richer DP state. Raw draft products are proxies.

**Selection theorem.** For unit node budgets and fixed depth cap, sort by descending R, ancestors first on ties. Reach never increases along an edge. Hence every sorted prefix is feasible and attains the unconstrained sum of the largest M masses. Frontier greedy is exact. If cycle time depends only on size and depth, is positive and nondecreasing in depth, scanning every size and depth cap is exact. At the cap of any competitor the sorted prefix of the same size has at least its reward and no greater depth. The local solver implements this search. A single unbounded greedy list followed by a stopping test can miss a shallower tree.

**Exact connection.** A Varn order chooses increasing path cost C(v), equivalently decreasing ρ^(−C(v)). It is optimal for *every* cardinality at a fixed cap iff that tie-broken order is nonincreasing in actual R. Necessity follows because at the first inversion some prefix misses a larger available sum, whereas the reach sort achieves it. For one budget it suffices and is necessary that no omitted mass exceed a selected one. Stationary binary transitions equal to g are sufficient for agreement. The relative cost ratio alone says nothing about that condition. For k=3 and two draft nodes, the Varn order takes 0 and 00. With binary probabilities (.55,.45), 00 has mass .3025 below .45 for 1. Greedy takes 0 and 1, gains .1475 expected tokens and uses one fewer level. Conversely (.9,.1) favors 00. Same costs, opposite decision. This is the false T2/T3 bridge.

### T3 · When unequal costs really change the answer

For integer additive node costs b_v and exact budget j, let F_v(j) be best total unconditional mass in a subtree containing v. Impossible entries are minus infinity. Each child u may be absent at zero spend or use F_u. Then

\[
F_v(j)=R_v+\max_{\sum j_u=j-b_v}\sum_{u}\max\{F_u(j_u),\,0\text{ if } j_u=0\}.
\]

The absent option is unavailable for positive spend. Conditioning on child spends proves the recurrence by induction. Optimize over j within budget, or divide by positive total cycle cost and scan the cost frontier. A greedy ratio can also fail. For two children of costs 1 and 2 and probabilities .4 and .6 with budget 2, taking the higher density .4 first blocks the better .6. For batched depth costs, use M and D instead of charging every node a separate target pass. For shape-dependent kernels track the necessary widths or measured states.

For exogenous context types x with weights π_x, maximize the ratio of summed rewards and times. Its optimum λ solves

\[
\sum_x \pi_x\max_S[\tau_x(S)-\lambda T_x(S)]=0.
\]

Subtract λ times the positive denominator and separate type decisions to prove the identity. This is the common-threshold rule in [the W4 drafter](phase1_modal_crystalspec/w4_manifold_drafter.py). With constant incremental chain cost c, T_d=V₀+dc, acceptance products decrease, and stop when the next product is at most cτ_d/T_d. Nonlinear verify steps or policy-dependent future context frequencies break that simple rule. For the latter, model the state transitions or directly measure the long-run totals. [Sequoia](https://arxiv.org/abs/2402.12374) provides a hardware-aware tree comparison.

### T4 · Exact CPU comparison, conditional on cost model

The excavation specifies a root, no finite tree construction. I give rank 0 the cheap edge, rank 1 the heavy edge, and score nodes by increasing number of zeros plus k times number of ones. Ties prefer greater draft reach, then shallower depth and lexical order. This implements the Gibbs product exactly without floating roots. It is a favorable, explicit interpretation of the proposed prior. The symmetric family uses complete binary levels. Greedy uses draft reach Q. The oracle uses evaluated reach R. All share the same top-two candidate space. Probability outside it exits immediately.

* Zipf 1 and 2 use 32 tokens with exact weights proportional to inverse rank to powers one and two, no top-two renormalization. Here Q=R.
* Python uses a smoothed token bigram estimated from 6,454 name, number and operator tokens in the W4 file. R counts matching rank paths at 5,901 overlapping roots in the Stage-1 file. Q averages the proposed path products at those starting tokens. This is a weak, mismatched draft on real local source, with correlated windows.
* Learned code uses the trained global shift + pointer models. Estimate Q as empirical top-two rank-prefix hit frequencies on a separate calibration set. R counts the same events on test, 2,048 prompts × three training seeds. The measure is zero past four steps. Rank trees are shared across prompts. No sampled rejection kernel or production probability trace is implied.

Time in draft-step units is **T = k + D + (M−1)/16** with M including root. k ∈ {2,3,4,8} is the requested verify/draft sensitivity sweep. The 1/16 slope is a stress assumption. A flat verify curve is also stored. The [local design](BLUEPRINT_L1_NEON.md) proposes one target pass per 16-row tile and five draft levels. Its 1.24 GB versus 83.8 MB read estimates do not calibrate this latency ratio. No matching H200 measurements were supplied. To convert rates to tokens/ms divide by measured draft-step ms under the same assumptions.

**Equal reservation.** All policies pay 15 rows and five levels, including padding. Fifteen permits a complete binary depth-three comparator. Values are committed tokens per draft time unit. This deliberately charges unused depth, including the learned task's fifth level. The next test removes that constraint.

| Profile | k | Symmetric | Varn | Greedy | Oracle |
|---|---:|---:|---:|---:|---:|
| zipf1 | 2 | 0.197674 | 0.197905 | 0.197905 | 0.197905 |
| zipf1 | 3 | 0.175401 | 0.174859 | 0.175605 | 0.175605 |
| zipf1 | 4 | 0.157639 | 0.155801 | 0.157823 | 0.157823 |
| zipf1 | 8 | 0.112193 | 0.110886 | 0.112324 | 0.112324 |
| zipf2 | 2 | 0.360441 | 0.393953 | 0.395583 | 0.395583 |
| zipf2 | 3 | 0.319828 | 0.351010 | 0.351010 | 0.351010 |
| zipf2 | 4 | 0.287440 | 0.315465 | 0.315465 | 0.315465 |
| zipf2 | 8 | 0.204574 | 0.224520 | 0.224520 | 0.224520 |
| python | 2 | 0.163717 | 0.162986 | 0.162986 | 0.163739 |
| python | 3 | 0.145270 | 0.144602 | 0.144621 | 0.145289 |
| python | 4 | 0.130559 | 0.127917 | 0.129976 | 0.130576 |
| python | 8 | 0.092921 | 0.091040 | 0.092505 | 0.092933 |
| learned code | 2 | 0.451844 | 0.543217 | 0.547164 | 0.547164 |
| learned code | 3 | 0.400932 | 0.478506 | 0.485512 | 0.485512 |
| learned code | 4 | 0.360331 | 0.430050 | 0.436346 | 0.436346 |
| learned code | 8 | 0.256452 | 0.306072 | 0.310553 | 0.310553 |

Varn beats symmetry in 9/16 and loses in 7/16. Against greedy it wins **0/16**, ties 5 and loses 11. It is dangerous to promote based on the symmetric comparison alone.

**Actual depth and size charged.** Each policy selects its best tree under Q across caps 0–5 and sizes 1–16, then is evaluated under R. The oracle selects under R. A single root disables speculation. The JSON also supplies in-sample tuning under R and a flat verify sensitivity.

| Profile | k | Symmetric | Varn | Greedy | Oracle |
|---|---:|---:|---:|---:|---:|
| zipf1 | 2 | 0.500000 | 0.500000 | 0.500000 | 0.500000 |
| zipf1 | 3 | 0.333333 | 0.333333 | 0.333333 | 0.333333 |
| zipf1 | 4 | 0.267238 | 0.267238 | 0.267238 | 0.267238 |
| zipf1 | 8 | 0.150093 | 0.150093 | 0.150093 | 0.150093 |
| zipf2 | 2 | 0.567806 | 0.567806 | 0.567806 | 0.567806 |
| zipf2 | 3 | 0.441689 | 0.442370 | 0.442370 | 0.442370 |
| zipf2 | 4 | 0.372404 | 0.372404 | 0.372404 | 0.372404 |
| zipf2 | 8 | 0.239029 | 0.240015 | 0.240015 | 0.240015 |
| python | 2 | 0.500000 | 0.500000 | 0.500000 | 0.500000 |
| python | 3 | 0.333333 | 0.333333 | 0.333333 | 0.333333 |
| python | 4 | 0.240786 | 0.240786 | 0.240786 | 0.250000 |
| python | 8 | 0.135236 | 0.135236 | 0.135236 | 0.135236 |
| learned code | 2 | 0.641741 | 0.660616 | 0.670476 | 0.670476 |
| learned code | 3 | 0.522347 | 0.547967 | 0.561553 | 0.561553 |
| learned code | 4 | 0.451844 | 0.485342 | 0.495991 | 0.495991 |
| learned code | 8 | 0.299644 | 0.333078 | 0.339619 | 0.339619 |

Varn ties greedy in 12/16 and loses all four learned-code cases. At k=3 both get 6523/1536 tokens, but Varn pays 31/4 versus 121/16. At k=4 on Python all three draft-tuned methods speculate when abstention is better. The flat-verify sensitivity also yields zero Varn wins over greedy. These are profiles, not independent statistical trials.

**Independent checks.** Every cap and size is cross-checked against an exact tree DP on R. All 676 rooted subtrees of the depth-three binary tree also verify every accessible weighted spend through 15 for all four k on Zipf 2. In a separate model where rank edges actually cost 1 and k individually, Zipf 1 at k=4 and budget 15 gives expected tokens **1.50620** greedy, **1.51805** Varn and **1.52462** exact DP. Here Varn can beat greedy and still leave reward on the table. This is a different resource model from shared verification.

**Decision.** Kill the direct allocator. Retain the pre-existing probability optimizer. A successor must beat tuned greedy and the best symmetric/abstain option by at least 3% in committed tokens/ms on the named MATH-500 and HumanEval workloads, with actual H200 curves, calibration held out, and unchanged target semantics. No such pass was measured here.

## D · KG-335D induction

### T1 · What the implementation changes

The [public Daughter sampler](https://cdn.openai.com/ctf-cdn/daughter-poetry-sampler/ee89db84-2c67-4b71-8e74-06f09fb077b5/index.html) implements affinity separately for each full-width head and again for the pointer after the stack. I checked the JavaScript in step, affinity and head, lines 183–275 of capture SHA-256 b64b573c6baa96f0747d6fc91ed2f5b1c61607dc2dd4b3ad92ce6932bc476982. It saves the raw first half before replacing it with the prior raw half, using zeros at the boundary. Reading the already shifted previous key recursively would propagate the boundary forever. Its two-layer network and separate post-stack pointer do not by themselves prove a one-layer result.

**Matched probe.** One causal block, d=64, H=2, learned absolute positions, layer normalization, residual attention and a 128-unit GELU MLP, 60 token IDs, **42,300 trainable parameters** per arm. Six arms share the same initialization hash within each seed. Standard keeps unmodified K. Global shifts the first 32 of 64 coordinates before the head split, so one head uses entirely previous keys. Per-head shifts the first 16 of each 32. Values and queries stay current. Pointer arms reuse head-zero scores to avoid adding parameters or a second post-block retrieval. A single softmax over vocabulary and position scores is followed by a scatter-add into token IDs, including repeated IDs. This tests an inexpensive variant of Daughter. It is neither a dedicated pointer projection nor a replica of its hidden features.

CPU FP32, seeds 33501–33503, AdamW at 0.003 with weight decay 0.01, gradient norm clip 1, 600 updates of 48 examples, 12 from each task per update. The identical batch list is reused across arms. Four supervised continuations per example, 115,200 training labels per run. Each test uses the same 2,048 held-out prompts per arm across seeds. A task tag precedes 20 history tokens and a cue. Tags make this an easier interference test than an unmarked mixed corpus.

* **Induction** samples 20 distinct symbols without replacement from 48. A uniform position 0–15 supplies the repeated cue, followed by its next four symbols. Every query has a unique earlier successor.
* **Code** repeats four synthetic statements of the form name = function argument followed by a terminator. The cue repeats one name. Punctuation and function IDs can collide. A correct first equals sign alone says little about the continuation.
* **Fresh rule** predicts four successive additions of 7 modulo 48. The history excludes the cue and all answers. It tests a learnable no-copy transition.
* **Fresh null** draws all 25 content tokens without replacement. For the first answer a perfect exclusion policy can reach 1/27. This is not an iid 1/48 null. Accuracy near 2% suggests the models did not fully exploit exclusion.

### T2 · Results and interference

Accuracies are exact top-1 match rates, shown as percentages. Loss is cross-entropy in nats. “First” scores the cue prediction. “All” averages the four teacher-forced positions. τ is one plus the length of the initial matching draft prefix at K=4, consistent with the bonus convention in measure_tau. The verifier here is a fixed supplied continuation. A separate free-running rollout matched the teacher-forced prefix count on **every** example. This tests one cycle per prompt. It cannot estimate stochastic target acceptance or repeated-cycle serving throughput. The JSON contains integer hits by step and accepted-length histograms. Values below average the three seeds.

| Task | Keys and readout | First % | All % | First loss | All loss | τ |
|---|---|---:|---:|---:|---:|---:|
| induction | Standard | 2.262 | 2.250 | 3.88890 | 3.88919 | 1.02262 |
| induction | Global | 67.611 | 67.590 | 1.30873 | 1.30749 | 3.67627 |
| induction | Per-head | 94.482 | 94.316 | 0.34431 | 0.34224 | 4.51676 |
| induction | Standard + pointer | 7.113 | 6.588 | 2.87396 | 2.86399 | 1.07617 |
| induction | Global + pointer | 100.000 | 100.000 | 0.00155 | 0.00164 | 5.00000 |
| induction | Per-head + pointer | 100.000 | 100.000 | 0.00246 | 0.00229 | 5.00000 |
| code | Standard | 100.000 | 65.218 | 0.01126 | 1.19065 | 2.60563 |
| code | Global | 100.000 | 74.666 | 0.00235 | 0.71643 | 2.86214 |
| code | Per-head | 99.951 | 79.732 | 0.00630 | 0.56395 | 2.98844 |
| code | Standard + pointer | 100.000 | 69.035 | 0.00069 | 0.60133 | 2.77327 |
| code | Global + pointer | 100.000 | 80.591 | 0.00143 | 0.34795 | 3.03646 |
| code | Per-head + pointer | 100.000 | 80.644 | 0.00016 | 0.34991 | 3.04150 |
| fresh rule | Standard | 100.000 | 100.000 | 0.01846 | 0.01719 | 5.00000 |
| fresh rule | Global | 99.984 | 99.996 | 0.01640 | 0.01374 | 4.99935 |
| fresh rule | Per-head | 99.333 | 99.235 | 0.04994 | 0.05379 | 4.92660 |
| fresh rule | Standard + pointer | 100.000 | 100.000 | 0.01191 | 0.01184 | 5.00000 |
| fresh rule | Global + pointer | 100.000 | 100.000 | 0.01002 | 0.00985 | 5.00000 |
| fresh rule | Per-head + pointer | 100.000 | 100.000 | 0.00983 | 0.00967 | 5.00000 |
| fresh null | Standard | 1.969 | 2.067 | 3.88981 | 3.89327 | 1.01986 |
| fresh null | Global | 1.774 | 1.855 | 3.90944 | 3.91405 | 1.01790 |
| fresh null | Per-head | 2.067 | 2.010 | 3.91288 | 3.92433 | 1.02132 |
| fresh null | Standard + pointer | 1.969 | 1.933 | 3.90918 | 3.91399 | 1.01986 |
| fresh null | Global + pointer | 1.921 | 1.937 | 3.90630 | 3.91256 | 1.01937 |
| fresh null | Per-head + pointer | 2.100 | 2.014 | 3.90157 | 3.90629 | 1.02132 |

**Adversarial reading.** Both shifted pointer arms achieve 24,576/24,576 induction labels across three runs sharing test prompts. The standard pointer adds little by itself. Global without pointer yields τ = 5, 5, 1.02881. Per-head without pointer yields 5, 5, 3.55029. A successful seed does not establish reliable optimization. On repetitive code per-head + pointer improves τ by **0.43587** over standard and **0.26823** over standard + pointer. The first token is trivial. Ambiguous successors still hurt. With this task mix the model cannot use a simple unique-predecessor rule at every step.

Per-head without pointer loses **0.07341** mean τ on the fresh rule and falls to 4.7798 for seed 33503. Both shifted pointer arms preserve τ=5 on that rule. Compared with plain standard, fresh-null mean loss increases by 0.01929 nats globally with pointer and 0.01303 per-head with pointer. The corresponding τ differences are −0.00049 and +0.00146. The evidence supports a copy bias with small null costs, no blanket immunity from interference. In particular the comparison with standard + pointer isolates the shift better than the comparison with standard alone. Three seeds and correlated prompts cannot certify the proposed Holm gate.

### T3 · Exact one-block construction

For a finite vocabulary take distinct six-bit sign codes e(x) in {−1,+1}⁶ for up to 64 tokens. Put the predecessor code in a shifted slice of each key, zero at the first position. A current query A scores position j by β times the dot product of e(A) and e(x_(j−1)), absorbing the attention scaling into β. Values and pointer IDs refer to x_j. Match score is 6β, every different predecessor scores at most 4β, and the sentinel scores zero. If exactly one predecessor matches, the correct successor B has a unique maximum. With N available positions and V vocabulary logits bounded by 4β, choosing 2β > ln(N−1+V) makes the matching pointer weigh more than all competing mass together. The unified distribution gives **exact argmax B** after duplicate aggregation. Finite softmax does not give probability one. The construction needs only six shifted coordinates. A hard attention read or token-coded values with a suitable readout can also recover B without a pointer.

For multiple matches at bounded length, add a monotone positional score δj with δ greater than ln(N−1+V), and choose 2β larger than δN plus that logarithm, keeping vocabulary competitors below the same margin. This selects the latest match. Without an ordering mechanism, two equal A keys followed by different tokens are ambiguous. Without any prior match a fallback must be specified. The construction uses an explicit neighboring-token operation. It does not implement arbitrary two-step pointer chasing. The literature also calls this successor task one-hop induction.

### T4 · The strongest justified separation

* **No positional information, local token inputs.** A single final query sees a multiset of independent key/value pairs. Permuting earlier tokens preserves every head's weighted sum and the aggregated standard pointer. The histories A B C A and A C B A require different answers. Thus such a block cannot solve all cases. Shift breaks precisely this invariance.
* **Positions allowed, bounded summaries.** Consider n bit tokens at even positions, with odd positions blank except a single marker A at 2i−1. End with fixed query A. Retrieving the successor returns bit i. For local keys and values and a fixed final query, the even positions can be summarized independently of i by each head's unnormalized weighted sum and denominator. If those additive summaries are exactly combinable with the odd summaries and occupy b total bits, all 2ⁿ bit strings must yield distinct summaries. Otherwise choose a differing i. Thus b ≥ n, counting any extra pointer statistics too. For the finite-precision model and assumptions in [Sanford, Hsu and Telgarsky](https://arxiv.org/pdf/2408.14332), the corresponding bound is hmp = Ω(n). It does not rule out d=64 on these short sequences. Nor does it apply unchanged to contextual features.
* **No unrestricted one-layer impossibility.** For example, at fixed finite length a position score j log B and digit values in 0…B−1 encode the whole input in a single attention sum up to a known normalizer. With enough precision and readout capacity a lookup on this finite set recovers the successor. Even a standard head can exploit contextual inputs already carrying the predecessor. The matched positional baseline here fails empirically. A universal impossibility claim is too strong.

**CrystalSpec transfer.** ManifoldTreeDrafter.forward consumes fused frozen target taps plus shifted next-token embeddings. chain_draft later recycles predicted hidden states. The target can already encode induction. The probe uses token inputs, learned positions and FP32, without W4, quantized taps, distillation or a pruned vocabulary. The production default group 128 does not divide hidden size 64. The current forward calls causal SDPA and returns vocabulary logits, with no exposed pointer scores or incremental KV path. A port must preserve alignment of next_tokens with the copied IDs, map pruned IDs to full target IDs, merge duplicates before proposing, and account for OOV probability in the verifier. At a tree fork read the parent's raw slice, never the preceding flattened sibling. Test rollbacks, packed boundaries, self-copy, RoPE placement if introduced and equivalence to sequential decoding.

The shifted K tensor keeps its shape. Incremental decoding needs the latest raw half per live branch or access to a recomputation. A dedicated pointer can require a separate key cache, token IDs, score scan, normalization and scatter. The sampler itself stores next slices. No argument certifies zero additional KV traffic or zero latency. Even if τ improves from 2.60563 to 3.04150, on that code distribution a cycle-time increase of about 16.73% erases the advantage. Against standard + pointer the margin is only 9.67%.

**Stage 2.** Run the matched W4 tap-based ablation at the intended 65M-token budget. Keep standard + pointer and shift-only controls, matched seeds and held-out code, retrieval, math and low-copy prompts. Require the planned ≥0.15 mean τ lift with Holm-adjusted p < 0.01, no material low-copy degradation and a net measured throughput win at equal output semantics. The present result promotes the experiment only.

## E · Syndrome-Mux

**T1 · Separate the payloads.** The vow decoder expects a nonzero Hamming syndrome and uses seven positions as base-seven digits. That is log₂7 bits per symbol at most, below three. It recovers a fixed example after deliberate flips. A three-bit tag needs the zero syndrome as well. The forensic fixture alone supplies no quantizer, noise law, or spare correction guarantee.

**T2 · Change basis.** A full-rank 3 × 7 binary parity-check matrix H has a 4-dimensional kernel and eight cosets. Given current rounding bits x and desired tag t, choose edits e with He = t ⊕ Hx. A Hamming matrix contains all seven nonzero columns, so a nonzero difference has a one-flip solution. A uniform independent tag requires a flip with probability 7/8 under minimum Hamming weight. That is 1/8 of coordinates on average. If all seven nearest levels are uniquely optimal every nonzero edit raises squared distortion. At exactly quantized values with grid spacing Δ the expected increase is at least 7Δ²/8 per group for single-level parity edits. A normalized Walsh transform preserves total squared energy. It can redistribute errors, but cannot cancel arbitrary bursts without a noise model and a projection or redundancy.

**T3 · Invert the obstruction.** If only some positions are editable at tolerable cost, every tag is possible exactly when the editable columns span all three syndrome bits. Solve the minimum weighted edit problem on eight syndrome states, with transitions for keeping or flipping each position. A low-cost pair can beat one expensive flip. Syndrome extraction must use the actual packed layout. Reassigning check bits can sacrifice error correction. A changing eviction signal in static weights requires writes or side state. Reading existing payload bytes once is plausible only if the needed group is already fetched and the decoder is fused. Random rounding alone is a weak comparator.

**T4 · Counting and integrity.** A seven-bit word has 128 possibilities. Four data bits plus three free tag bits use all 128, leaving no guaranteed detection or correction for that joint payload. The quotient is a syndrome space, with no automatic orthogonal separation of perturbations or equivalence to a [16,11,4] decoder. Three factors of the [4,3,2] single-parity code give [64,27,8]. Encoding 27 payload symbols requires 37 checks, **137.04% overhead relative to payload**, while 37/64 is the check share of the encoded block. A 2 × 2 × 2 corner pattern has even line sums and escapes detection. Minimum distance eight guarantees detection up to seven bit errors per binary codeword, or unique correction up to three under suitable decoding.

**Decision.** Kill the free-control-channel proposal. If revisited, compare nearest rounding, stochastic rounding, constrained minimum-distortion embedding and explicit metadata. Charge updates, traffic, failures, tag recovery, ECC loss and PPL. Retain the proposed >0.5% relative C4 PPL kill threshold, with a separate fault-injection gate for page integrity. No PPL result was produced.

## Reproduction and limits

From the sprint directory run the following. The optional output argument lets verification modes write independent files. The Stage-1 replay redirects its output to a temporary directory.

```bash
export CUDA_VISIBLE_DEVICES=""
python_cpu=[REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3
cd eim1_astra_probe
probe=probe_kg335d_halfshift_varnspec.py
scratch=$(mktemp -d)
"$python_cpu" -I -B "$probe"
"$python_cpu" -I -O -B "$probe" "$scratch/opt.json"
"$python_cpu" -I -B -W error "$probe" "$scratch/warnings.json"
cmp KG335D_RESULTS.json "$scratch/opt.json"
cmp KG335D_RESULTS.json "$scratch/warnings.json"
sha256sum --check SHA256SUMS
```

Python 3.12.16, PyTorch 2.15.0+cu132, CPU only, one intra-op and one inter-op thread, deterministic algorithms enabled. No bare assertions. The original Stage-1 digest is 4f182decde1902c9028d93dfec0a62ae1dc723f32e52e602ca820a207947562f. All three complete KG-335D runs produced **e454d182f128667ce116fa92e0612de58f6fc0e382e41b6be96b829593322f2c**. Counts and rational searches are exact. Training and log losses use floating point. Reproducibility was verified on this host and software build. The JSON pins the six local inputs. The probe itself needs no network or cloud execution.

The excavation's proposed deterministic halt fails the sieve. The conditional entropy, critical-path and coding bounds are real within their hypotheses. The measured scheduling comparison, calibrated verifier, branch-state cost and distortion budget remain testable. Treat unsupported universal transfers as **FALSE_BEDROCK_SUSPECT**.
