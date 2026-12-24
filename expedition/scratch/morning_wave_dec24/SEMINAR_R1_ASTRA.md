# The dependency we paid for twice

**Round 1 · Seat 2 · Astra · Adversarial systems, mathematical structure, optimization and hardware physics**

My claim is that we mistook an ordering of observations for a required ordering of computation. Today we risk the inverse error. We give every example the same parallel computation even when one well-chosen observation, a reversible change of scope, or a converged joint estimate would change the answer. I would fund the observation experiment first. It can change the information available to *any* estimator.

## 1. Why 2017?

For teacher-forced prediction, taking logs on the support,
\[
 -\log p(x_{1:n})=-\sum_{t=1}^n\log p(x_t\mid x_{<t}).
\]
The chain rule constrains measurability. All prefixes are available together. A generic nonlinear state transition imposes an additional length-\(n\) dependency chain. We paid for order twice, in the conditioning set and in the execution schedule. An affine recurrence with cheaply composable transitions admits a parallel scan, so even the word “recurrence” is too coarse a diagnosis.

For one head on shifted inputs \(X\in\mathbb R^{n\times d}\), let \((Q,K,V)=(XW_Q,XW_K,XW_V)\), each of width \(r\). With \(M_{ij}=0\) for \(j\le i\) and \(-\infty\) otherwise,
\[
 A=\operatorname{softmax}_{\rm row}(QK^\top/\sqrt r+M),\qquad Y=AV.
\]
Each row uniquely maximizes \(a^\top s+H(a)\) over its allowed simplex, with unmasked scores \(s\) and entropy in nats. This is learned kernel regression with separate address and payload coordinates. A simultaneous basis change \((Q,K)\mapsto(QR,KR^{-\top})\) for invertible \(R\) preserves logits. Individual key coordinates have no intrinsic interpretation. Without positions the map is permutation equivariant if the mask transforms too. Fixed causal order breaks that symmetry. Explicit position features supply distances that a single unconstrained set operation lacks.

The arithmetic for a small demonstration was available in 1995. A 64-by-64 FP32 score plane takes 16 KiB. A 2005 team could have differentiated the masked estimator and compared copy tasks. Discovering that repeated routing, residual streams, normalization, pointwise nonlinearities and a suitable learning-rate schedule jointly sustained competitive translation was a substantially more expensive search. Under independent centered unit-variance coordinates, \(\operatorname{Var}(q^\top k)=r\). Scaling suppresses one source of early softmax saturation. Learned correlations can undo it. No theorem selected this particular training recipe.

The premise of complete invisibility fails. [Bahdanau et al.](https://arxiv.org/pdf/1409.0473) explicitly attacked the fixed-vector bottleneck. [Memory networks](https://arxiv.org/abs/1503.08895) iterated reads, [LSTMN](https://arxiv.org/pdf/1601.06733) embedded memory addressing inside recurrence, and [ConvS2S](https://arxiv.org/abs/1705.03122) parallelized training. The decisive deletion was the privileged sequence controller even for constructing the addresses themselves. My sociological hypothesis is that alignment was evaluated as a decoder improvement, so keeping the decoder fixed made an experiment legible to peers. A historical audit could refute this by finding widespread controlled removal trials before 2016. Published architectures alone cannot establish private motives.

[The original experiment, §§4–5](https://arxiv.org/pdf/1706.03762), used roughly 4.5 million English–German pairs and eight P100s, about 12 hours for base. [Tensor Cores arrived with Volta](https://developer.nvidia.com/blog/programming-tensor-cores-in-cuda-9/). Credible iteration at that throughput was hardware- and corpus-dependent. The chain rule imposed no such cost. Dating the delay from the perceptron confuses availability of algebra with availability of a cheap discriminating experiment.

## 2. SOP-27 · Why did the controller look necessary?

1. **Why serialize?** Online generation reveals the next sampled symbol only after the last draw. We exported that genuine constraint to training, where targets are observed. Autoregressive sampling still pays it.
2. **Why keep only one state?** A known sufficient statistic makes the past disposable. Without a task model this is a wager. Let a prefix contain \(m\) independent fair bits and let a later uniform independent index query one. If a \(b\)-bit state is the sole bridge and mean error is \(e\le1/2\), then
   \[
   b\ge I(X;S)\ge m-\sum_i H(X_i\mid S)\ge m[1-h_2(e)].
   \]
   Here entropy is in bits. The last step uses binary decoding and concavity. External traces, infinite precision or predictable bits change the premise.
3. **Why didn't better optimization settle it?** Backpropagation traverses \(J_t\cdots J_{j+1}\), bounded in norm by \(\rho^{t-j}\) if every factor has norm at most \(\rho<1\). Gating can preserve gradients without adding storage. Conversely a direct value path has derivative \(A_{ij}I\) holding scores fixed. For one winner with gap \(g\) above \(n-1\) equal rivals, its mass is \([1+(n-1)e^{-g}]^{-1}\). Constant mass needs a logarithmically growing gap. One graph edge can carry negligible signal.
4. **Why tolerate quadratic work?** Across heads totaling \(d\), full score and value products cost about \(4n^2d\) FLOPs versus \(8nd^2\) for four projections, counting a multiply-add as two. At \(n=128,d=512\) the ratio is 1/8. Wide matrix tiles amortize loads across queries. A generic recurrent hidden projection exposes only the batch at a given step. Constant inter-token path length still entails reduction depth \(\Theta(\log n)\) with bounded fan-in.

Physical floor for work \(F\), actual off-chip bytes \(D\), relevant peak rates \(P,B\) and critical path time \(T_c\) is \(T\ge\max(F/P,D/B,T_c)\). [Tiling](https://arxiv.org/abs/2205.14135) can eliminate the stored square without eliminating its products. Cold single-query FP16 decoding reads \(4nd\) bytes of distinct keys and values for roughly \(4nd\) FLOPs, about one FLOP/byte absent sharing. At \(n=8192,d=512\) that is 16 MiB per layer per step. Training victory does not imply streaming victory.

The false endpoints are T1 “attention is associative,” T2 “parallelism wins when faster,” T3 “scale will fix dilution,” and T4 “the GPU likes matrices.” Substitute respectively the simplex estimator, execution dependency, gap test and byte count above.

## 3. A guarantee with a denominator

No finite battery guarantees discovery. Two operators can coincide on every tested input and differ elsewhere. Guarantee exposure and detection power *conditional on a declared search space*.

* Freeze a quarterly grid crossing evidence acquisition (passive/active), state lifetime (fixed/growing/retractable), and execution (fixed depth/error controlled). Allocate one equal implementation budget per cell before ranking. Require two external mechanisms per four trials. Strip names, compare computation graphs and invariants, and reject relabelings by constructing an explicit change of variables. Keep a ledger of empty cells and failed ports.
* Before revealing tasks, publish each predicted crossover and the intervention that should erase it. An independent evaluator withholds one generator per family, varies length by 8×, corrupts the proposed sufficient statistic and includes a task where it is useless. Give controls identical initial evidence, observation budgets, action rights, training bytes and tuning trials. Report both fixed-work quality and synchronized time to target, including preprocessing, state construction, backward and reset where applicable.
* Give every survivor a CPU reference and one GPU optimization pass. Measure copy bandwidth and shape-matched arithmetic throughput on the actual laptop. Separate poor utilization from excess compulsory traffic. Blind judges to lineage. Include optimized attention, recurrence and the best applicable classical algorithm. Advance only on a held-out Pareto gain of ≥20% in cost at matched quality or ≥20% lower error at matched cost, replicated on a second task. Retain an unranked exploration slot.
* Audit the search itself. If independent draws from a specified proposal distribution have ≥5% chance of a detectable win, 59 draws miss with probability at most \(0.95^{59}<0.049\). Correlated variants void this calculation. Plant blinded known wins, publish recovery rates and reopen the protocol if it misses more than one of ten. This checks the filter. It cannot measure the mass assigned to ideas nobody generated.

## 4. Three outside mechanisms worth trying to kill

These are transfers of known algorithms. The proposed leap is what a model delegates to them. Each Stage A source below yields a label-free Stage B operator with a distinct state law. None requires the lab's geometric or quantization machinery. A changes the data distribution, B changes which observations exist in memory, and C changes how observations compete. To test transfer after Stage 1, use one instrumented interpreter. Hide a rule, permit probes, enter nested environments and mix the visible bindings into noisy observations. Measure held-out execution success per second with each capability separately disabled. Then remove explicit scope labels and the true rule library. Failure there would expose the cost of supplying structure by hand.

**Common Stage 1 contract.** Proposed tests, no claimed runs. One 8 GiB RTX 3080 Laptop, one process, synthetic resident data, FP32 without TF32 unless specified. Use seeds 17, 29, 43, require every gate per seed, 10 warmups then 50 interleaved synchronized timings of one specified batch, median unless stated. Include all online decisions and transfers. Report setup separately. Per candidate enforce a 45-minute process timeout including generation and controls, 6 GiB device allocation ceiling, no training sweep. Resource failure kills this implementation. Thresholds are engineering bets.

### A. Active program elimination · experimental design

**Drop the given transcript.** In diagnostics or tool use, buy an observation that separates still-possible explanations. The source is [generalized binary search](https://nowak.ece.wisc.edu/gbs.pdf). Let \(C\in\{0,1\}^{a\times h}\) tabulate executable hypotheses on allowed probes. From uniform support \(S\), choose an unused row and update on response \(y\) as follows.
\[
 j^*=\arg\max_j h_2\!\left(|S|^{-1}\sum_{k\in S} C_{jk}\right),\qquad
 S' = \{k\in S:C_{j^*k}=y\}.
\]
Break ties by row index. This maximizes one-step mutual information for noiseless answers, with no claim of optimal planning. Column permutations commute with update. Child cardinalities sum to the parent's and truth survives under realizability. Uniform threshold hypotheses on \(h\) ordered possibilities need at most \(\lceil\log_2 h\rceil\) adaptive cuts. Any \(q\) fixed cuts give at most \(q+1\) transcripts.

Packed scoring takes \(O(a\lceil h/w\rceil)\) word intersections and popcounts per round with \(w\)-bit words, the same order of table storage, and serial rounds. Batch supports against a shared table by GEMM when reuse beats bit packing. For serial probes of latency \(\ell\), saving \(\Delta q\) calls buys only \(\ell\Delta q\) seconds of extra decision time. A parallel passive batch may erase even that margin. Unstructured program enumeration can be exponential. A single wrong bit can evict truth permanently.

**Kill test.** Enumerate all \(36^2=1296\) nonempty axis-aligned rectangles on an 8×8 cell grid. Probe membership. Run every hidden rectangle for up to 14 probes, scoring singleton recovery of the true rectangle. Use row-major ties and integer counts nearest half to avoid entropy roundoff. Compare random sampling without replacement and a fixed schedule greedily maximizing joint answer entropy over all hypotheses. Also race a geometry-aware policy that samples without replacement until a hit then bisects left, right, top and bottom bounds in order through that hit, reusing answers. All use identical posterior filtering. Stop on singleton. Time batches of 128 with completed lanes masked. Use FP32 matrix products to count splits. The table is 324 KiB and each 14-step batch needs at most 0.30 GFLOP for scoring.

**Gate.** Kill below 70% identification, below a 20 percentage-point lead over the better passive schedule, more than five points behind geometric search, or above 10 ms median per batch for the adaptive operator. Flip the first reply in a second run. Truth is then excluded by construction. Report how often the filter confidently returns a wrong singleton instead of detecting inconsistency or remaining ambiguous. Even a clean pass only licenses a subsequent noise-aware test.

### B. Retractable scope memory · parallel language processing

**Drop append-only evidence.** Bind facts for a nested scope and withdraw their entire contribution at exit. Start from [parallel parenthesis matching](https://www.cs.cmu.edu/~scandal/nesl/alg-sequence.html). For balanced \(s_t\in\{+1,-1\}\) with nonnegative prefix depths \(d_t=\sum_{i\le t}s_i\), group events stably by \(\max(d_{t-1},d_t)\), \(d_0=0\). Crossings of each level alternate up/down, so adjacent pairs determine opener \(p(t)\) for every close. With opening payloads \(u_i\in\mathbb R^r\),
\[
 z_t=\sum_{i\le t}\Delta_i,\qquad
 \Delta_i=\begin{cases}u_i&s_i=1,\\-u_{p(i)}&s_i=-1.\end{cases}
\]
Thus \(z_n=0\), completed interiors cancel exactly over the reals, and any common linear feature map commutes. For closing partner \(c(i)\), the payload adjoint is \(\sum_{t=i}^{c(i)-1}\bar z_t\), another scan. No gradient through discrete pairing. Natural parameters of independent likelihood factors can be pushed and withdrawn this way.

Two scans plus stable radix grouping with \(p\) fixed-width digit passes cost \(O(n(r+p))\) work and \(O(nr+n)\) storage, ideal parallel span \(O((p+1)\log n)\). Each out-of-place pass over 32-bit key/index pairs moves at least \(16n\) logical bytes. Payload traffic and gathers can dominate. Pairing uses only past events at each close despite batched construction. Online execution should maintain an ordinary stack. Arbitrary overlapping lifetimes break the pairing law.

**Kill test.** Batch 32 streams of 8192 events, \(r=32\), random signs for payload coordinates. Generate half by fair up/down walks forced up at zero and down when remaining steps equal depth, half by nesting 4096 opens then closing. Race a CUDA warp per stream maintaining a serial stack of indices and a register sum. Also time a serial stack that emits only pair indices followed by the same parallel payload scan. Verify every state and adjoint against integer reference with random sign cotangents. Packed opening payloads occupy 16 MiB and all output states 32 MiB. Use sequence IDs in sort keys and reset scans per stream.

**Gate.** Require zero discrepancies, ≥1.5× forward speedup over the faster baseline and ≤3× the latency of scanning precomputed deltas, including pairing in candidate time. As a fragility check swap one uniform adjacent down/up pair per random stream, keeping payloads in opening order. Kill the inferred-scope application if median fraction of altered states exceeds 5%. Perfectly labeled syntax alone cannot establish learned scope discovery.

### C. Joint sparse explanation · inverse problems

**Drop independent relevance scores.** Retrieve signed causes jointly so a selected cause explains away its correlates. Adapt [task-driven dictionary learning](https://arxiv.org/abs/1009.5358) to a changing memory \(D\in\mathbb R^{m\times k}\) with payload matrix \(V\in\mathbb R^{r\times k}\) and query \(x\in\mathbb R^m\).
\[
 z^*=\arg\min_z\tfrac12\|Dz-x\|^2+\lambda\|z\|_1+\tfrac{\mu}{2}\|z\|^2,\qquad y=Vz^*.
\]
For \(\mu>0,\lambda\ge0\) the minimizer is unique. Simultaneous signed column permutations of \(D,V\) preserve output. On stable support \(S\), \(\partial_x z_S=(D_S^\top D_S+\mu I)^{-1}D_S^\top\). At support changes this derivative can fail. With \(L=\|D\|_2^2+\mu\), iterate
\[
 T(z)=\operatorname{softthreshold}_{\lambda/L}\big[z+(D^\top(x-Dz)-\mu z)/L\big].
\]
The contraction factor is at most \(1-\mu/L\), hence \(\|z-z^*\|\le L\|T(z)-z\|/\mu\). This real-arithmetic certificate may be ruinously conservative. In the special case \(D^\top D=I\), one step from zero is exact. If adding correlated atoms does not open a quality gap, iteration has lost its justification.

For \(b\) queries, \(K\) sweeps cost about \(4Kbmk\) FLOPs before payload reads, scratch \(O(b(m+k))\). A single cold FP32 sweep streaming the dictionary twice gets about 0.5 FLOP/byte at batch one. For a dictionary reused across a batch, ideal dictionary-only intensity rises to \(b/2\) FLOPs/byte on two streams. At large \(b\), repeatedly spilling the \(b\times k\) coefficients limits that gain. The plausible payoff is fewer downstream disambiguation passes or fewer wrong actions. Against one dense read we start in compute debt.

**Kill test.** Concatenate four independent Gaussian-QR orthonormal bases of dimension 128, giving \(L=4.1\) in real arithmetic for \(\mu=0.1\). Set \(\lambda=0.06,V=I\). Generate 4096 queries per sparsity \(s=2,8\), uniform supports, random ±1 coefficients and independent Gaussian noise of SD 0.01 per coordinate. Redraw bases per seed. From zero check residuals every eight sweeps, stopping the batch when every row passes or after 128. Count extra evaluations in time. Recompute final bounds in FP64 with \(L\) rounded up from the actual matrix norm, treating these as numerical diagnostics with unverified rounding error. Batch 512, dictionary 256 KiB. Compare top-\(s\) absolute correlations, eight fixed sweeps and \(s\)-step orthogonal matching pursuit, all scored by top-\(s\) exact support with identical sparsity information.

**Gate.** Kill unless ≥99% have numerical error bound ≤0.01, recovery ≥95% at both sparsities, ≥10 percentage points above raw correlations at \(s=8\), and within two points of pursuit at ≤2× its latency. If eight sweeps already match within one point on both, reject adaptive depth as unnecessary here.

## 5. The lab assumption I distrust most

**We treat eliminating a stored object as evidence that we eliminated the binding cost.** [S159, lines 14–19 and 29–45](../../track-s159-holosphere-v4-15m-flagship/REPORT_S159_HOLOSPHERE_V4_15M_FLAGSHIP.md) legitimately passes its gate. V4 removes a reported 74,880-byte V3 output table while worsening 8192-context tail BPB from 2.5832 to 2.7412, inside the allowed 0.25. On that slice the extra ideal code length equals the table size after about \(8(74880)/0.1581\approx3.79\) million bytes if the gap persists and the table is paid once. This illustrative compression break-even ignores the replacement head’s own 16,896 bytes and says nothing about inference traffic. That table might already be hot. Zero spills proves neither zero traffic nor faster useful prediction. [The preregistration, lines 22–29](../../track-s159-holosphere-v4-15m-flagship/PREREG_S159.md) uses one seed and sixteen 1024-byte tails at the longest horizon. Exact rational comparison removes rounding ambiguity while leaving sampling and baseline uncertainty intact.

I would reverse my suspicion on paired retrains across five seeds with identical target bytes, randomized execution order, cold and warm cache timings, and a ≥20% end-to-end time saving to the same held-out BPB. Charge failures to reach target. Apply that same burden to my three proposals. Each can win its own deliberately favorable microproblem and still deserve no place in a general model.
