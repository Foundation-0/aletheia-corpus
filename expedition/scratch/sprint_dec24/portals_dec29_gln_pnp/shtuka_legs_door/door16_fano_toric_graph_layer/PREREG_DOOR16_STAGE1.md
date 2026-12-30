# Door 16 Stage 1 preregistration

This protocol freezes the GPU decision before any Door 16 GPU run. Short CPU development checks preceded sealing. No GPU outcome informed the protocol. The hypothesis concerns supervised synthetic reasoning with fixed compute and no pretraining. A CPU result cannot promote the hypothesis.

## Frozen experiment

The primary arm F uses the signed Door 9 triples with zero-based oriented lines
`012 034 056 135 164 263 254`. Each cyclic output gets three alternating minors. That is 42 multiplications, 21 subtractions and 14 further additions per seven coordinates. Calling this 42 MAC slots counts signed accumulations into zero. The explicit arithmetic model counts 77 scalar operations. No dense cubic tensor is formed.

With \(a=2/63\), \(\chi=1-a\), and blockwise \(N=aE_{12}\) in one-based indices, set

\[
T_m(h)=\chi(I+N)h+a m.
\]

This is a design choice using the reciprocal of Door 8A's sharp denominator and complementary weights adding to one. Door 8A proved a projected tariff and a cap equality under hypotheses. It supplied no learned gate or optimal neural step size. At fixed message the unique apex is \(m+(\chi/a)Nm\). The sharp induced infinity norm at step \(k\) is \(\chi^k(1+ka)\). A learned state-dependent message can destroy contraction. No accuracy gate can substitute for a proof of that stronger property.

The public `FanoToricApexLayer(state,u,v,branch=None)` in `fano_toric_layer.py` is parameter-free, blockwise and linear in the channel count for fixed arity. It adds the optional parallel message to the cross product before applying the gate. The cross product is equivariant for the orthogonal stabilizer of the three-form on each block. The shear, dense projections and classifier have no such general guarantee. The hybrid API is checked separately and has no scored sixth trained arm.

All five fitted cells receive the same ordered pair. RMS scaling with epsilon 1e-6 precedes a common trainable 84 by 84 linear mix. Two 42-dimensional tokens enter the interaction. A common 84 to 42 projection merges the two token outputs. Common means same architecture, same initial weights per seed and separate training. Only biases in the T2 and T3 heads are used.

| Arm | Interaction | State update |
|---|---|---|
| F | Two 42 to 56 projections U,V per token, then U of each token crossed with V of the other, then 56 to 42 | \(T_m\) |
| A | PyTorch multi-head self-attention over both tokens, 3 heads, Q,K,V,O learned, dropout zero, no requested weights | \(h+a m\) |
| B | Tokenwise SwiGLU with the same U,V and output sizes as F, applied after the joint input mix | \(h+a m\) |
| C | Only change the seven oriented triples. Shuffle three copies of each coordinate with seed + 16300 until a simple regular hypergraph with a missing pair is obtained | \(T_m\) |
| D | Same triples, initial parameters, shear and message injection as F | \((I+N)h+a m\) |

The shared wrapper is dense. Its input mix lets B see both arguments. A is a local attention control at the same receptive field, with full access to coordinates. The separate Gram-only probe has no trainable parameters and is excluded from speed comparisons. A proof for functions of a Gram matrix says nothing universal about projected attention, raw value streams or 2-WL with richer initial colors.

### Accounting

Each cell has \(10d^2\) parameters and uses \(14d^2\) dense forward MACs per ordered pair, with d=42. The tests check actual trainable counts and projection calls. Every trainable tensor must receive a nonzero gradient on the first update. Count dense MACs as two flops. Charge norms, residuals, gate, dot products, attention, SiLU, softmax, embeddings and heads using `budget` in the layer file. Count each simple scalar operation or transcendental as one. Exclude data movement, indexing, loss, optimizer and backward from the forward model. All training batches and evaluation lengths must have identical parameter counts and max/min forward FLOPs and cell costs at most 1.05. Training time includes backward and the optimizer. These counts are algorithmic estimates, independent of kernel fusion or hardware utilization.

### Data, endpoints and nulls

Each seed trains a fresh model on each task. For task index j=0,1,2, use CPU generator seed \(10000s+1000j+i\) on zero-based training step i and \(10000s+1000j+500+L\) at evaluation length L. Hold batches and label paths fixed across arms. All views of the same example remain a single experimental unit. No selecting the best view, checkpoint, seed, graph size or random-triple draw.

* **T1** uses 3 role-ordered graph vertices in seven coordinates. Draw independent integer 3 by 3 matrices in [-4,4] on a uniformly chosen oriented support. Accept nonzero determinant and absolute normalized volume at least 0.4. Pair every sample with the SO(7) flip of one active and one unused axis. Predict orientation sign. Split by trace of the Gram divided by the gcd of its entries, held out when divisible by 5. This keeps equal Grams, role permutations and common rational rescalings together. Use a shared learned lift on all three vertices. Initialize the cell at a times the first lift, process the second, then score by a learned readout paired with the third. Three extra views jointly change storage order and apply diagonal signs preserving every oriented blade. Reconstruct roles from the incidence map. Compare separately to the fixed cross product and the Gram-only probe \(S=\operatorname{softmax}(G/\sqrt7),\ (SGS^T)_{12}>(SGS^T)_{13}\). Verify every Gram stratum has equally many of each label.
* **T2** uses all 24 elements of S4 as 4 by 4 permutation matrices, row-vector multiplication in input order, and 24-class product labels. Verify all 576 products independently by matrix multiplication. Supervise every prefix from a learned initial state scaled by a. Cycle training lengths 12,2,3,...,11. At 32,64,128 sample uniform prefixes, choose a balanced final product and solve for the last input. Evaluate only the last state. The three additional views conjugate every factor and label by lexicographic S4 indices 1,8,17. Check the group law for each transformed label. Length 32 is diagnostic.
* **T3** uses directed permutation graphs with one marked source and one distinct marked target. Plant a source cycle of length 3 through N−1, uniformly conditional on parity. Draw an independent permutation on the complement. Draw reachable targets at distances 2 through period−1 or unreachable targets outside the cycle. Balance all four combinations of reachability and source-cycle parity. Randomize vertex storage independently four times, transporting successor edges and flags together. Check labels by a second successor walk. The only initial features are three role indicators. Roll out synchronous successor messages for N steps, then read the source. Train at N=12 and evaluate at 32. The primary score is joint four-class accuracy. Report the two marginal accuracies separately. This graph family has out-degree and in-degree one.
* For T2 and T3 record state RMS at step 12 and at the endpoint on the same trajectory, their ratio, RMS displacement and final maximum magnitude. These diagnose drift. They do not replace out-of-distribution accuracy.
* **E** applies to every arm and view. Derange complete inputs with their graph incidence across examples inside each view while retaining the original targets. Run a second forward pass and verify the resulting decisions equal the corresponding permutation of clean decisions. For every arm and length the pooled scrambled accuracy across seeds and views must lie within 0.03 of 1/2, 1/24 or 1/4 respectively. Failure blocks KG-3. Scrambling is a leakage check, with no additional seed votes.

### Execution and statistical rule

Full seeds are 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637. Use 256 updates, batch 96, 384 held-out examples per length before relabeling. Train each arm in FP32 with AdamW, learning rate 0.003, weight decay 0.01, default betas, norm clipping at 1, no scheduler, no dropout. Use the last update. Rotate arm order by seed index plus task index. Enable deterministic algorithms, highest float32 matmul precision and CUBLAS_WORKSPACE_CONFIG=:4096:8. Replay the entire grid twice. Use the first grid for decisions and timing. CPU smoke uses the first two seeds, 4 updates, batch 24, 48 held-out examples per length, and the same endpoints and replay checks.

For each seed and endpoint take each arm's minimum accuracy across the four views. Subtract the control's minimum from F's minimum. A win requires a difference **strictly greater than 0.02**. Use the exact one-sided binomial sign test of probability of such a win at most 1/2 under independent paired seeds. Ties count as losses. Bonferroni adjust over 3 endpoints times 4 controls. Each adjusted p must be at most 0.05 and the mean paired delta must exceed 0.02. With eight seeds this requires eight wins for each comparison, adjusted p = 12/256. No pooling individual predictions as independent seed trials.

| Gate | Necessary result |
|---|---|
| KG-1 | Seals valid, R4 3/3 identical and PASS, structural checks, complete matched grid, finite values, bitwise-equal replay digests including learning traces, parameters, gradients, states and logits. |
| KG-2 | On every T1 seed and view, learned F at least 95%, fixed cross 100% with absolute score at least one, and Gram-only exactly 50%. |
| KG-3 | T2 at both 64 and 128 and T3 joint at 32 each beat A, B and D under the paired rule. All E nulls must pass. |
| KG-4 | Beat C by the same rule at all three endpoints. If C ties or beats F in mean worst-view accuracy at even one endpoint, emit FANO_SPECIFICITY_FALSIFIED and drop the Fano-specific claim. Retain generic sparse products only as a hypothesis. Positive but nonsignificant evidence gives INSUFFICIENT_EVIDENCE and also blocks promotion. |
| KG-5 | Exact RTX 3080 device check. Peak PyTorch allocated, reserved and sampled whole-board NVML memory must each be strictly below 4 GiB. Median paired F/A milliseconds per training update must be at most 1.10 separately on each task. Exit allocated bytes must be zero. |

Warm up on the first 16 updates (CPU one), then synchronize around all remaining updates as a single wall-clock window. Include forward, loss, backward, clipping and optimizer. Pre-stage inputs. Report milliseconds per update and input tokens per second. CUDA uses expandable segments. Sample board power by CUDA UUID via NVML every 100 ms over both full grids including data preparation and evaluation. Require at least three samples, positive readings and gaps at most two seconds. Trapezoidal integration gives joules, divided by elapsed seconds, total processed input vertices or symbols, and 3600 for average watts, joules per token and Wh respectively. Count both clean and scrambled views, training and replay, once per input element. No idle-power subtraction. Board readings include background use. The sampled maximum can miss transients, so allocator peaks are also mandatory. CPU timing values are validated and discarded to keep the sealed receipt reproducible.

## Reproduction and fail-closed behavior

From this directory, the CPU command is

```bash
CUDA_VISIBLE_DEVICES="" "$HOME/.venvs/aletheia-gpu/bin/python3" -I -B run_door16_gpu_bench.py --device cpu --smoke
```

Only after the GPU reservation is released and one RTX 3080 is visible, the separate full command is

```bash
"$HOME/.venvs/aletheia-gpu/bin/python3" -I -B run_door16_gpu_bench.py --device cuda
```

The runner checks the preregistration manifest before and after execution and reruns all R4 modes. CUDA also verifies the complete prep manifest. The root CPU receipt is distinct from `gpu/STAGE1_VERDICT.json`. An atomic INCOMPLETE receipt precedes work. Errors write ERROR and return 1. A completed GPU kill returns 2. CPU smoke success returns 0 with stage1_pass=false. Only the full all-pass CUDA grid can promote Stage 1. File hashes are local integrity checks. No timestamp authority or external publication is implied.
