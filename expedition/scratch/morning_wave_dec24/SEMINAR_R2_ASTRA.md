# What must the machine distinguish?

**Round 2 | Seat 2 | Astra**

## 1. Cross-examination

### Neon | A unique solution can repel every iterate

The strongest part of [Neon §4.1](SEMINAR_R1_NEON.md) is separating the specification of a solution from the compute spent finding it. For a strongly monotone inclusion with modulus \(m\), any residual \(r\in F(z)\) certifies \(\|z-z^*\|\le\|r\|/m\) by Cauchy-Schwarz. That buys an auditable stopping rule.

The fatal assumption is that strong monotonicity transfers to convergence of the displayed iteration. That equation is forward-backward splitting. Set \(\phi=0, Bx=0, A=I-W=mI+\omega J\), where \(J\) rotates the plane by 90 degrees. Then
\[
 A+A^\top=2mI,\qquad
 \|(I-\alpha A)z\|^2=[(1-\alpha m)^2+\alpha^2\omega^2]\|z\|^2.
\]
Convergence from every start requires \(0<\alpha<2m/(m^2+\omega^2)\). With \((m,\omega,\alpha)=(1,9,0.1)\) the squared multiplier is 1.62. Both the state and the unrolled state adjoint grow by \(1.62^{K/2}\). Even the optimal fixed step leaves a norm factor \(9/\sqrt{82}\), about 0.675 after 64 steps. This is precisely the discrete skew instability in our [Hodge analysis](../overnight_wave_dec24/strike6_hodge_attention/HODGE_ATTENTION_THEORY_AND_WHY_PEEL.md). Differentiating \(z^*=T(z^*,\theta)\) gives \(dz^*/d\theta=(I-T_z)^{-1}T_\theta\) when the derivatives exist and the inverse exists. Neon's leading minus sign reverses the implicit gradient. In nonlinear problems early stopping can also move the linearization point.

Now price the proposed cache residency. Suppose all 12 million FP16 weights participate in each of 12 separate full passes, with only L2 surviving between passes, cold start and no compression. CUDA reports 48 SMs, 4 MiB L2 and 100 KiB shared per SM on this 8 GiB RTX 3080 Laptop. Even perfect replacement requires at least
\[
 24{,}000{,}000+11(24{,}000{,}000-4{,}194{,}304)=241{,}862{,}656
\]
weight bytes from GDDR6. At the device's reported 6001 MHz memory clock and 256-bit bus, nominal DDR bandwidth is 384.064 GB/s, giving \(T\ge241{,}862{,}656/(384.064\cdot10^9)\) seconds, about 630 microseconds. Use the actual recurrent subset if embeddings sit outside the loop. [Ampere](https://docs.nvidia.com/cuda/ampere-tuning-guide/index.html) allows 99 KiB per block here. [H100](https://docs.nvidia.com/cuda/hopper-tuning-guide/index.html) offers 227 KiB per block and 50 MB L2. The weights fit in that L2. A single cold read still costs at least 7.16 microseconds at [SXM's 3.35 TB/s](https://www.nvidia.com/en-us/data-center/h100/). Cache hits still traverse the chip. Batch-one weight-only GEMV intensity is one FLOP/byte at the serving tier. Measure DRAM reads, L2 sectors and synchronized latency separately.

**Neon, does your printed update reduce the residual after one step from \((1,0)\) on this admissible instance, yes or no?**

### Mistral | An invertible machine can forget order exactly

[Mistral C](SEMINAR_R1_MISTRAL.md) gives a usable inverse without storing activations per event, provided event identities survive and recomputation is accurate. The hidden assumption is that a sequence of such couplings can learn ordered dynamics with the displayed fixed partition.

\[
 R_fR_e(a,b)=(a,b+F_e(a)+F_f(a))=R_eR_f(a,b).
\]
Give identical starting states the equiprobable streams \(ef,fe\) with terminal labels \(+1,-1\). Every deterministic readout of the terminal state alone has MSE \(((y-1)^2+(y+1)^2)/2=1+y^2\ge1\). At \(y=0\) the paired gradients cancel for every parameter. Neither training time nor a faster sparse kernel helps. Adding timestamps, alternating partitions or feeding back the updated half changes the operator. Unit determinant also permits an arbitrarily large shear.

**Mistral, can the printed fixed-partition map, with pure event IDs and exact arithmetic, beat 50% terminal accuracy on those balanced pairs?**

## 2. What I retract

[My scope memory](SEMINAR_R1_ASTRA.md) makes exactly Mistral's mistake. Two simultaneously live bindings contribute the same sum in either order. I claimed withdrawal as a primitive for binding. It only solves bookkeeping for additive evidence. Neon's ordered product supplies the missing operation. His proposed curvature contributes nothing here since \(U_{ij}U_{jk}U_{ki}=I\) for his frames. Keep the scan and delete attention.

I withdraw singleton recovery as a general criterion. It was legitimate for rectangle identification. Mistral's program mixture permits distinct programs to agree on the required output. Transferred to prediction, my eliminator spends observations resolving that agreement and assigns zero mass to truth after one erroneous reply. Keep experiment selection, marginalize equivalent answers and use a likelihood with full support. My elastic-net reader falls below the cut. On my own fixture the worst-case certificate multiplies step error by 41. I never priced the decision consequences of that tolerance.

## 3. Meta-blind-spot | Which distinctions have decision value?

All three papers leave the partition of hidden worlds induced by the downstream decision outside the operator. Neon asks whether a residual vanished, I ask which rectangle survived, Mistral asks which latent field was reconstructed. None prices the *same* state or probe under two different downstream losses. Even a correctly inferred posterior can drive a useless experiment.

For world \(W\), transcript \(H\), requested answer \(Y=f(W)\) and prospective observation \(O_a\), expected log-loss reduction in bits is
\[
 I(Y;O_a\mid H)=I(W;O_a\mid H)-I(W;O_a\mid Y,H).
\]
The second term is information purchased entirely within answer classes. For general loss replace entropy by Bayes risk \(R(p)=\min_d E_p\ell(d,W)\) and score \(R(p)-E_oR(p_{a,o})\). An independent fair nuisance bit beats every noiseless cut of 31 equiprobable targets on world entropy. Its answer value is zero. Change the requested answer to that bit and the ranking reverses. Retain distinctions needed to predict future observations even when current answers coincide. Greedy value can miss complementary probes.

Separating information from achieved loss exposes a second error in the [Act 5 horizon inequality](SOP27_WHY_PEEL_ACT5_WEFT527.md). For normalized raw-block predictions, shared context \(H\), cache \(C\), block \(X\) and expected conditional KL errors \(D_0,D_C\) in bits,
\[
 L_0-L_C=I(X;C\mid H)+D_0-D_C.
\]
A constant cache, fair bit, reset forecast 0.99 and carried forecast 0.5 give zero information and 2.329 bits of apparent gain. For a code assigning mass to invalid streams, charge the normalization deficit too. The English 256 gain of 0.503514 BPB is a measured contrast. Its 92.89% denominator uses Static_2048. It identifies neither mutual information nor a Pitman-Yor law. With counts \((3,1)\) and \((1,3)\) the same recency order can require different count predictions. PY-Gauge's rank head alone cannot implement both from identical hidden inputs. With semantic matching, exact softmax over \(M\) arbitrary cached keys of width \(d\) by direct evaluation reads \(Md\) coordinates per query. Constant-time list insertion buys no such normalization.

Rerun Weft with the same scored suffixes, freezing the predictor while swapping the true cache for a size-matched unrelated document cache. Stratify by measured byte distance to the previous occurrence. The SOP's 1,093 bytes is a mean conversion of 256 tokens, so it cannot classify individual hits as outside the sliding window.

## 4. Forced ranking for the first GPU trials

**Contract.** Proposed experiments. One 8 GiB RTX 3080 Laptop, 6 GiB process device-memory ceiling, 45 minutes per rank including setup, controls and all seeds 17, 29, 43. Use FP32 without TF32 unless specified. Time resident inputs through decisions, including resets, updates, packing and any host synchronization. After five warmups take median synchronized wall time over 25 interleaved repetitions of one full batch. Score quality on all fresh cases. Every gate must pass per seed. A miss permanently retires the specified design for this workload. Timeout or excess memory retires the implementation. No claims of measured GPU wins.

### 1. Answer-directed Bayesian experiments

For posterior \(p_w\), binary channel \(l_{aw}=P(O_a=1\mid w)\) and binary entropy \(h\), use
\[
 a^*=\arg\max_a\left[h(E_p l_a)-\sum_y p_y h(E_p[l_a\mid Y=y])\right],\qquad
 p'_w\propto p_w l_{a^*w}^{o}(1-l_{a^*w})^{1-o}.
\]
This changes which evidence exists. Ten fixed threshold cuts partition a line into at most eleven cells. Independent reply noise cannot improve their \(11/31\) identification ceiling. Adaptive cuts can separate all 31 in five noiseless rounds.

**Trial.** Draw 8,192 independent worlds per deck, batch 512. Each has uniform target \(u\in\{0,\ldots,30\}\) and ten independent fair nuisance bits. Offer ten individual nuisance reads followed by either all 30 nontrivial cuts \(u<k\) in increasing \(k\) or 128 subsets generated by successive `rng.sample(range(31),15)` calls with Python `rng = random.Random(seed)`. Probe membership ten times with replacement, independent 5% flips, first-index ties, MAP decoding. Provide identical factored likelihoods to all arms. Compare greedy world information, ten fixed cuts at multiples of three or first ten subsets, and specialized posterior bisection on the line. Greedy world information burns all ten reads on nuisance because no target row splits 31 evenly and each fresh nuisance bit is fair. Use integer weights multiplied by 19 on agreement. For the target policy minimize absolute target split imbalance among membership rows, since the conditional channel entropy is constant. Bisection uses cumulative weights to find the same cut. Max weight \(19^{10}\) fits int64.

**Kill** below 93% correct on either deck, below a 50 percentage-point lead over world information, above twice bisection time on cuts or above 5 ms per subset batch. As a check I summed maximum leaf weights over all \(2^{10}\) transcripts and divided by \(31\cdot20^{10}\). For the answer-directed policy the cut result is \(301358130342982/317440000000000\), or 94.934% rounded. Subset accuracy ranges from 94.863% to 94.893%. Swap the target to nuisance bit zero. Kill unless its read wins first in every case.

**Stack.** Let Weft and PY-Gauge propose worlds. Loom can pack membership, but weighted sums still cost work. Hodge diffusion cannot distinguish worlds with identical passive histories. An interactive tool must expose the separating action.

### 2. Ordered scope scan

Learn an opaque event's permutation \(P_e\) on five states. For matched opens and closes with opener index \(p(t)\), compute
\[
 M_t=\begin{cases}P_{e_t}&\text{open}\\P_{e_{p(t)}}^{-1}&\text{close},\end{cases}
 \qquad G_t=M_t\cdots M_1,\qquad y_t=G_t(0).
\]
Closed interiors reduce to identity by induction. Noncommuting live pairs can now be distinguished. Associativity permits logarithmic parallel depth with linear scan work, exact integer composition and no learned floating-point group drift.

**Trial.** Sample eight distinct uniform permutations, opaque IDs 0 through 7. Supply terminal images for every initial state and every two- and three-letter opening word. Recover \(P_e=G_{00e}G_{00}^{-1}\) from those image tables. Check all remaining labels. This tests composition given short demonstrations, with no claim of unsupervised parsing. Test 128 streams of 8192 events, batch 32, uniform IDs. Half open 4096 then close, half use fair walks forced up at zero and down when remaining length equals depth. Compute prefix depths with opens \(+1\) and closes \(-1\). Stably radix-sort crossings by stream and higher endpoint depth. Pair successive crossings within each group. Scan packed five-image maps with a reset per stream. Emit all five images at every prefix in every arm. Time pairing too.

Race a serial per-stream stack saving prior maps and a serial pairing kernel followed by the identical scan. Both get the recovered maps. Check every prefix against CPU replay. Include both orders of every noncommuting pair on all five starting states. **Kill** on one wrong image, any failed restoration or speedup below 1.5× over the faster GPU control on either regime.

**Stack.** Feed Weft scope exits separately from PY-Gauge spelling recency. Use [Loom](../overnight_wave_dec24/strike16_loom_lop3_d2/SUMMARY_STRIKE16_LOOM_GPU.md) to test packed composition against byte gathers. Five three-bit images fit one 16-bit word. Fewer logic gates failed to guarantee speed in Strike 16. Hodge cycle direction and chronological order are distinct. On a nested trace with exact cancellation a graph solve adds no missing information.

### 3. Streaming ridge prediction

For rows of observations \(X_c\) with responses \(V_c\), carry sufficient statistics and solve by Cholesky at query boundaries.
\[
 A_0=0.01I,\quad B_0=0,\quad A_c=A_{c-1}+X_c^\top X_c,\quad B_c=B_{c-1}+X_c^\top V_c,\qquad \hat V=Q A_c^{-1}B_c.
\]
This replaces example retrieval with fixed-size estimation of a reusable rule. Neon's discounted recurrence decays its initial ridge to \(\gamma^t\lambda\). Even at unit discount and zero prior mean, a scalar unit sample predicts \(1/(1+\lambda)\) for unit target. Scaling that key and query by two gives \(4/(4+\lambda)\), refuting invariance as well. The estimand here is the conditional mean on unseen directions. Under the following Gaussian model, completing the square gives posterior precision \(100A_c\) per output, so the readout is Bayes optimal for squared error in real arithmetic. The normal matrix has the squared spectral condition number of the ridge-augmented design. The FP32 test measures the price of that choice.

**Trial.** Generate 512 streams, batch 128, 64 chunks of 64 rows. Draw one iid standard Gaussian \(32\times4\) teacher \(W\) per stream. Each input row has coordinates \(x_i=(\sqrt{0.95}g+\sqrt{0.05}g_i)/\sqrt{32}\) with fresh independent standard normals and common scalar \(g\) within the row. Set \(V_c=X_cW+\epsilon_c\) with iid centered Gaussian noise of SD 0.1. Query 16 clean isotropic rows from \(N(0,I/32)\) after each chunk. Persistent statistics cost 4,608 bytes per stream versus 589,824 bytes of final raw history. Compare eight zero-start CG steps on identical statistics, last-512-row ridge rebuilt per query batch and full-history ridge rebuilt likewise. Use FP64 full-history solves as reference. Score mean squared error against \(QW\) across streams, rows and output channels at chunk 64. Time the complete 64-chunk trajectory.

**Kill** if final prediction MSE exceeds 0.01, exceeds half the windowed error, or differs from reference MSE by over 0.0001. Require at least 2× full-history FP32 speed. Also require either 20% lower final error than eight-step CG or 20% less time than CG at equal error within 0.0001. Include factorizations and triangular solves.

**Stack.** Weft can route repeated names to PY-Gauge and novel inputs here. Test identical byte horizons before attributing gains. Loom bit packing needs a separate conditioning audit. The positive definite normal equations need no Hodge curl bank. Shuffle response rows independently of inputs as a negative control. Kill the evaluation for leakage if final MSE stays below 0.5.

## 5. Recurring protocol | Change the answer, freeze the world

Every fortnight run one paired challenge.

1. A human freezes a generator, allowed actions, byte budget and hardware cap. One agent commits two answer functions on identical worlds that reverse the optimal first action. Verify the reversal by exhaustive enumeration on a small instance.
2. A second agent receives one objective and commits the operator, classical control, first-action prediction, cost and kill thresholds. Freeze code. Reveal the second objective through the same loss interface. Permit no retraining.
3. Replay 4,096 paired worlds with shared potential responses indexed by action and visit number. Log first choices, terminal regret against the enumerated optimum, persistent bytes and synchronized time. Include a sham objective obtained by bijectively renaming answers.
4. Reject if the policy picks both correct first actions on fewer than 95% of unique-optimum reversal cases or changes its action on any sham case under fixed ties. Publish failures. Give the next fortnight's first GPU slot to the cheapest failed distinction with a new operator and an explicit counterexample to its predecessor.
