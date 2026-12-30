# ASTRA-4 • Routing, capacity expansion and observer noise

**Registered gates · routing PASS · expansion PASS · deconvolution PASS**

The four-way router scored 1.000 at each held-out length on purpose-built, order-identifiable streams. Mean pooling scored 0.500. The stream generator differs from the one in [weft-loom #89](https://github.com/Moissanite-Labs/weft-loom/pull/89). No deterministic or learned router can separate equally likely labels with identical ordered input laws.

Mean statistical validation NLL was 1.801105 for scratch, 1.745072 for shared-LR expansion, 1.744713 for differential LR and 1.740870 with routed inference. The worst blind/oracle MSE ratio across the 20 channel, width and SNR settings was 1.001683.

**Limits on the conclusions**

- Routing depends on the stream format. Changing the serialization while preserving the answers drove algorithmic routing accuracy to zero in the post hoc test.
- Differential LR beat shared LR by 0.000358 nats on average, with 2/3 paired wins. Shared LR beat scratch in every seed. The predicted Trap 5 penalty did not appear.
- Blind shrinkage raised mean language-model NLL in all 20 arm and SNR combinations. The MSE result does not transfer to this front end.

[Preregistration](PREREGISTRATION.json) SHA-256 `bc764068d587c26bee249475b0dfb785817feeb78554fa8cc2efbf899523fe15`. The local seal preceded CUDA and empirical scoring. It has no external timestamp. The code was implemented after the protocol was sealed. The SHA-256 of the concatenated files `race.py`, `streams.py` and `analysis.py` in that order was `a28012bfc9e584f43072597ec85477bc9aa3e2ecd4438264ae9bceaee01987f2` for every completed arm.

Each seed receives equal weight. Individual results retain full floating-point precision in JSON. Accuracy denominators are 1,536 per class and length across three seeds. NLL is in nats per predicted symbol. The decisions use unrounded numbers.

| Registered comparison | Observed | Met |
| --- | --- | --- |
| C NLL < B | -0.000358 difference | True |
| C NLL ≤ A | -0.056391 difference | True |
| D NLL ≤ A | -0.060235 difference | True |
| D > A at 128 | 0.980469 accuracy difference | True |
| D > A at 256 | 0.981771 accuracy difference | True |
| D tok/J > A | +36.57% | True |
| Birth shock < 0.00001 | 0 maximum | True |

## 1. Typed-order routing and exact computation • PASS

Every row has the same fields `(u,v,c,w)` for source, destination, operator and toll. The router sees a single prefix through the terminal answer position. It never receives a task index, target, partner, future token or length feature. At evaluation the four classes are mixed by a random permutation. Each length has 512 rows per class per seed. Training lengths are 12, 14, 16, 18, 20 and 22. All four evaluation lengths are unseen.

**What is identifiable.** In each graph pair, one row lists two directed paths with a forward shortcut per path. The copy/LM partner reorders the identical edges and payloads to have at most one directed join per four transitions. In the group pair both rows contain the same oriented star edges and payloads. The first has local out-and-back excursions, the second all outbound edges followed by returns. Operator codes select elements modulo 48 or 120. The order convention determines which algebra to use. This is a strong synthetic structural cue. The experiment tests dispatch when such conventions exist.

Mean signed incidence distinguishes open paths from balanced stars. Any function of a token bag gets at most one label in each equally weighted pair. The pooled centroid classifier attains that ceiling, including its deterministic tie break. The four-way ceiling of 1/2 follows from these pairs. This is a new benchmark, so 0.500 here and the earlier 0.485 are not directly comparable estimates. For the original indistinguishable copy and DAG laws, an arbitrary probability p of choosing copy gives balanced binary accuracy (p + 1 − p)/2.

**Causal computation.** Each new edge updates net flow, node degree, directed joins, adjacent reversals, reverse-edge two-cycles, source recurrence, orientation/toll bigrams and a noncommuting-neighbor count under the S₅ table. There is a single pass and a constant-size final reduction on a bounded alphabet. This gives O(L) time for the router. The exact topological solver uses a heap and can take O((V+E) log V). The neural branch uses quadratic attention.

Four Euclidean centroids are fitted on 128 examples per class at each training length, without held-out optimization. The primary features are the nonzero-flow flag, join fraction, clipped double reversal fraction and maximum incident share. The last five features each lie in [0,0.1]. These are the scaled reverse-edge rate, source recurrence, normalized bigram entropy, transition asymmetry and noncommuting-neighbor rate. For all L ≥ 12 in this generator, DAG join fraction is (L−4)/(L−1) ≥ 8/11 and copy has ≤ 1/4. Both have maximum incidence ≤ 3/L and zero reversal. Stars have maximum incidence 1. Local returns join throughout, blocked returns join at most once. The exact verifier bounds squared distance to any same-class centroid by the squared box diameter and distance to others by the squared gaps. The conservative margins in class order are 511/9680, 9/220, 3499/2420, 309/220. They certify separation on this support, even allowing arbitrary auxiliary values in their bounds.

**Answers.** From vertex 0 the graph lane returns reachability of vertex 1 plus the minimum toll to the reachable sink, encoded as 17 × reach + cost. A full lexicographically minimal topological order is checked separately. Independent references enumerate paths and use a separate ready-set implementation. Group scoring requires the entire product, checked against direct composition from the opposite end of the word. The 120-way neural head sees the same input and answer encoding. All variants use the same trained A forward pass with shadow routing and exact computation, so the neural control shares all 184,064 trainable parameters and its entire training budget. This compares decisions at matched backbone compute. D pays for live dispatch during its timed probes.

| L | Typed route | Pooled route | Copy, neural | DAG, neural | S₄ × Z₂, neural | S₅, neural | Neural algo | Pooled algo | Typed algo |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| 24 | 1.000000 | 0.500000 | 0.761719 | 0.093099 | 0.014323 | 0.007812 | 0.038411 | 0.368056 | 1.000000 |
| 64 | 1.000000 | 0.500000 | 0.583984 | 0.039062 | 0.011068 | 0.009115 | 0.019748 | 0.349392 | 1.000000 |
| 128 | 1.000000 | 0.500000 | 0.557292 | 0.035807 | 0.013021 | 0.009766 | 0.019531 | 0.347439 | 1.000000 |
| 256 | 1.000000 | 0.500000 | 0.574219 | 0.025391 | 0.019531 | 0.009766 | 0.018229 | 0.344835 | 1.000000 |

The gate requires typed routing ≥ 0.95 at every length, pooled routing at 0.50, hybrid algorithmic accuracy ≥ 0.95 and neural algorithmic accuracy < 0.25 at both 128 and 256, plus perfect clean solvers and nulls in the bands below. The algorithmic mean weights DAG and the two groups equally. Copy follows the neural lane and is excluded from this mean. Pooled routing can score some answers despite a wrong route because the numeric answer alphabets overlap.

| L | Hybrid DAG | Hybrid S₄ × Z₂ | Hybrid S₅ | Clean DAG / topo / S₄ × Z₂ / S₅ hits | Rewired reach | Scrambled S₄ × Z₂ | Scrambled S₅ |
| --- | --- | --- | --- | --- | --- | --- | --- |
| 24 | 1.000000 | 1.000000 | 1.000000 | 1536 / 1536 / 1536 / 1536 | 757/1536 (0.49284) | 33/1536 (0.02148) | 12/1536 (0.00781) |
| 64 | 1.000000 | 1.000000 | 1.000000 | 1536 / 1536 / 1536 / 1536 | 774/1536 (0.50391) | 29/1536 (0.01888) | 11/1536 (0.00716) |
| 128 | 1.000000 | 1.000000 | 1.000000 | 1536 / 1536 / 1536 / 1536 | 758/1536 (0.49349) | 31/1536 (0.02018) | 13/1536 (0.00846) |
| 256 | 1.000000 | 1.000000 | 1.000000 | 1536 / 1536 / 1536 / 1536 | 744/1536 (0.48438) | 36/1536 (0.02344) | 16/1536 (0.01042) |

For each graph an independent fair switch exchanges terminal destinations, including shortcuts. The comparison is balanced agreement on reachability against the original answer. This randomized intervention leaves about half unchanged by design. Always switching would invert every label. Each group null permutes the right-operand columns once per seed, length and group, holding the inputs fixed. These controls change the solver semantics. They test reliance on terminal wiring and the multiplication law.

The reference probabilities are 1/2, 1/48 and 1/120. The frozen tolerance is four binomial standard errors plus one count, giving inclusive count ranges 689–847, 9–55, 0–28 respectively. These are descriptive acceptance bands. A common scrambled table is shared within a cell. The gate does not establish statistical equivalence to independent guesses.

### Post hoc sensitivity to serialization

With fixed fitted centroids, I restricted distances to subsets of features. I also reordered each DAG as its copy partner and exchanged group port schedules while retaining each operator sequence. All original graph answers, topological orders and group products were checked unchanged. These counterfactuals intentionally leave the training convention. The last column is routing accuracy on the three algorithmic classes under those interventions.

| L | Primary four only | Join and reversal only | Extra five only | Changed order, all features |
| --- | --- | --- | --- | --- |
| 24 | 1.000000 | 0.900879 | 0.579102 | 0.000000 |
| 64 | 1.000000 | 0.805501 | 0.624186 | 0.000000 |
| 128 | 1.000000 | 0.753906 | 0.553223 | 0.000000 |
| 256 | 1.000000 | 0.750000 | 0.528483 | 0.000000 |

The changed-order test produced zero correct routes across 18,432 algorithmic rows, even though the exact answers remained the same. These classes can be recognized from serialization alone. The benchmark supplies no evidence that the router can infer an intended operation on arbitrary untyped data. This diagnostic has no role in the verdict.

## 2. Equal-clock expansion race • PASS

**The Trap 5 penalty did not reproduce.** B − A was -0.056033 nats per symbol. C − B was -0.000358 and C − A was -0.056391. C met the two NLL conditions. D met the registered dominance conditions, with a zero NLL tolerance. The paired NLL win counts were C over B 2/3, C over A 3/3, D over A 3/3 and B over A 3/3. The paired C − B deltas were -0.002676, -0.001547, +0.003148 in seed order, with a sample SD of 0.003088. The difference between means is small relative to that variation. These three paired seeds support descriptive comparisons only.

A trains the final width from scratch. B expands under shared decay. C expands with differential LR and Bessel damping. D uses the C training rule plus routed inference. Arm order was ABCD, BCDA, CDAB on seeds 101, 202, 303 respectively. Each model trained on balanced batches of 256 sequences from seeded banks with replacement. The loss adds terminal answer cross-entropy on all rows and next-token cross-entropy on the 64 copy/Markov rows. The first two symbols are uniform. Later steps use previous + 1 with probability 0.50, penultimate + 3 with probability 0.30, or a fresh uniform symbol otherwise, modulo 16. Validation uses 512 fresh length-24 rows and 23 predictions per row per seed.

Every arm has a 45-second synchronized clock. Each arm stops launching updates 50 ms before each phase boundary to let in-flight work finish. Expansion and the paired loss probe are charged to the second phase. Every 32nd step includes a 64-row live inference probe. D routes each probe online and uses neural inference only on fallback rows. D still learns all supervised tasks. The exact lane has no trainable weights. Final evaluations, router fitting, common disposable warmup and data generation are outside the clock. The per-step draws agree for shared prefixes across arms. Fixed wall time changes the number of draws and the optimizer trajectory.

| Arm | Steps, mean | Val NLL ± sample SD | Algo 128 | Algo 256 | W | J/tok | tok/J | Wh/run |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| A | 4188.3 | 1.801105 ± 0.014898 | 0.019531 | 0.018229 | 49.752 | 0.000123244 | 8129.84 | 0.621898 |
| B | 5206.0 | 1.745072 ± 0.014773 | 0.022352 | 0.017795 | 45.274 | 0.000090029 | 11113.20 | 0.565927 |
| C | 5344.7 | 1.744713 ± 0.011746 | 0.019097 | 0.018663 | 47.335 | 0.000091632 | 10913.51 | 0.591685 |
| D | 5342.0 | 1.740870 ± 0.013151 | 1.000000 | 1.000000 | 46.461 | 0.000090113 | 11103.12 | 0.580761 |

| Seed | Arm | Seconds | Steps to 18 s | Total steps | Train tokens | Val NLL | Algo 128 | Algo 256 | Abs ΔL₀ |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| 101 | A | 45.000075 | 1789 | 4338 | 18742272 | 1.81513417 | 0.027344 | 0.020182 | n/a |
| 101 | B | 45.000030 | 3250 | 5583 | 24171008 | 1.75367987 | 0.023438 | 0.018229 | 0 |
| 101 | C | 45.000081 | 3009 | 5309 | 22995968 | 1.75100422 | 0.024740 | 0.018229 | 0 |
| 101 | D | 45.000075 | 2596 | 4903 | 21243392 | 1.73993313 | 1.000000 | 1.000000 | 0 |
| 202 | B | 45.000088 | 2926 | 5076 | 22130176 | 1.75352108 | 0.026042 | 0.020833 | 0 |
| 202 | C | 45.000077 | 2839 | 5190 | 22641152 | 1.75197375 | 0.018229 | 0.022786 | 0 |
| 202 | D | 45.000080 | 2882 | 5954 | 25983488 | 1.75446403 | 1.000000 | 1.000000 | 0 |
| 202 | A | 45.000071 | 1921 | 4294 | 18680320 | 1.80271053 | 0.013021 | 0.015625 | n/a |
| 303 | C | 45.000065 | 3037 | 5535 | 24102400 | 1.73116171 | 0.014323 | 0.014974 | 0 |
| 303 | D | 45.000075 | 2829 | 5169 | 22499840 | 1.72821271 | 1.000000 | 1.000000 | 0 |
| 303 | A | 45.000070 | 1548 | 3933 | 17157632 | 1.78546906 | 0.018229 | 0.018880 | n/a |
| 303 | B | 45.000072 | 2805 | 4959 | 21606400 | 1.72801411 | 0.017578 | 0.014323 | 0 |

### Birth and stability

A starts with two independent 64-channel, two-head branches. Each embeds the four integer fields plus the low symbol derived from c, adds sinusoidal position and unrolls a tied causal attention and feed-forward update twice. A fused AdamW optimizer operates on each branch. B through D start with one branch. Growth doubles the parallel channel count to 128. Existing optimizer moments are retained. The newborn receives full-scale random incoming weights, a fresh optimizer and a zero readout. There is no cross-branch normalization.

For old and fresh activations h and z the logit identity is W h + 0 z = W h. This leaves the supervised loss unchanged at birth. The fresh readout gradient is a sum of error times activation transposes. It can be nonzero even when the initial incoming task gradient vanishes. The observed readout gradient norms ranged from 0.430385 to 0.505891. Birth began between 18.000025 and 18.000085 seconds.

Let g(t,T) = (1 + cos(πt/T))/2. The common peak is 0.002. A and B use peak × g(t,45). C and D reset the new rate to peak × g(t−18,27) and multiply this by 0.35/(1+0.35K) for the old branch. Here K = I₁(E)/I₀(E) uses scaled Bessel functions and E = 100 times the squared norm of the last old gradient. This single branch-level statistic is fixed at birth.

For the same step density the global tail has integrated multiplier 27/2 − 45 sin(2π/5)/(2π) against 27/2 after reset. The reset/global ratio is 2.0184. The measured sums below include the realized step counts. More cumulative LR cannot guarantee lower held-out loss.

| Seed | Arm | K | Σ LR old¹ | Σ LR new¹ | First branch NLL | Δ from adding second | FP residual | Kick gain |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| 101 | A | n/a | 1.258894 | 1.258894 | 2.078385 | -0.263251 | 0.752409 | 2.959006 |
| 101 | B | 0.999097 | 1.171246 | 1.171246 | 1.752313 | +0.001367 | 0.553341 | 2.798355 |
| 101 | C | 0.998741 | 0.618283 | 2.384025 | 1.743497 | +0.007507 | 0.628666 | 3.109432 |
| 101 | D | 0.998689 | 0.584617 | 2.254184 | 1.735098 | +0.004836 | 0.598421 | 2.894399 |
| 202 | B | 0.998421 | 1.091464 | 1.091464 | 1.754845 | -0.001324 | 0.539821 | 2.916201 |
| 202 | C | 0.998386 | 0.625371 | 2.411137 | 1.742986 | +0.008988 | 0.632465 | 3.230819 |
| 202 | D | 0.998664 | 0.721743 | 2.782901 | 1.745259 | +0.009205 | 0.648781 | 3.462250 |
| 202 | A | n/a | 1.147480 | 1.147480 | 2.005051 | -0.202341 | 0.702685 | 3.041887 |
| 303 | C | 0.999171 | 0.648031 | 2.499010 | 1.725827 | +0.005335 | 0.648649 | 3.352256 |
| 303 | D | 0.998492 | 0.615993 | 2.375046 | 1.721695 | +0.006518 | 0.630265 | 3.085478 |
| 303 | A | n/a | 1.182969 | 1.182969 | 2.048567 | -0.263098 | 0.651797 | 3.519195 |
| 303 | B | 0.998809 | 1.105618 | 1.105618 | 1.727276 | +0.000738 | 0.539585 | 2.858397 |

¹ Sums are after the 18-second boundary. A has two original branches. First-branch NLL removes the second logits at the final parameters without retraining. The residual is ‖Fₓ(h₂)−h₂‖/‖h₂‖. Kick gain compares the norm of the state difference after two iterations with an alternating ±0.001 initial perturbation norm. The two stability statistics use 64 length-24 examples and average both branches. Gain above one indicates amplification along this probe. Every measured gain exceeded one. C’s mean residual was 0.6366 versus B’s 0.5442, and its mean kick gain was 3.2308 versus B’s 2.8577. Both stability measurements favor B over C on this probe. Neither diagnostic establishes global fixed-point convergence.

### Interpreting the NLL gap

For a one-hot target y, first logits z and extra logits u, the exact per-target NLL increment is log ∑ᵢ softmax(z)ᵢ exp(uᵢ) − uᵧ. Averaging it gives the incremental column. The identity ΔNLL = Δ(first branch NLL) + Δ(increment) gives the following decomposition in nats per symbol.

| Comparison | First branch difference | Increment difference | Total difference |
| --- | --- | --- | --- |
| B − A | -0.29918981 | +0.24315691 | -0.05603290 |
| C − B | -0.00737476 | +0.00701630 | -0.00035846 |
| C − A | -0.30656457 | +0.25017321 | -0.05639136 |
| D − A | -0.30998389 | +0.24974926 | -0.06023463 |

C received 2.166× B’s mean newborn LR sum. Its second branch at evaluation raised NLL by 0.007277 on average. B matched or beat scratch. This run cannot establish a cure for the proposed late-birth penalty. The decomposition locates the measured gap exactly. The timing, old-rate change and newborn reset jointly affect optimization. These arms cannot identify a unique causal mechanism or attribute any change specifically to Bessel damping. C and D share the training rule but pay different inference costs.

### Power and throughput

| Seed | Arm | NVML samples | Start / peak / end °C | Mean W | J/tok | tok/J | Wh/run |
| --- | --- | --- | --- | --- | --- | --- | --- |
| 101 | A | 451 | 60 / 70 / 70 | 48.4765 | 0.0001163918 | 8591.669 | 0.6059575 |
| 101 | B | 450 | 72 / 72 / 72 | 48.2734 | 0.0000898723 | 11126.897 | 0.6034179 |
| 101 | C | 450 | 73 / 73 / 71 | 47.1629 | 0.0000922915 | 10835.229 | 0.5895370 |
| 101 | D | 450 | 72 / 73 / 73 | 42.9564 | 0.0000909949 | 10989.627 | 0.5369557 |
| 202 | B | 450 | 64 / 72 / 71 | 43.0838 | 0.0000876078 | 11414.512 | 0.5385487 |
| 202 | C | 450 | 72 / 73 / 72 | 45.9106 | 0.0000912490 | 10959.023 | 0.5738841 |
| 202 | D | 451 | 73 / 77 / 77 | 50.3815 | 0.0000872544 | 11460.742 | 0.6297704 |
| 202 | A | 451 | 76 / 78 / 75 | 51.3418 | 0.0001236802 | 8085.366 | 0.6417740 |
| 303 | C | 451 | 70 / 75 / 74 | 48.9306 | 0.0000913553 | 10946.272 | 0.6116339 |
| 303 | D | 450 | 75 / 75 / 74 | 46.0444 | 0.0000920896 | 10858.988 | 0.5755560 |
| 303 | A | 450 | 74 / 76 / 74 | 49.4368 | 0.0001296602 | 7712.470 | 0.6179614 |
| 303 | B | 450 | 76 / 76 / 73 | 44.4650 | 0.0000926081 | 10798.197 | 0.5558129 |

NVML device power was sampled via its C API about every 100 ms, with endpoints. The largest gap was 0.1167 s. Trapezoidal integration over the training clock gives joules. Each arm JSON contains rounded millisecond, milliwatt and temperature triples plus `nvml_avg_power_w`, `energy_j_per_tok`, `energy_tok_per_j` and `energy_wh_run`. Energy divides by all training input tokens, excluding probe tokens from the denominator while charging probe time to the run.

**Laptop power caveat.** These numbers describe GPU board power, including any idle intervals. They exclude CPU solver energy, system power, cooling and evaluation. Sensor averaging, thermal history, background load and boost clocks can change the ordering. D’s higher board tok/J than A does not establish a whole-system energy advantage or faster standalone inference.

## 3. Observer-noise deconvolution • PASS

**Model and exact scope.** Write $y=Hx+\eta$, with independent centered Gaussian signal and noise having covariances $sI$ and $vI$. Take power SNR $r=s/v$ in the latent coordinates. The observed SNR in mode i is $h_i^2 r$. In singular coordinates, for singular value $h$ and gain $g$,

$$
R(g)=s(gh-1)^2+vg^2
=\frac{sv}{sh^2+v}+(sh^2+v)\left(g-\frac{sh}{sh^2+v}\right)^2.
$$

The optimum is $g_*=h/(h^2+v/s)$. Its residual is uncorrelated with y and jointly Gaussian with y, hence independent. This proves conditional-mean optimality. With second moments alone the conclusion applies to linear estimators. Rotating back gives $(H^\top H+(v/s)I)^{-1}H^\top y$. For a ridge penalty $a$ the exact excess risk is

$$
R(a)-R_* = \frac{h^2(sa-v)^2}{(sh^2+v)(h^2+a)^2}.
$$

**Width and SNR.** For whitened coordinates $\mathrm{df}=D/(1+\lambda)$. Solving $2D/(1+\lambda')=D/(1+\lambda)$ gives $\lambda'=2\lambda+1$. The fixed base $1/25$ from the earlier readout comparison yields $27/25$ and the same df of 1600/13 at widths 128 and 256 respectively. For a general channel the trace is $\sum_i h_i^2/(h_i^2+\lambda)$, so this affine rule need not preserve df. The empirical comparison applies all five estimators at each width for a common reference.

For $h=s=1$ the oracle risk is $1/(1+r)$ and the competing risk is $(a^2+1/r)/(1+a)^2$. Their ratio is

$$
\frac{R(a)}{R_*}=1+\frac{(ar-1)^2}{r(1+a)^2}
=\frac{a^2 r+1+a^2+1/r}{(1+a)^2}.
$$

At $a=27/25$ the leading coefficient is 729/2704. **The ratio is Θ(r) in power SNR, or Θ(u²) in amplitude SNR $u=\sqrt r$.** O(r²) is a loose upper bound. Absolute affine MSE approaches a positive constant. Even applying the affine transform to the oracle base penalty $1/r$ gives exactly $1+r/4$ times oracle risk. The oracle penalty stays $v/s$ when per-coordinate signal and noise powers stay fixed. If total signal power is fixed and spread over twice as many coordinates, $s$ halves and the oracle penalty doubles.

### Exact per-coordinate risks for H = I

| Power SNR | Unregularized | Fixed 1/25 | Affine 27/25 | Oracle λ | Oracle risk | Affine / oracle |
| --- | --- | --- | --- | --- | --- | --- |
| 1/10 | 10 | 6251/676 | 6979/2704 | 10 | 10/11 | 76769/27040 |
| 1 | 1 | 313/338 | 677/1352 | 1 | 1/2 | 677/676 |
| 10 | 1/10 | 127/1352 | 1583/5408 | 1/10 | 1/11 | 17413/5408 |
| 100 | 1/100 | 29/2704 | 2941/10816 | 1/100 | 1/101 | 297041/10816 |
| 1000 | 1/1000 | 1/416 | 449/1664 | 1/1000 | 1/1001 | 34573/128 |

### Blind estimator and empirical scores

For the identity channel use $\hat v$ from independent noise-only blanks and $\hat s=\max(\overline{y_{cal}^2}-\hat v,10^{-12})$. For known nonzero diagonal gains replace the excess second moment by $\operatorname{mean}_i[(y_{cal,i}^2-\hat v)/h_i^2]$. Use $\hat\lambda=\hat v/\hat s$. There is no true SNR, test target or clean calibration signal in this estimator. It does require matched blanks and known gains. With only one Gaussian unit channel, $(s,v)=(1/4,3/4)$ and $(3/4,1/4)$ produce identical observation distributions and distinct optimal gains.

For fixed g and identity H a scalar SURE expression is $(g-1)^2\overline{y^2}+(2g-1)v$. Its minimizing nonnegative gain is the positive part of $1-v/\overline{y^2}$. This motivates the plug-in empirical-Bayes rule with an estimated noise level. With independent calibration the excess-risk square above applies conditionally on the fitted gain. Consistency follows from convergence of second moments at fixed positive s and v above the floor. Finite random calibration has no universal exact optimality guarantee.

The CPU simulation uses float64, five independent seeds 7001 through 7005 and 2,048 rows each of calibration, blank and evaluation data per setting. The second channel alternates diagonal gains 1/2 and 2. Each entry is a seed mean. Ratios divide means. Small sample ratios below one are possible. Full seed scores, fitted penalties, noise estimates and sample standard deviations are in [deconvolution.json](results/deconvolution.json).

#### Identity

| D | SNR | No ridge | Fixed | Affine | Oracle | Blind | Mean λ̂ | Blind / oracle | Affine / blind |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| 128 | 0.1 | 10.03079084 | 9.27559415 | 2.58816204 | 0.90788985 | 0.90811355 | 9.6680707 | 1.000246 | 2.8500 |
| 128 | 1 | 0.99937060 | 0.92538563 | 0.50072373 | 0.49992709 | 0.49993644 | 1.0020644 | 1.000019 | 1.0016 |
| 128 | 10 | 0.09978431 | 0.09376067 | 0.29280608 | 0.09078656 | 0.09078671 | 0.0998018 | 1.000002 | 3.2252 |
| 128 | 100 | 0.01001911 | 0.01074666 | 0.27250150 | 0.00992019 | 0.00992018 | 0.0100034 | 0.999999 | 27.4694 |
| 128 | 1000 | 0.00100299 | 0.00240629 | 0.26977059 | 0.00100198 | 0.00100198 | 0.0010024 | 1.000000 | 269.2370 |
| 256 | 0.1 | 9.99473500 | 9.24226691 | 2.58015113 | 0.90845463 | 0.90846962 | 9.9505916 | 1.000017 | 2.8401 |
| 256 | 1 | 0.99899742 | 0.92511044 | 0.50014864 | 0.49941820 | 0.49942647 | 1.0011156 | 1.000017 | 1.0014 |
| 256 | 10 | 0.10014106 | 0.09406482 | 0.29269462 | 0.09102361 | 0.09102363 | 0.0998682 | 1.000000 | 3.2156 |
| 256 | 100 | 0.00999240 | 0.01072064 | 0.27150749 | 0.00989476 | 0.00989476 | 0.0099889 | 1.000000 | 27.4395 |
| 256 | 1000 | 0.00100108 | 0.00240652 | 0.27003697 | 0.00100010 | 0.00100010 | 0.0010013 | 1.000000 | 270.0103 |

#### Alternating diagonal gains

| D | SNR | No ridge | Fixed | Affine | Oracle | Blind | Mean λ̂ | Blind / oracle | Affine / blind |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| 128 | 0.1 | 21.28420962 | 16.12585528 | 1.83849701 | 0.84594482 | 0.84736813 | 9.5365602 | 1.001683 | 2.1697 |
| 128 | 1 | 2.12604663 | 1.61913501 | 0.49982634 | 0.49938691 | 0.49941468 | 1.0017643 | 1.000056 | 1.0008 |
| 128 | 10 | 0.21224566 | 0.17019813 | 0.36711018 | 0.15482402 | 0.15482425 | 0.1002578 | 1.000001 | 2.3711 |
| 128 | 100 | 0.02128937 | 0.02570332 | 0.35401465 | 0.02052040 | 0.02052044 | 0.0099993 | 1.000002 | 17.2518 |
| 128 | 1000 | 0.00211781 | 0.01117025 | 0.35261531 | 0.00210990 | 0.00210990 | 0.0010013 | 1.000000 | 167.1245 |
| 256 | 0.1 | 21.25282601 | 16.09978271 | 1.83337558 | 0.84567543 | 0.84633570 | 9.9015476 | 1.000781 | 2.1663 |
| 256 | 1 | 2.12394092 | 1.61754482 | 0.50057306 | 0.50009237 | 0.50009572 | 1.0012055 | 1.000007 | 1.0010 |
| 256 | 10 | 0.21241804 | 0.17035114 | 0.36828084 | 0.15504284 | 0.15504412 | 0.1001644 | 1.000008 | 2.3753 |
| 256 | 100 | 0.02128110 | 0.02565279 | 0.35344692 | 0.02050211 | 0.02050212 | 0.0100023 | 1.000000 | 17.2395 |
| 256 | 1000 | 0.00212884 | 0.01115874 | 0.35217809 | 0.00212055 | 0.00212055 | 0.0010022 | 1.000000 | 166.0786 |

The high-SNR requirement is at least a tenfold reduction over affine at 1000. At 0.1, blind must match or beat affine. The maximum blind/oracle ratio was 1.001683 against the limit of 1.15. Minimum affine/blind ratios were 166.079 at 1000 and 2.166 at 0.1. The affine penalty happens to be close to the oracle at SNR 1.

**Implementation correction.** The first CPU run divided the noise numerator by squared channel gain as well as correcting the excess signal moment. That contradicts the frozen estimator. Its unscored output and erroneous line are retained in [posthoc_invalid_gain.json](results/posthoc_invalid_gain.json). The scored run uses the noise estimate in observation units with the original seeds, sizes and gates. The identity-channel mean blind MSE changed by at most 1.11e-16 from floating-point reduction order. No GPU arm or preregistration was changed.

### Front-end test on frozen sequence models

Independent noisy calibration embeddings and blank noise determine one blind scalar gain per branch. Nominal power SNR refers to unit variance. The gain applies to the summed embedding before positional encoding. Each pair below uses the same noise realization. The router still sees discrete structural tokens. These are LM losses on copy rows, outside the training clock.

| SNR | A raw | A blind | B raw | B blind | C raw | C blind | D raw | D blind |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| 0.1 | 2.718793 | 2.956886 | 2.775573 | 2.962605 | 2.782381 | 2.960932 | 2.777046 | 2.949372 |
| 1 | 2.055073 | 2.253891 | 2.089217 | 2.327086 | 2.085311 | 2.329358 | 2.081476 | 2.321617 |
| 10 | 1.828962 | 1.838284 | 1.784591 | 1.798895 | 1.782673 | 1.796158 | 1.779882 | 1.793073 |
| 100 | 1.801267 | 1.801775 | 1.748124 | 1.749110 | 1.748974 | 1.749909 | 1.744348 | 1.745179 |
| 1000 | 1.801666 | 1.801715 | 1.744987 | 1.745073 | 1.744732 | 1.744815 | 1.740923 | 1.740995 |

The gate reduced mean sequence NLL in 0/20 arm-by-SNR comparisons. Embedding MSE and downstream cross-entropy are different objectives. Scaling the embedding also changes its strength relative to the unchanged positional signal. The deconvolution verdict is restricted to the registered MSE tests.

## Reproduction and packaging

The guarded run used NVIDIA GeForce RTX 3080 Laptop GPU, torch 2.15.0+cu132, CUDA 13.2, Python 3.12.16 and NumPy 2.5.5. The first 120-second admission window expired without CUDA activity. The next attempt admitted the job with 13,600,776 KiB available and empty lake and leanchecker checks. The launcher held the two pool locks while the resource guard also held its canonical heavy lock. It monitored Lean during execution and imposed a 900-second child timeout. The verdict was flushed before teardown.

Peak CUDA allocation was 99.40 MiB and peak reservation was 134.00 MiB. Live allocated bytes at exit were 0. After process exit nvidia-smi reported 2 MiB. The guard returned 0.

[Exact verifier](verify_exact_identities.py) source SHA-256 `01bf6e8b5da0e78fea779ef69adef42fef835238073a8245655bcac724a2cc30`. The three modes in [R4.json](R4.json) produced exactly 454 bytes each. Common stdout SHA-256 `345eb124a86a7cb64e9c708966afcea2722626e962af3de8f7c77480801d1c3a`.

| Mode | Return code | stderr bytes | Byte-identical stdout |
| --- | --- | --- | --- |
| python3 -I -B | 0 | 0 | yes |
| python3 -I -O -B | 0 | 0 | yes |
| python3 -I -B -W error | 0 | 0 | yes |

Check the supplied receipts with these commands from the study directory. They use only the standard library and local files.

```bash
sha256sum -c SHA256SUMS
python3 -I -B verify_results.py
```

For a fresh campaign, copy just the scripts, frozen registration and its hash to an empty directory on a host with the stated guard and GPU environment. The runner resumes completed arms if their input hashes agree. Keep the archival receipts separate. The invalid first CPU run is historical and unnecessary for a fresh experimental run.

```bash
export HF_HUB_OFFLINE=1 PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True
export OPENBLAS_NUM_THREADS=1
py="$HOME/.venvs/aletheia-gpu/bin/python3"
python3 -I -B check_r4.py
"$py" -I -B deconvolution.py
bash run_guarded.sh
"$py" -I -B posthoc_order.py
python3 -I -B verify_results.py
```

### PR file list

Stage exactly the following files under `studies/astra04-hybrid-graph-difflr-deconv-gpu/`. WEIGHTS=0. The live session log, caches and temporary files are excluded. SHA256SUMS covers every listed file except itself. No repository changes were pushed.

```text
ASTRA04_REPORT.md
PREREGISTRATION.json
PREREGISTRATION.sha256
R4.json
SHA256SUMS
analysis.py
build_report.py
check_r4.py
deconvolution.py
posthoc_order.py
race.py
results/A_101.json
results/A_202.json
results/A_303.json
results/B_101.json
results/B_202.json
results/B_303.json
results/C_101.json
results/C_202.json
results/C_303.json
results/D_101.json
results/D_202.json
results/D_303.json
results/cuda_exit.json
results/deconvolution.json
results/gpu_verdict.json
results/host_exit.json
results/posthoc_invalid_gain.json
results/posthoc_order_audit.json
results/router_101.json
results/router_202.json
results/router_303.json
run_guarded.sh
streams.py
verify_exact_identities.py
verify_results.py
```
