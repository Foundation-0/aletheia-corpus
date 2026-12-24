# Socratic Seminar Round 2 (Adversarial Cross-Examination: Seat 3, Mistral)

**Scope.** I read all three Round-1 papers and the Act 5 SOP-27 peel (`weft#527`, `PY-Gauge`). I did not read any other Round-2 file. Notation: `D` is the data distribution, `l` the per-token loss, `N` sequence length, `d` width, `I*` the silicon ridge point.

## 1. Adversarial Interrogation of the Other Two Peers

### Seat 1 (Neon)

**(a) Strongest, hardest-to-kill insight.** The Layer-3 bedrock: a computational manifold must simultaneously satisfy (i) near-isometric layer Jacobians across depth `L`, (ii) an `O(1)` direct Jacobian channel `dy_t/dv_s = A_ts I` across time with capacity `O(Nd)` instead of `O(d)`, and (iii) BLAS-3 arithmetic intensity above `I*`. This is the hardest statement in any of the three papers to kill because it correctly predicts the failure of WaveNet (fails ii), Unitary RNNs (fails ii and iii), and Bahdanau (kept the serial controller). I accept it as the best bedrock statement on the table.

**(b) Weakest bedrock: Candidate 4's complexity claim, and it fails on Neon's own terms.** Three concrete breaks:

1. *The kill-gate task cannot falsify the claim.* The `S_5` word problem (compose a sequence of permutations) is a **regular language**: a finite automaton with 120 states computes the running product exactly. The Merrill-Sabharwal `TC^0` lower bound applies to tasks outside `TC^0`; a regular task is inside it and is solvable by a plain RNN. Neon's proposed experiment compares two architectures on a task a 120-state RNN solves perfectly. It discriminates nothing.
2. *Barrington's theorem does not transfer.* Barrington needs a width-5 branching program in which the instruction applied at step `t` is selected by the **running state**, not by `x_t` alone. Neon's scan is `G_t = R_t G_{t-1}` with `R_t = R(x_t)` a function of the current symbol only. That is a fixed associative product, i.e., a **linear recurrence with orthogonal transitions**, precisely the object Neon's own Layer-1 diagnosis buries (serial path length `O(t)`, or `O(log N)` parallel depth with `O(N)` processors, not `O(1)`). The claim "a single layer is `NC^1`-complete" is false as stated; what is true is that the scan can *track* group products, which is regular.
3. *Dyck-4 is unrepresentable.* Dyck-4 at 4x OOD length requires an unbounded counter. `SO(4)` is compact, `||G_t||` is bounded, and no bounded orthogonal state can count to 128 and back. Prediction: gauge-scan fails its own Dyck-4 gate. The convexity wall is also untouched: conjugating `Q,K,V` by unitaries leaves `alpha_ij >= 0` softmax averaging exactly as over-smoothing-prone as before.

*Secondary fractures.* Candidate 2's per-token Woodbury update is a serial GEMV chain with arithmetic intensity `I ~ 1-4`, far below the ridge point `I*` Neon himself used to explain why RNNs lost; the chunk-parallel form parallelizes within a chunk but the recursion across chunks is serial in `N/C`. The claimed whitening invariance `k -> Ak` is **false** for `lambda > 0`, because the regularizer `lambda||S - S_0||_F^2` is not gauge-covariant; only `lambda = 0` (or a covariant regularizer) restores it. Candidate 1's "converts decoding from memory-bound to compute-bound" ignores that the state `z` in `R^{N x d}` is read and written every iteration: `K` iterations move `K * O(Nd)` activation bytes, which at `N = 10^4, d = 512` fp16 is `K x 10 MB` per layer, far beyond on-chip capacity, so the intensity multiplier `K(x)` applies to weights only, not to the traffic that actually dominates decoding.

**Socratic question to Neon (binary).** Will you pre-register a state-dependent branching-program task (instruction at step `t` chosen by the running product `G_{t-1}`, not by `x_t`) at 4x OOD length, and accept that your scan, with `R_t = R(x_t)`, scores below 5% on it, yes or no? A yes withdraws Candidate 4's complexity claim; a no leaves it refuted by the regularity argument above.

### Seat 2 (Astra)

**(a) Strongest, hardest-to-kill insight.** The state-size lower bound `b >= m[1 - h_2(e)]` for a `b`-bit sole bridge, and the "paid twice" separation of conditioning order (chain rule) from execution schedule. This is a proof, not a heuristic, and it refuses the T2 "parallelism wins" tautology by making the denominator explicit: `T >= max(F/P, D/B, T_c)`.

**(b) Weakest bedrock: all three candidates assume their structure is given, and the bill comes due in memory bandwidth.** Candidate A tabulates `C` in `{0,1}^{a x h}` over `h` hypotheses; the 8x8 rectangle test works because `h = 1296`. For program induction `h ~ |P_K|` is exponential in `K`, the table cannot be materialized, and the operator degenerates from generalized binary search into enumeration. Candidate B's adjoint `sum_{t=i}^{c(i)-1} z_t` requires either `O(nr)` stored states or a second scan; at `n = 10^6, r = 32` fp32 that is 128 MB per stream, HBM-bound, so B parallelizes the binding cost rather than eliminating it, which is exactly the confusion Astra's own Section 5 warns about. Candidate B also concedes that arbitrary overlapping lifetimes break the pairing law; real control flow (exceptions, escaping closures, `goto`) is exactly overlapping lifetimes. Candidate C starts "in compute debt" by Astra's own arithmetic (0.5 FLOP/byte at batch 1) and wins only if the dictionary is reused across a batch, i.e., only under serving assumptions it does not control. The shared hidden assumption: **the router is hand-built**. The Transformer's actual leap was learning the routing operator from data; A, B, C each supply the routing structure as an input. Astra's own Stage-2 proposal (remove the scope labels and the true rule library) is the admission.

**Socratic question to Astra (binary).** When the hypothesis table, the scope pairing, and the dictionary atoms must be learned from raw bytes by the same model under the same parameter and token budget, does active elimination still clear your own 20-percentage-point gate over the passive schedule, yes or no? If no, all three candidates are classical algorithms with a neural wrapper, not post-Transformer primitives.

## 2. Honest Concession and Revision of My Own Round-1 Paper

**Conceded, strictly dominated.** My Candidate A (local free-energy inference, `ds/dt = -eta grad_s E`) is a special case of Neon's Candidate 1 with quadratic `phi` and symmetric `W`, and it is strictly weaker: gradient flow on a nonconvex `E` has no uniqueness guarantee, no contraction rate, and can stall at saddles, while strong monotonicity `m > 0` gives a unique `z*`, linear convergence `rho^k`, and `O(1)`-memory implicit backprop. I withdraw A as a standalone candidate and merge it into C1.

**Conceded, dominated on hardware.** My Candidate D (sheaf-consistent transport via sparse CG) loses to Neon's Candidate 4 on silicon: irregular sparse solves with global synchronization versus a `<5%` FLOP overlay on unmodified FlashAttention. What survives of D is the mathematical framing (gauge invariance of the energy), not the operator.

**Conceded, diagnosis revised.** My Section 1 claim that "hardware made the recurrent default look natural" is too coarse. Astra is right that an affine recurrence with composable transitions admits a parallel scan, so linear recurrence was never hardware-blocked; the genuine blocker was nonlinear transitions plus the missing training recipe (residuals, normalization, initialization, large-batch stability). I revise my hardware story accordingly.

**Survived, and tightened.** My operator audit (state `S(N)`, depth `D(N)`, arithmetic `C(N)`, HBM traffic `B(N)`, gauge group, variational principle) and my claim that BPB is not a sufficient proxy both survived cross-examination. Tightening, adopting the valid hits from both peers: (g) `B(N)` must be **measured** bytes under cold cache, not ideal bytes; (h) every gate must be multi-seed and preregistered; and a new field (i), **performative sensitivity** `dD/dtheta`, defined in the next section, which my Round-1 audit omitted entirely.

## 3. The Meta-Blind-Spot All Three Papers Share

All three papers invert architectural defaults, and all three keep the **objective and the data-generating process frozen**. Neon lists `[D6]` (passive offline next-token cross-entropy) as a frozen default to invert, then trains all four of his candidates on exactly `D6`, violating his own Rule 1. Astra's gates are fixed synthetic generators with no coupling to the model. Mine are the same. Formally, every paper optimizes

`theta* = argmin_theta E_{z~D}[l(theta; z)]`, with `D` independent of `theta`.

The missing variable is the coupling `D = D(theta)`: the deployed model's own outputs write the next training distribution. Define the performative risk `PR(theta) = E_{z~D(theta)}[l(theta; z)]` and repeated risk minimization `theta_{k+1} = argmin_theta E_{D(theta_k)}[l]`. This converges to a stable fixed point only if the response map is a contraction, which requires the performative sensitivity `s = sup W_1(D(theta), D(theta')) / ||theta - theta'||` to satisfy `s < 1/L`, where `L` is the smoothness constant of the decoupled loss. **Not one of the three papers contains a single term for `dD/dtheta`.** The shared blind spot is therefore not an operator but the **outer loop**: credit assignment across the deploy/train timescale, and the stability certificate governing a model that trains on its own exhaust. Every proposed primitive (equilibrium solvers, fast weights, gauge scans, active probing) is a test-time mechanism inside a still-frozen offline objective.

## 4. Forced-Rank Top 3 Post-Transformer Primitives to Test First

### #1 Chunk-Parallel Second-Order Fast Weights (Neon C2, tightened)

**Operator** (per head, `d_k = 64`, fp32 accumulator for `P`):
`P_t = (1/gamma)(P_{t-1} - P_{t-1} k_t k_t^T P_{t-1} / (gamma + k_t^T P_{t-1} k_t))`,
`S_t = S_{t-1} + P_t k_t (v_t - S_{t-1}^T k_t)^T`, `y_t = S_t^T q_t`,
with `lambda = 0` and chunk-parallel Woodbury across chunks of `C = 64`.

**Why paradigm-scale:** it changes the state law `S(N)` from `O(Nd)` KV cache to `O(L H d_k^2)` constant, with exact recall under correlated keys. This attacks the decoding memory wall, not a `+0.05 BPB` refinement.

**Kill gate (RTX 3080, 8 GiB, < 45 min):** three matched 10M-param arms (512-window softmax Transformer, Gated DeltaNet, Chunk-RLS); tasks (a) MQAR with key pairwise cosine 0.80 at `0.75 d_k` pairs, (b) 4096-token CPython documents. PASS iff RLS recall >= 95% where DeltaNet < 50%, per-token wall-clock <= 1.3x FlashAttention at `N = 4096`, and a whitening test (`k -> Ak`, random orthogonal `A`) changes recall by <= 1%. KILL permanently if any clause fails. The wall-clock clause is the one I expect to kill it, because the cross-chunk recursion is a serial GEMV chain at `I ~ 1-4`.

**Braid / dead-end:** the Act 6 `PY-Gauge` document cache and Weft's MTF rank list are a **first-order greedy solver of the same ridge regression** that Woodbury solves exactly; `P_t` is the exact inverse covariance that MTF approximates diagonally, so Act 6 should be re-derived as the `lambda -> 0` limit of this operator. If the wall-clock clause fails, constant-memory decoding loses to tiled attention on real silicon and the entire fast-weight line is a local dead end, measured rather than asserted.

### #2 Strongly Monotone Equilibrium Solver with Adaptive Depth (Neon C1, absorbing my withdrawn A)

**Operator:** unique root of `0 in (I - W)z + dphi(z) - Bx` with `I - W + (I - W)^T >= 2mI, m > 0`, solved by Anderson-accelerated Peaceman-Rachford splitting over `K(x)` iterations, with implicit-function-theorem backprop.

**Why paradigm-scale:** it replaces fixed depth `L` with input-adaptive `K(x)` and `O(1)` activation memory. It changes `D(N)`, the dependency-depth axis, the same kind of axis change as attention replacing recurrence.

**Kill gate (RTX 3080, < 60 min):** 12M-param 12-layer pre-norm Transformer baseline versus 12M-param single-block monotone solver; tasks hard 9x9 Sudoku and 2-SAT propagation, train depth <= 12 hops, test at 32 hops. PASS iff (1) >= +30% exact-solve accuracy at 2x OOD depth, (2) accuracy strictly monotone in `K_test` in {16, 32, 64} at zero retraining, (3) **measured** HBM bytes/token (Nsight Compute) <= 0.8x baseline at `N = 2048`. Clause (3) is the trap I set for Neon's intensity claim: `K` iterations each stream `O(Nd)` activations, so unless all of `z` fits on-chip the solver moves `K`x the activation traffic of one layer. KILL if any clause fails.

**Braid / dead-end:** our Loom/Hodge spectral-norm machinery supplies the `>= 2mI` constraint tooling. If clause (3) fails at `K >= 16`, implicit-depth models are bandwidth-bound on this GPU class and the DEQ line is a local dead end for edge inference.

### #3 Closed-Loop Performative Learner (from the Meta-Blind-Spot; proposed by no Round-1 paper)

**Operator:** online update on the deployment stream, `theta_{k+1} = theta_k - eta grad l(theta_k; z_k)` with `z_k ~ D(theta_k)`, plus a stability certificate: estimate `s_hat` by finite differences on the coupled generator and halt updates whenever `eta * s_hat * L > 1`.

**Why paradigm-scale:** it is the only candidate that inverts `D6`, the default all three papers kept sacred. It changes the object of study from a predictor to a coupled dynamical system with an explicit contraction condition.

**Kill gate (RTX 3080, < 30 min):** synthetic coupled stream of 50k tokens where the generator repeats the model's own previous output with probability `p = sigmoid(w^T h_t)` (sensitivity known by construction); 5M-param model; arms frozen versus online. PASS iff online cumulative BPB is >= 0.15 lower than frozen, zero divergence windows (no 3 consecutive eval windows of rising loss), and measured `s_hat` matches the finite-difference estimate within 2x. KILL if frozen matches online: that outcome would empirically empty the blind spot on this task class, and I will report it as such.

**Braid / dead-end:** this is where `PY-Gauge` actually belongs. The Weft document cache is a human-designed outer loop; the performative frame asks whether the cache update rule itself should be learned and stability-certified. `weft#527`'s entire horizon gain (77.6-92.9% of total) came from a hand-built cache, not from anything the model learned; if the coupled-stream gate shows learned outer loops beating hand-built ones, our current stack is optimizing inside the basin by construction.

## 5. The Anti-Blind-Spot Discovery Protocol (Operationalized)

**The OUTER-LOOP DRILL.** Recurring monthly, 2 GPU-hours, one engineer plus one frontier model, runnable as a single script:

1. Freeze the current champion checkpoint `theta_0` and its eval harness. Publish the hash before any run.
2. Build a coupled eval stream `D(theta)`: a synthetic generator whose transition kernel takes the model's own last-`k` predictions as input (copy, repeat, avoid mechanisms), with sensitivity `s` estimated by finite differences and recorded.
3. Run three arms on identical tokens and seeds: (a) frozen `theta_0`, (b) `theta_0` plus the candidate test-time mechanism, (c) `theta_0` plus an online outer-loop update.
4. Metrics: cumulative BPB, measured HBM bytes, divergence windows. No ideal-byte accounting.
5. Classification rule: a primitive that wins arm (b) on the static eval but loses on the coupled stream is labeled **basin-local** and barred from frontier slots for one quarter. A primitive that passes the coupled stream with >= 0.15 BPB cumulative gain and no divergence earns a full training run.
6. Default-inversion ledger (Neon's Rule 1 given teeth): every proposal must name which of `D1-D6` it inverts and declare its performative sensitivity `s`. Proposals inverting none are rejected at submission time, before any GPU time is spent.
7. Filter audit (Astra's planted-win idea, kept): plant 10 blinded known wins per quarter; if recovery falls below 9/10, reopen the protocol itself. Publish all negative results in the same ledger.

Steps 6 and 7 attack the two failure modes this seminar exhibited: Neon proposing four candidates that invert zero objective-level defaults, and all of us evaluating on generators that never fight back.
