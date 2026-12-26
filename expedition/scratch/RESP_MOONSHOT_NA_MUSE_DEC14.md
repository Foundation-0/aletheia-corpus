Stand in 2031. The absurd default of 2026 is this: science buys dense floating-point heuristics at industrial scale, then publishes results that no one can certify, falsify, or reproduce exactly.

One eigenvalue is computed by floating-point iteration and called stable. One model proof is sampled 320 times and called verified. One GPU is advertised at peak operations per second and called understood. One conjecture survives because nobody built a cheap machine whose only job is to kill it.

The stack you hold is badly shaped for training a frontier model. It is well shaped for the opposite work: exact checking, mass parallel search, rapid falsification, and privileged measurement of small hardware truth. The four moonshots below use that asymmetry directly. Do not split a flagship across all four. Fund two flagships and one wild card.

## Moonshot 1: A Certified Stability Atlas for Sparse Coupled Systems

### (a) Exact scientific bottleneck

Consider a sparse linearised system

$$ \dot x = A(p)x, \qquad A(p)\in\mathbb{Q}^{n\times n} $$

over a parameter box $p\in[p^{-},p^{+}]$. The scientific question is not "what instability does a floating-point eigensolver report at one point?" It is: **does $A(p)$ have any eigenvalue with $\Re\lambda\ge 0$ for any $p$ in the box?**

Floating-point methods fail this question in three ways.

First, eigenvalue computation is ill-conditioned. A backward-stable solver returns exact eigenvalues of $A+E$ with $\|E\|\approx u\|A\|$, where $u$ is unit roundoff. If the stability margin is smaller than the induced eigenvalue perturbation, the sign of $\Re\lambda$ is not decided by the output, however many H100s produced it.

Second, sampling finitely many $p$ values proves nothing about the continuum between samples. Bifurcation can occur and return between grid points.

Third, dense eigensolvers cost $O(n^{3})$ and destroy sparsity. For a grid, circuit, or networked oscillator problem, the scientifically relevant object is sparse, structured, and often reducible.

The exact alternative exists but is almost never deployed at sweep scale. Reduce by Schur complement (Kron reduction) where the structure permits it:

$$ S = A_{11}-A_{12}A_{22}^{-1}A_{21} $$

over the rationals, preserving the relevant spectral information under stated conditions. Then count unstable eigenvalues exactly by Sturm–Habicht inertia of the characteristic polynomial, with no floating-point drift:

$$ N_{+}(a,b)=\text{sign variations of the Sturm–Habicht sequence on } (a,b) $$

implemented in exact integer or rational arithmetic. The output is not a point estimate. It is a certificate: a count, checkable by an independent party, that survives re-computation bit for bit.

Current practice fails because exact rational arithmetic is slow, branchy, and embarrassingly parallel rather than GPU friendly. That is precisely why this stack fits it.

### (b) Asymmetric advantage (why ~$550 of this stack beats big labs)

Big labs optimise for dense differentiable throughput. Exact rational Sturm sequences have huge intermediate integers, irregular control flow, and no useful gradient. They do not belong on a $30-per-hour training cluster. They belong on roughly 900 isolated CPU sandbox-hours, which is what Daytona provides.

The synergy is exact:

- **Daytona ($299.60 bucket):** the sweep itself. Thousands of parameter boxes, topologies, and sparsity patterns certified independently in parallel. Each sandbox is isolated, so a pathological integer blow-up in one case cannot corrupt or stall the sweep.
- **Baseten ($99.99 bucket):** independent certificate checking as a burst service. A certificate produced on Daytona is re-verified in a fresh 0.45-second microVM that shares no state with the producer. Tens of thousands of untrusted-certificate checks become a routine falsification step rather than a bespoke audit.
- **Flat-rate frontier reasoning:** derivation and auditing of the reduction conditions, interval subdivision strategy, and the match between the mathematical theorem and its C11/Python implementation. This is human-equivalent proof engineering at zero marginal token cost.
- **Lean 4.36.0 plus `leanchecker --fresh []`:** the small, reusable kernel lemmas (sign-variation counting, rational arithmetic identities) get formal statements and kernel-checked proofs, so the atlas rests on 8,353 verified theorems of the base rather than on trust in one Python script.
- **HF and Nebius GPU buckets are deliberately minor here.** A few GPU hours are enough for baseline floating-point comparisons (SciPy/ARPACK style eigensolvers on A100 or H200) to quantify where float methods disagree with exact counts. The B300 allocation is not needed for this moonshot and should not be forced into it.

Big labs structurally ignore this because a certified atlas produces no leaderboard gain and no training-run speedup. It produces a public object that can contradict published floating-point stability claims. That is unglamorous, adversarial, and exactly where the remaining value sits.

### (c) Concrete 72-hour experiment and exact kill gate

**Hours 0–12: build the reference pipeline.** Implement one exact path end to end: sparse rational input $A(p)$ at box vertices and centre, optional Schur/Kron reduction with explicit side conditions, Faddeev–LeVerrier or interpolation-based characteristic polynomial in exact arithmetic, Sturm–Habicht inertia count for the right half-plane boundary, and an interval subdivision loop that either certifies a whole parameter box stable or splits it. Implement the floating-point baseline with a stated tolerance policy.

**Hours 12–48: run the sweep.** Generate a benchmark set where the truth is knowable by construction: families of sparse matrices with planted eigenvalues at controlled distance $\delta$ from the imaginary axis, for $\delta$ down to $10^{-12},10^{-14},10^{-16}$ relative scale, across $n$ from tens to low thousands with controlled sparsity. Add a second family drawn from coupled oscillator and network Laplacian structures with rational parameter intervals. Run Daytona workers over cases and boxes. Every certificate then passes through the Baseten burst checker in a fresh microVM.

**Hours 48–72: adversarial comparison and replication.** For every case where exact and floating-point verdicts disagree, rerun both from clean state. Publish the disagreement set with full rational inputs so anyone can check the claim without trusting the pipeline.

**Kill gate / falsifier.** Kill the moonshot if any one of the following holds at hour 72:

1. Exact disagreeing verdicts with the floating-point baseline occur in **fewer than 1%** of cases that are within a pre-registered near-boundary band, so the method solves a non-problem.
2. Cost per certified box exceeds **60 CPU-seconds at $n\ge 500$** on median, so the atlas cannot scale beyond toy sizes within the Daytona budget.
3. Any Baseten independent check rejects a Daytona certificate for a reason other than a declared implementation bug that is fixed and re-run within the window.

**Go threshold.** Proceed only if exact certification flips at least **5%** of near-boundary floating-point verdicts, with zero unreconciled certificate-check failures, at a median cost compatible with certifying at least $10^{4}$ boxes inside the remaining Daytona hours.

A matched null is built in: if floating-point eigensolvers with interval refinement agree with exact counts everywhere in the band, the honest result is "float was enough," and the project stops.

### (d) Public world impact if it hits

A public, machine-checkable stability atlas: rational benchmark families with certified eigenvalue counts, an open exact/Sturm–Habicht tool chain, and a documented set of cases where standard floating-point pipelines give the wrong stability sign. That cracks open certified analysis for power-grid small-signal stability, coupled oscillator and clock networks, circuit stability screening, and any sparse design loop that currently trusts an eigensolver sign it cannot defend. The field-breaking claim is not a new solver trick. It is a change of evidentiary standard: stability becomes a certificate that a stranger can recheck, rather than a number printed by one library on one machine.

### (e) Dollar-by-dollar resource plan (share of Portfolio Flagship 1)

Total flagship share: approximately **$210**.

- Daytona: **$120** (about 360 sandbox-hours for the sweep and disagreement reruns)
- Baseten: **$40** (about 8,000–12,000 independent certificate-check bursts)
- HF Cloud: **$30** (roughly 6–12 A100/H200 hours for the floating-point baseline at matched scale)
- Nebius Token Factory: **$10** (candidate family generation and baseline configuration synthesis; deliberately small)
- Nebius B300: **$0** for this moonshot
- Brev: **$0** for this moonshot
- Flat-rate reasoning and Lean/C11 exact certifiers: the remaining effort, at zero marginal credit cost

## Moonshot 2: A Popper Machine — Mass Falsification of Machine-Generated Conjectures

### (a) Exact scientific bottleneck

Formal proving and automated conjecture generation suffer from a structural asymmetry that the field measures badly. Given a statement $S$, a prover that produces a kernel-checked proof establishes truth. But the economically dominant failure mode is the converse: plausible false statements, plausible-but-unprovable goals, and prover outputs that are accepted by a pipeline and later collapse under rechecking.

The bottleneck is not generation. Frontier and open models generate candidate lemmas, candidate counterexamples, and candidate proofs at industrial volume. The bottleneck is **sound, cheap, adversarial adjudication at generation scale**:

$$ \text{candidate} \;\xrightarrow{\;\text{score}\;}\; \text{survives sampling} \;\neq\; \text{candidate is true} $$

Pass@$k$ metrics on fixed benchmarks measure the prover's ability to satisfy a curated set. They do not measure how often the whole generator–prover pipeline produces confident falsehoods on fresh statements, because there is no standing falsifier whose job is to search for counterexamples to generated claims rather than proofs of them.

For arithmetic and algebraic statements over $\mathbb{Q}$, falsification has exact teeth. A claimed identity, inequality, root claim, or contraction claim can be attacked with rational interval arithmetic and Krawczyk certification:

$$ K(x,X)= x - YF(x) + \bigl(I-YF'(X)\bigr)(X-x) $$

If $K(x,X)\subset \operatorname{int}(X)$, a unique root in $X$ is certified. If interval evaluation separates the claim from zero, the claim is refuted with a rational witness. Either way the verdict is exact and portable. Without a dedicated falsification stage, these claims rest on floating-point plausibility.

### (b) Asymmetric advantage

This is the one moonshot where every bucket earns its keep, and where big labs are structurally blind because falsifying their own generators is not a rewarded metric.

- **Nebius Token Factory ($117.96 token bucket):** tens of millions of open-weight tokens for mass candidate generation — conjectures, putative counterexamples, proof attempts, and statement mutations. Generation is where token volume matters, and this is the cheapest place in the portfolio to buy it.
- **HF single-GPU bursts:** run the 8B open-weights formal Lean prover itself (the one with 37/80 Pass@4 and 73/320 verified proofs on its reference set) plus candidate-ranking models. Eight to twenty-five focused GPU hours is enough for a serious adjudication run and wholly insufficient for training, which is the point: this stack cannot win a training race and should not enter one.
- **Daytona:** parallel Lean compilation and exact rational falsifier execution. Lean checking is CPU work, embarrassingly parallel across candidates, and miserable on GPUs.
- **Baseten:** the sub-second microVM is the natural unit of adjudication. Each candidate gets a fresh isolated environment, compiles or evaluates, and dies. A poisoned or looping candidate cannot contaminate the next verdict. Ten concurrent microVMs at 0.45-second boot turn falsification into a throughput statistic rather than a research project.
- **Exact certifiers and Lean kernel:** Krawczyk and interval-Farkas refutations for numeric claims; `leanchecker --fresh []` as the final court for proof claims. A candidate is "killed" only by a rational witness or a kernel verdict, never by another model's opinion.
- **Flat-rate frontier reasoning:** design of mutation families that target the generator's actual failure modes rather than random strings.

Big labs misallocate here by construction. Their incentives reward Pass@$4$ on benchmarks they partly control. A standing falsifier that publishes the generator's false-claim rate is a reputational liability inside a lab and a public good outside one. That gap is the opening.

### (c) Concrete 72-hour experiment and exact kill gate

**Hours 0–16: define claim families with exact adjudicators.** Pre-register four families where truth is decidable by the available weaponry: (i) rational polynomial identities and inequality claims decidable by exact evaluation and interval separation; (ii) nonlinear root-existence and uniqueness claims decidable by Krawczyk; (iii) linear feasibility and infeasibility claims decidable by rational Fourier–Motzkin with Farkas certificates; (iv) Lean lemma candidates emitted by the prover pipeline, adjudicated by kernel rechecking in fresh environments.

**Hours 16–44: generate at volume.** Use Token Factory inference to produce at least 20,000 candidate claims with stated confidence and provenance (which generator, which prompt family, which prover attempt). Reserve a held-out slice generated after all thresholds are frozen.

**Hours 44–72: adjudicate everything.** Every candidate passes through the exact or kernel adjudicator on Daytona, with a Baseten fresh-microVM recheck of every positive verdict and every refutation witness. Models never adjudicate models. Disagreements between generator confidence and exact verdict are the dataset's core object.

**Kill gate / falsifier.** Kill the moonshot if, on the held-out slice:

1. The exact falsifier refutes **fewer than 2%** of high-confidence generated claims, meaning the generator is already sound enough that a falsification stage adds nothing; or
2. Fewer than **90%** of refutations reproduce identically in fresh Baseten microVMs, meaning adjudication itself is not reliable; or
3. Adjudication throughput falls below **1,000 candidates per Daytona/Baseten hour-equivalent**, meaning the method cannot scale to the generation volumes that create the problem.

**Go threshold.** Proceed if the falsifier kills at least **10%** of high-confidence false claims with rational or kernel witnesses, at a measured cost per killed claim low enough to project adjudicating one million generated claims inside a follow-on budget of the same shape.

The matched null is the generator's own self-consistency: if majority-vote resampling by the generating model identifies false claims as accurately as exact adjudication, the Popper Machine adds nothing and dies.

### (d) Public world impact if it hits

A public falsification benchmark and live adjudication service design: claim families, generator false-claim rates by family, rational refutation witnesses, and a reproducible pipeline that any lab can run against its own generator before publishing theorems. More importantly, it reframes the unit of progress in autoformalisation from "proofs sampled" to "falsehoods killed per dollar." If the false-claim rate of current pipelines is as high as the go threshold expects, this changes how every group cites machine-generated mathematics: unverified generated claims become laboratory hazards to be contained, not results to be listed.

### (e) Dollar-by-dollar resource plan (share of Portfolio Flagship 2)

Total flagship share: approximately **$190**.

- Nebius Token Factory: **$85** (bulk candidate generation; the one place token volume is the experiment)
- HF Cloud: **$35** (8B prover runs and ranking; roughly 7–14 hours depending on A100 versus H200 mix)
- Daytona: **$85** (Lean compilation plus exact falsifier execution at scale) — note Daytona is shared across flagships, see portfolio accounting below
- Baseten: **$45** (fresh-environment adjudication and witness rechecks)
- Nebius B300: **$0**
- Brev: **$0**
- Flat-rate reasoning, Lean infrastructure, exact certifiers: zero marginal credit cost

## Moonshot 3: Ground Truth for the New Low-Bit Hardware — Exact Microarchitecture, Not Marketing TOPS

### (a) Exact scientific bottleneck

Every new accelerator generation publishes peak throughput $\Pi_{\text{peak}}$ in operations per second. Almost no public, reproducible, cycle-level account exists of achieved throughput as a function of the quantities that actually decide kernel economics:

$$ \Pi_{\text{achieved}}( \text{dtype},\ \text{shape},\ \text{layout},\ \text{transform},\ \text{occupancy}) $$

together with the memory-traffic identity that bounds it,

$$ T \;\ge\; \max\!\left(\frac{\text{FLOPs}}{\Pi_{\text{peak}}},\ \frac{\text{bytes moved}}{BW_{\text{mem}}}\right) $$

and the realised deviation from that bound, attributable to specific stalls: tensor-core pipeline bubbles, shared-memory bank conflicts, transform overhead for orthogonalisation of activations and weights, and quantization/dequantization traffic that vendors exclude from the headline number.

This matters now because low-bit formats (FP8, FP4-class encodings, block-scaled variants), Hadamard/orthogonal transforms for outlier suppression, and split-weight representations are being adopted on the basis of peak-rate arithmetic rather than measured cost. A transform that improves a model's quantisation error in exact spectral terms can easily cost more in achieved throughput than the smaller dtype saves. Nobody outside the vendors can currently measure this trade on `sm_120` and `sm_100` parts with root-level profiling access, because that access is precisely what cloud tenants are normally denied.

The scientific obstruction is measurement access plus experimental discipline, not theory. The roofline bound is exact. What is missing is the public table of realised exceptions to it, per microarchitecture, per dtype, per transform.

### (b) Asymmetric advantage

This moonshot is a pure shape match. Its expensive inputs are rare in combination and cheap in this portfolio: root SSH with `ncu` profiling on `sm_120` (Brev, $14.18), a small amount of `sm_100` B300 time (Nebius AI Cloud, $25.00), and contrast hardware (HF H200, A100, RTX PRO 6000). No big lab will publish a competitor-usable atlas of its own silicon's inefficiencies. Hyperscalers who could measure this have no incentive to give it away. Academics who would publish it cannot get root profiling access on current-generation parts. The $14.18 Brev bucket is therefore worth more than its price suggests by orders of magnitude: it is the price of admission to evidence that is otherwise not for sale.

The rest of the stack supports it without waste:

- **Daytona:** sweeps of kernel configurations, shape grids, and layout variants across roughly 900 sandbox-hours; compilation and result reduction are CPU work.
- **Baseten:** not central here; a small allocation is used only for isolated reruns of timing harnesses when a measurement looks anomalous, to exclude environment contamination. Most of the Baseten budget belongs to Moonshots 1 and 2.
- **HF Cloud:** cross-generation contrast runs on H200/A100/RTX PRO 6000 under identical kernel code, so each `sm_120` result has a matched earlier-generation control.
- **Nebius B300 ($25.00):** the `sm_100` arm of the study. This is irreplaceable within the portfolio and worthless for the other moonshots, which is exactly why it should be spent here.
- **Nebius Token Factory:** small allocation for synthesis of kernel variants and harness code generation, audited by exact timing rather than by plausibility.
- **Spectral and weight-space operators:** blockwise orthogonal/Hadamard transforms and split-weight consolidation are the experimental variables. The question is their true measured cost against their exact quantisation benefit, which is computable in rational spectral terms on CPU.
- **Flat-rate reasoning:** harness design and stall-attribution analysis.

### (c) Concrete 72-hour experiment and exact kill gate

**Hours 0–18: build one portable harness.** A single GEMM/quantisation-transform benchmark family with dtype, shape, layout, transform on/off, and block-scaling as controlled variables, compilable for `sm_80`/`sm_90` contrast parts, `sm_120`, and `sm_100`. Every run records achieved throughput, bytes moved, and `ncu` stall attribution under root access where available.

**Hours 18–56: execute the grid.** On Brev (`sm_120`): full grid including FP16/BF16/FP8 paths and Hadamard-transformed variants, with `ncu` profiles on a stratified subsample. On Nebius B300 (`sm_100`): the `sm_100`-compilable subset. On HF: matched H200/A100/RTX PRO 6000 controls. Daytona sweeps shape/layout configurations that do not need the GPU and pre-reduces profile data.

**Hours 56–72: test the roofline exceptions.** For each configuration compute $\Pi_{\text{achieved}}/\Pi_{\text{roofline}}$ and check whether deviations replicate across reruns and are explained by named `ncu` stall classes. Quantify the transform tax: achieved throughput with and without blockwise Hadamard pre-transform at matched quantisation error, where error is computed exactly on CPU from the spectral operators.

**Kill gate / falsifier.** Kill the moonshot if any of the following holds:

1. Achieved throughput matches the naive roofline within **5%** across the grid once traffic is counted honestly, meaning vendor peaks plus textbook bounds already describe reality and there is no hidden structure to publish; or
2. Stall attribution does **not** replicate within **10%** across repeated profiled runs (thermal or clock variance dominating), meaning the accessible hardware cannot support publishable microarchitectural claims at this budget; or
3. The B300 allocation yields fewer than **3 usable profiled hours** after bring-up, meaning the `sm_100` arm cannot be executed and the cross-generation claim collapses.

**Go threshold.** Proceed if at least one dtype/transform/shape regime shows a **reproducible deviation of 20% or more** from the honest roofline, attributed to a named stall mechanism, and the transform tax reverses the naive dtype ranking in at least one regime (that is, the nominally faster low-bit path is slower in achieved terms once transform traffic is paid).

The matched null is the roofline itself. If reality matches it, the atlas is a confirmation, not a discovery, and the credits should stop.

### (d) Public world impact if it hits

The first open, cross-generation, root-profiled cost atlas for low-bit and transform-based GEMM on `sm_100` and `sm_120` silicon: achieved rather than advertised rates, measured transform taxes, and named stall mechanisms for the regimes where marketing arithmetic fails. That directly changes kernel and quantisation design decisions across the field, because practitioners would choose dtype and transform policies from measured cost curves instead of peak-rate tables. It also creates a reusable measurement discipline (portable harness plus honest traffic accounting) that outlives any single GPU generation.

### (e) Dollar-by-dollar resource plan (share of Portfolio Flagship 3)

Total flagship share: approximately **$95**.

- Brev: **$14.18** (essentially the whole bucket; this is the scarce input and should be spent first, before it expires)
- Nebius B300 AI Cloud: **$25.00** (the whole B300 line; `sm_100` arm only)
- HF Cloud: **$25** (H200/A100/RTX PRO 6000 matched controls)
- Daytona: **$25** (shape sweeps, compilation, profile reduction)
- Nebius Token Factory: **$6** (kernel-variant synthesis under exact timing audit)
- Baseten: **$0** beyond anomaly reruns charged to Flagships 1–2
- Flat-rate reasoning: harness and attribution analysis at zero marginal cost

## Moonshot 4 (wild card): Exact Infeasibility Certificates as a Search Pruner for Synthesis and Scheduling

### (a) Exact scientific bottleneck

Combinatorial synthesis and scheduling search rests on a weak logical primitive: the solver samples candidates and rejects them one at a time. For a candidate partial assignment $x$, the decisive question is often not "does this completion work?" but the linearised necessary condition:

$$ \exists\, y\ge 0:\; Ay \le b,\; Cx = d \quad\text{over } \mathbb{Q} $$

If this system is infeasible, **every** completion of $x$ is infeasible, and the entire subtree can be pruned with a Farkas certificate:

$$ \exists\, z\ge 0,\ w:\; z^{\top}A + w^{\top}C = 0,\;\; z^{\top}b + w^{\top}(-d) < 0 $$

Current practice rarely exploits exact rational Farkas/Fourier–Motzkin pruning at scale, because floating-point LP verdicts near the feasibility boundary are not sound pruning oracles: a numerically "infeasible" answer may prune the true solution, and a numerically "feasible" answer proves nothing about the integer or structural completion. Search therefore proceeds by enumeration and hope, and candidate generation by language models has made the enumeration space larger without making the pruning sounder.

The obstruction is exactness under interval uncertainty: parameters and coefficients arrive as intervals and rationals, and only exact rational separation decides infeasibility without false pruning.

### (b) Asymmetric advantage

- **Nebius Token Factory:** mass generation of candidate partial assignments, schedules, and synthesis sketches — the enumeration pressure that makes pruning valuable.
- **Daytona:** rational Fourier–Motzkin/Farkas machinery is CPU-bound, branchy, and parallel across independent subtrees. This is the 900 sandbox-hour bucket's natural work.
- **Baseten:** each prune decision that kills a large subtree is rechecked in a fresh microVM from its Farkas certificate, so a pruning bug cannot silently delete the solution space. Certificate checking is short and exact, which suits 0.45-second boots.
- **Flat-rate reasoning:** encoding families where exact linear necessary conditions are strong (resource-constrained scheduling, rational constraint systems, network-flow-like synthesis) rather than weak.
- **HF/Brev/B300:** deliberately near zero. This wild card is a CPU-and-tokens experiment. Spending GPU credits here would be portfolio theatre.

Big labs ignore it because better candidate generation demos well, while a sound pruner merely makes search smaller and results more trustworthy. The value is invisible in a demo and decisive in a proof.

### (c) Concrete 72-hour experiment and exact kill gate

**Hours 0–20: pick two problem families with planted solutions.** Resource-constrained scheduling instances and rational linear synthesis instances, each generated with a known feasible solution hidden in the space, plus near-boundary infeasible variants. Implement exact rational Farkas pruning at partial nodes and record subtree sizes pruned per certificate.

**Hours 20–52: run matched search.** Arm A: candidate generation plus enumeration with floating-point feasibility screening. Arm B: identical generation plus exact Farkas pruning, with every prune certificate rechecked on Baseten. Measure nodes visited, time to first solution, and soundness (planted solution found).

**Hours 52–72: boundary stress.** Move instance parameters toward the exact feasibility boundary in rational steps and measure false-prune and false-feasible rates for both arms.

**Kill gate / falsifier.** Kill the wild card if any of the following holds:

1. Exact pruning reduces visited nodes by **less than 30%** at matched generation, meaning the linear necessary conditions are too weak to matter; or
2. **Any** false prune occurs (planted solution pruned by a certificate that passes independent recheck), which would refute the implementation's soundness claim outright; or
3. Exact pruning is slower in wall-clock terms than floating-point screening on the Daytona budget despite node reduction, meaning integer blow-up eats the combinatorial win.

**Go threshold.** Proceed only with **zero false prunes**, at least a **5× reduction** in visited nodes on the scheduling family, and certificate recheck cost below **5%** of total runtime.

The matched null is Arm A fixing the same instances in the same wall-clock budget. If enumeration plus float screening ties exact pruning, the wild card dies and its Daytona hours revert to Flagship 1.

### (d) Public world impact if it hits

A reusable pattern and toolset: exact rational infeasibility certificates as a sound pruning layer inside enumeration, synthesis, and scheduling search, with measured prune rates and a public instance suite including boundary cases. The broader contribution is methodological. It demonstrates that a large share of brute-force search budget is currently spent re-disproving infeasible subtrees one leaf at a time, and that exact certificates can delete those subtrees wholesale with a checkable reason.

### (e) Dollar-by-dollar resource plan (share of wild card)

Total wild-card share: approximately **$80**.

- Daytona: **$45** (exact FM/Farkas search at scale)
- Nebius Token Factory: **$20** (candidate assignment and sketch generation)
- Baseten: **$15** (prune-certificate rechecks in fresh microVMs)
- HF Cloud: **$0**
- Nebius B300: **$0**
- Brev: **$0**
- Flat-rate reasoning and Lean formalisation of the Farkas soundness lemma: zero marginal credit cost

## Top 3 Credit-Burning Traps to Ruthlessly Avoid

**Trap 1: Training or fine-tuning anything frontier-shaped.** Eight to twenty-five single-GPU hours and one small B300 line cannot produce a competitive trained model, and tens of millions of open-weight tokens cannot be converted into training value by wishing. The output is a dated checkpoint, an eval table nobody trusts, and credits converted into redundancy. The correct use of tokens is generation under exact adjudication, never generation as the result.

**Trap 2: Leaderboard chasing on reasoning or prover benchmarks.** Submitting the 8B prover or a prompted agent to a public Pass@$k$ table burns the HF bucket to re-measure a number the field already has, under selection pressure that rewards overfitting to the set. It produces no certificate, no falsifier, and no artefact that survives the benchmark's retirement. If a benchmark run does not end in kernel-checked proofs or rational refutations, it is entertainment dressed as evaluation.

**Trap 3: Horizontal sprawl — a little of everything, certified nowhere.** The visible failure mode of expiring-credit budgets is spreading Daytona hours, microVM bursts, and GPU hours across many demos so that every bucket shows activity. Each demo then lacks the matched null, the independent recheck, and the kill gate that would make its result believable. One certified atlas with an adversarial recheck beats ten dashboards. Volume is not rigour, and with 72-hour kill gates the discipline is cheap precisely because the buckets are small.

## Recommended Portfolio Allocation

Fund **two flagships and one wild card**, sequenced so the scarcest inputs are spent first.

- **Flagship 1 — Certified Stability Atlas: about $210.** The most durable artefact: exact certificates, a public benchmark with planted near-boundary cases, and a change in evidentiary standard for sparse stability claims. Funded mainly by Daytona and Baseten, with a small HF baseline.
- **Flagship 2 — Popper Machine: about $210.** The highest-leverage methodological shot: it attacks the false-claim rate of machine-generated mathematics directly, uses the Token Factory as intended (volume under adjudication), and produces a benchmark any lab can reuse against its own generator.
- **Hardware Ground Truth (Moonshot 3): about $95, executed first in time.** Smallest dollar share, highest scarcity. Brev root profiling and the B300 line expire into uselessness unless converted into measurements immediately. Run its 72 hours first, in parallel with Flagship 1 build-out, because deferring it risks losing the only irreplaceable inputs in the portfolio.
- **Wild card — Exact Infeasibility Pruner (Moonshot 4): about $60–$80, strictly gated.** Fund only its 72-hour matched experiment. Its kill gate is the harshest (one false prune ends it), and hours saved by killing it early revert to Flagship 1's sweep.

Portfolio accounting against the buckets: Daytona's $299.60 is split roughly $120/$85/$25/$45 with a residual held for disagreement reruns. Baseten's $99.99 concentrates on Flagships 1–2 where fresh-environment adjudication is load-bearing. HF's $40–$65 is spent as matched controls and prover runs, never as training. Nebius is split by function rather than by habit: about $111 of Token Factory to generation under adjudication in Flagship 2 and the wild card, and the full $25 B300 line to the `sm_100` arm of Moonshot 3. Brev's $14.18 is spent entirely and early on `sm_120` profiling.

The unifying bet is simple to state and hard to imitate at this price: in a field spending billions on fluent approximation, the next asymmetric unit of scientific value is **exact, independently recheckable verdicts** — certificates, refutations, feasible-or-not separations, and measured hardware truth — produced at sweep scale by a stack that was never shaped for anything else.