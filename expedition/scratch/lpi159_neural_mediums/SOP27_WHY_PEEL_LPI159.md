# LPI-159 · SOP-27 recursive Why-Peel

**N0 · Stage-1 only · H4 deferred.** The most informative observation is a failure inside a success. An explicit minimum-depth rule beats the trained valuation network by 13.14 percentage points on exactly the same examples. Likewise, an exact parity rule beats the trained bit network. Those comparisons separate what information survived encoding from what training extracted.

| Decision | What survives the audit |
|---|---|
| K1 | v1 partial. v2 passes the global budget test and wins on absolute error. Bounded 1.593× misses the 1.25× pass cutoff, below the 2× kill cutoff. |
| K2 | v1 falsified. v2 still fails the +15 pp minimum on gcd30 and misses H2b. The 60% control target has no information-theoretic justification. |
| K3 | v1 falsified. v2 clears the learned chain comparisons on this construction. The numerical 9/4 claim in H3b is false. |
| K4 | No promotion, prior-art upgrade, deployment or hardware inference. The proposed V2 protocol below is prospective. |

**Evidence key.** V1 and V2 line numbers refer to `probe_lpi159_mediums.py` and `probe_lpi159_mediums_v2.py`. Gates come from `PREREG_LPI159_NEURAL_MEDIUMS.md`. Results come from the three compact summaries and `STAGE1_V2_VERDICT.json`. The logging receipt says the original Stage-1 artifact predates logging. Exploratory seeds 0–2 informed the repair. Seeds 3–5 were fresh for the frozen v2 comparison. Several things changed together. Deltas between versions describe two experiments and cannot identify single causes. Exact identities below concern specified operators. No claim of formal verification of the learned networks is implied.

## Recursive Why-Peel · L0 → L5

Start with five assumptions to check in order. Each step removes one from the unexplained set.

**L0 · Why did the verdict change? (5 left)** A model name was taken to specify a computation, a coordinate distance to specify semantic similarity, a repaired representation to guarantee invariance, an invariant to guarantee sufficiency, and a good decoder to be able to recover anything missing. Replaying the judgments requires separating those assumptions.

**L1 · Why trust a model name? (4 left)** The convenient common interface in 2026 is a vector plus a learned score. A symmetric term can be followed by an order-sensitive readout. A “Haar” vector can contain only scalar residues. Test observable identities at the output, including every swap and duplicate, before comparing fit. The v1 autopsy below rejects the name as a specification.

**L2 · Why trust distance in the repaired coordinates? (3 left)** A wrap from $m-1$ to $0$ costs almost one in normalized scalar coordinates. The same one-step move elsewhere costs $1/m$. Repeating a key leaves a span fixed while changing mass. Swapping the endpoints of a path preserves symmetric distances while changing entailment. Specify which transformation must preserve a result and which must transform it predictably. Use a matched null that breaks just that law.

**L3 · Why should an encoder enforce the law through the readout? (2 left)** Character multiplication intertwines addition, but a generic head can ignore it. A skew term permits direction, but its sign need not be transitive. A damped solve changes when a row gains weight. Put the law at the decision interface. Compare exact residue equality, a strict cone sign and provenance-normalized solves with their unconstrained versions. A single violated commutation identity kills the corresponding exactness claim.

**L4 · Why should a preserved quantity suffice? (1 left)** The zero/nonzero tests of residue channels suffice for gcd30. Equal depths discard the units needed for addition. A topological rank orders incomparable nodes too. Independent observations and copies may have identical contents. Inversion gives the missing inputs respectively as unit residues, negative reachability witnesses and observation IDs. Hold the old features fixed and vary each missing input. If the correct answer changes, the old interface was insufficient.

**L5 · Why can't a larger decoder always repair this? (0 left)** For a surjection $E:X\to Z$ and desired answer $f$, a decoder $f=h\circ E$ exists iff $E(x)=E(x')$ implies $f(x)=f(x')$. Necessity follows by substitution. Sufficiency follows by defining $h(z)$ on any representative, uniquely on the image. On a discrete distribution the sharp success bound is $\sum_z\max_y P(E=z,Y=y)$, attained by a cell mode. Randomization averages those choices and cannot improve the maximum. **TRUE_BEDROCK** applies precisely to a fixed, lossy interface with conflicting answers. Stop there. Learning cost, generalization and routing remain empirical questions.

### Puzzle Artwork · the common structure

**Q1 · What is fixed?** The common design rule is **functorial invariance under quotient, group and order homomorphisms** in the limited sense of commuting input and output operations. For each admitted map $t$, require $F(t x)=\bar t F(x)$, with identity and composition preserved. For nuisance transformations $\bar t$ is identity. For translations it can be a phase. For order maps it can mean one-way preservation of a witness. The unique object in L5 is the induced answer on the quotient image. There is no unique network.

**Q2 · Where can construction details disappear?** Each row gives the exact interface and the condition under which erasure is safe.

| Medium | Erasure boundary | What fails if pushed farther |
|---|---|---|
| Schur–Green | Consistent constraints $Xw=v$ determine an affine solution set. Repeated equations disappear in its minimum-norm solution. For $q=X^\top c$, any solution gives $q^\top w=c^\top v$. Equivalently the row-space projector $X^+X$ forgets the choice of spanning rows. | A linear projection is a conditional mean under appropriate assumptions, e.g. isotropic Gaussian weights and noiseless observations. V2:76–81 uses a weighted ridge fit. It remembers multiplicity. |
| Pontryagin–Haar | At the exact map $\mathbb Z\to\mathbb Z/m$, reduction respects addition and multiplication. Characters pull back along reduction, e.g. $\chi_{p^{k+1}}^p=\chi_{p^k}$. For capped ternary sums $m=27$ suffices. | V2:252–270 uses a finite selection of phases **and** logs. Only the periodic branch forgets magnitude. A finite tower cannot resolve arbitrarily deep carry. |
| Strassen–Krein | Pass from a preorder to equivalence classes under mutual reachability before imposing strict inequalities between classes. Positive paths push forward under monotone maps, allowing equality for collapsed vertices. Strict margins require strict preservation. | A monotone map may introduce comparisons. Reflecting nonreachability requires stronger hypotheses. V2:350–357 erases confidence at thresholding. The sign depends solely on potentials. |

**Q3 · What collides?** Preserving distinctions needed for a witness competes with identifying equivalent presentations. Their exact collision is $\ker E\subseteq\ker f$ in equivalence-relation notation. Make the quotient too coarse and the two answers collide. Keep it too fine and the model can exploit irrelevant multiplicities or magnitude. The sharp boundary is visible in the tie table, the swap identity and the ridge residual below.

A single flat dot product supplies none of these three guarantees by default. Even a real vector can encode a finite ring faithfully, and Transformers can have different query and key maps, several heads and nonlinear programs. The results support explicit contracts for operations in a shared residual stream. They provide no impossibility theorem about $\mathbb R^d$. The missing measurements are cross-operator interference, finite precision, provenance and the cost of identifying the right operation from text. This is a branch-specific application of factorization, with no extension of a universal law established.

## Live autopsy · four tests on the v1 decisions

T1 separates implementation and capacity. T2 changes basis or metric. T3 inverts the failure via a dual or quotient. T4 requires a sharp obstruction on the actual input class.

### K1 · Does duplication mean evidence?

- **T1.** V1:101–110,149–174 used an independent Gaussian query. With fewer independent rows than ambient dimensions there is an unseen component of the target. The shared affine readout of a softmax-weighted scalar average also restricts extrapolation. v1 Schur/softmax/linear MSE at 16 copies was 4.903/8.806/51.164 with ratios 1.009/0.943/5.489. Schur missed the 3× advantage. v1 border AUROC was 1.0000 vs 0.5993.
- **T2.** V2:90–130 keeps a Gaussian arm and adds an exact barycentric arm, with 128 trainable parameters each. Duplicating a key of initial softmax mass $s$ changes its total mass to $rs/(1+(r-1)s)$. Linear attention adds $r-1$ times its original contribution before the bias. Neither preserves a fixed interpolation target in general.
- **T3.** Invert aggregation into a joint budget check. For $G\succ0,H>0$, the border with blocks $(G,v;v^\top,H)$ is PSD iff $H-v^\top G^{-1}v\ge0$, equivalently $G-vv^\top/H\succeq0$ by either Schur complement. V2:153–205 fixes $H=1$, all six pair energies below .98, global energies .75 or 1.25. Scaling both keys and values by 2.5 cancels in the undamped quadratic form. AUROC **0.9990 vs 0.4966** at fixed dimension. The 257-parameter Bessel arm starts at identity with damping. The comparator called PairwiseMLP sees the entire flattened instance. Initialization and operator priors differ.
- **T4.** **FALSE_BEDROCK_PEELED** for a general failure of conditioning. **TRUE_BEDROCK** for identification from just six pass/fail bits here, since both labels yield six passes. Likewise, without a prior, adding a null-space vector to $w$ preserves $Xw$ but changes a query outside the row span. Neither obstruction bounds a model given all four taps in the bounded arm.

| v2 arm · MSE $r=1\to16$ (mean seed ratio) | Schur–Green | Softmax | Linear |
|---|---:|---:|---:|
| Gaussian | 2.013 → 2.012 (1.000×) | 7.807 → 7.834 (1.003×) | 6.606 → 68.734 (10.467×) |
| Bounded | 6.34e−7 → 1.01e−6 (1.593×) | .0734 → 2.514 (34.30×) | .0828 → 42.355 (512.32×) |

### K2 · Did v1 test the proposed arithmetic?

- **T1.** V1:502–514,544–563,626–704 used wrapped scalars, a small ReLU stack, inactive parameter padding and 150 single-example updates. All four carry means were 68.23%. Tower product/gcd were 7.55/64.06%. Equal means alone do not establish identical predictions. V2:299–322 uses 11,849 participating parameters per model, 1,800 minibatch updates, three heads and inverse-frequency loss. Both generic controls underfit even in training.
- **T2.** For $\chi_m(n)=\exp(2\pi i n/m)$ the one-step distance is always $2\sin(\pi/m)$. V2:252–262 supplies $m^{-1/2}$-weighted phases at 2,4,8,3,9,27,5,25 and pair products. The weighting uses square roots of cylinder masses. This does not implement a complete Haar wavelet basis. Compare flat phase weights and scalar residues at equal training budget to isolate weighting.
- **T3.** $\chi_m(a)\chi_m(b)=\chi_m(a+b)$ and conjugation gives the difference. Testing phase one at 3,9,27 decodes capped carry exactly in ideal arithmetic. The feature product does **not** give $\chi_m(ab)$. Residues modulo 4 and 9 determine the product modulo 36 via local multiplication and CRT. V2 learns that readout.
- **T4.** **FALSE_BEDROCK_PEELED** for intrinsic inability of the tower. Even a normalized scalar residue is injective on its finite alphabet. v2 mixes extra features, capacity and training. Its scores cannot isolate Haar weighting. The +13.26 pp gcd gap to bits still trips K2. The valuation-only information bound needs its own hypotheses below.

| Train inputs 1–2,000 · natural OOD % on 10,000–1,000,000 | capped $v_3(a+b)$ | $ab\bmod36$ | $\gcd(a,b,30)>1$ |
|---|---:|---:|---:|
| Character tower | 98.76 | 92.42 | 100 |
| ValuationOnlyAblation | 62.52 | 41.22 | 96.79 |
| Sinusoidal | 30.35 | 1.46 | 51.55 |
| Binary bits | 18.74 | 9.98 | 86.74 |
| Majority | 67.55 | 12.92 | 63.23 |

### K3 · Did direction control the decision?

- **T1.** V1:825–829 leaked order through $[e_i,e_j]$ in the “symmetric” MLP. V1:943–997 allowed reuse of negatives and substituted incomparable pairs for cycle insertions. Its symmetric reverse score of 86.82% was no certificate. Krein reverse was 74.66%, contradiction 62.08% vs bilinear 71.88%. V2:391–447 separates held-out pairs and excludes incomparable swap/complement orbits from training.
- **T2.** V2:360–375,482–486 checks all 3,136 swaps per seed. For $s(i,j)=s(j,i)$ the positive and reversed-negative correctness indicators sum to one under a common tie rule. Thus 17.08% forward plus 82.92% reverse is exactly 50% paired accuracy. **TRUE_BEDROCK** for this balanced symmetric interface. Reverse accuracy alone can be 100%.
- **T3.** V1 added a potential difference to unrestricted terms that could override its sign. V2:334–357,466–494 uses $(\min_k[u_{jk}-u_{ik}]-.05)(\mathrm{softplus}(\mathrm{raw})+.1)$. A positive edge forces every coordinate gap above .05. Gaps telescope along paths. A length-$k$ cycle would require $0>k(.05)$. A skew term can affect training and confidence but cannot override the sign. Separately, finite Strassen feasibility asks whether $\delta=\min_\pi\pi(R^c)=\max_S[\mu(S)-\nu(R(S))]$ vanishes for probability marginals. A source-to-left, allowed-edge, right-to-sink flow leaves exactly this maximum cut deficit unmatched. This is forbidden mass, distinct from an optimal LP duality gap. V2 runs no transport solver.
- **T4.** **FALSE_BEDROCK_PEELED** for the claimed failure of directed inference. **TRUE_BEDROCK** for fitting strict cycles with positive gaps. Acyclicity alone does not certify all incomparable pairs. V2 uses 841 parameters each on 56 known nodes. Cycle and negation labels coincide by construction, with different scoring rules. These are transductive closure tests.

| v2 accuracy % | d3 | d4 | d5 | d6 | forward / reverse | cycle / negation |
|---|---:|---:|---:|---:|---:|---:|
| Strict cone | 94.79 | 91.67 | 90.62 | 89.58 | 100 / 100 | 91.67 / 89.37 |
| Symmetric | 59.90 | 54.86 | 54.17 | 45.83 | 17.08 / 82.92 | 55.21 / 57.71 |
| Unconstrained bilinear | 60.42 | 45.83 | 35.42 | 52.08 | 42.92 / 52.50 | 49.38 / 48.54 |

**Tripod check (V1:1169–1185, V2:500–526).** T1 removes the hardcoded 9/4. T2 distinguishes path lengths realized as squared norms ($G=I_3$, distortion 1 in that convention) from lengths as ordinary norms ($C_o=2I_3-11^\top$, spectrum $-1,2,2$, determinant −4). T3 normalizes maximum ordinary stretch to one. For root-relative leaf vectors,
$$12/D^2\le\sum_{i<j}\|u_i-u_j\|^2=3\sum_i\|u_i\|^2-\|\sum_i u_i\|^2\le9.$$
T4 gives **TRUE_BEDROCK** $D^2=4/3$ attained by a centered equilateral triangle of unit circumradius. The proposed 9/4 is **FALSE_BEDROCK_PEELED**.

## Four-test sieve · three residual surprises

### 1 · Is 62.52% the ultrametric ceiling?

**T1 · Identify the target and the information.** There is no uniform probability law on all positive integers. Use independent uniform residues at every prime-power precision (Haar limit), then count the actual finite box separately. V2:245–264 predicts $Y=\min(3,v_3(a+b))$. The model gets depths at 2, 3, 5 **plus** scaled log1p of each input. Exact logs are injective. Even after the V2 float32 cast, replay counted 990,001 distinct scaled logs for 990,001 OOD integers. Thus unrestricted Bayes accuracy given the actual input vector is 1. This says nothing about feasibility of learning the inverse with this MLP from smaller integers.

**T2 · Strip to two depths.** Write $A=v_p(a),B=v_p(b)$. Then $P(A=k)=(1-1/p)p^{-k}$. Summing squared masses gives
$$T=P(A=B)=\frac{(1-1/p)^2}{1-p^{-2}}=\frac{p-1}{p+1},\qquad P(A\ne B)=\frac2{p+1}.$$
On unequal depths the smaller depth wins surely. On a tie $k$, divide out $p^k$ to get independent units $u,v$. Of the $(p-1)p^{j-1}$ unit classes modulo $p^j$, exactly one cancels $u$. For excess $J=v_p(u+v)$,
$$P(J\ge j)=1/[(p-1)p^{j-1}]\ (j\ge1),\quad P(J=0)=\frac{p-2}{p-1},\quad P(J=j)=p^{-j}\ (j\ge1).$$
Other prime depths are independent under the product Haar law by CRT. This independence need not be exact on a finite interval.

**T3 · Invert ambiguity into an optimal decoder.** For odd primes choose $J=0$. For 2 choose $J=1$. The uncapped optimum is
$$B_p=1-T+T\max\left(\frac{p-2}{p-1},\frac1p\right)
=\begin{cases}p/(p+1)&p\ge3\\5/6&p=2.\end{cases}$$
For odd $p$ clipping at $c\ge1$ leaves $J=0$ modal on ties below $c$ since even the entire positive tail is at most its mass. Both depths at least $c$ force the label. Thus $B_{p,c}=B_p+(1-B_p)p^{-2c}$. For 2 the tie at $c-1$ already forces the cap, so replace $c$ in the exponent by $c-1$. At 3 the non-tie contribution is $1/2$, the tie contribution $1/2\cdot1/2=1/4$. The sum is **3/4**. **5/8** would follow from guessing uniformly among four labels on ties, a weaker randomized policy.

**T4 · Exact boundary.** **TRUE_BEDROCK** for two depths and natural 0–1 accuracy. L5 proves optimality and the decoder attains it. Uniform modulo 27 gives **547/729**. For the inclusive OOD interval, count residue $i$ by $\lfloor(10^6-i)/27\rfloor-\lfloor(9999-i)/27\rfloor$, weight each residue pair by the product, group by clipped depths and sum the largest label counts. This gives **735412455557/980101980001 ≈ 75.03428%**. Revealing higher ternary depths cannot help when one depth already reaches 3, since the label is then known. The 60% gate and the claim of saturation at 62.52% are **FALSE_BEDROCK_PEELED**.

The same 12,288 examples give a direct test. Depth here is measured before clipping.

| Slice | Examples | Valuation MLP correct | $\min(A,B,3)$ correct |
|---|---:|---:|---:|
| Unequal | 6,132 | 6,094 (99.38%) | 6,132 |
| Equal | 6,156 | 1,589 (25.81%) | 3,166 |
| All | 12,288 | 7,683 (62.52%) | 9,298 (75.67%) |

The finite sample can exceed population accuracy. The model nearly implements the easy branch and loses 1,577 correct answers relative to the rule on ties. Inverse-frequency cross-entropy targets reweighted posteriors proportional to $P(y\mid x)/P_\mathrm{train}(y)$ in the population idealization. It need not maximize natural accuracy. These counts explain the score without claiming uniform guessing or identifying one optimization cause. V2 macro accuracy was 44.63%. Neither a score above 60% nor one just above 75% proves leakage.

### 2 · Why did bits reach 86.74% on gcd30?

**T1.** V2:248,269–270 asks a binary question. Twenty bits identify each integer in range. Bit zero alone reveals $n\bmod2$. In replay, binary predicted positive on **3,196/3,196** both-even pairs. Among 9,092 others it recovered only **52/1,322** positives and made 359 false positives. Thus accuracy is $(12288-1270-359)/12288=86.74\%$. The parity rule alone got 89.24% on these draws. This is behavioral evidence for the shortcut, without assuming the internal circuit.

**T2.** For $m=\prod p^{e_p}$,
$$\gcd(a,b,m)=\prod_{p\mid m}p^{\min(A_p,B_p,e_p)}.$$
For squarefree $m$ the positive label is the OR of common-prime divisibility bits. No units are needed. A deterministic valuation decoder scores 100% with all relevant primes. For 30 the observed valuation MLP got 96.79%. No strict representation gain over the oracle is possible.

**T3.** On a complete CRT period the probability of no shared odd divisor of 30 is $(1-1/9)(1-1/25)=64/75$. Predict yes iff both even. Accuracy is $1/4+(3/4)(64/75)=89/100$. For $105=3\cdot5\cdot7$ all four parity cells have the same negative probability
$$(1-1/9)(1-1/25)(1-1/49)=1024/1225.$$
Parity-only Bayes accuracy is the 83.59% negative majority, with **50% balanced accuracy**. Restricting both inputs to odd numbers over complete periods also leaves those odd-prime rates unchanged. A valuation baseline for 105 must include 7. V2's original tower and depth features omit it.

**T4.** **TRUE_BEDROCK** for parity-only independence at 105 on complete periods, and valuation sufficiency for both moduli. **FALSE_BEDROCK_PEELED** for any intrinsic 86.74% limit or general arithmetic advantage. All bits together determine every odd residue via $\sum_j b_j2^j\bmod p$.

**Exploratory intervention.** Change only the gcd training and test modulus to 105, keep both input parities, recompute class weights and retrain the binary multitask model. Seeds 3/4/5 give natural **61.40/40.11/46.70%**, balanced **51.65/48.98/49.52%**. Mean natural 49.41% (sample majority 83.53%), balanced **50.05%** vs 83.62% at 30. This comparison changes label frequency too. It tests this training procedure, without establishing a generalization limit for bits.

### 3 · Is a 1.593× ratio consistent with near-invariance?

**T1.** V2:76–81,94–100,123–127 repeats only row one, with the same value. Let $X$ contain the six original feature rows, $G=XX^\top$, $D_r=\mathrm{diag}(r,1,\dots,1)$, $c=(.05,.19,.19,.19,.19,.19)^\top$. Since $\sum c_i=1$, the affine query feature is $X^\top c$ and target $t=c^\top v$ in exact arithmetic. Gain $g$ and $\lambda=\mathrm{softplus}(\ell)$ are learned. The seed-mean MSE changes by $3.80554\cdot10^{-7}$ from $6.34160\cdot10^{-7}$ to $1.01471\cdot10^{-6}$. The reported 1.59327 is a mean of within-seed ratios.

**T2.** One unit row with unit query and target gives $f_r=r/(r+\lambda)$ at unit gain. Its exact squared output change is
$$ (f_r-f_1)^2=\frac{\lambda^2(r-1)^2}{(r+\lambda)^2(1+\lambda)^2}.$$
Its loss **falls** with $r$. Duplicating all rows equally replaces $\lambda$ by $\lambda/r$ in every mode. Neither scalar argument explains the observed increase.

**T3.** For a single repeated row $x^\top$, let $P=(X^\top X+\lambda I)^{-1}$ and $w_1=PX^\top v$. The rank-one update is
$$w_r-w_1=\frac{(r-1)Px(v_1-x^\top w_1)}{1+(r-1)x^\top Px}.$$
Equivalently put $B_r=D_r^{-1}$, $z_r=(G+\lambda B_r)^{-1}v$. Substitution into the weighted normal equations gives $w_r=X^\top z_r$. Then
$$f_r=g c^\top Gz_r=g(t-\lambda h_r),\quad h_r=c^\top B_r z_r,$$
$$L_r=((g-1)t-g\lambda h_r)^2,\qquad (f_r-f_1)^2=g^2\lambda^2(h_r-h_1)^2.$$
These are exact per episode. For fixed $G\succ0$ and bounded $g$, $h_r$ stays bounded by $\|c\|\|v\|/\lambda_{\min}(G)$ for $r\ge1$. Thus the output change is $O(\lambda)$ and its square $O(\lambda^2)$. At $g=1$, $L_r=\lambda^2h_r^2$, so $L_r-L_1=\lambda^2(h_r^2-h_1^2)$. Loss is also second order if $g-1=O(\lambda)$. For arbitrary fixed gain the difference can have a first-order cross term. This is a fixed-design statement, with no uniform conditioning claim over random episodes.

**T4.** **TRUE_BEDROCK** for nonzero finite-ridge drift as a possibility, witnessed even by the scalar example. **FALSE_BEDROCK_PEELED** for interpreting the ratio as a universal lower bound or as failure of exact interpolation. At $\lambda\to0^+$, consistent repeated constraints give the same minimum-norm interpolant. Then $f_r=gt$ and unit-gain loss is zero for every $r$. The ratio at zero is undefined. Weighting each authenticated copy by $1/r$ also restores the original objective for every positive $\lambda$. Duplicate measurements with independent noise need a different likelihood.

The exact oracle uses $X=((1,0),(1,1))$, $v=(2,1)$ and $c=(1/4,3/4)$. Here $G^{-1}v=(3,-1)^\top$. The leading term cancels at $r=1$ and survives at 16. Direct primal and dual losses agree, while $L_{16}/L_1=135932281/3171961$ at $\lambda=1/10$. A ratio can grow even as both errors vanish.

**Numerical attribution.** Evaluate the dual formula in float64 on the replayed weights, using the exact affine construction. Ratios in the last column come from the frozen float32 run.

| Seed | $\lambda$ | $g$ | Dual MSE 1 → 16, units of $10^{-6}$ | Frozen ratio |
|---|---:|---:|---:|---:|
| 3 | .0105023 | 1.000311 | .815975 → 1.322311 | 1.62057 |
| 4 | .0107504 | 1.000134 | .624371 → 1.007611 | 1.61374 |
| 5 | .0105716 | 1.000304 | .462177 → .714266 | 1.54550 |

With gain set to one, all three still increase (.892→1.411, .721→1.109, .463→.716 in the same units). The paired mean squared output change with learned gain is $5.98836\cdot10^{-8}$. Its difference from the change in MSE comes from the cross term $2(f_1-t)(f_{16}-f_1)$. The full solve reproduces the direction and scale. Rounding alone and scalar shrinkage are inadequate explanations.

## 2035 Future-Back Inversion

Imagine a 2035 assistant asked to reconcile two copies of a lab report, add two part numbers modulo 27 and reject a circular dependency. A trace shows the observation IDs it merged, three residues of the sum and the path closed by the rejected edge. A reviewer can change just one condition, such as marking the second report as an independent measurement, and predict which outputs should move.

Looking back, what seems primitive is asking the same undifferentiated $\mathbb R^d$ stream to infer **when repetition counts, when wraparound counts and when direction counts** from next-token error alone. The engineering bet is a small typed interface within the model. The learned part chooses operands, units, provenance and relation. The operator returns an answer plus a residual, congruence or path that can be checked independently. The decoder must use it. Deliberately corrupt a valid certificate while preserving surface tokens. If answers and verification behavior never change, the interface may be decorative. Test this before increasing its width.

## LPI-95 · five neighboring experiments

### U-1 · Composition multiplier

**Schur–Green over characters.** On a finite product of residue groups of size $M$, use the complete normalized character vector. Its Gram entry is $M^{-1}\sum_\chi\chi(x)\overline{\chi(y)}=\mathbf1[x=y]$ by geometric summation. Collapse consistent duplicates. The undamped read at any covered class exactly returns its value. For addition, form the query by multiplying phases first. An equivalent rational implementation uses a one-hot residue index. This solves interpolation of a consistent periodic table on covered classes. Unseen classes have zero kernel against the table. Ordinary least squares on phases has no general guarantee of solving linear equations over a composite ring. Compare exact lookup, raw scalar ridge, partial characters and the composed read on collisions, repeats and uncovered classes. Kill exactness on one incorrect covered class or silent acceptance of a conflicting value. Require an explicit coverage flag.

**Order over evidence.** Let the memory supply edge costs, then tentatively insert $v\to u$. Return the existing path $u\leadsto v$ when it closes a cycle. With one new edge and a previously acyclic graph, every new cycle must contain that edge. Removing the cheapest edge of one path need not break other paths. For a mandatory insertion, minimum-cost retraction of old edges with fixed nonnegative additive costs is exactly an $u$–$v$ minimum edge cut, since every such path must be hit and that suffices. Verify against exhaustive deletion on tiny DAGs, including two disjoint paths. Compare potential alone, closure alone and cost-aware cuts. Kill on a residual cycle or excess cost. This is a restricted revision problem. Multiple simultaneous insertions, negations and changing posterior costs need separate semantics.

For either composition measure $S_{AB}-S_A-S_B+S_0$ on matched tasks with score $S$ oriented higher-is-better. Also test all three pairwise combinations on unrelated prompts. A negative interaction or a regression on either component blocks a synergy claim.

### U-2 · Parameter-free invariants

1. Collapse authenticated replays or assign total weight one per observation. Use a rank-revealing solve on unique consistent constraints at $\lambda\to0^+$, with a residual check before interpolation. Compare a repeated ID, an independent ID with equal values and a conflicting replay. Reject any implementation that silently merges the last two into the first.
2. Use integer mod 27 equality, multiplication mod 4 and 9 followed by CRT, and prime-divisibility masks as exact teachers. Change the input by a multiple of the relevant period. Hold valuations fixed while changing cancellation. A single wrong invariant or incorrect changed label kills the teacher.
3. In a DAG, longest-path level gives integer gap at least one on each edge. Verify positive reachability by a path and negative reachability by a forward-closed set containing the source and excluding the target. For probability constraints return a supported coupling or a violating cut. Compare rank alone against reachability on disconnected chains. One false proof kills the verifier.

### U-3 · Crossover break $N^*$

Specify the workload before naming a crossover. For $N$ context rows of width $d$, one streamed rank-one update costs $O(d^2)$ with $O(d^2)$ state. A batched build via $X^\top X$ and a factorization costs $O(Nd^2+d^3)$, plus reads. For $N$ causal queries compare matched causal block solves against dense attention, without exposing future keys. At fixed batch, device and precision, fit
$$T_A=a_A+b_A N^2d,\qquad T_G=a_G+b_G Nd^2+c_Gd^3.$$
For $\Delta=a_G-a_A+c_Gd^3\ge0$, the model predicts
$$N^*=\frac{b_Gd^2+\sqrt{b_G^2d^4+4b_A d\Delta}}{2b_A d}.$$
This is a model for a specified implementation. For a single query both scans can be linear, so no such crossover follows. For tensor-core batching, fit $T_j(B)=\alpha_j+\beta_j B$ locally for fused vs reference implementations. When the fused slope is smaller, the first candidate batch is the first positive integer strictly above $(\alpha_f-\alpha_r)/(\beta_r-\beta_f)$.

Sweep $d=32,64,128$, $N=128,\ldots,16384$ by doubling and $B=1,2,4,\ldots,64$. Freeze kernels, use 20 warmups and 100 synchronized timed repeats per cell. Include routing, copies, solve, precision recovery and verification. Report p50/p95, memory, residuals and tokens/s. Check predicted crossings on interleaved held-out lengths. Require two successive measured wins with valid residuals. Report no observed crossover otherwise. CPU Stage-1 supplies no hardware threshold.

### U-4 · LOCK × KEY across pillars

| Lock | Exact key and test |
|---|---|
| SiliQuant · compensate other coordinates after fixing quantization error $e_T$ | For $H_a=H+aI\succ0$, minimizing $e^\top H_a e$ with fixed block gives $e_T^\top[(H_a^{-1})_{TT}]^{-1}e_T$ by eliminating free coordinates. Compare direct constrained solves and a diagonal proxy. Kill the identity on one exact mismatch. The formula does not solve the discrete codebook search. |
| SiliSense · update an information matrix after one sensor row | With $P=A^{-1},t=Px,\rho=1+x^\top t$, $\det(A+xx^\top)=\rho\det A$ and $\mathrm{adj}(A+xx^\top)=\rho\,\mathrm{adj}(A)-\det(A)tt^\top$. Compare every prefix with refactorization, plus duplicated sensor IDs vs independent readings. Reject a mismatch. V2:133–150 checked related Woodbury energies across 43 prefixes to $1.14\cdot10^{-13}$. |
| Model Specializer · locate changed behavior in `inkling-2-mini-base` vs a specified post-trained checkpoint | Freeze matched token positions, duplicate IDs, signed swaps and congruent rewrites. Measure read drift, observed tripod distortion with the distance convention fixed and $\|\mathrm{skew}(W_Q^\top W_K)\|_F^2/\|W_Q^\top W_K\|_F^2$ for nonzero blocks. Compare intervention effects with rank-matched random patches. Kill a mechanistic explanation if removing the implicated branch leaves the paired effect intact. A skew norm alone cannot certify entailment. |
| Bayt al-Hikma · algebraic and algorithmic heritage | Limit the analogy to auditable operations. Adding the same term to both sides preserves a solution set. Euclidean remainder replacement preserves common divisors since $d\mid a,b\iff d\mid b,a-qb$. Verify each rewrite in integers. No historical attribution of modern operators or architecture follows. |

### U-5 · Moissanite-Labs strike · proposed PREREG-LPI-159-V2

**Primary intervention.** Give a frozen model a small adapter that can route an extracted operand pair, evidence ID or edge to a checked operator and write back the answer and witness. First test whether the gain survives replacing gold inputs with extracted ones. This is a design for a new decision. V1's failed gates stand. Freeze and hash the protocol, splits, checkpoint IDs, tokenizers, compute budgets and scoring code before generating fresh test outcomes.

| Stage | Independent arms and endpoints | Proposed decision |
|---|---|---|
| A · synthetic controls | Five fresh seeds 6–10. Use disjoint streams, 4,096 arithmetic pairs per seed per distribution, 1,024 memory episodes and 100 held-out DAGs per seed. Separate all exact teachers from learned arms. Match active parameters, inputs, training budgets and tuning budgets. | Require all teacher identities and witness checks. Freeze on validation only. Any failure blocks the affected branch. Report every seed, both micro and balanced metrics and all nulls. |
| A1 · data | Vary $r=1,4,16$, conditioning, ID semantics and noise. Test provenance-aware vs ordinary ridge, softmax and linear. Compare border rule vs flattened and explicitly pairwise controls with initialization ablations. | Require bounded MSE at 16 ≤$10^{-5}$, paired squared drift ≤$10^{-6}$, ≥3× lower MSE than both attention controls, AUROC ≥.90 and advantage ≥.15. Still publish raw ratios and V1 gates. Require conflict detection, with no automatic merge of independent observations. |
| A2 · numbers | Preserve 1–2,000 → 10,000–1,000,000. Stratify ties by cancellation, include same-depth opposite labels, separate pure depths from depth+log and ablate phase products, weights and logs. Compare bit, sinusoid, scalar, CRT and character arms. Retain gcd30/105 as diagnostics with prime 7 available. | Require ≥90% balanced accuracy on capped carry and mod36 product and ≥15 pp over the better generic learned control on each. Require chance on balanced identical-feature opposite-label pairs for the pure-depth control. Do not demand a valuation failure on gcd. |
| A3 · logic | Separate known-node tests from new DAGs with shuffled names and an edge-context encoder shared by all arms. Train distances ≤2, hold out 3–6. Include incomparable nodes and independent cycle-only, negation-only, both and neither cases. Compare symmetric, bilinear, potential-only, skew-only and full models with the same closure access. | Require ≥85% balanced at each depth and each contradiction task, ≥95% forward and reverse separately and ≥10 pp over both generic controls on depth and contradiction. Drop the skew contribution claim if potential-only ties. |
| B · tokenized H4, conditional on a new go decision | Freeze `inkling-2-mini-base` and a named post-trained counterpart. Pair 1,000 held-out semantic instances per family with unseen templates, digit splits, paraphrases, reordered reports and swapped graph endpoints. Include natural text distractors. Compare base, matched generic adapter, learned routing, shuffled witnesses and gold-parse oracle separately. | Score final generated answers and verified witnesses, parser recall and conditional operator accuracy. Never supply gold metadata to the end-to-end arm. Require a positive lower 95% paired confidence bound for gain over both base and generic adapter per family, held-out language perplexity ≤1.005× and end-to-end time ≤1.5×. Stop if a gain vanishes on text or either budget fails. |

Use the same five seeds for paired synthetic arms. Require mean gates and positive gain direction in at least four of five seeds where a learned gain is claimed. For B resample underlying instances with their paraphrases together, 10,000 paired bootstrap draws, with simultaneous bounds across the six primary family/control comparisons via Bonferroni. Report each checkpoint separately. Keep all failures and abstentions in the denominator. A gold-parse gain lost under learned extraction localizes the failure to the interface and cannot promote H4.

## Verification receipt

**Exact-Q.** Run from this directory with `python3` and the listed switches followed by `verify_lpi159_ultrametric_ceilings.py`. The oracle independently counts residue-cell maxima at caps 1–3 for 2,3,5,7, weighs the actual ternary box, enumerates complete parity periods and compares two exact ridge solves. The general proof is above. The script checks finite instances, without fitting or rounding learned weights.

| Switches | Exit | stderr bytes | Result |
|---|---:|---:|---|
| `-I -B` | 0 | 0 | PASS |
| `-I -O -B` | 0 | 0 | PASS |
| `-I -B -W error` | 0 | 0 | PASS |

AST bare asserts **0**. Script SHA-256 `9edfb3398d4eb7e204ee904f1110c93d43de12bbd1e556a97ffded404d1190a4`. Byte-identical stdout SHA-256 `185f787dcdb48692a328fc895ec2f021e32db81862e8db007e6c1f48aea63b4a`.

**Separate empirical audit.** CPU PyTorch in `~/.venvs/aletheia-gpu/bin/python3`, CUDA hidden, same three flag sets. Full numerical dictionaries for `2` and `1A_bounded` matched the frozen JSON before any intervention. The diagnostic runs, including the 105 substitution, produced identical stdout SHA-256 `3949e102f1f547209e2e036ee40e983bc26dde5774d757a10835fb5e4bf5ccfb`. V2 source SHA-256 `baf5c5fca389c4e3641721b3f6138e6dc00c2825c7067f7f4eccf7309e23a78e`. No update to the frozen probe or verdict.

<details>
<summary>Reproduce the exploratory audit from the experiment directory</summary>

The wrapper captures fitted models in memory. The final substitution keeps the existing JSON field name `gcd30` for the 105 head and prints it as `gcd105`. Run the following in a fresh process for each flag set.

```python
import runpy, json, torch
p=runpy.run_path("probe_lpi159_mediums_v2.py")
torch.use_deterministic_algorithms(True)
torch.set_num_threads(1)
torch.set_num_interop_threads(1)
models=[]
def capture(m,*args,**kw):
    p['fit'](m,*args,**kw)
    models.append(m.eval())
p["exp2"].__globals__["fit"]=capture
with open("STAGE1_V2_VERDICT.json") as f: frozen=json.load(f)["experiments"]
for task,call in [('2',p['exp2']),('1A_bounded',lambda:p['exp1a'](True))]:
    models.clear()
    if call()!=frozen[task]: raise ValueError(task)
    print(task,"all metrics matched")
    with torch.no_grad():
        for i,s in enumerate(p["SEEDS"]):
            if task=='2':
                a,z=p['numbers'](s,7,4096,10000,1000000)
                def pred(j):
                    return models[4*i+j](p['number_features'](a,list(p['NUMBER_MODELS'])[j]))
                y=pred(1)[:,:4].argmax(1)
                d=p['valuations'](a,3)
                non=d[:,0]!=d[:,1]
                mode=d.amin(1).clamp(max=3)
                b=pred(3)[:,40:].argmax(1)
                even=(a%2==0).all(1)
                print(s, "counts: total, val correct, mode correct on non/tie. total, predicted pos, true pos, TP on even/other")
                for h in [non,~non]:
                    print(int(h.sum()),int((y[h]==z[h,0]).sum()),int((mode[h]==z[h,0]).sum()))
                for h in [even,~even]:
                    print(int(h.sum()),int(b[h].sum()),int(z[h,2].sum()),int((b[h]*z[h,2]).sum()))
            else:
                m=models[3*i].double()
                k,v,q,y=[x.double() for x in p["field"](s,2,1024,True)]
                x=m.phi(k)
                g=x@x.mT
                w=torch.tensor([.05]+[.19]*5,dtype=torch.double)
                t=v@w
                lam=torch.nn.functional.softplus(m.log_lambda)
                print(s,'gain',float(m.gain),'lambda',float(lam))
                out=[]
                for r in (1,16):
                    d=torch.diag(torch.tensor([1/r]+[1.]*5,dtype=torch.double))
                    u=t-lam*((w@d)*torch.linalg.solve(g+lam*d,v.unsqueeze(-1)).squeeze(-1)).sum(1)
                    out.append(u)
                    print('r, unit-gain MSE, fitted MSE (ideal affine), fitted MSE (original inputs, double)',r,float(((u-t)**2).mean()),float(((m.gain*u-t)**2).mean()),float(((m(torch.cat([k,k[:,:1].expand(-1,r-1,-1)],1),torch.cat([v,v[:,:1].expand(-1,r-1)],1),q)-y)**2).mean()))
                print('squared output drift',float(((out[1]-out[0])*m.gain).square().mean()))
x=torch.log1p(torch.arange(10000,1000001,dtype=torch.double))
import math
print('unique scaled logs',int((x/math.log1p(2000)).float().unique().numel()))
def odd(*args):
    ab,y=p['numbers'](*args)
    y[:,2]=(torch.gcd(torch.gcd(*ab.T),torch.tensor(105))>1).long()
    return ab,y
p['exp2'].__globals__.update(numbers=odd,NUMBER_MODELS={'BinaryBitsMLP':(75,74)})
for s,row in p['exp2']()['seeds'].items():
    print('gcd105',s,row['ood_class_counts']['gcd30'],row['models']['BinaryBitsMLP']['ood']['gcd30'])
```

</details>
