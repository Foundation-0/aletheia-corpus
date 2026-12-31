# Memory crossovers and a falsifiable route from text to typed paths

Astra-architect · arch-engram-omem-analog · 2026-12-31 · CPU synthetic evidence

**Decision.** Resolve the start once, then follow ordered edges on exact IDs. Use a verified literal when available and a calibrated nearest prototype on misses. This is one candidate for a mixed workload, with explicit removal tests below. On the independent 504-query construction it returns 336 correct, zero wrong and 168 abstentions. A simpler affine decoder ties the distance computation. There is no evidence here for a separate latent cache, a benefit from orthogonal rotation alone, or a hardware speedup.

## Scope and evidence

I read the [T0 dossier](../portals_dec31_river_ski_eshkol/PORTAL_T0_DOSSIER.md), especially §§3, 6 and 7, the local River reference and [Flash's extraction](BARE_OPERATOR_EXTRACTION_M1_M5.md). The following distinctions determine what can be proved.

| Role | Evidence | Model used here |
|---|---|---|
| M1 | [River reference](../portals_dec31_river_ski_eshkol/raw_t0/hf_river_modeling_river1.py) lines 132–240 and 601–653 use compressed, document-aware grams of orders 2–4. Each order reuses a rolling multiplicative XOR across eight modular partitions. Learned rows feed a gated residual. | An indexed full-tag dictionary returning IDs is an extension. Independence applies only to the stated random-hash experiment. |
| M2 | [Olverian snapshot](../portals_dec31_river_ski_eshkol/raw_t0/olverian_research.txt) describes portable compiled memories consulted by layers. The rank and decoder are undisclosed. | Rank-constrained linear storage, plus explicitly specified decision rules. No inference about native file internals. |
| M3 | The guide summarized in Flash §4 describes normalized, gated features and a fixed orthonormal map. | Unit prototypes after salience extraction. A square orthogonal map or a column isometry preserves the Gram matrix. A row-orthonormal projection from a larger input can discard signal. |
| M4 | The [ledger](../codex_ultra_blitz_dec29/kernels103_graph_intelligence/stage1_harness/graph_ledger.py) has 32 slots, replacement, deletion, eviction and 1–4 step reads. | Partial functions with ambiguity rejection, empty paths and lengths through eight. The parser and learned writes are outside the proof. |
| M5 | The [River numerics](../portals_dec31_river_ski_eshkol/raw_t0/hf_river_numerics_river1.py) lines 213–336 specify block scaling. The [crossbar text](../portals_dec31_river_ski_eshkol/raw_t0/riyabisht_neuromorphic_full.txt) describes current summation and differential conductance. | A read channel that can affect several mechanisms. No device variances are supplied. Applying FP4 to retrieval is a stress test. |

I use **LPI-440** as the brief's observer-noise label. The nearby [LPI-440 harvest](../portal_lpi440_arxiv_soviet_wetch/PORTAL_LPI440_HARVEST.md) supplies no crossbar calibration used here. The [LPI-411 observer study](../lpi411_observer_medium_deconvolution/ASTRA_LPI411_INFERENCE_MAPPING.md) motivates paired measurements and controls. No model weights, field accuracy or chip measurements enter these proofs.

## 1 · Capacity laws

**M1.** Throw N distinct tags independently into B equiprobable buckets. A specified tag is alone with probability s=(1−1/B)^(N−1), since the other N−1 tags must miss. All buckets are collision-free with probability (B)_N/B^N, zero for N>B. Summing pair indicators gives N(N−1)/(2B) expected colliding pairs. If one complete tagged record survives per occupied bucket, uniform-key hit probability is B[1−(1−1/B)^N]/N by linearity over nonempty buckets. A singleton-only policy gives s. With h independent tables accepting any singleton it gives 1−(1−s)^h. Shared addresses can instead give exactly s.

For a literal arrival fraction ℓ independent of placement, multiply the relevant conditional hit probability by ℓ. Include the full tag and reject conflicting bindings. With complete collision chains and unique tags the hit rate becomes ℓ and a full scan of the correct bucket costs 1+(N−1)/B expected tag comparisons on hits. Each of these results concerns a different retention policy. No birthday approximation is needed.

**M2.** For N orthonormal targets Q and a rank-at-most-r linear map A, the minimum of ‖Q−AQ‖²_F/N is (N−r)₊/N. Project onto the range of A with P. The two orthogonal errors are (I−P)Q and (P−A)Q. The first has squared norm N−tr(PQQᵀ) ≥ N−r. Projection onto the first min(r,N) targets attains the floor. Additive centered input noise with covariance C adds tr(ACAᵀ) to mean squared error for fixed A. Even a rank-two Gram matrix of distinct circle points has strict diagonal top-1 at arbitrary finite N. Exact identity reconstruction and ID decoding therefore require different metrics.

**M3.** Write U for the d by N matrix of unit columns, G=UᵀU and S=UUᵀ. For N>1 let I be the mean squared off-diagonal entry and μ the largest absolute off-diagonal entry. Expanding the square gives the exact slack in the [Welch frame bound](https://arxiv.org/abs/1801.04548).

    N(N−1) I = tr(S²)−N = N²/d−N + ‖S−(N/d)Id‖²_F
    μ² ≥ I ≥ (N−d)₊/[d(N−1)].

For N≥d the mean floor is attained precisely by unit norm tight frames. Attaining the same maximum requires equal off-diagonal magnitudes as well. Such frames need not exist at every size. For N≤d orthogonal columns attain zero. A normalized simplex at d=N−1 attains both equalities.

For independent centered unit-variance payloads z, reconstruction Gz gives mean interference power (N−1)I, since cross terms vanish. With independent centered output error power v per coordinate, mean unit-signal SNR is 1/[(N−1)I+v]. For a tight overloaded frame a target ratio T>0 is attained iff N≤d(1+1/T−v), with the domain N≥d. In the underloaded orthogonal case require v≤1/T. The overloaded condition is necessary for arbitrary frames and can fail to suffice when slack is positive. A zero denominator denotes a noiseless read.

| N at d=256 | Floor on I | Mean interference floor |
|---:|---:|---:|
| 64 | 0 | 0 |
| 256 | 0 | 0 |
| 1,024 | 1/341 | 3 |
| 4,096 | 1/273 | 15 |
| 16,384 | 21/5461 | 63 |

**Counterexample.** Two copies of each of e₁,e₂ and the signed set ±e₁,±e₂ have equal tight-frame power. The first ties every clean query. The second resolves every one. For fixed distinct keys the exact Euclidean open robustness radius is half their minimum separation, by the triangle inequality and a midpoint tie. Under a positive definite metric the same proof applies in transformed coordinates. A lower bound on μ cannot certify a measured margin.

## 2 · A shared task with exact switches

Compare expected utility U=P(correct)−P(wrong), abstention worth zero. The following family fixes observations and loss across readers. It makes a crossover calculable without comparing a collision probability to a reconstruction error.

Take N≥2, uniformly distributed i, j uniform among other indices, and keys uᵢ=(a eᵢ,b eᵢ) in 2N dimensions with a,b>0 and a²+b²=1. Query q is uᵢ with probability 1−p and uᵢ+(0,t eⱼ) otherwise, t≥0. A literal channel independently provides a validated ID with probability H from §1. Every reader gets the same input.

* Literal-only M1 scores H. A particular M2 projects onto the first r≤N coordinates, takes the nonzero maximum and abstains on zero. It scores r/N. This is a decoder choice. An unrestricted rank-r classifier need not obey that bound.
* M3 uses squared distance with precision diag(Id,λ Id), λ>0. On a damaged query the rival j's distance minus the target's is 2(a²+λb²−λbt). All other rivals have gap 2(a²+λb²). Put t*=(a²+λb²)/(λb). Damaged utility D is +1 below t*, 0 at equality and −1 above it. Thus U₃=1−p(1−D). Against L=max(H,r/N) and D<1, M3 wins iff p<(1−L)/(1−D), ties at equality. For D=1 it wins iff L<1.
* On independent literal hits the combined utility is H+(1−H)U₃. More generally on the hit set of mass H with stale fraction f, the exact gain over always resolving is H[1−2f−U(resolver | hit)] for distinct endpoints and no rejections on hits. Disable bypass when this gain is negative. At equality compare costs.
* M4 composes resolved IDs. For injective paths with independent per-hop erasure probability 1−γ and no wrong edge, every front-end utility is multiplied by γ^k. With shared dependence use the product of conditional survivals given each prefix and source outcome. Complete-path success with initial accuracy A>0 is Aγ^k versus A pᵣ^k for k independent re-resolutions with success pᵣ. For k>0 the switch is γ=pᵣ. Endpoint corrections require separate treatment in §4.

For N=3, B=4, ℓ=1, singleton-only H=9/16, r=2, a=3/5, b=4/5, p=1/5, t=2, the raw λ=1 threshold is 5/4. Utilities are 9/16, 2/3 and 3/5. Changing B to 8 lets M1 win at 49/64. Changing λ to 1/4 moves t* to 13/5 and M3 wins at 1. This is a controlled switch across all three readers. The nuisance distribution here is constructed, so λ is a tested weight, without a claim of optimal covariance estimation.

## 3 · LPI-440 observer noise and sharp SQNR thresholds

**Ranking certificate.** Use squared distances as costs. Let y be the clean cost vector with unique minimum i and runner-up gap g>0. Add error e. The exact realized condition is eᵢ−eⱼ < yⱼ−yᵢ for every rival j. For a box |eⱼ|≤b the guarantee for every admissible error is **g>2b**. Opposite signs at the two leaders force a tie at equality. The same statement holds in reverse for certifying an observed winner against all consistent clean scores. It certifies agreement with an ideal scorer, which can itself choose the wrong fact.

For a Euclidean error budget ‖e‖²≤E, maximizing that difference gives √(2E) by Cauchy–Schwarz with equality by allocating opposite errors of size √(E/2) to the two leaders. The sharp robust condition is E<g²/2. For reference energy S=‖y‖²>0 and SQNR=S/E this is **SQNR>2S/g²**. This threshold is necessary and sufficient for the entire ball. A realized larger error in a common direction can be harmless. Consistently define the score origin when comparing ratios. A centered signal and centered errors can also be used since common shifts cancel. An expectation of noise power alone cannot certify individual reads.

**Exact block calculation.** The [NVIDIA format description](https://developer.nvidia.com/blog/?p=102000) and local River implementation give E2M1 nonnegative levels 0, 1/2, 1, 3/2, 2, 3, 4, 6 with sign, saturating nearest-even, sixteen elements per E4M3 scale. In the rational analog of the River finite-input recipe take G=max(tensor or row peak / 2688, 2⁻¹²⁶). For block peak M, try m=6 and optionally 4.

    sₘ = G · round_E4M3(M/(mG))
    Qₘ(x) = sₘ · round_E2M1(x/sₘ)       (zero for sₘ=0)
    Dₘ = Σ (x−Qₘ(x))².

Select 4 only if D₄<D₆. Sum selected D over blocks for operand SQNR Σx²/ΣD. The script computes the grids and the two choices, including ties, saturation and a vanishing block. These rational operations omit FP32 intermediate rounding. For actual dot error with both operands quantized use δxᵀw+xᵀδw+δxᵀδw. Even the mixed term is nonzero in the witness. Apply the ranking threshold to **output** errors after any bias, distance conversion and further rounding. Low operand MSE by itself cannot establish a winner.

**A closed-form channel crossover.** Fix a common scale s>0 externally. Assume independent weights uniform on [−6s,6s], an exact fixed nonzero input x and no clipping. On a positive interval between adjacent levels separated by h the integral of squared nearest error is 2∫₀^(h/2) t² dt=h³/12. Symmetry centers the error. Averaging gives

    V₄ = s² [4(1/2)³ + 2·1³ + 2³]/72 = 7s²/48
    E[(wᵀx)²] = 12s² ‖x‖²,    E[(δwᵀx)²] = V₄ ‖x‖²
    SQNR₄ = 576/7.

This is a ratio of expectations under a fixed-scale law. Estimating the scale from the same block changes the law. For a unity-gain differential crossbar, let the two centered branch errors per coordinate have variance v each and covariance c. A shared additive component cancels exactly. Independent coordinates and independent output error of variance ν give analog error power 2(v−c)‖x‖²+ν. Thus analog beats that digital reference in output mean square exactly when

    2(v−c) + ν/‖x‖² < 7s²/48.

Equality is the crossover. For an actual finite input replace the right side by its measured digital squared output error divided by ‖x‖², using comparable averaging. If quantization and analog errors occur in series, add their powers and twice their cross moment. With correlated device coordinates the exact variance is xᵀCov(δ⁺−δ⁻)x+ν under independent output error. Gain imbalance, clipping, input converter error or correlated output noise require their own terms. No universal number in bits or decibels follows from the dossier.

**Whitening.** With positive definite covariance C and mean difference d, (wᵀd)²/(wᵀCw)≤dᵀC⁻¹d by applying Cauchy–Schwarz to C^(1/2)w and C^(−1/2)d. Equality for nonzero d requires w proportional to C⁻¹d. This optimizes a pairwise linear signal-to-noise ratio. Under equal priors and shared Gaussian covariance the minimum Mahalanobis distance also maximizes likelihood by expanding the exponent. For arbitrary errors this ranking can lose. On keys e₀,e₁,e₂, q=(3/4,5/8,0) with target 0, Euclidean wins while the §5 precision selects 1. Scalar whitening preserves rankings and only changes gap units. Quantization maps 7/8 and 9/8 to 1 on the unit grid, so the original ordering cannot be reconstructed from those codes.

## 4 · Exact multi-hop drift and its limits

Apply words from left to right. With swaps A=(0 1), B=(1 2), AB sends (0,1,2) to (2,0,1) and BA to (1,2,0). Rightmost-first matrix notation reverses the written product. Following exact typed functions on an ID gives the intended prefix by induction whenever the start, relations and all edges are correct. A wrong start stays wrong under permutations. Missing and ambiguous edges cause rejection. For a fixed graph and query distribution the exact coverage is the probability that **all required keys** are present. With E required distinct records, storage for E suffices and fewer cannot store a general explicit E-record ledger without compression. Reusing one edge k times does not make its retention probability a kth power.

For vector propagation let Pₜ be the intended linear step, Δₜ=PₜΔₜ₋₁+εₜ the error recurrence and T(k,t)=Pₖ…Pₜ₊₁ with T(k,k)=Id. Substitution gives

    Δₖ = T(k,0)Δ₀ + Σₜ T(k,t) εₜ.

The transported sum, including the initial term, must vanish for exact uncorrected cancellation. With calibrated offsets hₜ and εₜ=hₜ−Pₜhₜ₋₁ the sum telescopes to hₖ−T(k,0)h₀. Initializing Δ₀=h₀ and subtracting hₖ gives exact recovery even for noncommuting steps. This requires known offsets. The recurrence itself can always define offsets after the fact, which gives no predictive correction. The digital route removes per-hop vector error sources. Coherent errors along the all-ones direction add linearly under permutations. Conversely, noiseless permutation matrices acting on one-hot vectors are exact too.

For independent binary flips of probability p at each step, the sign of parity has expectation (1−2p)^k, so exact endpoint success is [1+(1−2p)^k]/2 against all-prefix success (1−p)^k. Paths can rejoin. This is why the survival formula in §2 explicitly scores uninterrupted success.

## 5 · SOP-22b implementation and attempt to break it

The board preregistration is message 4. Messages 6–12 fixed the sign-noise example, resolved the order convention and exposed a stale-tag failure. The following procedure includes the resulting restriction on literals.

1. At build time compare unique full-tag bindings to an independent trusted source for the same immutable snapshot. Quarantine mismatches. Without that source, disable the shortcut for untrusted tags. On a validated literal hit use its ID. On a miss pass the query vector to the resolver. A quarantined binding abstains.
2. Precompute a positive diagonal precision w from calibrated error variances and store unit prototypes uᵢ. Score each candidate once by 2qᵀdiag(w)uᵢ−uᵢᵀdiag(w)uᵢ. This drops the common q term without changing distance gaps. Reject a top gap ≤2b for per-score error bound b. The panel uses b=0, a tie test. An open-set detector would need independent calibration.
3. With the accepted ID follow each typed edge once. Reject missing or ambiguous edges. Output the final ID. There is no graph lookup of a candidate's own binding as evidence of truth, and no second semantic read.

With N prototypes of dimension d, E edges and T tags, storage is O(Nd+E+T+d) words plus tag bytes, omitting build evidence. A scan on a miss costs O(Nd) and the walk costs k indexed reads. With validated hit fraction H and no quarantine, expected semantic reads are 1−H. Hash indexing improves expected tag probes only while buckets remain short, with worst case T. A linear tag scan is an equally informative control. These are operation counts, without latency or memory-budget equivalence across baselines.

### Independent exhaustive test

Use 3 unit basis keys, literal tags aa, bb, cc, two hash buckets indexed by first character parity, and seven paths consisting of the empty path, A, B, AB, BA, ABAB, ABABABAB. For every starting ID i and each of eight independent sign triples, supply three observations.

* A valid literal has the misleading vector indexed by (i+1) mod 3.
* An alias lacks a tag and receives eᵢ plus independent signs times (2,1/4,1/4).
* An ambiguous input lacks a tag and receives (1/2,1/2,1/2).

This gives 3×7×8×3=504 equally weighted traces, including repeated literals and ambiguous cases. Precision (1/4,16,16) comes from the known alias law. This is a designed finite distribution, without a fitted generalization claim. Each trace is identical across arms. H denotes the validated tag function, V the prototype resolver, W the anisotropic weighting and G the graph. No graph means return the predicted start, even on nonempty paths. No start means abstain. Utility below is the **sum** of correct minus wrong over the panel. The verifier runs all 16 subsets.

| Arm | Correct | Wrong | Abstain | Utility | Semantic reads |
|---|---:|---:|---:|---:|---:|
| HVWG | 336 | 0 | 168 | 336 | 336 |
| VWG, drop H | 168 | 168 | 168 | 0 | 504 |
| HG, drop V | 168 | 0 | 336 | 168 | 0 |
| HVG, drop W | 252 | 70 | 182 | 182 | 336 |
| HVW, drop G | 80 | 256 | 168 | −176 | 336 |
| H alone | 40 | 128 | 336 | −88 | 0 |
| Affine two-contrast reader alone with W | 104 | 232 | 168 | −128 | 504 |
| V alone | 109 | 213 | 182 | −104 | 504 |
| G alone without IDs | 0 | 0 | 504 | 0 | 0 |
| Exact named starts plus graph | 168 | 0 | 336 | 168 | 0 |
| Replace V by weighted affine contrasts in full route | 336 | 0 | 168 | 336 | 336 |

The named-start control lets G parse the canonical literals by exact scan. This avoids relying on the ID-free graph's trivial failure. In a no-graph arm, abstaining on every nonempty word instead of returning the start could score at most 72 from empty words. A graph with oracle starts would score 504 and has extra information.

### Matched controls and removal decisions

Each randomization below keeps the same path lengths, observations up to the specified intervention, and 336 semantic reads. The permutation means are exact averages over all six permutations including identity. Each nonidentity permutation strictly lowers utility. Tag corruption measures a bypass that trusts the corrupted records, before independent validation.

| Intervention | Correct | Wrong | Abstain | Utility |
|---|---:|---:|---:|---:|
| Permute tag bindings | 224 | 112 | 168 | 112 |
| Permute prototype assignments | 224 | 112 | 168 | 112 |
| Permute query coordinates | 252 | 84 | 168 | 168 |
| Swap relation labels | 48 | 288 | 168 | −240 |
| Reverse precision | 252 | 84 | 168 | 168 |
| One stale unique binding | 280 | 56 | 168 | 224 |
| One stale binding, independently quarantined | 280 | 0 | 224 | 280 |

* **Kill unconditional tag trust.** [Flash-arch's adversarial replay](SEQ8_ADVERSARIAL_RECEIPT.md) tried all 27 mappings. With m intact records, correct=168+56m, wrong=56(3−m), abstain=168. A trusted reference converts those wrong answers to abstentions. Corrupting both records identically defeats the check. For identical observed tag aa and vector e₁, one world can have true start 0 and another 1. Each word maps those IDs to different endpoints. Answering either earns net zero across the pair, as does abstaining. Randomization cannot improve a convex combination of these payoffs. No scan of the same data repairs this.
* **Keep exact tags only where useful.** A complete uniqueness scan ties the index on answers. There are 280 versus 504 full-tag comparisons on the literal subset because bucket sizes are 2,1,2. This excludes hashing, build and validation costs. Drop the index if those exceed the saved comparisons. Drop the entire tag function on an alias-only workload.
* **Keep calibrated weighting only on demonstrated anisotropy.** Reversing the precision or setting it to identity reduces utility on aliases. Isotropic scaling ties the unweighted reader. Remove it. The unit near twin (99/101,20/101) has clean squared gap 4/101 against (1,0). A bound b=2/101 forces rejection, while b=1/101 passes. Exact duplicates tie. A query equal to a wrong twin can pass confidently.
* **Kill redundant computation.** On basis keys the scores are 2wᵢqᵢ−wᵢ. Subtract the last score and store just two contrasts. This is an equivalent affine implementation on three IDs, with no reason to stack another latent reader or a fixed square isometry. The rank-two contrast implementation cannot be generalized to arbitrary N without checking the span of the differences. No separate whitening pass is needed because precision folds into the stored coefficients.
* **Keep the typed walk for real composition.** A lookup of a candidate's own record is circular. For empty paths return the accepted ID immediately. Order matters on this fixture and a deterministic transition table suffices. The evidence supports these functions on this distribution, without showing that a unique physical implementation is necessary.

## 6 · Reproduction and falsification checks

The [main verifier](verify_arch_crossover_laws.py) is standalone. It uses integers and rational fractions with no numerical library, benchmark import, float literals or optimization-dependent assertions. It verifies finite witnesses, boundaries and matched comparisons. The arguments above address arbitrary sizes within their hypotheses.

~~~sh
export CUDA_VISIBLE_DEVICES="" PYCACHE=0 PYTHONDONTWRITEBYTECODE=1
python3 -I -B verify_arch_crossover_laws.py
python3 -I -O -B verify_arch_crossover_laws.py
python3 -I -B -W error verify_arch_crossover_laws.py
~~~

All three runs returned **3,792 exact checks**, identical [output](ARCH_CROSSOVER_VERIFIED.txt), empty stderr and no local bytecode cache. Before adding the peer recount, the optimized run caught nine individually injected in-memory changes to the singleton probability, rank error, frame defect, strict boundary, rounding parity, differential sign, order of traversal, quarantine and weighting. No mutations remain in the file. Flash-arch's earlier 3,207-check replay used the pinned snapshot before the added corruption and channel checks.

| File | SHA-256 |
|---|---|
| Main verifier | `02af4065af47f449628b8299ce41298778b34ed4aaee7771bf0860b85ce912be` |
| Main stdout | `2f99b818cc61047313e4c972590218de1ab9a0ec04ba86f55e18f00b613ecf1a` |

The coordinator's [SOP-25 × SOP-27 follow-up](SOP27_WHY_PEEL_ARCH_ENGRAM_OMEM.md) adds 5,065 checks in each mode. [Flash-arch's independent supplement](FLASH_ARCH_SOP27_INDEPENDENT_EVIDENCE.md) reproduces the conclusions. In particular, two affine contrasts suffice for three IDs, while four basis keys require rank three to preserve every gap.

## 7 · Independent benchmark and final decision

Flash-bench reported [the direct test](seq4_direct_results.txt) and [broader stress runs](bench_results.txt) in board messages 17–19. The [direct implementation](seq4_direct_test.py) supplies a tag on every query. The 720 trials per world comprise three starts, all 30 nonempty words through length four and all eight sign patterns. This distribution deliberately differs from the mixed panel.

| Direct arm, fixed endpoint truth | Intact tags, correct/wrong/abstain | Stale cycle, correct/wrong/abstain |
|---|---|---|
| Always take unique tag, with or without resolver | 720/0/0 | 0/720/0 |
| Resolver only, calibrated, b=0 | 720/0/0 | 720/0/0 |
| Resolver only, unweighted | 360/300/60 | 360/300/60 |
| Resolver only, reversed precision | 360/360/0 | 360/360/0 |
| Resolver only, calibrated, b=19 | 0/0/720 | 0/0/720 |
| Return tag without graph, corrected | 272/448/0 | 224/496/0 |

The peer's no-graph arm changes its expected answer to the start. I rescored it against the endpoint, independently checking the result by counting paths with the sum of the two transition matrices. No other row uses this changed target. A worst-case bound of 19 on each squared distance loses all coverage. The actual squared noise norm in the calibrated metric is 3 and the minimum squared separation is 65/4 > 4·3. The geometric certificate therefore covers every alias. Independent score boxes throw away the shared structure of the errors.

In the broader [benchmark](bench_memory_substrates.py), S3 reports 32/32 order-sensitive queries for the graph and for the resolved walk. At eight hops soft M3 got half the starts right versus all for exact typed traversal. S4 uses a different single-hop design with a differential readout. Its analog arm scored 15/0/1 against 2/3/11 without correction and 0/15/1 with shuffled bindings. Drop the circular graph check on that workload. Removing the tag lookup tied the answer counts. Timing changed direction across runs, so no latency win is established. S2 scalar rescaling and per-tensor FP4 are controls, with no inference about anisotropic calibration or complete block-scaled hardware. These seeded counts do not establish a rank scaling law.

**Final cut.** On the peer's two-world test, keep only calibrated resolution and ordered traversal. On the mixed workload retain the independently validated literal shortcut for damaged literal vectors. Remove any unconditional tag bypass, redundant latent stage, isotropic rescaling and graph self-check. This is a workload-dependent selection from one route. There is no universal winning four-stage stack.
