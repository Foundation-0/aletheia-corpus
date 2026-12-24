# LPI-244 public-safe operator audit

**Status: PARTIAL.** Four executable probes completed; no product unlock is verified. Public-only RAG retrieval, the actual O1 operator, live model tests, and independent formal verification remain open.
**Verifier SHA-256:** `a521daf3cba17b2f7c9fa7021f575a5a1f79729d2158278050e53cef4ace8bab`.
**R4 execution parity:** PASS under `-I -B`, `-I -O -B`, `-I -B -W error`; all three JSON byte hashes `5a4a0ca27d1337edc9af51b20d03bb2a94522ef7a645de99b32b4fd835d2d39c`.
| Rank | Verdict | Action and decisive result |
|---|---|---|
| 1 | PARTIAL/REGIME_BOUNDED | Test prime-log RoPE on real held-out workloads: at L=4096 synthetic frequency coherence 0.015708 vs geometric 0.998618; actual-shaped pressure conditioning is not consistently better. |
| 2 | PARTIAL/REGIME_BOUNDED | Certify a scan contraction before using a finite error budget: rho=1/2, delta=1/100, K=6 gives 63/1600; rho=1 gives 3/25. |
| 3 | PARTIAL/REGIME_BOUNDED | Test normalized update order on real Layer 24-27 activations: toy anti-aligned cosine -0.8 gives difference 0.231305; no evidence yet of an O1 mechanism. |
| 4 | FALSIFIED/OBSTRUCTED | Do not replace the byte code with the complete equal-block E8 product for its packing margin: squared minimum chord 1/8 vs 3/2, at 64 vs 8 fixed bits. |
| 5 | FALSIFIED/OBSTRUCTED | Do not claim irrational frequencies have a positive infinite-horizon separation floor, or that asymptotic erasure eliminates fixed-grid finite-K error. |
| 6 | PARTIAL/REGIME_BOUNDED | A metric-free curvature or house substitution requires a proved operator-specific error bound; no such transfer has been established. |

## Scope, provenance, and interposition

This report uses only the six user-supplied Stage-A operators and local files under the four permitted project roots. The named upstream revision and its six operator formulations were supplied by the request; this audit did not inspect or independently certify that revision. No source theorem is promoted merely because it shares a word with a target. No private source path or private repository was accessed.

`python3 -I -B tools/portal_ingest_interpose.py --help` succeeded. The corresponding system-Python Caelis help failed at `transformers` import; the specified Aletheia Python ran its `--help` successfully. **Neither tool was run against the full database.** Source inspection shows that portal's FTS routine selects *all* titles, summaries and tags, and Caelis selects *all* node summaries. The database has not been established as public-only; neither tool's ordinary invocation provides a provenance filter that prevents those reads. Running them blindly would not establish the requested zero-private-content condition. Consequently there are **no real RAG hits in this report** and SOP-19 automated full-portfolio retrieval is incomplete. A separately curated, source-provenance-verified public database and a portal tool accepting that database are required; similarity ranks do not establish exact-operator transfer.

Local anchors: Tidepool [`pressure.hpp`]([REDACTED_SECRET:unix_home_path]/Projects/tidepool/src/pressure.hpp), [`codecs.hpp`]([REDACTED_SECRET:unix_home_path]/Projects/tidepool/src/codecs.hpp), [`model.hpp`]([REDACTED_SECRET:unix_home_path]/Projects/tidepool/src/model.hpp), [`quant.hpp`]([REDACTED_SECRET:unix_home_path]/Projects/tidepool/src/quant.hpp); cartography [`UNIFIED_OPERATOR_ATLAS.md`]([REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/UNIFIED_OPERATOR_ATLAS.md), [`CONVERGENCE_WEAVES.md`]([REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/CONVERGENCE_WEAVES.md), [`UNLOCK_FRONTIER.md`]([REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/UNLOCK_FRONTIER.md); [`PiDichotomy README`]([REDACTED_SECRET:unix_home_path]/Projects/continuum/packages/pi-packing-covering-dichotomy/README.md); [`HeritageExactOperators.lean`]([REDACTED_SECRET:unix_home_path]/Projects/bayt-al-hikma/heritage-exact-operators/HeritageExactOperators.lean). These are local workspace links, not independently checked publication or repository-visibility attestations.

## Reproduction and numerical conventions

[`verify_lpi244_cross_pollination.py`]([REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/verify_lpi244_cross_pollination.py) has no bare assert; [`lpi244_results.json`]([REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/lpi244_results.json) is the common output. Run each command with `CUDA_VISIBLE_DEVICES='' OPENBLAS_NUM_THREADS=1 [REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3` and respectively `-I -B`, `-I -O -B`, `-I -B -W error`, followed by the verifier path. RNG seed is 244. Exact results use integer or Fraction operations; trigonometric, condition, and MSE results are float64 experiments, with float16 W4 scale rounding. No independent implementation, Lean proof, source mutation audit, or statistical confidence interval is claimed.

## A. Phase frequencies and pressure: OP-3

**PARTIAL/REGIME_BOUNDED.** The supplied coordinate gives `pi * log_pi(p) = ln(p)` in the stated time units. This is a change of time scale; unscaled prime logs and standard RoPE do not have equal frequency ranges, so raw wins cannot be attributed exclusively to prime structure. Geometric frequencies are `10000^(-j/32)`, prime logs are ln(first 32 primes), golden frequencies are `2*pi*frac(j*(sqrt(5)-1)/2)` for j=1..32. Define frequency-column Gram `G_jk = (1/L) sum_{n=0}^{L-1} exp(i*n*(omega_k-omega_j))`. Coherence is maximum absolute off-diagonal; single floor is min absolute wrapped individual phase over all lags 1..L-1 and frequencies; joint floor is min across lags of RMS chord length over all 32 frequencies. Small single floor is a near-collision, even if no exact collision occurs.

| L | Family | Gram coherence | single phase floor (rad) | joint chord floor | pressure cond lambda 8 / 32 |
|---:|---|---:|---:|---:|---:|
| 64 | geometric | 0.999999662 | 0.000133352 | 0.260188 | 1.579575 / 3.131695 |
| 64 | prime | 0.942502 | 0.00452805 | 1.290633 | 1.630628 / 3.382990 |
| 64 | golden | 0.212293 | 0.00284694 | 0.901439 | 1.608630 / 3.234803 |
| 256 | geometric | 0.999994599 | 0.000092594 | 0.260188 | 1.607134 / 3.268400 |
| 256 | prime | 0.294027 | 0.00408170 | 1.238754 | 1.603298 / 3.236319 |
| 256 | golden | 0.0577162 | 0.00108743 | 0.227149 | 1.626901 / 3.342980 |
| 1024 | geometric | 0.999913578 | 0.000060289 | 0.260188 | 1.571031 / 3.128576 |
| 1024 | prime | 0.0700506 | 0.000132500 | 1.159504 | 1.618104 / 3.322761 |
| 1024 | golden | 0.00869715 | 0.000256708 | 0.0538174 | 1.625043 / 3.315497 |
| 4096 | geometric | 0.998618 | 0.000060289 | 0.260188 | 1.593239 / 3.209872 |
| 4096 | prime | 0.0157076 | 0.00000705895 | 1.083972 | 1.573854 / 3.160462 |
| 4096 | golden | 0.00203861 | 0.0000374532 | 0.0205602 | 1.608383 / 3.255314 |

Pressure uses 64 synthetic Gaussian vectors, `u_i = R(i) x_i/sqrt(1+||x_i||^2)` and `I + lambda*(sum_i u_i u_i^T)/64` with w_i=1, matching the code's form and both lambda values. For L>64 the same 64 sites are spread across the requested span. The geometric head uses the code's 16 frequencies `10000^(-j/16)`, whereas the 32-column Gram above describes a separate standard 64-dimensional Transformer. The code actually has two 32-dimensional heads and 64 table positions, not a 4096-site pressure solve. No grid-mode or real activations were tested.

**Obstruction:** rational independence does not provide a uniform positive collision floor: compactness of a finite torus gives arbitrarily close simultaneous returns for any finite set of real frequencies. Even this finite experiment has a prime single-frequency near-collision of 7.06e-6 at L=4096. Better frequency-column coherence does not imply better attention quality, pressure conditioning, or trained Transformer quality. For nonnegative w, the pressure matrix is SPD with minimum eigenvalue at least 1; any conditioning claim additionally depends on the data and weights.

**Kill gate:** compare matched angular range and learned/held-out activation distributions, positions and lambda; require consistent pressure condition or downstream loss/accuracy improvements over geometric and range-matched irrational nulls across seeds and lengths, plus performance and retraining cost. Do not claim v1.1 speedup or architecture unlock before this.

## B. E8, byte codec, W4: OP-5

**FALSIFIED/OBSTRUCTED** for a direct equal-block E8 product replacement of the byte code on minimum packing separation; **PARTIAL** for a rate-distortion experiment. Construct 240 E8 roots as 112 integer roots `(+-1,+-1,0^6)` and 128 even-parity half-integer roots, normalize to S7, and take 8 independent blocks of norm `1/sqrt(8)`. Exact integer enumeration yields S7 minimum squared chord 1 and product minimum squared chord 1/8; Euclidean nearest-neighbor packing radius is half the minimum chord, `sqrt(1/8)/2`. Tidepool enumerates 256 byte codewords: 4 entries of 1/2, maximum off-diagonal inner product 1/4, minimum squared chord 3/2, packing radius `sqrt(3/8)`. They encode different information: 240^8 states require 63.2551 ideal bits, or eight fixed 8-bit indices, while byte code has 256 states and 8 bits. Its decoder enumerates 256 four-entry scores. Naive E8 nearest decoding needs eight 240-way 8D inner-product searches (15,360 multiply terms before reductions); specialized lattice decoding is not measured.

For 256 seeded isotropic S63 samples, unoptimized equal-block E8 reconstruction MSE per coordinate = `0.0053579445`; W4 round-and-clamp with separate fp16 scale per group 32 yields `0.0001474267` at 4.5 bits/weight including scale. This is **not a matched-rate comparison** and W4 represents weights, not the same byte channel; no conclusion about optimal quantization, W4 task accuracy, or byte reconstruction can be made. The fixed block-energy codebook also has a constructive coverage weakness: a unit vector wholly in one block has maximum dot product at most `1/sqrt(8)` with any codeword, hence squared distance at least `2 - 1/sqrt(2)`. This is a lower bound on worst-case squared covering radius, not its exact value. No full 64D spherical covering comparison was performed.

The continuum README limits the dimension-eight classification to the specified root shells and rational-angle framework, with external classical bridges; it does not prove all 64D codebooks inferior or preclude other dimensions from having useful quantizers. Kill gate: matched total bits including norms and scale, byte round-trip/error correction, realistic activation and weight distributions, exact packing and covering certification, and measured decoder latency. Reject byte substitution if it loses the existing exact margin or round-trip guarantee.

## C. Merge order and opposition: OP-6

**PARTIAL/REGIME_BOUNDED.** The supplied description does not give the binary operation `.+`, its variance state, or signed-weight formula. Its commutator, associator, and non-cancellation cannot be inferred. As an explicitly different proxy, define `N(x)=x/||x||` and `x star y = N(x+y)` when nonzero. It is commutative where defined, and its exact associator is

`N(N(u+v)+w) - N(u+N(v+w))`.

For `u=(1,0), v=(0,1), w=(-1,0)`, its norm is `sqrt(2-sqrt(2)) = 0.7653668647`. For sequential normalized residual updates `N(N(u+q)+z)` vs `N(N(u+z)+q)`, use `u=(1,0), q=(-0.8,0.6), z=(0,1)`: cosine `u.q=-0.8` and difference `0.231305039`. The corresponding Euclidean updates are equal by addition. The counterexample `q=-u` makes the first normalization undefined; other collinear examples can yield zero order difference, so cosine below -0.5 does not imply a universal Omega(1) difference. The magnitude is an example, not an asymptotic lower bound.

Tidepool actually uses a projected tangent increment and normalization, not this binary merge; standard Transformer residuals are generally additive and layer normalization does not justify replacing them with the proxy. The proxy provides neither a non-cancellation witness for the undefined O1 operation nor an explanation of LoRA, SLERP, TIES, DARE, MoE, or the observed value brake. Kill gate: obtain the actual O1 state and signed law, then compare its exact associator with recorded activations, true layer operations, order-swapped interventions, and matched Euclidean/normalization controls.

## D. Finite perturbation, contraction, and gauge: OP-2 / OP-4

**PARTIAL/REGIME_BOUNDED.** Given an independently established bound `e_(k+1) <= rho*e_k + 2*delta`, `e_0=0`, and `0 <= rho < 1`, the error is at most `2*delta*(1-rho^K)/(1-rho)`, bounded by `2*delta/(1-rho)`. At `rho=1` the bound is `2*K*delta`; for `rho>1` it grows geometrically. These are upper bounds, not a theorem that every error trajectory diverges: zero or cancelling perturbations remain bounded even if rho >= 1. Fraction witnesses with worst-case same-sign perturbations at delta=1/100 and K=6 give `63/1600` for rho=1/2, `3/25` for rho=1, `133/320` for rho=3/2. The factorial limit only erases slack if delta actually tends to zero with scale; W4's fixed fp16 group scale does not automatically do so.

The real scan includes `8*z`, nonlinear control, pressure, tangent projection, observed-site resets and normalization. No global rho<1, uniform minimum pre-normalization norm, or 2*delta bound for this full nonlinear map has been established. Quantization acts on weights, and its propagated state error needs an explicit operator-to-state Lipschitz conversion. The sensitivity of N(x) grows as x approaches zero. Measure or certify these quantities first, including coupled scan state and saturation; terminate the proposed guarantee if the certified bound is >=1 or the pre-normalization norm can vanish.

The gauge equivalence in OP-4 concerns uniform positive scaling of all terms under its stated axioms. A normalized direction and cosine are invariant to positive scaling of the complete vector; a raw norm is not. An attention/MLP norm ratio is invariant only under *common* scaling, not independent scaling. RMSNorm with epsilon, affine gain, residual addition, and W4 rounding/clipping are not automatically invariant. `I+lambda*S` is preserved by `u -> c*u` only with `lambda -> lambda/c^2`; scaling u alone is not gauge. For PC-WSC `H+aI`, common scaling of both H and a scales the matrix and leaves its condition number unchanged, but fixed a changes the regularization regime. This is algebra, not a measured attribution to a particular layer.

## OP-1 and seven target pillars

1. **Tidepool:** Gram pressure is an actual weighted sum of outer products and Cholesky solves, not merely a scalar curvature. A toy max-entry house cannot determine conditioning: diagonal matrices diag(1,epsilon) and I both have max entry 1 while their unshifted condition numbers are 1/epsilon and 1. This example is not a claim about the upstream `boxDeg` definition. A safe substitution needs a proved bound for the *defined* house on the specific weighted PSD matrix and output error, including lambda and finite precision. The identity shift is already an eigenvalue floor under nonnegative weights.
2. **Interpretability / architecture:** OP-4 yields the common-scale null above; OP-6 gives an order-sensitive toy to motivate intervention. Neither identifies Layer 24-27 mechanism or establishes Platonic structure. Collect exact activations and interventions; compare to unnormalized additive residuals.
3. **Quant / Weft / SiliQuant:** The transferable object is the finite perturbation recurrence, conditional on an explicit W4-to-state bound. PC-WSC has a testable `(H,a)->(cH,ca)` algebraic symmetry; mixed precision and fp16 scales break exact output equivalence. No new Hessian-free PC-WSC method follows from OP-1.
4. **HoloSphere / HoloEmit / SiliKernels:** Orthogonal rotations can preserve norms while changing weighted Gram entries across positions; FWHT and AVX implementation similarity alone is not an operator isomorphism. Benchmark actual transforms and solve cost; no S126/S164 performance claim is inferred.
5. **Math / continuum:** Root-shell classification and the conditional Leech decoupling have the precise boundaries in the local README. No consequence for arbitrary S63 optimum follows. Faddeev-LeVerrier or Cayley transfer needs a stated matching polynomial/operator and non-singularity hypotheses; none established here.
6. **Bayt al-Hikma:** `kashi_cubic_banach_contraction` and `kashi_sin1_contraction_factor_625` establish a genuinely parallel *conditional contraction inequality* in the historical package, not contraction of the Tidepool scan. The paper's rationalized chord identity is a distinct cancellation-control operator; no claim that it improves RoPE is supported. SOP-16 textual provenance beyond the cited package was not independently audited.
7. **OptiFab / verification:** The same explicit perturbation recurrence can be applied to any independently certified contractive iteration. This does not establish that an OptiFab system is contractive. Aletheia next steps are exact rational recurrence and gauge proofs plus negative controls, not a claim that this script has passed Lean or full T1-T4 product gates.

## U-1 through U-5 and T1 through T4

- **U-1 composition:** Conditional scan Lipschitz certificate plus bounded perturbations gives a finite-horizon error budget. The missing connection is the real scan's verified rho and per-step error.
- **U-2 parameter-free generalization:** The recurrence proof is general in K, rho, delta; it does not generalize a fitted numerical rho to all inputs.
- **U-3 crossover:** For 0<rho<1, ratio of finite bound to its infinite limit is `1-rho^K`; the horizon for fraction `1-epsilon` is the smallest K with `rho^K <= epsilon`. No performance break-even is measured.
- **U-4 dual lock/key:** Lock is finite-rounding accumulation; key is a certified contraction and perturbation bound. They must hold for the same state space and norm.
- **U-5 recursive expansion:** Heritage rational contraction -> general recurrence -> candidate Tidepool state-error budget is a conditional chain, not a verified three-pillar product unlock.

**T1 prototype/capacity:** Toy cases, finite sample, unmatched rates and synthetic heads limit all performance claims; code defects versus intrinsic walls remain separable only after actual workloads. **T2 representation:** normalized and Euclidean order controls separate a proxy's normalization effect; scale changes need matched parameters. **T3 dual/inversion:** the E8 product's smaller separation gives an exact packing counterexample for that specific full codebook, while the finite perturbation bound exposes the contraction threshold. **T4 bedrock:** the byte-vs-product minimum-distance statement is exact under those codebook definitions; it does not rule out a selected E8 subcode or a different rate. Torus recurrence rules out uniform infinite-horizon phase separation for finite frequencies. No universal no-go for metric-free curvature or a performance theorem is certified. All other boundaries remain open and should not be mislabeled as fundamental impossibilities.

## Next falsifiable work

1. Create a public-provenance-filtered RAG database and make both tools consume it without loading other records; record safe hit IDs and prove the actual operator maps.
2. Capture real Tidepool head vectors and bounded weights, then rerun frequency tests with matched angular range, real context topology, grid mode, performance and task-quality controls.
3. Bound the full scan Jacobian and quantization-induced state error on a specified input domain; reject a contraction-based claim when its hypotheses do not hold.
4. Obtain a public mathematical definition of O1 and derive its associator, commutator and cancellation behavior; compare with actual attention/MLP interventions.
5. Benchmark E8 variants against byte and W4 on separately defined matched-rate tasks, with rounding, decoder time and exact reliability included. Do not treat the present incomparable MSEs as a product comparison.
