# VERDICT: TRACK_B_STAGE1_COMPLETE
S0: CONFIRMED_INSTABILITY | M1: PROMOTE_TO_STAGE2 | M2: PARTIAL

# VERDICT_S0: CONFIRMED_INSTABILITY

## Decision

**Advance one residual-stream test with an explicit projection and a known one-lag correction.** H64 plus LUT4 passed all 144 primary contrasts for that codec. The gain came from reconstructing discarded dynamics. A separate learned lag on rounding alone increased MSE by about 21%. A full current-state regressor also beat the learned lag in the hidden-state probe. These results give no basis for assuming a learned lag will correct arbitrary quantization error.

**Keep the architecture result conditional.** GENERIC passed 32/32 registered comparisons. Against a stronger matched control with arbitrary within-tile coupling, GENERIC cleared seven of eight follow-up comparisons. The eighth was inconclusive. GENERIC also lost on isolated impulse attenuation. The tracking result depends on a known phase/error split and noisy fitting. I use PARTIAL for the broader architecture claim and select only M1 for the GPU design.

This is a CPU study of operators from Track A §1.5 and Parts 3–4, informed by the T⁰ interposition. The current brief's gates govern. The older T⁰ replication proposals, production speed claims, physical conjectures in PR #101 and a claim of literature priority are outside these results. No GPU experiment was run.

## S0 · Independent quadratic variation

I read the two designated reports, used no Track A source or executable, and built the Fourier Hessian directly on the ten symmetric metric components in `indep_check_bianconi_instability.py`. Fractions carry the exact arithmetic. The calculation concerns the local vacuum action including its volume element, four dimensions, signature (−+++), zero cosmological constant, compactly supported variations and the log branch analytic at the identity. Matter and its perturbations are set to zero. The extension to negative β is mathematical. [Bianconi, Eqs. 35, 37, 41–45, 58 and Appendix B](https://arxiv.org/pdf/2408.14391) takes β positive.

### Normalization and variation

Let (x,y,u) weight the scalar, Ricci and two-form **traces outside the logarithms**. Appendix B (B24, B29–36) gives the induced two-form metric as the half-antisymmetrized product before flattening. Flattening doubles the entries on ordered pairs i<j. In a flat orthonormal frame the curvature block is therefore
`T[ij,lm] = 2 R_ijlm η^ll η^mm` for l<m. Its trace is R and its trace-square is the full Riemann contraction, with both pair orderings accounted for. A half-sized conventional curvature map would give different coefficients. I use the direct-sum negative log of the mixed operator, consistent with the eigenvalue log sum and linear 3βR limit. This specifies the reading despite inconsistent intermediate notation in (43) and (B40).

Through quadratic order in h, with c=x+y+u,

    √|g| [β c R + β²/2 (x R² + y Ric² + u Riem²)].

Here the first term keeps the complete Einstein second variation. Higher curvature powers start at cubic order about flat space. In 4D discard the Euler density under these boundary conditions. The quadratic coefficients become a=x−u and b=y+4u for R² and Ric². In particular the unweighted scalar-square cancels but the Ricci-square survives.

Write k for the derivative symbol, z=k·k for □, h for the covariant perturbation and h' for a test variation. The linear Ricci tensor is
`r_ij = (k_i k^a h_aj + k_j k^a h_ai − z h_ij − k_i k_j tr h)/2`.
With R₁=tr r and G₁=r−ηR₁/2, the Hessian divided by β pairs h' with

    −c G₁(h)  plus the bilinear contributions
    β [x R₁(h')R₁(h) + y r(h'):r(h) + u tr(T(h') T(h))].

The minus sign follows from varying the covariant metric. Equivalently the linear field equation after division by β is
`(c+β b □/2)G₁ + β(a+b/2)(η□−∂∂)R₁ = 0`.
Its trace is `[−c + β(3a+b)□]R₁=0`. In de Donder gauge `k·h=k tr(h)/2`, so `r=−z h/2`. Transverse traceless h gives the other factor `z(c+β b z/2)`.

For a gauge-independent check at z≠0 define ω=kkᵀ/z, θ=η−ω, P₀h=θ(θ:h)/3, P₂h=θη⁻¹hη⁻¹θ−P₀h. Both annihilate kξᵀ+ξkᵀ. For transverse p, the harmonic representative is p+ω tr p, a pure-gauge shift. Its curvature equals that of p. Every nonzero spin-2 p has nonzero r, and nonzero scalar p has nonzero R₁. A gauge transformation changes the harmonic constraint by zξ, so no residual gauge freedom removes these non-null poles.

| Hessian component | P₂ coefficient | P₀ coefficient |
|---|---:|---:|
| −G₁ | z/2 | −z |
| R₁ product | 0 | 3z² |
| r product | z²/4 | z² |
| T trace product | z² | z² |

Thus the inverse factors come from `z[c+β b z/2]/2` and `−z[c−β(3a+b)z]`. This argument does not count the z=0 scalar projector as a propagating scalar. The script checks the table for all 100 ordered basis pairs at each z in {−1,−7,4,1}, ranks 5+1, four gauge directions, both lifts and the Euler cancellation. It also extracts the masses directly from harmonic amplitudes diag(0,1,−1,0) and diag(−3,1,1,1) at unit temporal derivative by homogeneity. The general projector formulas supply the analytic continuation beyond those finite tests.

| Weights | (c,a,b) | βm²₂ = −2c/b | βm²₀ = c/(3a+b) |
|---|---|---:|---:|
| (0,1,0) repaired | (1,0,1) | −2 | 1 |
| (1,1,1) three blocks | (3,0,5) | −6/5 | 3/5 |
| (1,−4,1) Euler | (−2,0,0) | absent | absent |
| (1,0,0) scalar only | (1,1,0) | absent | 1/3 |
| (2,−5,1) signed | (−2,1,−1) | −4 | −1 |

For c≠0 a zero denominator removes that higher-derivative pole. If c=0 the Einstein expansion is degenerate and this inference is inapplicable. Nonnegative weights with b>0 give 3a+b=3x+y+u>0, enforcing opposite signs. Signed Euler weights remove both poles at this order and change the Einstein prefactor. Rescaling real couplings **inside** each log would square those couplings in the quadratic terms. It cannot produce the signed Euler cancellation this way.

For β>0 the tensor is tachyonic, for β<0 the scalar is. With the massless tensor residue chosen positive, partial fractions of the spin-2 inverse give opposite residues for the two tensor poles. The extra tensor is a relative ghost even for positive m². At spatial wavenumber |p|²<−m² a negative-mass-squared mode grows as exp(t√(−m²−|p|²)). Homogeneous diagonal polarizations already witness the growth in the local log domain. This establishes a linear instability of the full local equations. Order reduction in a low-energy expansion could exclude these high-frequency branches. No nonlinear endpoint or quantized theory follows.

## Statistical design and receipts

[PREREG.md](PREREG.md) was fixed before fitting or scoring. It sets separate primary Holm families of 720 and 32 tests. A sample is a paired seed block, n=24. M1 uses independent test batches conditional on one common calibration and fixed dynamics. M2 refits per seed. Conditions share seeds. There is no independence claim across conditions. Each ratio is sum(candidate loss)/sum(control loss) on paired seeds. Percentile 95% intervals use the same 4,096 resampled seed-index vectors from RNG 421. The exact one-sided sign test uses the upper binomial tail of strict wins after removing ties. It tests win probability, a different quantity from the mean ratio. Require ratio <1, upper endpoint <1 and Holm p≤.05. Intervals are marginal. Exploratory families of 24 and 8 are corrected separately and labeled.

[All 784 contrasts](contrasts.tsv) include both p-values, intervals, wins and pass flags. [M1 means](m1_means.tsv) and [M2 means](m2_means.tsv) give all cells. [m1.json](m1.json) and [m2.json](m2.json) retain full-precision seed losses and individual paired ratios. Numbers below are rounded.

## M1 · What the memory formula buys

For linear U and projection P, Q=I−P, insert I=P+Q at each unresolved factor. Induction gives

    P U^(t+1) = Σ[s=0..t] P U (Q U)^s P U^(t−s) + P U (Q U)^t Q.

The s=0 term is the Markov update. The others act on earlier resolved values. An 8-dimensional independent random linear example with pair averaging gave maximum entrywise error 4.424×10⁻¹⁷ through t=16 including the residual. A full resolved history can evaluate the history terms if the kernels are known. An unknown initial Qx₀ remains unidentifiable in general. Closing the projected process by repeatedly discarding Q changes the trajectory, so feeding back predictions need not reproduce the resolved truth.

Rounding is nonlinear. A noisy Hx+η also needs an observation model. Neither automatically implements an orthogonal projector. One can work with a linear transfer operator on laws or conditional expectation on a space of observables, but a nonlinear codebook on vectors does not inherit the displayed identity. The experiment isolates a case with exact elimination **before** coding.

### Benchmark

In orthonormal resolved and hidden coordinates y,z of size 64 each, the dynamics are

    y' = A(y) + B(z)                    z' = C(y) + D(z)
    A(y) = (.86 y + .025 n tanh y) R    C(y) = .4 (y + .08 n tanh y) R
    B(z) = (−c ⊙ z / .4) R              D(z) = r z R.

R is a row-vector plane rotation with angles evenly spaced from .08 to .36 radians over 32 planes. The paired coefficients c span .01 to .16. n=0,1 selects linear or mildly nonlinear. The rank view selects the first 64 coordinates. The average view on pairs (l,h) uses y=(l+h)/√2 and z=(l−h)/√2, so lifting y produces the orthogonal pair average. The angles are reversed in this second synthetic system. These are related constructions, not independent real architectures.

Exact substitution gives
`y[t+1]=A(y[t])+Σ[j=1..t] B D^(j−1) C(y[t−j])+B D^t z[0]`
even at n=1 because B,D are linear. The hidden propagator is QU restricted to the hidden subspace in the linear case. Its norm after j steps is rʲ. The linear lag operator norm is .16 r^(j−1), so the fraction of the infinite sum of norms omitted by k lags is exactly rᵏ. This is a tail diagnostic, not the rollout error fraction. For n=1 the C bound gains a factor 1.08. No chaotic regime is needed or claimed.

* Start from independent Gaussians, tripling every 13th resolved channel starting at zero and scaling hidden coordinates by .12. Use 96 calibration trajectories (42100) and 8 per test seed (43000–43023). No truth is fed back after initialization. Scores average 16 autonomous steps of coordinate MSE and KL(softmax true y ∥ softmax decoded y) in nats. These distributions are synthetic scores, distinct from partition KL below.
* Markov-0 uses A. Naive-Gain multiplies A by a least-squares scalar targeting clean next y on coded calibration inputs. MZ-1 adds BC of the previous rollout state. MZ-2 also adds BDC of the second previous state. Missing lags are zero. MZ-Null uses the same BC after a fixed coordinate permutation of the previous decoded state (422). No arm gets z₀ or hidden history. Kernels are known and the gain baseline is scalar. Neither a general learned closure nor optimal gain for a multistep objective is assumed.
* Use full precision or 16 uniform levels on [−1,1] or the 16-entry asymmetric LUT in the script. Each coded vector uses an absolute maximum FP32 scale and nearest levels. H64 is the normalized Sylvester matrix (±1/8), checked exactly orthogonal. Apply before coding and invert after decoding. This is a controlled H64/LUT surrogate, with no claimed replication of the prior SphereMap gains.
* All five primary arms maintain the same three-slot ring per codec. Nibbles are packed, 32+4 bytes per vector, 108 bytes per trajectory. The FP64 reference uses 1,536 bytes. Logical minimum live history for Markov, MZ-1 and MZ-2 costs 36, 72 and 108 bytes. Equal reserved space does not make the lag free. A separate one-slot 12-bit baseline spends 96+4=100 bytes and leaves eight unused under the cap. Counts exclude common operators, calibration data, scoring and transient computation. No serialized weights.

### Results

For rank, linear, r=.2, each entry gives MSE / KL. H rows implement Rot+MZ-1 in the MZ-1 column. Every baseline in those rows also gets H64.

| Codec | Markov-0 | Naive-Gain | MZ-1 | MZ-2 | MZ-Null |
|---|---:|---:|---:|---:|---:|
| FP64 | .046249/.025135 | .011618/.007063 | .001193/.000600 | .000209/.000095 | .094192/.048767 |
| Raw uniform | .076753/.039455 | .024457/.013581 | .020343/.009263 | .018392/.008295 | .124744/.063330 |
| H64 uniform | .063473/.033236 | .017865/.010282 | .008987/.004349 | .007119/.003421 | .113573/.058396 |
| Raw LUT | .063812/.034133 | .020132/.011370 | .012614/.006144 | .011067/.005284 | .108752/.056196 |
| H64 LUT | .055089/.028568 | .016492/.009387 | .007296/.003411 | .005997/.002770 | .103749/.053056 |
| H64 12-bit | .046250/.025135 | .011618/.007063 | — | — | — |

H64 LUT, same cell, MZ-1 divided by control. All six contrasts have 24/24 wins, p=2⁻²⁴ and Holm p=.00004291534423828125.

| Control | MSE ratio [95%] | KL ratio [95%] |
|---|---:|---:|
| Markov-0 | .132433 [.126419,.138621] | .119381 [.111232,.127567] |
| Naive-Gain | .442376 [.428169,.455456] | .363330 [.340768,.386199] |
| MZ-Null | .070319 [.066985,.073699] | .064282 [.060401,.068489] |

For pair averaging with n=1 at r=0, H64 LUT versus gain gives MSE .466929 [.457614,.475906] and KL .391672 [.370491,.413329], same corrected p. Across both fast settings, both views, both dynamics, both metrics and all controls, the largest upper CI endpoints by codec were raw uniform .897033, H64 uniform .557277, raw LUT .693821 and H64 LUT .507606. All compressed routes passed the registered fast gate.

**718/720 primary passes.** The two failures were raw uniform versus gain at r=.6 on average-view MSE. Linear .988795 [.964999,1.011685], 12 wins. Nonlinear .999161 [.976356,1.021569], 10 wins. Both Holm p=1. Raw uniform also loses descriptively to the 12-bit gain baseline on the example above. A rotation effect alone cannot explain the within-codec H64 results.

H64 LUT crossover, equal average over the four view/dynamics cells. Last column is the worst MZ-1/control point ratio over all 24 contrasts at that r.

| r | MZ-1 MSE | MZ-2 MSE | MZ-1 KL | MZ-2 KL | Worst ratio |
|---:|---:|---:|---:|---:|---:|
| 0 | .00725427 | .00725427 | .00339674 | .00339674 | .494782 |
| .2 | .00818489 | .00669814 | .00386091 | .00312043 | .468662 |
| .4 | .0136505 | .00711541 | .00658399 | .00333359 | .558535 |
| .6 | .0328115 | .0140853 | .0163218 | .00689704 | .744675 |
| .8 | .107108 | .0613918 | .0593074 | .0346409 | .818465 |
| .95 | .328319 | .242996 | .222721 | .171047 | .699777 |

At zero the second lag vanishes exactly. At .2 it cuts mean MSE by 18.2%, at .4 by 47.9%, and at .6 by 57.1%. The first sampled point where the second lag more than halves MSE is .6. At .95 even two lags omit 90.25% of the infinite norm sum. Absolute errors rise sharply while relative advantages need not be monotone because controls also degrade. There is no one-lag sign reversal for H64 on this grid.

### Two adversarial checks after registration

For rank, H64 LUT, r=.2, replace the known kernel by a ridge fit of next-step clean residual relative to A on either previous or current decoded y, same 64×64 parameter count, penalty .01 times mean Gram diagonal. Activate both after one step. Use the same calibration and evaluation splits. Also remove the entire hidden system and iterate A alone. In `probe` the order is Markov, learned lag, learned current, shuffled lag. Contrast suffixes 0, 2, 3 index these controls.

| Dynamics | Markov MSE | Fitted lag | Fitted current | Shuffled |
|---|---:|---:|---:|---:|
| Hidden linear | .055089 | .008650 | .007211 | .126861 |
| Hidden nonlinear | .072170 | .009998 | .008147 | .173466 |
| Rounding only linear | .014863 | .018069 | .016810 | .018611 |
| Rounding only nonlinear | .019145 | .023201 | .021452 | .023565 |

Hidden linear lag versus Markov gave .157022 [.150816,.163715], Holm p=.000001431. Against current it gave 1.199588 [1.179615,1.221745], Holm p=1 for superiority. Rounding-only linear versus Markov gave 1.215678 [1.177668,1.254367] on MSE and 1.215023 [1.171694,1.259494] on KL, both Holm p=1. Even the known one-lag MSE .007296 is slightly worse than the fitted current map .007211 in the example. A lag beating scalar gain does not establish that a rich memoryless map cannot substitute for it.

### Finite laws and a sharp bound

For block mass π, uniform lift s and P=sπ, set the macro transition to πΦs. Then the commutator on μ is πΦ(I−P)μ. L¹ contraction and Pinsker give the requested √(2D) bound in nats. For nested P₁,P₂ the log ratio log(P₁μ/P₂μ) is constant on each fine block. Integrating against μ or P₁μ gives the same value, proving the KL chain rule, with zero blocks omitted. This applies to probability laws with the specified lift. Decoding a point code or a softmax need not implement it.

* The script also compares exact prime-log coefficients for probabilities (1,…,8)/36 and block sizes 2 then 4. For 256 Dirichlet laws on 16 states the largest chain residual was 1.943×10⁻¹⁶. Commutator/bound min, mean, max were (.088958,.354772,.773010) for a permutation and (.011802,.065658,.156539) for a stochastic kernel.
* Sharpness uses μ=(1+e,1−e,1+e,1−e)/4, pairs as blocks, swap middle coordinates. The L¹ defect is exactly e for 0<e<1. Twice the KL is (1+e)log(1+e)+(1−e)log(1−e)=e²+e⁴/6+O(e⁶). The ratio tends to one from below. At e=.5,.1,.01,.001 it is .977532385, .999164364, .999991666, .999999917. The constant is optimal as a limit. Exact positive-defect equality is unnecessary.

## M2 · Reversible tracking with dissipative errors

For autonomous ẋ=M∇S with symmetric PSD M, Ṡ=∇SᵀM∇S≥0. Integration on a periodic orbit forces M¹ᐟ²∇S=0 throughout and hence rest. At a critical point of S the product M Hess S has the characteristic polynomial of M¹ᐟ² Hess S M¹ᐟ² and real spectrum. This argument neither covers arbitrary discrete networks nor forbids all driven group computations. We test commuting rotations, with no non-Abelian expressivity claim.

Use four tiles (p₁,p₂,e₁,e₂), E=Σ‖p‖²/2, S=−Σ‖e‖²/2. Thus **S increases** and the error potential −S decreases. L acts only on p by skew 2×2 matrices and M only on e by symmetric PSD matrices. The degeneracies give Ė=0 and Ṡ≥0. A unit implicit midpoint step on generator G gives F=(I−G/2)⁻¹(I+G/2), acting on rows. In exact arithmetic the phase Cayley map is orthogonal and symplectic on each plane. The normal eigenfactors are (1−d/2)/(1+d/2) for d≥0, of modulus ≤1. The full damped step need not conserve the whole norm. The sign convention on the dissipative generator is −M.

### Controls and tasks

Each matched arm fits 16 independent scalar coefficients and deploys one frozen dense 16×16 FP64 matvec per step, 256 multiplies and 240 adds by dot-product counting. Parameter matching counts generator coordinates before feasibility projection. Clipping can put a fit on a lower-dimensional boundary. Training and matrix construction costs differ. Regression uses target minus input against midpoint times basis on 12 length-16 trajectories per seed. The target has independent Gaussian label noise σ=.075. Inputs follow undisturbed dynamics. Apply least squares then clip positive symmetric generator eigenvalues in constrained dissipative fits. Separate random streams for training, test and permutation derive from 52100–52123.

| Arm | Four parameters per tile unless specified |
|---|---|
| GENERIC-Exact | One phase skew rate and three symmetric normal entries, projected to negative semidefinite |
| Pure-M | Four diagonal decay rates projected nonnegative, S=−‖x‖²/2 for this arm |
| Pure-L | Four skew basis pairs 12,34,13,24, full norm invariant |
| Unconstrained-LM | Phase and normal planes each have unrestricted scalar gain rate and skew rate. Can expand, no enforced conservation, no cross-plane entries |
| Null-Shuffle | One random conjugating coordinate permutation of fitted GENERIC, preserving spectrum and disrupting alignment |
| FreeTile-16 | Exploratory arbitrary real 4×4 shared across tiles after row scaling by the true relative phase and decay rates. All cross-plane entries free. 16 parameters total |
| Dense-256 | Extra unconstrained full 16×16 generator, same step FLOPs, 256 parameters, excluded from matched tests |

The matched LM basis contains the truth, but its restricted coupling could favor a known splitting. FreeTile-16 explicitly allows arbitrary mixing inside a tile and receives the true rate ratios. It is a stronger follow-up, still shared across tiles. A wholly free 16×16 cannot have 16 independent scalar parameters. Every free generator admits the usual skew plus symmetric decomposition, with no PSD requirement.

Task A uses four unit phase circles with step angles .14,.29,.45,.62 radians. Task B has half the examples at phase zero and half on simultaneous periods 8,12,16,24, common period 48 verified numerically. Classify periodic when mean squared full-state displacement over the last four steps exceeds .25. Both tasks start with Gaussian normal errors and use normal generator decay rates .65,.85,1.05,1.25. The phase generators are 2 tan(angle/2) times the unit skew. The truth is deliberately compatible with GENERIC. There is no learned manifold identification.

Each test batch has 64 independent starts. Clean length 16 has no injected disturbance. Lengths 64 and 128 receive shared off-manifold Gaussian inputs σ=.08 before each step except one σ=2 shock halfway. Reference and model see the same disturbance. Score full-state MSE across the entire trajectory and the eight steps starting with the shock update. This latter measure includes phase error accumulated before the shock. An independent unforced impulse isolates rejection.

### Results by arm

G, M, L, U, N, F denote GENERIC, Pure-M, Pure-L, matched LM, shuffle and FreeTile. Each row averages 24 seed losses.

| Task / horizon | G | M | L | U | N | F |
|---|---:|---:|---:|---:|---:|---:|
| A clean 16 | .001864 | .485736 | .464202 | .003607 | .579078 | .002231 |
| A 64 | .013273 | .476544 | 1.57921 | .079755 | 1.16052 | .039480 |
| A 64 shock | .018885 | .542691 | 2.37023 | .066438 | 1.57703 | .034845 |
| A 128 | .045454 | .473694 | 1.75574 | .697443 | 1.22433 | .307180 |
| A 128 shock | .047076 | .472344 | 2.53989 | .352558 | 1.70343 | .167092 |
| B clean 16 | .001694 | .259667 | .462243 | .003799 | .412359 | .002570 |
| B 64 | .010706 | .245030 | 1.57658 | .113870 | .988648 | .058614 |
| B 64 shock | .016443 | .279194 | 2.36796 | .083107 | 1.46484 | .047038 |
| B 128 | .034974 | .237961 | 1.74640 | 1.98377 | 1.05680 | .674391 |
| B 128 shock | .038351 | .225028 | 2.52979 | .598159 | 1.53097 | .276719 |

| Horizon | G/U MSE [95%] | G/U shock [95%] | Holm p MSE / shock |
|---|---:|---:|---:|
| A 64 | .166422 [.123909,.220799] | .284245 [.212730,.378165] | 1.90735e−6 / 2.98023e−6 |
| A 128 | .065173 [.044683,.096476] | .133528 [.098529,.181972] | 1.90735e−6 / 1.90735e−6 |
| B 64 | .094022 [.070139,.127160] | .197853 [.146146,.267274] | 1.90735e−6 / 2.98023e−6 |
| B 128 | .017630 [.010939,.030124] | .064115 [.045945,.090766] | 1.90735e−6 / 1.90735e−6 |

The two 64-step shock contrasts against U won 23/24 seeds. The other 30 primary contrasts won 24/24. At B 128, G/M .146976 [.111975,.181966], G/L .020026 [.015224,.024798], G/N .033095 [.025340,.040717], all Holm p=1.90735e−6. The extra Dense-256 fit was unstable, with mean spectral radii 1.3262 and 1.32745 and 128-step MSE 2.001×10⁷² and 2.023×10⁸¹. The underexcited fast-decay directions and noisy, unregularized fit make this a poor practical baseline. No claim against tuned dense models.

**Limits that affect promotion**

* G cleared 7/8 comparisons against FreeTile-16. A 64 shock had ratio .541968 [.362162,.808653], 16/24 wins, Holm p=.075795. The bootstrap and sign test address different endpoints. The gate requires both. At A and B 128 the MSE ratios were .147973 [.080602,.276063] and .051861 [.034481,.086458], both Holm p=.000011921.
* Clean length-16 mean loss favored G. U beat G on 3/24 A and 2/24 B seeds, F on 9/24 and 4/24. Removing fitting noise gave effectively tied 128-step MSE for G and U (A 2.196×10⁻²⁹ vs 2.175×10⁻²⁹, B 6.705×10⁻³⁰ vs 6.698×10⁻³⁰), even with the test shocks. The apparent advantage is regularization under noisy estimation.
* B 128 classification accuracy in G,M,L,U,N,F order was 1, .5, .973958, 1, .507812, .978516. U tied G on classification at every length. Pure-M cannot sustain the target phase orbit. Pure-L's classification success does not imply contraction.
* In unforced 128-step A-style phase tests the worst relative E drift for G was 1.533×10⁻¹⁴ (A fit) and 1.821×10⁻¹⁴ (B fit), with zero observed S decreases. U mean maximum drift was 16.3574 and 109.212. Pure-L conserves total energy while allowing phase leakage. Its mean phase drift was .556368 and .470157.
* After eight steps on a pure normal impulse the mean remaining **total energy fraction** was .000643622 for G, .000443592 for M, 1 for L, and .000029545 for U in both tasks. Faster rejection by M and U is real. They lose on joint tracking. F gave .000600783 and .000534466. Rejection alone offers no basis for a superiority claim.


## M3 · One deferred RTX 3080 experiment

**Decision question.** Does a one-lag correction made from the actual layer maps improve projected Qwen residuals beyond a memoryless map using the same byte budget? This is an accuracy and overhead experiment. It promises no speedup. Run only in a future released GPU window. Current heavy reservation stays untouched.

**Frozen setup.** Local Qwen2.5-1.5B-Instruct snapshot `989aa7980e4cf806f80c7fef2b1adb7bc71aa306`. Only config and file metadata were checked (28 layers, width 1536, 12 query and 2 KV heads, tied output, model file 3,087,467,144 bytes by stat). Offline inference, BF16 frozen model, batch one, no gradients, FP32 reductions, attention cache disabled for full causal prefill. Set a 5.5 GiB device cap including workspace and abort on excess. Stream weights directly from the external cache, no copies in expedition. Document peak host and device usage. No changes to the model files.

**Data and split.** Before loading weights, freeze a manifest of 128 distinct local English prose/code documents, 64 each, with SHA-256 deduplication and fixed tokenizer revision. Sort by hash within type. First 16 of each type calibrate, remaining 48 of each type test. Use first 257 nonpadding tokens from documents long enough, one 256-input next-token window per document, no cross-document windows. Freeze all masks, fits and arms before evaluating the 96 test documents. This specifies a future sampling plan. No dataset availability or result is assumed.

**Operators.** Use four consecutive residual blocks 20–23 (zero-based). Each Fᵢ acts on the whole causal sequence including its residual connection. Use the same fixed P retaining 23 of 24 contiguous 64-channel groups, dropping the group with lowest calibration mean energy at entry to block 20, ties by lowest index. Q=I−P. Work with zero-filled decoded 1536-vectors yᵢ in range P. Encode each retained group by the exact H64 LUT from M1. Initialize with compressed P x₂₀. For Markov use code/decode of P Fᵢ(yᵢ). For one lag use Markov on the first step, then

    uᵢ = Q Fᵢ₋₁(yᵢ₋₁)
    yᵢ₊₁ = decode(encode(P Fᵢ(yᵢ + uᵢ))).

Recompute u transiently from the preceding compressed input. Never retain discarded full-precision coordinates from the original pass. At exit feed y₂₄ into the remaining frozen blocks. With linear varying F this adds exactly P Fᵢ Q Fᵢ₋₁ P yᵢ₋₁. For nonlinear blocks it is an explicit truncated reconstruction. The residual identity may keep Q dynamics slow. On calibration compute the RMS of Q[Fᵢ(yᵢ+uᵢ)−Fᵢ(yᵢ)] divided by RMS(uᵢ) over noninitial updates. Record it per block and stop the fast-memory proposal if any ratio exceeds .2 or the denominator vanishes. This is a directional diagnostic, no proof of a global norm bound.

**Cost and falsifiers.** Two packed slots of 23×36 bytes cost 1,656 bytes per token, 423,936 per window, all matched arms. Zero additional persistent KV. Three extra block evaluations for the lag must be charged. Record transient buffers separately. Compare identical projection and H64 Markov, calibrated scalar gain, shuffled previous channels (fixed permutation 422), a current-only 64×64 ridge correction per retained group fitted on projected teacher next-state residuals at calibration, and a single-slot 8-bit H64 uniform gain baseline (23×68 bytes). Include uncompressed teacher, projection-only and H64 quantization-only diagnostics. Measure forward KL of teacher to arm on all positions in logit chunks, next-token NLL, projected MSE, peak memory and synchronized median prefill time after five warmups over 30 paired repeats. Fit no test-time scale except the specified per-vector quantizer scale.

Require ≥5% lower mean KL against **each** of the five controls with paired document bootstrap upper ratio <1 and one-sided Holm sign p≤.05 across five contrasts. Require upper paired 95% bound on NLL increase vs each control ≤.005 nats/token, no nonfinites, and ≤20% median time overhead versus compressed Markov. Otherwise stop, publish every failure and do not promote to decode. These are prospective decisions. M1's learned-current result makes that baseline essential.

## Matrix-log and relative-entropy guardrail

1. For real matrices a real log exists iff the matrix is invertible and, for **every** negative eigenvalue and **every** Jordan block size, the number of such blocks is even. See [Culver criterion, Theorem 2.7 in Gallier](https://www.cis.upenn.edu/~cis6100/matlog.pdf). Thus diag(−1,−2) has determinant 2 but no real log. −I₂ has the real skew log π[[0,−1],[1,0]], yet no symmetric real log. The principal analytic branch excludes the closed negative real axis. Positive determinant, successful log-absolute-determinant and a real nonprincipal logarithm are all insufficient loss checks.
2. For symmetric/Hermitian Y=I+X require Y≻0 for a finite Hermitian log. Equivalently λmin(X)>−1. For symmetric Y the supremum of log det H−tr(HY)+n over H≻0 is −log det Y at H=Y⁻¹ if positive, and unbounded along H=I+s vvᵀ when vᵀYv≤0. For KL-like mismatch use tr Y−n−log det Y, whose first derivative vanishes at I. The bare negative trace-log has a linear term and is not by itself a divergence.
3. For finite-dimensional quantum relative entropy use Hermitian PSD trace-one ρ,σ and require supp ρ ⊆ supp σ, else return +∞ as a domain failure. Evaluate tr ρ(log ρ−log σ) on supports, with 0 log 0=0. Do not replace noncommuting matrix logs by elementwise logs or log of a quotient. For differentiable finite training choose full-rank densities explicitly, e.g. normalize BB*+εI by its trace and document the changed objective.
4. Validate finite entries and Hermitian residual before factorization. Prefer BB*+εI, ε>0. In FP32 or FP64 check a scale-relative eigenvalue margin, e.g. λmin>100 machine-epsilon times max(1,‖Y‖₂), plus successful Cholesky. Use 2Σlog diag(chol Y) for log det, stable eigensolvers for Hermitian logs, solves for inverses. Log minima, condition numbers and nonfinite gradients. Reject invalid batches or steps and backtrack. Never mask a failure with absolute eigenvalues, determinant sign alone or silent clipping.
5. Domain safety and dynamic stability are separate. At SPD Y the Hessian of −tr log Y along symmetric V is ‖Y⁻¹ᐟ² V Y⁻¹ᐟ²‖²_F, while the opposite sign is concave. A skew direction at I gives tr(V²)<0 for the negative log-determinant extension. For nonlinear Y(θ) there is also a −tr(Y⁻¹Y″) term. Check the actual update Jacobian, step size and drift under perturbations. S0 derives poles of a particular higher-derivative action near Y=I. It supplies no universal tachyon theorem for indefinite inputs or ML losses.

## R4 and provenance

Run `bash verify.sh` from this directory with Python 3.14.8 and NumPy 2.5.5 on PATH. The run prepended `$HOME/Projects/astra-m4-weightspace/.venv/bin` to PATH for an existing interpreter with NumPy. [R4.log](R4.log) records the exact flags, input hashes, three hashes per output and byte comparisons. All four files passed `python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`. The two ML scripts share only Track B's paired-test helper. S0 imports no project code. No dependency installation or network calls by the experiments.

| Output | SHA-256 (same in all three modes) |
|---|---|
| s0.json | `66d3e546d0ba44c01f7e06c50b61e4340ec1a74cebad70b50da12500b51290e1` |
| m1.json | `edd5843080f4683572b2de1c47a4aa11d86729c09215c940643751c1b7d9ae89` |
| m2.json | `b34dcfcf76619ad4b013d7e6f0de705ed50a4837b10d7336152a1f76c36726af` |
| paired.json | `b8f688562a968c63fa314856ffaa11a74b931793b8e106c575824c328205a0e8` |

CPU only, one BLAS thread, 1,700,000 KiB per-process virtual limit, CUDA_VISIBLE_DEVICES empty, HF_HUB_OFFLINE=1, PYTHONDONTWRITEBYTECODE=1 and WEIGHTS=0. No device queries, GPU calls, Lean tooling or model loads. AST scan found 0 bare assertions. Track B contains zero caches and weights. Expedition already contained unrelated bytecode and binary artifacts. A workspace scan found no .pyc/.pyo or .safetensors/.gguf/.pt/.bin/.ckpt/.pth files newer than the briefing at audit time. No unrelated files were deleted. The checksum manifest covers stable deliverables including this report, excluding itself and the live session log.

| Input | SHA-256 |
|---|---|
| Track A report | `c2c3e1d85b9c1a194fa14f5a5c2cefaeba63860eb11b0ce5b848d05f56a56e99` |
| T⁰ interposition | `15c7ffade8d68b94e48b775e6c1574baf941bcdd203c1517156161e1e97981be` |
| Registration | `1099d78a973d1c0eec5b78638ae60d4e8771302d82664fbd84123bfca2d2cb36` |
