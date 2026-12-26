# LPI-160 Corpus Expedition: Recursive False-Bedrock Audit Report

- **Auditor:** `SubQ Savant 1.4 Free (opencode)`
- **Packet:** `CORPUS_FALSE_BEDROCK_PACKET_COMPACT.md`
- **False-Bedrock Resurrections:** `15`
- **Confirmed True Bedrocks (Do NOT Reopen):** `8`

## Cross-Corpus Meta-Pattern (Puzzle Artwork)
- **blind_spot:** The corpus treats the first non-invariant scalar as the wall (raw Delta^3, global mean hMSE, scalar diffusion, Euclidean grids, half-frequency quaternions, uncentered JL, raw accuracy). 10 of 15 resurrections are representation/metric/lift artifacts (T2+T3), and most were logged as terminal verdicts rather than as SURPRISE data to invert.
- **fix:** Mandatory SOP-25 inversion at the first surprise: name the transformation (basis, metric, symmetry quotient, dual, lift) under which the failed test is not invariant, invert it, re-test there, and only then record a kill.
- **counts:** {'resurrections': 15, 'T1': 3, 'T2': 7, 'T3': 3, 'T4': 2, 'true_bedrocks': 8}

## Ranked False-Bedrock Resurrections (T1–T4 Sieve + Recursive Why-Peel)

### 1. FB-01 — Discrete-grid pass vs exact interior fail is a sampling artifact; certify by interval Krawczyk
- **rank:** 1
- **domain:** Continuum
- **citation:** cartography/CONVERGENCE_WEAVES.md:L934
- **ids:** Universal Wave-7 Obstruction Law; verify_c44 490e83343dc03f8e; instance EXP-Q53e Foundation-0/continuum#83@964c1d8a; B47 continuum#51@2640ebcf
- **stopping_wall:** Across 8 fields: smooth discrete grids (centre, 128 corners, 16^2..64^2) PASS yet the exact interior point FAILS; logged as a universal obstruction law.
- **sieve:** T2
- **why_peel:** L1: A finite grid passes, so the discrete certificate looks sufficient.; L2: A grid is a measure-zero sample; the residual is nonzero between nodes, so a pass on nodes says nothing about the domain.; L3: The object that must be certified is the continuous residual f(y)=0 on a set Y of functions, not a table of points.; L4: The correct certificate is an interval fixed-point operator: K(Y)=y0-C f(y0)+(I-C J(Y))(Y-y0).; L5: Only if K(Y) is not contained in Y for every admissible Y is the solution genuinely absent; that would be bedrock.
- **repaired_operator:** Krawczyk/Brouwer: if K([Y]) subset int([Y]) with C=J(y0)^-1 in Q and J([Y]) an interval Jacobian, then f has a unique zero in [Y]. For the h=3/4 plasma finite-volume residual, all coefficients are rational, so the whole inclusion is exact-rational checkable.
- **kill_gate:** Over the full domain [0,1] in exact rationals: if K([Y]) subset int([Y]), the interior fail is sampling (promote to a proof); if K([Y]) meets the boundary of [Y] at every subdivision, the failure is real (kill).
- **yield:** HIGH
- **target_repo:** Foundation-0/continuum

### 2. FB-02 — Artin-Schreier wall W-I is an order artifact, not a Farkas obstruction; the dual lives in the tropical semiring
- **rank:** 2
- **domain:** Math / Number Theory
- **citation:** cartography/PI_IDEAS_LEDGER.md:L613
- **ids:** LPI-92 E6; W-I; UNLOCK_FRONTIER.md:L1287; math0#116@bee7c162 (TropicalValuationCone 104 + KarpBellmanFordDual 21)
- **stopping_wall:** W-I: 280182^2+1 = 0 mod 5^8, recorded as one of 4 irreducible anti-unification walls that 'kill total order/Farkas in Z_5'.
- **sieve:** T3
- **why_peel:** L1: No field order exists on Q_5, so a primal Farkas certificate with lambda >= 0 cannot be written.; L2: Farkas duality needs only a total order on the value group, not on the field.; L3: v_5 gives Gamma=Z, which is totally ordered; the obstruction is the missing order, not the missing certificate.; L4: Tropicalize: Ax<=b becomes min-plus A tensor x <= b, and the dual is a min-plus potential (Karp/Bellman-Ford).; L5: The only true wall would be infeasibility of the tropical system itself.
- **repaired_operator:** Tropical Farkas: (exists x: Ax<=b) iff not (exists lambda: lambda >=_trop 0, lambda^T A =_trop c, and every column minimum is attained at least twice). Exact witness for W-I: since 5 = 1 mod 4, i is in Z_5, and 280182^2+1=(280182-i)(280182+i) with v_5(280182-i)=v_5(280182+i)=4; the relation min(4,4) is attained twice, which is exactly the strict-dominance condition.
- **kill_gate:** Encode the W-I system exactly and compute the tropical dual: if the minimum is attained twice in every column with exact integer arithmetic, W-I is not bedrock. One counter-column kills the claim.
- **yield:** HIGH
- **target_repo:** Foundation-0/math0

### 3. FB-03 — Equal-diffusion no-go is exactly the D proportional to I case; matrix diffusion has an explicit Turing witness
- **rank:** 3
- **domain:** Physics / Continuum
- **citation:** cartography/frontier_portals.md:L2185
- **ids:** W10-OBS-23 Turing Equal-Diffusion Symmetry-Breaking Impossibility
- **stopping_wall:** For any stable homogeneous reaction Jacobian (tr J<0, det J>0), scalar equal diffusion cannot break symmetry; logged as an impossibility.
- **sieve:** T3
- **why_peel:** L1: No Turing pattern appears with D=dI.; L2: D=dI commutes with J, so every eigenvalue of J-qD is an eigenvalue of J shifted by the same -qd<0.; L3: The obstruction is commutativity [J,D]=0, not diffusion.; L4: Matrix D with unequal entries breaks the commutator and opens a band where the dispersion is negative.; L5: The exact criterion is the sign of sigma(q)=det(J-qD) on q=k^2>=0.
- **repaired_operator:** Exact 2x2 witness: J=[[2,1],[-7,-3]] is stable (char poly lambda^2+lambda+1, Re lambda=-1/2), D=diag(1,4) gives sigma(q)=1-5q+4q^2=(4q-1)(q-1)<0 exactly on q in (1/4,1). Equal diffusion gives sigma_eq(q)=1+q+q^2>0 for all q. General n=2 criterion: instability iff d1 J22 + d2 J11 > 0 and (d1 J22 + d2 J11)^2 > 4 d1 d2 det J.
- **kill_gate:** Kernel-check the exact polynomial sign and stability of J in Lean over Q. If confirmed, the equal-diffusion impossibility is only the D proportional to I case; run the matrix-diffusion band experiment in continuum. If the band is numerically empty, keep the wall.
- **yield:** HIGH
- **target_repo:** Foundation-0/continuum

### 4. FB-04 — Measured bandwidth above the declared peak means the peak model, not the hardware, was the wall
- **rank:** 4
- **domain:** ML / SiliSense
- **citation:** cartography/frontier_portals.md:L2340
- **ids:** H16c Super-HBM L2 Wall, Late Fold-37 Addendum #3186-#3194
- **stopping_wall:** 601.02 GB/s Triad (1.69x) and 817.72 GB/s (2.30x Peak) on RTX 3080, logged as a wall smashed by 2.30x.
- **sieve:** T1
- **why_peel:** L1: A measured value exceeds the declared peak, which is impossible under the model.; L2: The declared peak is the HBM number (GDDR6X, 320-bit, about 760 GB/s), while the working set was 2 MiB.; L3: 2 MiB fits L2, so the applicable bound is L2 bandwidth, not HBM.; L4: A working-set-aware roofline is the correct operator; the '2.30x peak' is a cache-regime measurement.; L5: HBM bandwidth is a hard bound only for W > L2, which is the true bedrock.
- **repaired_operator:** P(W) = min(P_compute, B_HBM + (B_L2 - B_HBM) 1[W <= L2]). Test statistic: R(W) = B_eff(2 MiB)/B_eff(64 MiB).
- **kill_gate:** Run the identical Triad at W=2 MiB and W=64 MiB: if R >= 1.5, the wall was a cache-regime artifact and the corrected roofline ships; if R ~ 1, the L2 explanation is dead and the 2.30x peak number needs an erratum.
- **yield:** HIGH
- **target_repo:** Moissanite-Labs/silisense

### 5. FB-05 — Margin-loss kill was a scale-coordinate artifact; answer-token CE is the sufficient statistic
- **rank:** 5
- **domain:** ML / SiliQuant
- **citation:** cartography/UNLOCK_FRONTIER.md:L244
- **ids:** Track S215 EXP-Q106c; Track S217 EXP-Q107b; UNLOCK_FRONTIER.md:L261; PI_IDEAS_LEDGER.md:L464,L471
- **stopping_wall:** L_margin (L16-26 o,down r=6 + lm_head r=8) FALSIFIED KG-1..3=F; post-hoc ZO-BOLT L_ans + lm_head r=8 gave 66.15% (+2.06 pp K1, +1.80 pp K2, p=.003).
- **sieve:** T2
- **why_peel:** L1: The pre-registered margin objective failed its kill gates.; L2: Margin normalizes by a logit gap, which is not invariant under per-layer scale.; L3: Quantization error is anisotropic in the Hessian eigenbasis; Layer 0 has kappa=8.12e20 and crashes both FP64 and FP32 Cholesky at a=0 (1/64), with a0*=0.0824.; L4: The scale-covariant sufficient statistic is the answer-token cross-entropy under exact per-layer damping a_l*=eps_b/kappa(H_l).; L5: The residual limit is pass@k sharpening under entropy collapse, not the margin.
- **repaired_operator:** Scale-invariant margin m_l = (p_c - max_{j!=c} p_j)/(1+a_l) with a_l* = eps_b/kappa(H_l). Target theorem: argmin L_margin(a_l*) = argmin L_ans.
- **kill_gate:** Compare per-layer argmin rankings: if a_l* restores agreement with L_ans on >= 80% of layers (matched null 50%), the L_margin kill is a coordinate artifact; otherwise keep the kill.
- **yield:** HIGH
- **target_repo:** Moissanite-Labs/siliquant

### 6. FB-06 — Half-frequency quaternion attention generates U(1)^d; faithful SU(2) requires distinct frequencies
- **rank:** 6
- **domain:** Aletheia / ML
- **citation:** verification/AUDIT_LOG.md:L4761
- **ids:** PREREG-S110 / TerraCore; H7b = BLOCK_INVALID_DESIGN; H8c Part 3
- **stopping_wall:** AMEND_BEFORE_GPU: H7b BLOCK_INVALID_DESIGN because Quat-SU2-Rel is secretly Abelian half-frequency RoPE.
- **sieve:** T2
- **why_peel:** L1: The design was blocked as invalid.; L2: With half-frequency pairs, each 2x2 block is a planar rotation with shared frequency, so the generated group lies in a product of circles.; L3: The representation is non-faithful: the diagonal subgroup is in its kernel, so the kernel is not {+-1}.; L4: Use the fundamental quaternion action rho(q)x = q x qbar, or distinct frequencies per block.; L5: A faithful SU(2) representation needs at least two distinct |omega| (or the full non-Abelian conjugation action).
- **repaired_operator:** In C^2, rho(q_theta) = diag(e^{i theta}, e^{-i theta}) for q_theta = e^{i theta}, and rho(q_phi) = [[cos phi, -sin phi],[sin phi, cos phi]] for q_phi = cos phi + j sin phi. Exact commutator norm: ||[rho(q_theta), rho(q_phi)]||_F^2 = 8 sin^2(theta) sin^2(phi), nonzero iff sin theta sin phi != 0. The map is 2-to-1 onto SO(3), hence genuinely non-Abelian.
- **kill_gate:** At theta=phi=pi/2, the commutator norm^2 is 8>0 and the group closure reaches SU(2) (faithfulness). If a 0-BP shortcut on Pi-10 keeps >=95% of full-quaternion accuracy, resume the GPU build; if not, the original block was correct.
- **yield:** HIGH
- **target_repo:** Foundation-0/aletheia

### 7. FB-07 — Hadamard rotation vs RTN is a sparsity phase boundary; the correct operator is a per-tensor selector
- **rank:** 7
- **domain:** ML / Weft
- **citation:** cartography/CONVERGENCE_WEAVES.md:L83
- **ids:** W2-K3 Had.16.3 Sparse-Router and Uncalibrated-4b Walls; SUM-circuit signed cancellation barrier
- **stopping_wall:** Unrotated RTN beats Had.16.3 below p_nnz* in (0.0625,0.10) at 2b and (0.20,0.50) at 3b; logged as a wall.
- **sieve:** T2
- **why_peel:** L1: The rotation is not uniformly better.; L2: At high sparsity, rotating mixes nonzero entries with zeros, so the quantized support becomes dense and the per-weight budget collapses.; L3: The right comparison is per-tensor quantization MSE, not a global bpw.; L4: There is a crossover p*, and the correct operator is the per-tensor minimum of the two MSEs.; L5: No single fixed orthogonal rotation dominates at all sparsities; that is the true wall.
- **repaired_operator:** MSE(p) = (1/d) E||W - Q(W)||_F^2; selector Q* = argmin_{Q in {RTN, Had.16.3}} ||W - Q(W)||_F^2. Target lemma: MSE_H(p)/MSE_RTN(p) is monotone in p, so the crossover is unique.
- **kill_gate:** Exact MSE on real 2b/3b weights at p in {0.05,0.1,0.25,0.5}: if the crossover is unique and the hybrid beats both by >=0.01 bpw-equivalent, promote; if MSE_H >= MSE_RTN on every grid point, keep the wall.
- **yield:** HIGH
- **target_repo:** Moissanite-Labs/siliquant

### 8. FB-08 — V2B2 mode collapse is support erasure, not an entropy law; a floor restores pass@k>0
- **rank:** 8
- **domain:** ML / SiliQuant
- **citation:** cartography/PI_IDEAS_LEDGER.md:L238
- **ids:** EXP-SGQ4-V2B-2; V2B2_COMPLETE_ALLTIME_LOW_1MODE_8_91_DISTINCT_311_KG_V2B2_FAIL_CLOSED
- **stopping_wall:** V2B2_FAIL_CLOSED at the all-time low: 1 mode, 8.91 bpw, 311 KG.
- **sieve:** T1
- **why_peel:** L1: The run collapsed to one mode and was closed.; L2: Entropy collapse alone cannot make pass@k zero: the temperature map pi -> pi^tau preserves support for every finite tau>0.; L3: pass@k = 1 - E[(1-p)^k] > 0 iff the correct set still has positive mass, so the failure is support erasure by the update.; L4: A mixture floor pi_eps=(1-eps) pi+eps/N guarantees positive support with bounded KL cost.; L5: A true wall exists only if the pass@1 cost of the floor exceeds the pass@k recovery.
- **repaired_operator:** pi_eps = (1-eps) pi + eps/N with eps = 1/(10N) implies pass@k >= 1-(1-eps/N)^k > 0 for every correct token still in the support, and KL(pi||pi_eps) <= -log(1-eps) + eps log(N/(N-1)).
- **kill_gate:** Replay the 3-seed collapse run with the floor: if the pass@k=0 cases recover with <=0.2 pp pass@1 cost, the wall was support erasure; if not, the collapse is a genuine capacity limit.
- **yield:** HIGH
- **target_repo:** Moissanite-Labs/siliquant

### 9. FB-09 — Model-specializer stall on BC5CDR is class imbalance; balanced delta is the right objective
- **rank:** 9
- **domain:** ML / Model Specializer
- **citation:** cartography/frontier_portals.md:L6226
- **ids:** LPI-141; Portal 710; arXiv:2612.25603v2
- **stopping_wall:** Delta = max(0, M_opt - M_base) stalls on TNER BC5CDR (-5.94 pp raw; ~90% background tokens produce an FP+FN double penalty), Cochrane APO, and BillSum >32k.
- **sieve:** T2
- **why_peel:** L1: Raw metric decreases after specialization.; L2: With ~90% negatives, raw accuracy/F1 is dominated by the background class, so a real gain on entities can be hidden.; L3: The imbalance-invariant functional is the balanced mean M_bal=(TPR+TNR)/2 (or cost-sensitive risk with threshold tau*=N/(N+T)).; L4: Re-evaluate the same checkpoints under M_bal; the 4-agent loop itself is unchanged.; L5: The true wall is reference-free judging (Cochrane APO), not entity recognition.
- **repaired_operator:** Delta_bal = max(0, M_bal(opt) - M_bal(base)), M_bal=(1/2)(TP/T + TN/N). Equivalently Bayes threshold tau* = N/(N+T) for the cost-sensitive risk.
- **kill_gate:** Recompute BC5CDR from stored predictions: if Delta_bal >= +2 pp while Delta_raw <= 0, the stall is metric-only (promote with the new objective); if Delta_bal <= 0 too, keep the stall.
- **yield:** HIGH
- **target_repo:** Foundation-0/f0

### 10. FB-10 — Raw third difference is the wrong estimator; filtered jerk has an exact cubic SNR law
- **rank:** 10
- **domain:** Math / ML
- **citation:** cartography/UNLOCK_FRONTIER.md:L529
- **ids:** D3 Principle; HWI-608.3/609.1/618.1 at PI_IDEAS_LEDGER.md:L129-L131; Foundation-0/continuum#71@7e8e57d02412 (PI_IDEAS_LEDGER.md:L705)
- **stopping_wall:** Zero D3 gain on pure quadratics (T=0: 1.02-1.43x worse than AdamW); raw unfiltered Delta^3 collapses under noise.
- **sieve:** T2
- **why_peel:** L1: Raw Delta^3 is noise-dominated and useless.; L2: The difference kernel [1,-3,3,-1] amplifies white noise: ||Delta^3 delta||^2 = 20 sigma^2.; L3: Zero gain on quadratics is not a failure but the defining annihilation property: ker Delta^3 = span{1,n,n^2}.; L4: The usable object is a smoothed third derivative; the gain is governed by the cubic Taylor term 6 c3.; L5: On exactly quadratic losses there is no free lunch (true bedrock); beyond it the jerk penalty is the right regularizer.
- **repaired_operator:** J_sigma(theta) = (1/2)||S_sigma Delta^3 theta||^2 with S_sigma a 5-point Savitzky-Golay smoother (exact on cubics). SNR: cubic signal 6 c3 vs noise sqrt(20) sigma, so SNR>=1 iff c3 >= sqrt(5/9) sigma = 0.7454 sigma.
- **kill_gate:** On L(theta)=(1/2)theta^T H theta + c3 theta^3 with exact rational H and c3/sigma in {0,1,5}: predicted equal to AdamW at c3=0 (within 1%) and >=1% better at c3/sigma=5. Beating AdamW at c3=0 falsifies the quadratic-null bedrock; losing at c3=5 kills the repair.
- **yield:** HIGH
- **target_repo:** Foundation-0/continuum

### 11. FB-11 — One Pythagorean witness killed a universal isolation claim; the parent law is a discriminant classification
- **rank:** 11
- **domain:** Physics / Math
- **citation:** cartography/PI_IDEAS_LEDGER.md:L979
- **ids:** LPI-125 Wave-3 U-2; Wave-4 U-2 foundation-0/fractals#70@e7eaf31359dc (PI_IDEAS_LEDGER.md:L983); follow-up at L985
- **stopping_wall:** U-2 FALSIFIED (2,229 checks): 465 extremal, 38 reducible, 48 subextremal algebraic-unit boundaries; explicit Pythagorean witness (n,m,t,chi)=(2,1,3/4,24/25) with lower root (3-sqrt5)/2 and norm +1.
- **sieve:** T4
- **why_peel:** L1: A single witness refutes 'extremal points are isolated'.; L2: The witness is a rational point on the Pythagorean conic, so it is a boundary family, not an anomaly.; L3: The Kerr threshold is controlled by the cubic discriminant Delta = n^4(32n^2 - 27 m^2 t^2), not by a point set.; L4: The correct classification is by sign of Delta plus arithmetic of the index j, already shipped as 48,870 exact checks.; L5: The remaining wall is the 5-adic behaviour of the Kerr boundary, not the existence of the witness.
- **repaired_operator:** Classify (n,m,t) by sign(32n^2-27m^2 t^2) with fold chi* = 24 sqrt(6) n m/(27m^2+32n^2); test the 5-adic prediction v_5(j) = -2(a+1) for j=3*5^a against the physics0 defect.
- **kill_gate:** For a=0..10, compute exact v_5(t) on the Kerr boundary: if 0/11 match -2(a+1), kill; if >=9/11 match, promote the 5-adic law.
- **yield:** MED
- **target_repo:** Foundation-0/fractals

### 12. FB-12 — Looped-depth contraction was falsified because the fixed point is a mixture, not a contraction
- **rank:** 12
- **domain:** ML / Hone
- **citation:** cartography/CONVERGENCE_WEAVES.md:L497
- **ids:** CONV-C29-03; Hone#6 H14a-Contractive; P682 (frontier_portals.md:L5983); P602 DMO Jensen gap (frontier_portals.md:L5311)
- **stopping_wall:** H14a-Contractive: FALSIFIED_EVEN_WITH_CONTRACTION, logged as a doubly-falsified equilibrium wall.
- **sieve:** T3
- **why_peel:** L1: The state-contraction hypothesis failed.; L2: Looped LMs refine existing top-1 probabilities (42-68% of tokens) far more than they change top-1 (3-22%), so state norm is the wrong observable.; L3: The fixed point is a mixture r_d proportional to pi_d p_d, not a single map.; L4: The exact identity is the Jensen gap L_Exp-CE = L_DMO + KL(pi||r).; L5: At matched FLOPs longer CoT beats extra recurrence in 9/10 settings, which is an empirical limit, not an information-theoretic one.
- **repaired_operator:** Halting functional Delta_t = KL(pi_t||pi_{t+1}) + H(pi_t); halt at t* = min{t: Delta_t < eps and argmax stable}. KL(pi||r) >= 0 with equality iff pi=r is the exact certificate.
- **kill_gate:** On 3-seed looped Inkling, AUROC of Delta_t for pass@4 >= 0.85 and >= 0.1 above the contraction-norm baseline: if yes, replace the halting rule; if no, keep the contraction wall.
- **yield:** MED
- **target_repo:** Moissanite-Labs/hone

### 13. FB-13 — Erdos record constants are finite-product truncations; stationarity and exact LP decide whether the wall is optimal
- **rank:** 13
- **domain:** Erdos
- **citation:** cartography/PI_IDEAS_LEDGER.md:L1009
- **ids:** Erdos #311 V2-PASS record 0.81272134509199892; Erdos #1082 D(P)>79n/234 (PI_IDEAS_LEDGER.md:L1010); Foundation-0/math0#185@b6c35d7
- **stopping_wall:** liminf (-log delta(N))/N < 0.81272134509199892 (655-record product, exact optimum 0.812721345091998919348...) and D(P) > (79/234) n ~ 0.337607 n.
- **sieve:** T4
- **why_peel:** L1: A record bound is not a theorem about the limit.; L2: The 655-term product is a truncation of an infinite extremal object.; L3: The extremal problem is variational in one parameter a.; L4: Its stationarity is aF'(a)=F(a) with F(a)=sum_p log(1-p^-a), giving an exact algebraic equation for a*.; L5: If the limit constant has no closed form, the transcendental value is the true wall.
- **repaired_operator:** For #311: solve aF'(a)=F(a) exactly and Richardson-extrapolate the 655-term product. For #1082: write the extremal problem as a rational LP over triangle-free configurations and dualize; 79/234 is a feasible vertex, so compare with the exact LP optimum.
- **kill_gate:** #311: if the Richardson limit is >= 0.8127213 (no gain >= 1e-4), the wall is near-optimal; if lower, peel. #1082: if the exact LP optimum equals 79/234, the constant is a polytope vertex (true wall); if strictly larger, improve the bound.
- **yield:** MED
- **target_repo:** Foundation-0/math0

### 14. FB-14 — A printed corollary is false at one integer; exact normalization repairs the whole congruence family
- **rank:** 14
- **domain:** Number Theory
- **citation:** cartography/frontier_portals.md:L5698
- **ids:** Portal 652; arXiv:2608.18892; EXP-P9-PROKV-EXACTSOS-QUASIMOD-PHYSICS-BRAID; Foundation-0/math0#125
- **stopping_wall:** Printed Corollary 1.4 claims a Mersenne-prime congruence, but b_6(144)=792577 = 1 mod 3; the exact repair is 2^{dp-1} = (p+1)^p/2.
- **sieve:** T1
- **why_peel:** L1: One printed corollary fails at n=144.; L2: The failure is a factor-2 normalization slip, not a theorem failure.; L3: The repaired exponent identity is exact: 2^{dp-1} = (p+1)^p/2.; L4: Re-derive the whole family with the corrected normalization.; L5: The genuine wall is the p-adic valuation bound that survives the correction.
- **repaired_operator:** Exact checkable statements: b_6(144)=792577 and 792577 mod 3 = 1 (digit sum 37). For p=3 the repair gives 2^{dp-1}=32=2^5, so dp=6. Re-run the congruence for every Mersenne p with the corrected denominator.
- **kill_gate:** Exact integer computation for n<=144 and Mersenne p<=31: the printed form must fail exactly at n=144 and the repaired form must hold 100%. If the printed form also fails elsewhere, escalate to a full family erratum.
- **yield:** MED
- **target_repo:** Foundation-0/math0

### 15. FB-15 — Sexagesimal sine is a representation wall; the exact value is a cubic over Q(sqrt2,sqrt3,sqrt5)
- **rank:** 15
- **domain:** Bayt al-Hikma
- **citation:** cartography/PI_IDEAS_LEDGER.md:L254
- **ids:** B50 bayt-al-hikma#32@fcb385f3; kashi_cancellation_bit_loss_wall at PI_IDEAS_LEDGER.md:L456
- **stopping_wall:** Proven >2k+2-bit cancellation loses bits; exact base-60 sin 1 degree has 18 digits vs 17 in binary64.
- **sieve:** T2
- **why_peel:** L1: Fixed-radix cancellation loses bits.; L2: Binary64 has 53 mantissa bits, so any 18-digit sexagesimal value is not representable.; L3: The exact object is an algebraic number, not a floating-point decimal.; L4: sin 3 degrees is in Q(sqrt2,sqrt3,sqrt5), and s=sin 1 degree solves the exact cubic 4s^3-3s+sin3=0.; L5: The fixed-radix ulp floor is the true bedrock (Shannon precision).
- **repaired_operator:** sin 3 = sin(18-15) = ((sqrt5-1)/4)((sqrt6+sqrt2)/4) - (sqrt(10+2 sqrt5)/4)((sqrt6-sqrt2)/4) in Q(sqrt2,sqrt3,sqrt5). Isolate the root s in (0.01745,0.01746) by Sturm over rational interval enclosures of the radicals, then expand in radix 60 by x -> floor(60x), x -> 60x-floor(60x).
- **kill_gate:** Compute 10 sexagesimal digits exactly and compare with al-Kashi 0;01,02,49,43,11,14,44,16,26,18: match => the wall was representation-only; mismatch => historical erratum.
- **yield:** MED
- **target_repo:** Foundation-0/bayt-al-hikma

## Confirmed True Bedrocks (Calibration Controls — Do NOT Reopen)

### 1. TB-1
- **citation:** cartography/frontier_portals.md:L6044
- **statement:** Cell-probe lower bound for dynamic dictionaries: P[errs] OR seqProbes > (1/24) N lg lg N.
- **why_irreducible:** Unconditional information-theoretic depth-collapse bound; no basis, metric, or prototype choice is involved, so it must not be reopened.

### 2. TB-2
- **citation:** cartography/PI_IDEAS_LEDGER.md:L381
- **statement:** SOP-27 stop at Rice's theorem (LPI-62, cited 2604.11935).
- **why_irreducible:** Every non-trivial semantic property of programs is undecidable; any further 'why' is a computability bedrock, not a corpus gap.

### 3. TB-3
- **citation:** cartography/PI_IDEAS_LEDGER.md:L388
- **statement:** SOP-27 stop at Layer-3 Plancherel (LPI-63).
- **why_irreducible:** Plancherel for locally compact abelian groups is a completed theorem; peeling past it only restates harmonic analysis.

### 4. TB-4
- **citation:** cartography/PI_IDEAS_LEDGER.md:L654
- **statement:** Bedrock stop: |F_p^x| = p-1, the Teichmuller exponent governing Fermat, von Staudt-Clausen, Legendre and Kummer notches.
- **why_irreducible:** The multiplicative group of a finite field has p-1 elements; it is a finite-group fact, and the Kummer notches are consequences, not bypasses.

### 5. TB-5
- **citation:** scratch/portal_lsernau_abc_lean/atlas_wt_fermat_catalan_beal/graph/roadmap/Physics/classical-mechanics/flight-and-spaceflight/spacecraft-attitude-dynamics-and-control/bhat-bernstein-obstruction-to-continuous-attitude-stabilization-on-so3.md:L11
- **statement:** Bhat-Bernstein: no continuous globally stabilizing attitude feedback on SO(3) (and Brockett's obstruction for fewer inputs).
- **why_irreducible:** Topological: pi_1(SO(3)) = Z/2 forces the unwinding phenomenon; only discontinuous or hybrid feedback escapes, which is a design choice, not a missing theorem.

### 6. TB-6
- **citation:** scratch/portal_lsernau_abc_lean/atlas_wt_fermat_catalan_beal/graph/roadmap/Analysis/distributions/wavefront-sets-worked-capstone/wavefront-obstruction-for-opposite-boundary-values.md:L5
- **statement:** Schwartz impossibility: the product u_+ u_- has no distributional limit, so Hormander's zero-section exclusion cannot be dropped.
- **why_irreducible:** A classical impossibility of multiplying distributions; any multiplication must add structure (regularization, wavefront control) rather than prove the bare product exists.

### 7. TB-7
- **citation:** scratch/portal_lsernau_abc_lean/astra_unlocks/DEEP_GENERATIVE_PEEL_LPI149/SUMMARY_LPI151.md:L26
- **statement:** Entropy is only subadditive; F -> -log F gives exact additivity but entropy does not.
- **why_irreducible:** Subadditivity of entropy is a theorem with equality conditions; treating it as a fixable defect is a category error.

### 8. TB-8
- **citation:** cartography/frontier_portals.md:L828
- **statement:** P vs NP barriers: relativization (Baker-Gill-Solovay), natural proofs (Razborov-Rudich), algebrization (Aaronson-Wigderson).
- **why_irreducible:** Meta-impossibilities for whole proof classes; a new attempt must evade all three, which is a design constraint, not a wall to be 'peeled' by more compute.
