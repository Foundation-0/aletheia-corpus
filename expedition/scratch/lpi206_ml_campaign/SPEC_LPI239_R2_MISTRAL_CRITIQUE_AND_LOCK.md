# LPI-239 | Stage-2 Round 2 | Mistral adversarial critique and Stage-3 lock (Tidepool)

Round 2 of the dual-model ping-pong. Reviewer: `vibe/mistral-5-0-flash --thinking high`. Date: 2026-12-21.
Inputs read in full: Round-1 blueprint (Astra), Wave 2B SOP-25 x SOP-27 peel, LPI-242 arXiv excavation, LPI-241 Alpoge excavation, staged corpus receipt, plus the actual staged files on disk.
Verification engine: `/tmp/lpi239_r2_verify.py` run with `[REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3 -I -B`, FP64 central finite differences, zero bare asserts. Result: **87 checks, 0 failures**. Full receipt in section 8.

**VERDICT: `NEEDS_ROUND3_ARBITRATION`.** All Round-1 equations that I could test are mathematically correct (parameter counts, all manual adjoints including the pressure solve, the chord algebra, the codec margins). Four of the five attacks are confirmed with concrete numerical counterexamples and have exact drop-in repairs that preserve the 98,688 scalar parity. Three of those repairs modify equations Astra froze in Round 1 (section 3.3 preactivation, section 3.4 halt rule, section 8.1 data plan), so under the dual-model protocol they require a 3-minute Astra tie-break. Each dispute is narrow and fully specified both ways in section 7, so Stage 3 can compile immediately after arbitration. Nothing else is open.

Zero em dashes in this file. No Stage-3 compilation or training was started.

---

## 1. Task 1 | Independent audit of Astra's math, parameter counts, manual BPTT adjoints

### 1.1 Exact parameter count parity: VERIFIED, no discrepancy

Enumerated every array from the Round-1 definitions (script checks S1.1 to S1.8):

| Arm | Arrays | Scalars | FP32 bytes |
|---|---|---:|---:|
| Tidepool encoder block (x2) | 4x A[64,64], G,V[128,64], D[64,128], a,b[64] | 41,088 each | 164,352 each |
| Tidepool shared scan (x1) | U,G,V,D[64,64], a,b[64] | 16,512 | 66,048 |
| **Tidepool total** | 24 arrays | **98,688** | **394,752** |
| Baseline block (x2) | WQ,WK,WV,WO[64,64], WG,Wup[128,64], WD[64,128] | 40,960 each | 163,840 each |
| Baseline table + gains | E[257,64], 5 gains [64] | 16,768 | 67,072 |
| **Each baseline total** | 20 arrays | **98,688** | **394,752** |

Parity is exact across all three arms. I also re-verified the section 5.2 optimizer arithmetic by hand: row counts 2(576+2)+256+2 = 1,414, column counts 2(512+128)+256+128 = 1,664, 704 row pairs, 6 row singletons, 832 column pairs, and the b=1 allowance (128+8)*98,688 + 256*1,542 = 13,816,320 all check out. The section 7.1 tape arithmetic also checks: 34F + 1,792 + 6(15F + 81,920) = 2,524,928 B per lane with F = 16,384 B, and the FP64 solve save 2(2*32*64 + 32^2)*8 = 81,920 B per scan.

### 1.2 Manual adjoints: VERIFIED CORRECT against central finite differences

All checks FP64, central differences at h = 1e-6, nonlinear loss L(Y) = ||Y - T||_F^2 + <G, Y> so the test exercises real curvature, tolerance rel err < 1e-5 as required.

**Section 4.3 pressure solve adjoint (the critical one).** Setup: N = 7 sites, p = 5, lambda = 3.7, random U_c, random positive w. A = I_p + (lambda/N) U_c diag(w) U_c^T, Cholesky solve A Y = U_c. Astra's pullback:

- Z = A^{-T} Ybar (A symmetric), H_A = -sym(Z Y^T), Sbar = lambda H_A, lambda_bar = <H_A, S>_F
- U_c_bar = Z + (2/N) Sbar U_c diag(w), w_bar_i = u_i^T Sbar u_i / N

Results: **dL/dU_c max rel err 2.63e-07, dL/dw 1.09e-08, dL/dlambda 1.59e-08. All pass.** Both occurrences of U_c (the two Gram legs inside A, factor 2, and the RHS path, the Z term) are present and correct. No sign error, no transpose error, no missing factor of 2 or 1/N, no missing w-gradient term. I independently re-derived the pullback analytically before running the script and obtained the same equations.

Mutation testing (the harness must have teeth): dropping the Z term gives rel err 1.89, halving the factor 2 gives 1.14, flipping the sign gives 1.48, and dropping the symmetrization in H_A gives 1.88. All detected. One vacuous mutation worth recording: transposing Sbar is undetectable because Sbar = -lambda sym(Z Y^T) is symmetric by construction, so Sbar^T = Sbar. This is a property of the correct formula, not a gap in the test.

Also verified: solve residual ||A Y - U_c||/max(1,||U_c||) = 2.8e-16; with unit-norm columns and w <= 1 the eigenvalues of A lie in [1, 1+lambda] for both production lambdas 8 and 32 (measured [1.023, 1.628] and [1.092, 3.513] on the random instance, consistent with the trace bound lambda_max(S) <= tr(S) <= 1).

**Section 4.1 vector-op library.** All five adjoints pass: n(x) 3.7e-09, B(x) 3.0e-09, s(t) 6.2e-09, P_z y with respect to y 1.8e-09, and P_z y with respect to z including the denominator differentiation 8.5e-09. Astra's z-adjoint -a e - (z^T e)(y - 2az)/(z^T z) with a = z^T y/(z^T z) is correct; I re-derived it analytically as well.

**Section 4.2 scan recursion (step 1, the c/q/delta chain with the scan-2 Q rule).** Mini-chain z1 = n(z + cF), delta = ||z1 - z||, a = clip((delta-0.35)/0.15, 0, 1), Q = 0.50 + 0.47 a^2 (3-2a), c2 = Q*delta, loss = c2 + <g, z1>, with delta placed in the active region (measured delta = 0.4000, a = 0.3333). Adjoints vs FD: wrt z 1.2e-09, wrt F 1.3e-10, wrt c 2.1e-11. All pass. The flat-portion claim (dQ/d(delta) = 0 on a = 0 and a = 1) verified numerically (exactly 0.0 both). Note on notation: delta_i^2 means the chord at scan two, not a squared chord; the spec says so explicitly and the adjoint is consistent under that reading. I initially misread it as a square and re-derived; under the correct reading there is no missing factor of 2*delta.

**Controller fixtures (section 3.4).** Both reproduce exactly: second chord 0.30 gives Q = 0.50 and R_2 = 0.28125 (measured 0.28125); tangent forces of norm 0.98 from c = 3 give chords 1.1645, 0.5127, 0.4496, 0.4012, 0.3623 (spec: about 1.16, 0.51, 0.45, 0.40, 0.36), Q = 0.97, R_5 = 0.3515 > 0.34 so scan six executes. The chord identity delta^2 = 2 - 2/sqrt(1+||T||^2) and delta <= ||T|| <= c verified on 500 random tangent draws.

**Conclusion for Task 1:** Astra's manual BPTT is correct everywhere I could test it. No corrected equation is needed. The remaining untested adjoint paths (encoder reverse, baseline attention backward, optimizer) are covered by Round-1's own section 9.1 FD prerequisites, which I endorse and keep.

### 1.3 The 9x activation bound (section 3.5): algebraically TRUE, but it does not prevent collapse

The bound holds: h = g v with g in [1/4, 3/4], v in [1/2, 3/2] gives h in [1/8, 9/8], so max/RMS <= (9/8)/(1/8) = 9 and the per-channel panel RMS ratio is likewise <= 9. Verified on 2,000 random draws (worst observed 2.23; the extreme 9 requires one entry at 9/8 with all others at 1/8).

But the bound says nothing about effective rank, and Attack 3 (section 3 below) constructs a field that passes every current G3 statistic while being rank 1 across sites. The floor h >= 1/8 does bound the channel-energy participation ratio from below (about 3.1 for 64 channels), but it does not bound the rank of the site-by-channel activation matrix, which is what carries information. See section 3, Attack 3, for the counterexample and the repair.

---

## 2. Task 2 | The five adversarial attacks, executed

Each attack below gives: the concrete counterexample (all numbers from the verification script), the SOP-27 T1-T4 false-bedrock classification, and the locked drop-in repair.

### Attack 1 | "Pressure can erase the evidence": CONFIRMED for the pressure path

**Counterexample (script S7).** N = 64 sites, p = 32, one head, lambda = 8, w = 1 on observed sites 0..62 and w = 0.5 on the hidden query site 63. Context A has columns u_i = v_i (random, norm 0.9, mimicking ||B(q)|| < 1). Context B flips the signs of 28 of the 63 context columns: u_i = s_i v_i, s_i in {-1,+1}, query column unchanged.

- ||S_A - S_B||_F = 0.0 exactly (u u^T is invariant under u -> -u), so A_A = A_B exactly.
- The solve satisfies the per-column property Y_:i = A^{-1} u_i (verified), hence the pressure output at the query site is p_63 = R_63^T A^{-1} u_63, which depends on the context **only through S**. Measured: ||p_63^A - p_63^B|| = 0.0 exactly. The pressure field at any site is blind to the odd parity (sign) of every other site's column.
- The context sites' own outputs do flip (||p_0^A - p_0^B|| = 1.45, all 28 flipped sites verified), because the RHS path carries each site's own column. So the solve is injective in U_c overall, but a site's pressure input sees other sites only through their second moment.
- The signed first-moment field mu = (1/N) sum_j w_j u_j distinguishes the contexts: ||mu_A - mu_B|| = 0.117.

**LPI-241 O1 integration.** The Alpoge obstruction O1 (the variance-additive merge is non-associative and has no cancellation under negative signs) is exactly this phenomenon one level down: any second-moment-only aggregation of signed contributions structurally cannot recover odd-parity information. Script check S7.7 confirms u u^T = (-u)(-u)^T. O1 sharpens Attack 1 from a capacity concern to a structural statement: a pressure path built only on S cannot transport signed context, period. The directed stencil and encoder field C do carry signed information (they read z^0 directly), so the model as a whole is not blind; the defect is local to the pressure branch, which is the branch Round-1 advertises as its core primitive.

**T1-T4 classification.** T1 (prototype vs artifact): the counterexample is exact arithmetic on the solve inputs, not a training artifact. T2 (basis swap): sign flip is a gauge of the second moment but not of the first; the obstruction survives any basis change that preserves S. T3 (dual/inversion): the RHS path is the dual channel and it does carry own-column sign; the defect is specifically cross-site transport through A. T4: **CERTIFIED_BEDROCK** that the pressure field at site i is a function of (own column, S) only; **FALSE_BEDROCK_SUSPECT** for any claim that the Thomson-Schur solve alone transports signed context.

**Repair R1 (drop-in, zero new parameters, parity preserved).** Add a signed first-moment transport field alongside the even-moment pressure solve. Per head h, once per scan:

    mu_h = (1/N) * sum_j w_j u_jh                    (rotated space, O(Np) MACs)
    mu_i = concat_h ( R_ih^T mu_h )                  (unrotated per site, O(N p^2) MACs; uses R_ih^T R_jh = R_(j-i)h)

and change the section 3.3 preactivation from m_i = s(ell_i + 4 p_i + C_i) to

    m_i = s(ell_i + 4 p_i + C_i + mu_i)              (fixed coefficient 1.0)

Cost: H(Np + N p^2) = 2*(2,048 + 65,536) = 135,168 MACs per scan, about 64% on top of the pressure solve budget (419k FLOPs per scan) and about 13% on total scan cost; must be charged in the section 8.3 cost ledger. The gain modulation can alternatively ride the existing Value-Brake (multiply mu_i by beta_i or mean(v_i), both already computed) for a trainable gain with still zero new parameters; that variant is dispute D2 in section 7. The field breaks the sign symmetry (S7.6) and, via the relative-position form R_(j-i), adds directed odd-parity transport that the Gram cannot express.

### Attack 2 | "The controller can manufacture stillness": CONFIRMED, with an honest scope limit

**Counterexample (script S8).** Take any unit z and a radial proposal y = 0.7 z. Then d = P_z y = 0 (measured 8.7e-17), so F = beta B(d) = 0, T = cF = 0, z1 = z, delta = 0. The controller arithmetic then gives a = 0, Q = 0.50, c_next = 0, and R_2 = 0 <= 0.32, so the latch fires at scan 2 (the earliest legal latch). Placing this still state near a wrong codeword (z = n(E_0x7A + 0.05 noise), true byte 0x41) decodes to the wrong byte 0x7A with a top-2 gap of 9.28, and a full six-scan replay produces the identical state, so the Round-1 proximity certificate ("close to the six-scan output") holds while the answer is wrong. Round-1 section 3.4 admits this in prose ("Zero motion can permanently trap a bad guess") but the deployed latch rule does not guard against it.

**Scope limit, stated honestly.** No label-free rule can detect a confidently-wrong still state. What a label-free rule CAN do is guarantee that an early exit loses nothing relative to full depth. Round-1 already contains the instrument: a byte whose top-2 logit gap exceeds 32 R_k is decode-invariant over the remaining scans, by Cauchy-Schwarz on l_b = 16 E_b^T z (|delta l_b| <= 16 ||delta z|| <= 16 R_k, gap drift <= 32 R_k; constant re-verified in S8.5).

**Perrone P3 integration (superharmonic module inequality).** The arithmetic-rig module condition sum_y M(x,y) Q(y) <= Q(x) transfers as a potential-function pattern: define the codec residual energy Phi_k = sum_{i in J} min_b ||z_i^k - E_b||^2 and require lax non-increase along accepted transitions as an additional halt diagnostic. This is adoptable only as a runtime gate, not a proof, because training does not guarantee the inequality; I record it as an optional diagnostic, not a load-bearing certificate. Perrone's S4.2 information-loss obstruction (total composition not recoverable from per-path composites) is respected by Round-1's full six-scan BPTT and its exact replay oracle; no pairwise shortcut may be introduced in Stage 3.

**T1-T4 classification.** T1: the stillness construction is exact controller arithmetic, reproducible in a unit test of the actuator. T2: the certificate metric (proximity to full-depth output) is the wrong metric for correctness; it certifies stability, not quality. T3: inverting the halt rule from "small chord" to "small chord AND large own-logit margin" changes what is certified from stability to decode invariance. T4: **CERTIFIED_BEDROCK** that the chord envelope alone cannot distinguish wrong-still from right-still; **CERTIFIED_BEDROCK** that gap > 32 R_k implies decode invariance in real arithmetic.

**Repair R2 (drop-in, label-free, preserves the finite-horizon guarantee).** Change the latch rule in section 3.4 step 4 from "latch when 2 <= k < 6 and R_k <= 0.32" to:

    latch at scan k only if R_k <= 0.32 AND for every hidden site i the top-2 codec logit gap
    gap_i(z^k) > 32 * R_k * kappa_fp,  kappa_fp = 1 + 2^-17 (FP enclosure allowance)

The gap computation uses only the model's own logits (no test labels), runs only on scans where the cheap condition R_k <= 0.32 already holds (amortized cost near zero), and is read-only: it gates a continuous halting decision, it commits nothing. This is a deliberate, documented exception to "the external codec gets one read at the exit"; the read must be charged in the cost ledger. Extra halt conditions only delay exit, so the R_k envelope and every FP check in section 3.4 remain valid; the guarantee is strengthened, not broken. Script S8.4 verifies the gate blocks an uncertain moving state (gap 0.0 < 32*0.28 = 8.96). Confidently-wrong still states remain an **OPEN_BOUNDARY**: they exit early with the wrong answer, but full depth gives the same wrong answer, so the early exit itself loses nothing; the residual risk is model quality, which G2 measures.

**Tension flagged as dispute D1.** A hard margin gate can suppress nearly all early exits early in training (gaps start small; the threshold at R_2 = 0.28 is 8.96 logit units against a logit range of [-16, 16]), which collides with G5's requirement that at least 25% of easy windows exit at scan 2. Section 7 specifies both resolutions fully.

### Attack 3 | "The activation floor can hide low rank": CONFIRMED against the current G3

**Counterexample (script S6).** Build the panel field h_ij = alpha_i * beta_j over 64 sites x 64 channels with alpha in [0.5, 1.5] (site profile) and beta in [0.25, 0.75] (channel profile). This is realizable inside the legal ranges as g_ij = 0.5 alpha_i in [1/4, 3/4] and v_ij = 2 beta_j in [1/2, 3/2], so h = g v stays in [1/8, 9/8] (measured range [0.125, 1.125]). The site-by-channel matrix is exactly rank 1: every channel is a scaled copy of one site profile.

Current G3 statistics on this field, all passing:
- raw max/median per-channel RMS = 1.50 (< 20 required)
- raw max/RMS = 2.07 (< 20)
- centered max/median = 1.50 and centered max/RMS = 2.45, with nonzero centered median 0.147 (so the zero-denominator failure does not fire)
- every channel varies across sites, so the centered check that catches constant channels does not fire

New-guard statistics on the same field: participation ratio of the centered matrix = **1.0000**, max pairwise |correlation| between channel profiles = **1.000000**, spectral entropy = **0.0 bits**. A healthy random field scores PR = 31.3. So the current gates certify a rank-1 representation as healthy.

**Feng integration (Law-4 compliant).** Only the dossier-certified self-contained results are used, as diagnostic justification, never as load-bearing theory: Proposition 14.2 (all rank tests can pass simultaneously while modular error tends to 1) is the exact warning that rank-only diagnostics are insufficient, which is why the repair below uses energy concentration and correlation, not rank alone; the eq 12.4 correlation ceiling and the Appendix A exact optimum max gamma^2 = 4/d^2 supply the declared scale for pairwise shared-latent correlation ceilings (at d = 64, 4/d^2 ~ 0.001, so near-unit pairwise correlation is far outside any crossed-match optimum). Theorem 14.3, abc, ERH, Schanuel, mu(pi) = 2 and omega = 9/4 are **not used anywhere** in this spec, per the strict Law-4 ban.

**T1-T4 classification.** T1: the counterexample is a legal point of the g,v parameterization, not an artifact. T2: the metric swap is the core issue; max/RMS bounds amplitude, not diversity. T3: the dual view (channel-energy participation ratio) is bounded below by the floor (~3.1) but the site-profile rank is not, which is exactly the gap the current gates miss. T4: **CERTIFIED_BEDROCK** that section 3.5's bounds imply nothing about effective rank; **FALSE_BEDROCK_SUSPECT** for any implication from bounded activations to quantization robustness (Round-1 already disclaims this in prose; G3 as written does not enforce it).

**Repair R3 (drop-in, adds measurements to G3, no equation change).** Add to gate G3, computed on the centered site-by-channel activation matrix H~ (per encoder block, per shared-scan invocation, per baseline block, at initialization and at each scored checkpoint):

1. Participation ratio PR = (sum_k lambda_k)^2 / sum_k lambda_k^2 over singular values lambda_k = sigma_k^2 of H~. **Require PR >= 8** (of 64).
2. Max pairwise |Pearson correlation| between distinct channel profiles of H~. **Require <= 0.995** (declared ceiling informed by the Feng App. A scale 4/d^2; near-duplicate channels indicate crossed-match collapse).
3. Spectral entropy of the normalized lambda, reported; require >= 2.5 bits (of max 6) as a soft diagnostic, hard-fail only on PR and correlation.

Script S6.8 to S6.11 verify the rank-1 field fails all three new guards while a healthy field passes PR >= 8.

### Attack 4 | "The comparison can reward leakage or a weak baseline": CONFIRMED on both halves

**Half 1: the staged corpus violates Round-1's own staging requirements (script S11, direct disk audit).**

- `code_val.bin` is 110,977 B with 7 records from **1 distinct trajectory**, all from shard train-00250. Round-1 section 8.1 step 4 requires **at least 500,000 validation bytes and 20 validation trajectories**. Both fail. The staging script itself records "Shard 250 is too small to reach 1 MB."
- `code_train.bin` has 259 records but only **36 distinct source trajectories**, with up to **18 rows from a single trajectory**. Each row serializes the full message list, so rows from one trajectory at different assistant steps duplicate their entire cumulative prefix. Round-1 section 8.1 step 2 says "Retain only the longest conversation per trajectory"; the staged data did not implement this.
- The receipt admits "Shared text or task relationships are not ruled out" between train and val, and the Round-1 window-level protections (64-byte windows, within-split dedup, 32-byte substring exclusion of train windows matching val) were not applied at staging time at all; the staged files are raw records.
- Val supports at most ~1,734 raw 64-byte windows before any dedup or exclusion, against the required >= 512 after filtering. The margin is unsafe.
- The visual side is clean: 4,096 train tiles (2,048 easy / 2,048 hard) and 512 val tiles (256/256), each tile 16 patches of 8x8 continuous float32 in [-1, 1], layout [tile][patch_row*4+patch_col][pixel_row*8+pixel_col], matching the receipt.

**T1-T4.** T1: artifact-level, verified from MANIFEST.json rows_used and the offsets files. T2: the metric swap is bytes-vs-trajectories; 8.39 MB of train bytes over 36 trajectories is a much smaller effective dataset than the byte count suggests, and prefix duplication lets all arms memorize shared prefixes. T3: the dedup inversion (keep longest conversation per trajectory, or keep only non-overlapping spans) is the exact repair direction. T4: **CERTIFIED_BEDROCK** that the staged corpus does not meet the Round-1 section 8.1 thresholds; any Stage-3 score produced on it is invalid for the preregistered comparisons.

**Repair R4 (drop-in, entirely outside the training binary).** Restage before any Stage-3 run:
1. Trajectory-level dedup: group all eligible rows by source_trajectory_sha256, keep only the longest conversation (max assistant_step) per trajectory, per Round-1 section 8.1 step 2. This removes the cumulative prefix duplication within each split.
2. Validation volume: pull additional pinned shards (the task suggests train-00240..00254; Round-1's own plan is a hash-mod-10 split over all eligible rows) until val reaches **>= 1,000,000 bytes and >= 20 distinct trajectories** (the stricter of the task and Round-1 thresholds), with train refilled from further shards to keep the combined 5,000,000 to 8,000,000 payload byte band.
3. Implement the Round-1 window protections in the C++ pre-flight data-audit mode (or in the staging script): 64-byte windows from assistant-message spans, within-split exact dedup, removal of any train window sharing a contiguous 32-byte substring with any val window, verified zero intersection by exact byte comparison, requiring >= 4,096 train and >= 512 val windows after filtering.
4. Re-freeze MANIFEST.json and SHA256SUMS; record the new hashes in the Stage-3 manifest. The split-rule choice (hash-mod-10 over all shards vs shard-banded val) is dispute D3.

**Half 2: baseline fairness audit.** The AR and MDLM baselines are architecturally fair (same d, H, p, geometry, rotations, kernels, parameter count, gradient clip, data order) but carry three unverified strength risks that could manufacture a Tidepool win:
- AdamW beta_2 = 0.95 (section 6) is nonstandard against the 0.999 default; under a 220 s budget it adapts faster but noisier, and nobody has measured which regime favors the baselines here.
- Peak LR 0.002 * f_t for a from-scratch 98k-param model is plausible but untested; the tied table init N(0, 0.02^2) gives near-uniform initial logits, so the baselines must additionally learn their output table while Tidepool's codec is fixed. That asymmetry is inherent to the treatment, but its magnitude depends on the table init scale and LR.
- No baseline hyperparameter has been piloted; the 6 x 10 s warm-up strips are currently specified only for thread-count selection.

**Repair R5 (drop-in, preregistered).** Extend the warm-up strips into a baseline-strengthening pilot: before the primary timed run, sweep each baseline arm over LR x {0.5, 1, 2, 4} and beta_2 in {0.95, 0.999} on a fixed pilot panel drawn from training data only, adopt the best config per arm by pilot loss, log the full sweep in the manifest, and freeze it before any held-out score is read. Keep the trained-unigram BPB and nearest-patch null (already in section 9.2) as absolute floors so no arm can pass G2 on a weak baseline. Any post-hoc baseline change after seeing held-out scores invalidates the comparison.

### Attack 5 | "The memory and FLOP model can fail on silicon": PARTIALLY CONFIRMED, arithmetic mostly sound

Verified arithmetic (script S10): the shared scan block is 66,048 B, which **exceeds the 48 KiB (49,152 B) L1d**, so the full scan block cannot be L1d-resident; it fits the 512 KiB L2 design limit easily, and all Tidepool weights (394,752 B) fit L2 while two packed copies (789,504 B) do not, exactly as Round-1 states. The eight training tapes total 20,199,424 B = 19.26 MiB, exceeding the 16 MiB L3 design limit (Round-1 admits this). The inference loop allocation 451,072 B fits 512 KiB; model plus loop 779,776 B exceeds L2 but fits L3. The W4 payload arithmetic 98,304*(18/32) + 384*4 = 56,832 B and the 18 B per 32-scalar group cost (16 B codes + 2 B binary16 scale) check out. The section 7.2 register tiling is arithmetically consistent: M = 8 rows x 2 ZMM output vectors = 16 accumulators plus broadcast and weight registers stays well under 32 ZMM; the K = 64/128 weight panels are 8,192/16,384 B as stated.

Findings and required additions:
1. **L1d residency claim needs scoping.** Round-1's hot-loop capacity argument holds at L2, not L1d. Repair R6a: tile the scan so the active matrix (U, or G, or V, or D, each 16,384 B) plus the active activation panel fits L1d, and report L1d-resident vs L2-resident bytes separately in G1 via the hardware counters Round-1 already mandates.
2. **FP64 solve throughput on i9-11900H is unmeasured and is the largest latency risk.** The i9-11900H is a Tiger Lake-H part: AVX-512 is enabled and FP32 FMA downclocking is modest (unlike Skylake-X), but client Tiger Lake parts have historically reduced FP64 AVX-512 throughput relative to FP32. The pressure solve is FP64 by contract. Repair R6b: add a pre-flight FP64 FMA microbenchmark (achieved FP64 FLOP/s vs FP32, plus frequency and throttle logging already required by section 7.2 item 4); if the FP64 solve exceeds 15% of measured scan time, report it in G1 and keep the FP64 contract (do not silently switch precision); any FP32-with-refinement variant is a separate preregistered experiment.
3. **W4 G32 vs the Wave 2B rotation-distortion inequality: consistent, with one accepted risk.** Round-1 section 7.3 uses unrotated symmetric RTN W4 G32, which matches Wave 2B D1's default (identity, or group-constrained H = direct-sum H_32). The Wave 2B exact inequality (A) (D_H < D_0 iff A_g + L_g < 0) and its exact rational counterexample (D_0 = 0, D_H = 16/49 and the inverse) certify that any cross-group rotation such as H128 has a checkpoint-specific sign, so Round-1 is right not to enable H128. The accepted risk: Wave 2B D1.3 recommends training the quantized operator inside the loss, while Round-1 defers W4 to post-training and labels low-bit quality a hypothesis; G4 is the kill gate for that risk and I keep it unchanged.
4. **Tape traffic:** 19.26 MiB of tapes per update round-trip streams from RAM by design; at realistic bandwidth this is milliseconds per update and not a blocker, but G1 must report measured tape bandwidth and the optimizer ratio (already required < 0.15).

**T1-T4.** T1: all numbers reproduced from the spec's own ledger and the disk. T2: the metric swap is L2-resident vs L1d-resident; the spec's capacity table conflates them in one place (the hot-loop paragraph). T3: no dual inversion available; silicon measurement is the only arbiter, hence R6b. T4: **CERTIFIED_BEDROCK** for the byte arithmetic; **OPEN_BOUNDARY** for achieved FP64 throughput, cache behavior and downclocking until the pre-flight microbenchmarks run.

---

## 3. Task 3 | External codec upgrade and dual-modality alignment

### 3.1 Byte codec under Perrone's conjoint dichotomy: sound, margin certified

Round-1 section 2.1 maps byte b = 16a + c to E_b = (1/2)[e_a, e_c, e_{a xor c}, e_{a xor m(c)}] with m(c) = ((2c) mod 16) xor (3[c >= 8]). Script S2 verifies exhaustively: m(c) is exactly multiplication by x in GF(16) = GF(2)[x]/(x^4+x+1); c -> c xor m(c) = (1+x)c is injective (1+x invertible modulo the irreducible x^4+x+1); any two of the four slots recover (a, c) for all 256 bytes x 6 slot pairs; all codewords are unit norm; the max off-diagonal inner product is exactly 1/4; the min pairwise distance is exactly sqrt(3/2) = 1.224744871392; the nearest-codeword decoding margin is exactly **sqrt(3/8) = 0.612372435696**; exhaustive round trip passes; argmax_b E_b^T z equals nearest codeword on 200 random sphere points; 3,000 random perturbations below the margin all decode correctly.

Perrone integration: the encode map b -> E_b is injective, so by Proposition 3.40 / Theorem 3.41 (over the arithmetic rig, conjoints exist exactly for injective functions) the codec sits on the conjunctive side of the dichotomy: an exact adjoint-style inverse exists, and nearest-codeword decoding preserves byte identifiability for every perturbation of norm below sqrt(3/8). The decode map (sphere -> 256 bytes) is the non-injective quotient direction; per the lumpability chirality warning (P5) I document the directions explicitly: encode is injective (strong direction), decode is a Voronoi quotient (exact lumpability wrt the codebook partition by construction, lossy direction). Beyond the margin, decoding can flip; that is a declared distortion boundary, not a hidden one. No change to section 2.1 is required.

### 3.2 Continuous 2D visual codec for the actually staged data: specified, zero learned parameters

Round-1 section 2.2 specifies binary 16x32 sprites, but the staged corpus is continuous 32x32 grayscale tiles in [-1, 1] split into 16 patches of 8x8 float32 pixels. The Round-1 sprite codec therefore does not match the staged modality and must be replaced for Stage 3. Design goals: zero learned parameters, no change to any core weight, same N = 64 sites on S^63, same corruption interface, external loss and metrics.

**Primary codec (per-pixel circle codec, one 8x8 patch = one canvas).** The staged layout gives 16 patches per tile; take one 8x8 patch as one 64-site canvas on the 8x8 grid geometry Round-1 already defines (west/east/north/south stencil, grid RoPE). Site i holds pixel value v_i in [-1, 1] encoded as

    E(v) = v * e_0 + sqrt(1 - v^2) * e_1   in S^63   (coords 0,1 used; 2..63 zero at encode)

Decode from an arbitrary unit z (the core moves states off the curve): r = hypot(z_0, z_1); if r < 2^-20 decode v = 0 and flag the site; else v_hat = clip(z_0 / r, -1, 1). This is nearest-point-on-circle decoding in the (e_0, e_1) plane. Script S9 verifies: exact round trip on 201 values; under perturbation ||z - E(v)|| <= eps the value error is at most ~0.36 eps (measured worst ratios 0.32 to 0.36 for eps in {0.01, 0.05, 0.1, 0.2}), so the codec has a Lipschitz-1 readout with margin proportional to latent error, the continuous analogue of the byte margin sqrt(3/8).

Loss and metrics stay external: hidden-site MSE (or fixed-variance Gaussian NLL) on v_hat vs v, reported as MSE and PSNR = 10 log10(MAX^2 / MSE) with MAX = 1 declared in the manifest (values live in [-1, 1]). The forward corruption is unchanged (variance-preserving ambient Gaussian then sphere projection); the terminal-noise branch never reads the target, exactly as for bytes. One tile = 16 canvases, giving 65,536 train and 8,192 val visual canvases from the staged files with zero re-staging.

**Alternative (DCT-coefficient variant, documented not adopted).** Same canvas, but site i holds the i-th 2D-DCT coefficient of the patch, each coefficient read through its own circle codec with a fixed a-priori scale table (zero learned parameters, table frozen in the manifest); decode applies the inverse DCT. This spreads information across all 64 coords per site instead of 2. It was not adopted because the per-pixel variant needs no scale table and matches the staged [patch][pixel] layout directly; either variant leaves every core weight untouched, which is the requirement that matters.

**Weight-sharing statement.** The core (encoder A_j, G, V, D, a, b; scan U, G, V, D, a, b) processes whatever unit vectors the external codec writes. Byte canvases and visual canvases differ only in the codec tables and the external loss, so the same 98,688 scalars run both modalities with not a single weight changed, satisfying the LPI-238 x LPI-239 x LPI-242 boundary requirement. G6 (modality swap) keeps its bitwise-replay requirements and adds: visual round-trip PSNR at initialization reported as a codec sanity floor, and zero observed-site changes across the text/image/text replay.

---

## 4. Dossier integration summary (the four post-Round-1 inputs)

- **Wave 2B SOP-25 x SOP-27:** the exact rotation-distortion inequality (A) and the T4 absorbing-mask obstruction are integrated in Attack 5 (identity-rotation W4 default confirmed correct) and Attack 2 (the still-state construction is the continuous analogue of the absorbing fixed point; the margin gate is the revisable-decision repair). The D2 median-floor condition (D) informs the G3 centered checks, which I showed are necessary but not sufficient (Attack 3).
- **LPI-242 (Feng):** only self-contained verified operators are used, as diagnostics: Prop 14.2 and the eq 12.4 / App. A 4/d^2 ceilings justify the G3 correlation guard (Attack 3); the two-error fixed-point bound R/r >= (1-eps^2)(q - log2(1+eps))/(q+b) is adopted as the pre-flight accumulator audit formula if any fixed-point SIMD path is ever introduced (the FP64 Gram contract makes it dormant for now). Strict Law-4 ban respected: Theorem 14.3, abc, ERH, Schanuel, mu(pi) = 2, omega = 9/4 appear nowhere load-bearing. One adversarial note from checking the Perrone transfer honestly: the pressure solve (I + lambda S) Y = U_c is a resolvent fixed point in the Kleene-star sense (Y = U_c - lambda S Y), but its Neumann series diverges at the production lambdas 8 and 32 (lambda_max(lambda S) up to 32 > 1), so the direct Cholesky solve Round-1 mandates is not just an implementation choice, it is required; the series reading must not be smuggled into any Stage-3 shortcut.
- **LPI-242 (Perrone):** Thm 3.41 / Prop 3.40 integrated in section 3.1 (injective encode, certified margin); P3 superharmonic modules integrated as an optional runtime diagnostic in Attack 2; P5 chirality documented for both codecs; the S4.2 information-loss obstruction recorded as a binding constraint on any looped-scan shortcut (full six-scan BPTT only); P1 resolvent fixed point integrated with the divergence caveat above.
- **LPI-241 (Alpoge):** O1 integrated as the structural sharpening of Attack 1 (second-moment merge cannot cancel odd parity; verified numerically). P2 (submodular Suffix-KKT guard) assessed and **not adopted**: Round-1's section 5.3 allocation is a deterministic function of the frozen LR schedule with greedy marginal assignment that is already exactly optimal for its separable surrogate, so there is no data-derived degree function for a runtime submodularity gap check to attach to; recorded as OBSTRUCTION with that reason. P5 (the FL/Schur recurrence is the same rank-2 bordered-Gram Schur complement as the JSP-000546 spectral input) adopted as one additional pre-flight check: compute the pressure inverse three independent ways (Cholesky, the B_j determinant recurrence already in section 9.1, and the bordered-Gram Schur complement) on exact rationals at p = 1..8 and require agreement.

---

## 5. Updated preregistered kill gates G1 to G6 (Stage-3 edition)

Changes relative to Round-1 are marked [R2]. Everything not marked is unchanged from Round-1 section 9.3.

- **G1 Training productivity.** Unchanged thresholds (>= 2,000 sites/s, >= 20% of the faster baseline, >= 1 complete period, optimizer ratio < 0.15, successful wall and compute matching). [R2] Add: report L1d-resident vs L2-resident bytes per scan (Attack 5, R6a); report achieved FP64 FLOP/s from the pre-flight microbenchmark and the FP64 solve share of scan time (R6b); charge the R1 mean-field transport and any R2 margin-gate reads in the cost ledger.
- **G2 Predictive quality.** Unchanged (B_Tide <= min(B_AR, B_MDLM) + 0.25 bits/byte and >= 0.10 better than unigram; hole accuracy and UTF-8 clauses). [R2] Precondition: scores are valid only on the R4-restaged corpus; any run on the current staged files is invalid for G2. [R2] Baselines must have passed the R5 strengthening pilot, frozen before held-out scores are read.
- **G3 Outliers.** Keep all Round-1 clauses (raw maxima < 20, raw max-to-median <= smaller baseline + 1, centered < 20, zero denominator fails, top-1% energy share logged). [R2] Add the R3 effective-rank guard: participation ratio >= 8 and max pairwise channel |correlation| <= 0.995 on the centered site-by-channel activation matrix, at initialization and at both co-primary checkpoints, every block and scan; spectral entropy >= 2.5 bits reported as a soft diagnostic.
- **G4 Native W4 robustness.** Unchanged (K <= 0.030 nats and <= min baseline + 0.003; Delta <= 0.05 bits and <= min baseline + 0.01; per-hole accuracy, distinct-2, payload equality clauses). [R2] Note: G4 remains the kill gate for the accepted post-training-only quantization risk (Attack 5 item 3).
- **G5 Adaptive relaminarization.** [R2] Modified per dispute D1 (section 7): under option A (hard margin gate) the exit-rate thresholds (>= 25% easy exits at 2, k_e <= 3.6, k_h - k_e >= 0.5) must be re-derived from a pilot before the primary run; under option B (certify-only) the Round-1 thresholds stand and every exit is labeled CERTIFIED (gap > 32 R_k kappa_fp, decode provably invariant, zero flips required on replay) or UNCERTIFIED (replayed at full depth, flips counted and reported, rate reported). Both options keep: no endpoint bound violations, accuracy and CE loss vs six scans on each panel, the >= 1.10x realized throughput clause, the reversed-depth equal-work null with the 0.005 bits clause, and fixed depths 2..6 published.
- **G6 Modality swap.** Keep all Round-1 clauses. [R2] Replace the binary-sprite panel with the staged continuous tiles under the section 3.2 circle codec: zero clean round-trip errors on bytes, visual MSE/PSNR reported against the declared MAX = 1, hidden-pixel accuracy replaced by hidden-pixel MSE with a preregistered threshold set from the initialization codec floor, bitwise identical text logits across text/image/text replay, zero observed-site changes, unmodified weight hash verified before, between and after modalities.

---

## 6. Stage-3 build contract (what is locked, what changes, pre-flight)

**Locked without arbitration (verified in this round):**
1. All dimensions, parameter counts and the 98,688 parity (section 1.1).
2. All manual adjoints in sections 4.1, 4.2 (tested chain) and 4.3, exactly as written in Round-1 (section 1.2). No corrected equation is needed.
3. The chord algebra, controller fixtures, Q rule and R_k envelope arithmetic (section 1.2).
4. The byte codec section 2.1 including the sqrt(3/8) margin (section 3.1).
5. The optimizer arithmetic of section 5.2 and the tape/memory ledger arithmetic of section 7.1 (re-verified).
6. The W4 G32 identity-rotation default and payload arithmetic (Attack 5).
7. The continuous visual codec of section 3.2 (new, replaces the binary-sprite codec for the staged data).

**Changes requiring the Round-3 tie-break (each fully specified both ways in section 7):** D1 halt-rule shape (Attacks 2), D2 mean-field gain (Attack 1), D3 validation restage rule (Attack 4). Default recommendations: D1 option B (certify-only), D2 option A (fixed coefficient 1.0) or B (beta_i modulation) per Astra's preference, both parity-preserving; D3 option A (hash-mod-10 over all shards, Round-1's own plan) with the task's shard band 00240..00254 as the fallback.

**Pre-flight checklist added to Round-1 section 9.1:**
1. FP64 FMA throughput microbenchmark on the actual i9-11900H, with frequency and throttle logging (R6b).
2. Three-way exact-rational pressure-inverse agreement: Cholesky vs B_j determinant recurrence vs bordered-Gram Schur complement, p = 1..8 (LPI-241 P5).
3. Data-audit mode implementing the R4 window protections, run on the restaged corpus, thresholds >= 4,096 train / >= 512 val windows, >= 1 MB val, >= 20 val trajectories, zero 32-byte train/val intersections.
4. Baseline-strengthening pilot R5 executed and frozen before the primary run.
5. Codec exhaustive tests extended to the circle codec: round trip on a declared grid of values, perturbation-error slope <= 1 verified (measured ~0.36).

**Explicit non-goals for Stage 3:** no H128 or any cross-group rotation; no QAT (post-training W4 only, G4 is the gate); no Neumann-series or fixed-point iteration shortcut for the pressure solve (diverges at production lambda); no pairwise per-path composition shortcut in the scan loop (Perrone S4.2); no use of Feng Theorem 14.3 or any number-theoretic headline claim anywhere.

---

## 7. The three narrow disputes for the 3-minute Round-3 tie-break

**D1 | Halt-rule shape (Attack 2 repair R2).** Round-1 froze the latch as "R_k <= 0.32" only.
- Option A (hard gate): latch only if R_k <= 0.32 AND all hidden gaps > 32 R_k kappa_fp. Strongest certificate (every exit decode-invariant), but suppresses early exits while gaps are small and forces re-derivation of G5's exit-rate thresholds from a pilot.
- Option B (certify-only, recommended): exits follow the Round-1 chord rule; each exit is labeled CERTIFIED when gap > 32 R_k kappa_fp (decode provably equals the six-scan decode; zero flips required on the full-depth replay) or UNCERTIFIED otherwise (replayed, flips counted and reported). Preserves G5 thresholds, adds a strict correctness layer, keeps the codec read amortized and read-only.
- My recommendation: B. The dispute is only about G5 threshold semantics, not about whether the margin check exists.

**D2 | Mean-field gain (Attack 1 repair R1).** The signed first-moment field mu_i must enter the section 3.3 preactivation with some gain.
- Option A (recommended): fixed coefficient 1.0, m_i = s(ell_i + 4 p_i + C_i + mu_i). Zero new parameters, simplest BPTT (one extra additive path).
- Option B: modulate by the existing Value-Brake, m_i = s(ell_i + 4 p_i + C_i + beta_i * mu_i) (or mean(v_i)). Still zero new parameters and parity-exact, gives a trainable gain through weights that already exist, at the cost of coupling the transport gain to the brake.
- Not offered: a fresh trainable scalar per head, because +2 scalars breaks the 98,688 parity that the whole experiment is built on.

**D3 | Validation restage rule (Attack 4 repair R4).** The staged val (110,977 B, 1 trajectory) is invalid under Round-1 section 8.1 regardless.
- Option A (recommended): implement Round-1's own plan, hash-mod-10 split over all eligible rows from all pulled shards, trajectory-level dedup (longest conversation per source_trajectory_sha256), val >= 1 MB and >= 20 trajectories, train refilled to the 5-8 MB combined band.
- Option B: keep the staged shard-banded design and pull shards train-00240..00254 for val (the task's suggestion), with the same dedup and thresholds.
- Both options include the window-level protections (64 B windows, within-split dedup, 32 B substring exclusion, >= 4,096/>= 512 windows). The dispute is only about the split rule, and both converge on identical thresholds.

---

## 8. Verification receipt (summary; full output retained in session scratchpad)

Engine: `/tmp/lpi239_r2_verify.py`, run as `[REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3 -I -B`, NumPy 2.5.5, FP64, zero bare asserts, all outcomes recorded through a check() helper. **87 checks, 0 failures.**

| Block | Checks | Result |
|---|---|---|
| S1 parameter parity | 8 | 98,688 exact on all three arms; block subtotals exact |
| S2 byte codec | 10 | GF(16) map, two-slot recovery, dmin = sqrt(3/2), margin = sqrt(3/8), round trips, 3,000 sub-margin perturbations |
| S3 pressure adjoint | 10 | rel errs 2.6e-07 / 1.1e-08 / 1.6e-08; four mutations all detected; eigenvalue bounds |
| S4 vector-op adjoints | 5 | all < 1e-8 rel err including the P_z z-denominator term |
| S5 scan chain + fixtures | 9 | chain adjoints < 1.3e-09; both section 3.4 fixtures reproduce exactly |
| S6 9x bound + rank collapse | 11 | bound holds; rank-1 field passes all current G3 stats, PR = 1.0, corr = 1.0 |
| S7 Attack 1 | 7 | ||dS|| = 0 exact, query pressure output identical, ||dmu|| = 0.117 |
| S8 Attack 2 | 5 | still-state latch at scan 2 on wrong byte; margin gate blocks uncertain state |
| S9 circle codec | 5 | exact round trip; value error <= 0.36 eps |
| S10 cache arithmetic | 8 | L1d/L2/L3 relations and W4 payload verified |
| S11 corpus audit | 9 | val 110,977 B / 1 trajectory; train 259 records / 36 trajectories / max 18 per trajectory |

Temporary files: `/tmp/lpi239_r2_verify.py` and `/tmp/lpi239_r2_verify_output.txt` are deleted after this report is written, per the task rules. Nothing was written inside `expedition/` except the two required output files.
