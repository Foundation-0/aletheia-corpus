# REPORT W19-HONE-VERGE-DIFFUSION-LOOPS (LPI-232)

**Excavation of the looping accuracy/quality-amplification mechanisms in `Moissanite-Labs/hone` and `Foundation-0/verge`, and across our past work, for integration into Diffusion Synchronous Scan Cycles.**

Every dynamical claim below is backed by `scripts/verify_hone_verge_diffusion_loops.py`: **76/76 checks PASS**, exact rational arithmetic, `0` floats, `0` bare asserts, three interpreter modes byte-identical (`-I -B`, `-I -O -B`, `-I -B -W error`), SHA-256 `4f51a6fa60bfc9953cc3b473ee0b0a7c4eed460dcc0e33e784135192fefb9bed` over `w19loops_r4/out_{A,B,C}.txt`.

---

## 0. Provenance (SOP-9: every branch, every open PR)

Local clones were absent for both repos (`find $HOME/Projects -maxdepth 4 -iname '*hone*' -o -iname '*verge*'` returned only unrelated `convergence` files). Both were cloned read-only into `scratch/lpi206_ml_campaign/w19loops_src/` and every non-main branch was enumerated.

| Repo | Default branch HEAD | Examined branches / PRs |
| --- | --- | --- |
| `Moissanite-Labs/hone` | `main @ 33048ee0166341e3f8a39d70113ed7f98fd3aed3` (`2026-12-15`, merge of PR #23; pushed `2026-12-16T03:13:20Z`) | Open PRs #1, #6, #11, #12, #16, #17, #18, #19, #24 plus all `origin/feat/*`, `origin/fix/*`, `origin/dvn/*` branches. Read in depth: #16 `feat/loopsplit-pcwsc-doorbell-braid @ 0fe3946`, #19 `feat/tikhonov-whitened-spectral-dmo-certs @ 273a08f`, #24 `feat/shifted-e8p-and-woodbury-readout @ 886257a`, #6 `feat/hone-0-scale2-braided @ 831c08d`, and `feat/exact-quant-stability-cayley-gap @ 7c01a0c` |
| `Foundation-0/verge` | `main @ 4d22f22ca9e0e760af16ea575ab65a827a9ab510` (`2026-12-13`, merge of PR #16; pushed `2026-12-20T07:54:17Z`) | Open PRs #13, #15, #17 to #31 plus all `origin/feat/*`, `origin/fix/*`, `origin/dvn/*` branches. Read in depth: #26 `feat/m13-lmi-lakatos @ 626741b`, #25 `fix/suite-a-lakatos`, #13 `feat/physics-conservation-obstruction-braid-lean` |

Supporting sibling repos read for this report: `siliconcordat/weft`, `aska-physical/heat-diffusion-cranknicolson-certs` (both cloned read-only into the same scratch directory), plus the local expedition records cited inline.

---

## 1. What the two repos are, stripped of names

**hone** is a fixed-point refinement engine. A weight-tied operator `T_theta` is iterated on a continuous latent canvas until a relative residual is small, with an exact constraint projection inside the loop, delta-sparse propagation, halting gates, and an implicit-adjoint training path. It is a synchronous scan `x_{k+1} = Pi_C((1 - alpha) x_k + alpha T_theta(x_k))` with an adaptive clock.

**verge** is a certificate engine for the boundary between proof and counterexample. Its central loop is Lakatos tightening: a conjecture is proved (exact `SOS`) or refuted (exact primitive-integer witness), the witness expands a subspace, and the parameter is tightened to the exact boundary. Around it sit exact buckling scans, interval enclosures and compression quotients.

Both are, in bare terms, **iterated maps with a certificate attached to each iteration**. The question this report answers is which certificate makes the iteration improve quality and which certificate is decorative.

---

## 2. hone: the loop mechanisms

### 2.1 H3/H4 contractive refinement core (`hone/refine.py:290-622`)

The registered operator and halting rule (`docs/PREREGISTRATION.md:49-53`):

```
x_{k+1} = T_theta(x_k, c)
halt at K = min { k <= K_max : ||x_k - x_{k-1}||_2 / (||x_{k-1}||_2 + eps) < tau }
||x_K - x*|| <= L/(1-L) ||x_K - x_{K-1}||      (Banach envelope, L in (0,1))
```

The architecture doc adds the damping (`docs/ARCHITECTURE.md:73`):

```
x_{k+1} = Proj_{S^{d-1}}( (1 - alpha) x_k + alpha F_theta(x_k, c) ),   alpha in (0,1)
```

with "spectral regularisation ... bounded scalar gains gamma < 1" targeting empirical Lipschitz contraction `L < 1`.

The core's exact ingredients (`refine.py`):
- residual `r_k = ||x_k - x_{k-1}|| / (||x_{k-1}|| + eps)` (line 553);
- ACT halting probability `p_k`, clipped to the remaining mass, with `sum_k p_k = 1` (lines 574-593);
- the halting gate `sigmoid(w_h^T x_hat_k + c_r log(r_k) + b_k)` (lines 569-573);
- delta-sparse gate `|Delta x_{k,i}| > eps * rms(x_{k-1})` with a matched random-mask null (lines 427-446);
- exact proximal projectors `Pi_C` for affine conservation `Pi(x) = x - A^T (A A^T)^{-1} (A x - b)` (lines 71-91), sphere radius, zero-sum and typed-sphere constraints (lines 118-142);
- implicit adjoint / phantom-gradient (JFB) path (lines 530-607).

**Lean bedrock** (`lean/HoneCore/ContractiveRefinement.lean:17-232`, 11 public theorems per the module table at `docs/PREREGISTRATION.md:213`, literal `[]` axioms):
- `geometric_contraction_nat`: `q * d(k+1) <= p * d(k)` implies `q^n * d(n) <= p^n * d(0)`;
- `strict_residual_descent`: `p < q` and `q * d1 <= p * d0` and `0 < d0` imply `d1 < d0`;
- `geom_telescoping_identity` and `banach_halting_envelope`: `(q - p) * (G_m * d) <= q^m * d`;
- `arg_weight_unit_mean_conservation`, `arg_weight_upper_bound`, `arg_weight_flat_invariance` for `w_t = 1 + p_t - pbar`.

**Measured outcome** (`docs/ENGINE_AND_SCALE1_RESULTS.md:61`, `:154`): the H3 LM pilot **met its kill gate**. Adaptive depth executed `75.8M` FLOPs/token at `K_exec = 6` (`39.2M` expected at `K_exp = 3.11`) and reached PPL `37.868`, against fixed depth `37.9M` FLOPs/token at `K_exec = 3` and PPL `37.541`. On Suite B, adaptive depth scored `0.474` against `0.449` for the fixed-depth null while spending `2.00x` the refinement steps, with `Delta K = -0.90` (the halting gate spent more depth on easy 1-hop trajectories than on unlearned 3/4-hop chains).

**Exact-Q verification** (F1): a tied core `A = [[1/2, 1/4],[0, 1/2]]` is certified `L = 2/3` by `L^2 I - A^T A >= 0` (minors `7/36`, `19/144`), while `L = 3/5` is rejected (`det = -13/1250`). After damping `alpha = 1/2`, `rho(B) = 3/4` but the Euclidean certificate `L = 3/4` is rejected (`det = -9/1024`) and so is `L = 4/5` (`det = -639/160000`); `L = 9/10` certifies. The exact Lyapunov matrix `P = [[16/7, 24/49],[24/49, 884/343]]` satisfies `B^T P B = P - I` entry by entry, and `(4/5)P - B^T P B` is PSD, so the P-norm contraction factor is `4/5` while the best Euclidean certificate is `9/10`: the contraction factor is metric-dependent. The P-energy envelope `d_8 <= (4/5)^8 d_0` and the a posteriori bound `d(x_1) <= 81 d(step)` both hold exactly.

**Failure mode recovered**: contraction factor is metric-dependent. `rho(J) < 1` is not a Lipschitz certificate for a non-normal `J`.

### 2.2 The residual is not monotone (non-normal transient growth)

For `N = [[1/2, 4],[0, 1/2]]`, `rho(N) = 1/2` yet from `e_0 = (0,1)` the squared error goes `1 -> 65/4 -> 257/16 -> 577/64`. Exact-Q verified. A residual-halting schedule can therefore see growth for several scans even when the map is stable, and a "residual decreased" test is not a stability certificate.

### 2.3 Rotation: exact limit cycle at `rho = 1`

`R = [[0,-1],[1,0]]` has exact period 4 from `(1,0)` and constant squared residual `2`. No residual threshold below `sqrt(2)` ever halts. Verified exactly.

### 2.4 Loopsplit braid guards (PR #16, `feat/loopsplit-pcwsc-doorbell-braid @ 0fe3946`)

Study `studies/loopsplit-pcwsc-doorbell-braid/`, README title "Looping a layer without lying to yourself". Five physical layers, three-layer core looped twice, eight logical cache slots with `cache_idx = prelude + loop * core + layer`, and doorbell `epoch * 65536 + physical * 16 + loop * 4 + 1`. Header: 24 bytes (`HLDB` magic, loop/layer, slot, physical count, doorbell, mixing denominator `131072`, damping scaled by `65536` at `4096`, i.e. `a = 1/16`).

Exact operators:
- joint Hessian `H_eff = H_0 + (1/2) H_1 + (1/16) I`, checked by fraction-free Bareiss leading minors `[168, 24944, 3129984, 302266624]`, all positive, and by exhaustive displacements in `{-1,0,1}^4` with minimum quadratic form `7/4`;
- mixing matrix `M` with `65536` on the diagonal and the next cyclic entry, all rows and columns summing to exactly `131072` (doubly stochastic, margin zero in scaled integers);
- GDN head pairing `qh = vh % 16` over 32 value heads: zero mispairs versus 30/32 for contiguous grouping.

Matched ablation (exact rational rollout error, README table): baseline `87575/16384`, dual-pass Hessian only `80221/16384` (8.40%), doubly stochastic guard only `5075/1024` (7.28%), doorbell only `31775/16384` (63.72%), single-pass Hessian with other guards `1717/1024` (68.63%), full braid `1283/1024` (76.56%), over-damped `a = 16` `2095/1024` (61.72%), negative damping `a = -2` `4717/1024` (13.82%), unscaled mixing rounding `47639/32768` (72.80%), aliased slots with joint calibration `4481/1024` (18.13%).

The study states the three honest complications: the doorbell dominates because a miscalibrated joint Hessian only pays once the second pass reads its own slots; over-damping actively hurts (`2095/1024` worse than doorbell-only `31775/16384`); and the joint Hessian trades single-pass fidelity for rollout stability. `verification.json` SHA-256 `0c27b1721e47b2ea6131085eb36caf9ecc5b71ddd039d521f739c335168a3a16`, 60/60 mutants rejected in both the Python and C11 verifiers.

**Exact-Q verification** (F2): the mixing matrix is doubly stochastic with margin zero; the unscaled rounding leaves row sums at `9/8` (margin `16384` in scaled integers); a stale aliased read of `e = (1,0,0,0)` yields `||E||^2 = 5/2` against `1/2` fresh, a factor `5`; the over-damped row `2095/1024` exceeds doorbell-only `31775/16384` while the full braid `1283/1024` is below both; negative damping `a = -2` has an exact witness with `v^T H_eff v = -1`, whereas `a = 1/16` has positive minors `17/16`, `289/256`; and `H_joint` dominates each regularised single-pass Hessian.

**Bare failure mode**: cache aliasing turns the looped layer into `E_{k+1} = M E_k + E_k`, i.e. an eigenvalue `1 + lambda(M)` instead of `lambda(M)`. Reusing a slot silently converts the mixing eigenvalue `1/2` into `3/2`.

### 2.5 Tikhonov-whitened spectral bounds and the dual-loop Hessian (PR #19, `@ 273a08f`)

Study `studies/tikhonov-whitened-spectral-dmo-certs/`. Prior art named honestly: Distributionally Robust Quantisation (DRQ) and the Depth-Marginalised Objective (DMO), both cited by arXiv id in the README. Contributions are exact Löwner inequalities, a large-spectrum obstruction, multi-pass covariance dominance, and a constructive rational DMO Jensen gap.

Loop-relevant results:
- `C = (1-beta) H + beta I` gives `beta I <= C <= ((1-beta) lambda_max(H) + beta) I`.
- For a weight-tied layer run twice with distinct Hessians, `2 H_joint = (H^(1) + a I) + (H^(2) + a I) >= H^(k) + a I` for both passes. Among convex combinations, the worst-case inverse weight `max(1/theta, 1/(1-theta))` is uniquely minimised at `theta = 1/2` with value `2`.
- Orthogonal-subspace counterexample: calibrating only on pass 1 gives zero pass-1 loss and pass-2 error `h_2 gamma^2`; with `h_2 = K a + 1` the pass-2 error exceeds `K` times the regularised pass-1 loss for arbitrary `K`.
- DMO Jensen gap: with `pi_d = w_d/W`, `r_d = w_d p_d/S`, the exact factor is `K_W = prod (pi_d/r_d)^{w_d} = S^W / (W^W prod p_d^{w_d}) = exp(W KL(pi || r)) >= 1`, equality iff all `p_d` equal. Recorded values: uniform 2-depth `1`, sharp `(9/10,1/10)` `25/9`, weighted 3-depth `w=(1,2,3), p=(1/2,1/3,1/6)` `15625/8748`, constant 4-depth `1`, and the sweep `M in {1,2,4,8,16}`: `1, 625/512, 2401/1024, 14641/2048, 130321/4096`.

Verification: `143/143` Lean theorems with `[]` axioms, `56` exact Python checks, C11 byte-identical certificate, `68/68` mutants killed.

**Exact-Q verification** (F9): all four recorded `K_W` values reproduce exactly; the five-point sweep is reproduced by the reconstructed family `w = (1,1,1,1)`, `p = (M,1,1,1)/(M+3)`, giving `K_W = (M+3)^4/(256 M)` on all five points (the reconstruction is inferred from the recorded values, not read from the repo source); non-constant likelihoods give `K = 125/108 > 1`.

**Bare meaning**: marginalising over loop depth is never worse than committing to one depth, and the excess is exactly a KL divergence. It is zero only when every depth is equally good, which is exactly when the loop carries no depth-specific information.

### 2.6 Rounding boxes, nonlinear bifurcation and Cayley mixing gaps (`feat/exact-quant-stability-cayley-gap @ 7c01a0c`)

Study `studies/exact-quant-stability-cayley-gap/`. The question is what happens between two quantisation levels. Two-state block `A_2 = [[u, k+v],[v-k, -u]]`, `d = k^2 - u^2 - v^2`, characteristic `z^2 + d`; three-state `z^3 + dz - (k+v)/8`; four-state `z^4 + dz^2 - (k+v)/4`. Witnesses: `(U k, interior, Jury excess, visits)` = `(2097153, (41,-57), 4194305/4398046511104, 21)`, `(2080704, (-49,41), 32321/68719476736, 22)`, `(1835009, (65,31), 4194305/4398046511104, 22)` with `U = 2^21`. The centre and all four corners are stable; 5,376 grid evaluations per block still miss a region where iterates grow without bound. Subtract 4 from each `U k` and the whole closed box passes with `rho < 1 - 2^-24`.

Nonlinear part: `x' = h + g x/(1 + x^2)`, `y' = x/4 + ell y`, with adverse endpoint rounding of radius `e_b = 2^{-b-1}` and Krawczyk enclosure `m - Y R(m) + (I - Y R'(X))(X - m)`. Coarsening admits the endpoint. One path: at `b = 3` two attractors and a saddle, threshold fold at `h = -1/3`, at `b = 2` one attractor. Another: at `b = 4` global contraction `31/32`, at `b = 3` a flip at `g = -1`, at `b = 2` a saddle and an attracting two-cycle.

**Bare failure mode**: a box can have every corner stable and an interior point unstable, and a rounded loop can gain a two-cycle that the exact loop does not have. Sampling the corners is not a proof.

### 2.7 Wishart-pullback orthogonal micro-plasticity (H7, `hone/plasticity.py:43-145`)

`g_a = H_A + a I` with `H_A = (1/N) X_A^T X_A` and `a = a_rel tr(H_A)/d_in`; projector `P_a = a (H_A + a I)^{-1} = I - H_A (H_A + a I)^{-1}`, eigenvalues `a/(lambda_i + a)`. Controls: `random_orth_matched` (same spectrum, Haar `Q`), `random_lora` (`P = I`), `a0_collapse` (`P_0 = I - V_r V_r^T`).

This is a one-step resolvent, not an iteration, but it is the exact solution of the fixed-point equation `(H_A + a I) P = a I`. It is the same algebraic object as the Tikhonov covariance `(1-beta)H + beta I` and the Woodbury ridge, which is why the loop analysis carries over: the loop's error component along an anchor direction is multiplied by `a/(lambda + a)`, strictly less than 1, while the component along a null direction is multiplied by exactly 1.

Registered kill gate (`docs/PREREGISTRATION.md:156`): `< 1%` forgetting and `>= 98%` retained accuracy, beating both `a = 0` and random-orthogonal nulls at `p_Holm < 0.05`.

### 2.8 Gauge canonicalisation (H2, `hone/gauge.py:43-81`)

`SphereRMSNorm`: `x -> sqrt(d) x / (||x||_2 + eps)`, an exact projection onto radius `sqrt(d)` with `Pi o Pi = Pi`. `GaugeSphereLinear`: `W_eff = diag(s) W_hat` with unit rows, invariant to positive row rescaling. This is the `Pi_C` slot of the scan: a non-expansive idempotent projection. Exact-Q verified (F10): for `x = (3,4,0,0)` and `y = (0,0,3,4)`, `||Pi(x)||^2 = 4 = d`, `Pi` idempotent, and `||Pi(x) - Pi(y)||^2 = 8 <= 50 = ||x - y||^2`.

### 2.9 The registered quantisation-times-contraction margin

`docs/PREREGISTRATION.md:173`: "check whether low-bit rounding introduces limit cycles that defeat residual halting; require rational margin `L_eff + delta_quant < 1`." This single line is the sharpest statement in either repo of the loop-improvement condition, and it is exactly the separation developed in Section 7.

### 2.10 H14a implicit adjoint: a measured echo chamber

`docs/ENGINE_AND_SCALE1_RESULTS.md:61,164`: the tested JFB configurations reached `974.118` and `965.657` PPL, stalling at the WikiText-103 unigram floor (`~6.87` nats), "because `h_{k+1} = h_k + Delta_theta(h_k, k)` has `rho(J_T) ~ 1` and no per-step input injection `x_0`, so `(I - J_T)^{-1}` does not converge". The registered H14a conditions (`K >= 8`, contractive or reversible, multi-seed) remain untested.

This is the cleanest measured instance of the echo-chamber failure in our own record: a residual loop with no anchor, `rho ~ 1`, and the Neumann series of the implicit adjoint diverging.

---

## 3. verge: the loop mechanisms

### 3.1 The Lakatos tightening loop (`verge/lakatos.py:288-433`)

Bare operator:

```
M(alpha) = alpha A + C            (symmetric pencil, A, C in Q^{n x n})
prove:     exact LDL^T gives M = sum_k d_k ell_k ell_k^T, d_k > 0  => CERTIFIED
refute:    exact primitive-integer w with w^T M w < 0
tighten:   alpha' = max_w ( - w^T C w / w^T A w )   (Rayleigh cut)
           then exact subspace determinant interpolation on span(V)
invariant: alpha <= alpha' <= alpha*        (strict when a witness exists)
```

The exactness is real: `exact_psd_or_refute_all` (`lakatos.py:80`) eliminates positive pivots first, lifts negative-pivot witnesses back through the elimination, and every witness is re-checked by `require(val < 0)` (`lakatos.py:342`) while every cut is checked by `require(ray > alpha)` (`lakatos.py:361`). Tightening modes are `RAYLEIGH_CUT` or `SUBSPACE_DET_DIM_m` after Lagrange interpolation of `det(alpha A_V + C_V)` and exact rational root extraction.

Strategies and their exact outcomes (README table): `multimode_rref` converges exactly in `1` step on all `3/3` configured pencils (`alpha* = 9/2`, `247/210`, `7/3`); `naive_first_only` (single-pivot ablation) stalls with `> 2000`-bit coefficient swell; a 24-step dyadic bisection misses the exact `alpha*` on `3/3`.

**Exact-Q verification** (F3): for `A = I`, `C = [[-1,1/2],[1/2,-1]]`, the witness `(1,-1)` has `w^T M(0) w = -3` and Rayleigh cut `3/2 > 0` (strict progress). At `alpha* = 3/2` the pencil is PSD and singular. Multi-mode takes the maximum over both witnesses and certifies in one step. First-only takes `(1,0)` to `alpha = 1`, where the pencil is indefinite (`det = -1/4`) but both diagonal entries are exactly zero, so the negative-diagonal witness generator returns nothing: an exact stall of the refuter, not of the pencil (a hidden witness `(1,-1)` with value `-1` still exists). For separation `1/q` the interpolated root is `1 + 1/(2q)` with denominator bit length `k+1` for `q = 2^k`, verified for `k = 1, 4, 8`.

**Bare failure mode**: mode collapse of the refuter. When the witness generator can only see negative diagonal pivots, an indefinite pencil with zero diagonal produces no witness, the loop's progress invariant goes silent, and the coefficient denominator grows with the separation.

### 3.2 SOS versus refutation: the two-sided certificate

`exact_psd_or_refute_all` returns either a sum of squares with exact rational weights or a set of negative directions. Both are checked, never trusted: `verify_sos_exact` reconstructs the matrix exactly. The Lean side proves the rational Rayleigh cut strict progress (`VergeCore/Lakatos.lean`, `lakatos_rayleigh_rational_cut_strict_progress`) and the Schur dichotomy at `9/2`. `78` public plus `25` private equals `103/103` theorems with literal `[]` axioms.

### 3.3 Extended-Frege quotient compression (`verge/ef_compression.py:103-190`)

`ProofDAG` is a hash-consed typed DAG: `_add_node(op, args, val, irreversible)` returns an existing node id for identical `(op, args)`. The compression ratio is `Delta K = K_unfactored - K_quotient` under the `S_N` quotient bank `{p_1, p_2, e_2, Delta_2}`. Measured: `10241/64` (`160.0x`) at `N = 10` and `8527/36` (`236.9x`) at `N = 12`, with `20/20` random non-invariant definition banks yielding `Delta K < 0` (a genuine null, not a vacuous one).

**Bare operator**: `Q o Q = Q` (a quotient idempotent) followed by DAG deduplication, which is a fixed point of the canonicalisation map. It is the discrete analogue of `Pi_C`: project onto the orbit quotient, then never pay twice for the same orbit.

### 3.4 Prestress buckling scan (`verge/stability.py`, `periodic.py`, `docs/STABILITY.md`, `docs/ZONE.md`)

Per bar: `v^T(k w d d^T + s I) v = k w (d^T v)^2 + s v^T v`. The scan certifies `CERTIFIED_STABLE`, `MARGINAL_MECHANISM`, or `UNSTABLE_BUCKLING` by exact inertia (positive/zero/negative counts), with sparse Schur elimination and a lifted first negative direction. Long-run numbers: at `k = 39/4` the F3 cell balances yet three directions buckle on the doubled period, one with energy `-1784/15`; the exact transition is the positive root of `696k^2 - 6325k - 5625`. In 500 adversarial lattices, 131 of 468 single-cell releases buckled on a doubled period, and an independent NumPy eigensolver agreed with all 9,000 exact inertia checks. Continuous Bloch scan: `K(q) = (cos q - 3/5)^2 - 1/50` passes all periods through five, a six-cell trial has energy `-3/25`, and 139 of 500 chains passed all four short-period screens and still buckled.

**Bare operator**: a loop over the Brillouin torus, `T_q = K(q) M + G`, with a refutation (negative inertia) stopping the scan. The certificate is a finite cover: `verge/weyl.py` and `docs/GRAM.md` reduce "positive at every phase" to an exact rational Gram lift `K - eps I = Phi* Q Phi > 0` with all `LDL^T` pivots checked. `docs/ZONE.md` states exactly when a finite phase grid suffices and when it does not (triangular, re-entrant and braced square can buckle between the short phases).

**Bare failure mode**: a single-cell test is not a periodic test, and a finite sample of phases is not a cover. The loop over phases must terminate in a proof, not in a grid.

### 3.5 Krawczyk enclosures (`studies/.../nonlinear.py`, `docs/STABILITY.md`)

`K(X) = m - Y R(m) + (I - Y R'(X))(X - m)`. Strict inclusion `K(X) subset int(X)` gives a self-map and a contraction in the radius-weighted sup norm, hence a unique root. The checker rejects overlapping root enclosures and declines to classify a multiplier interval touching the unit circle. This is the verified form of a loop: one enclosure replaces arbitrarily many iterates.

### 3.6 PR #26: LMI Lakatos lifting (`feat/m13-lmi-lakatos @ 626741b`)

"Exact-rational polynomial and conic Lakatos lifting with an independent checker". The PROOF.md records a measured gate coverage: removing 84 of 174 `require` gates is noticed (83 by rejection, 1 by a crash), 90 are not, 4 outside Part A, and the control count is 92. That is the honest self-audit of a verifier: most gates are load-bearing, a minority are redundant by earlier conditions.

---

## 4. Wide-aperture corpus: other looping quality-gain mechanisms

### 4.1 FERN + anchored Cayley `SO(d)` loop (`scratch/FINDINGS_EXP_PORTAL_BRAID_FERN_IKEY_DEC14.md`)

24 seeds, `d = 64`, `T = 1024`. Unanchored residual explodes: `log10 RMS = 33.94`, cosine `0.517`, relative `L2 = 0.950`. Cayley `SO(d)` anchored bounds it to `O(1)`: `log10 RMS = 0.237`, NVFP4 cosine `0.9960`, relative `L2 = 0.0898`, orthogonality defect `0.2632`; `Joint1b x 4/6` cosine `0.9970`, relative `L2 = 0.0774`, FWHT gate `59.15%`, Holm `p = 3.00e-4`. Gain-1.0 free versus Cayley is honestly non-significant (`p = 0.1677`). Under 4-bit, `Joint1b` cuts KL `0.0005434 -> 0.0003338`. The `iKey` arm shows the same lesson: `pinv_lambda0` collapses (`||R||_2 = 77.13`, accuracy `71.81%`) while `woodbury_tikhonov` holds (`||R||_2 = 1.25`, `99.28%`).

**Bare mechanism**: the loop must be anchored by an exact invariant (orthogonality, ridge invertibility). Without the anchor the repeated application is expansive.

### 4.2 Looped-Qwen: recurrent depth with contraction guard (`scratch/PORTALS_P241_LOOPEDQWEN.md`)

`Qwen3.8-27B`, 64 layers, core `24..39` traversed `T in {1..4}`, prelude and coda frozen, `62,853,632` adapter params (`0.23%`). LoopCD-Hidden exit `h_cd = rms_match(m_{T-1} + omega (m_{T-1} - m_ref), m_{T-1})` with `omega = 0.15` (deliberate extrapolation, not contraction). Reported: `T=3 + LoopCD` `88.9%` versus `85.0%` stock on 314 pooled items, isolated LoopCD lift `15W/5L`, GPQA 68 to 80, LCB v6 67.5 to 77.5, AIME 2025 86.7 to 90.0. The proposed local guard is a Riccati orbit damper `rho_hat < 0.618034 = phi^{-1}` plus a norm-gated EchoLock halting with hysteresis. The document is explicit that Banach/Riccati contraction governs only the recurrent core transitions and must not clamp the extrapolation vector.

**Bare mechanism**: recurrent depth is useful, but the useful part is an extrapolation with a guarded norm, not a plain fixed-point iteration. The guard is a contraction certificate on the *increment*, not on the state.

### 4.3 M2ML-09 looped quantisation resonance (`scratch/m2ml09_looped_quant_resonance/SOP27_WHY_PEEL_M2ML09_LOOPED_QUANT_RESONANCE.md`)

The strongest version predicted that one unbiased rounded weight, reused many times, feeds the same perturbation into the same near-neutral mode. At the same first draw, 480/480 linear comparisons favoured fresh storage at depth 64, yet tied rounding won 63/2,880 undamped gated comparisons. The first exact reversal needs only two states: for `diag(1,-1)` the upper shear sees a sign change every tick, so reuse cancels in pairs while a deliberately reversed stored error adds. Frequency of reuse alone fails. The matched damped FP4 distance reached `4.766e-7` while the distance from the desired original response was `0.713794`: replacing the reference silently changes the claim.

**Bare mechanism**: looping over a reused quantised object is safe only under a shared contractive metric; the mean squared distance to the nearest stored code is not the distance to the intended response.

### 4.4 Al-Kashi cubic fixed point (SOP-16 heritage anchor, `Foundation-0/bayt-al-hikma @ 75db3cc`)

`g(x) = (sin 3deg + 4x^3)/3`, proved contractive with Lipschitz `L = 1/625 < 1` inside the invariant ball `[0, 1/50]` (`kashi_sin1_contraction_factor_625`, `kashi_cubic_banach_contraction`), plus the rationalised chord identity `(2R - s)(2R + s) = c^2` that removes catastrophic cancellation.

**Exact-Q verification** (F7): with a rational surrogate `c = 1/20`, `g(1/50) = 3127/187500 <= 1/50` (invariance), `|g(x) - g(y)| <= |x - y|/625` on the ball via the exact factorisation `x^3 - y^3 = (x-y)(x^2 + xy + y^2)` and `x^2 + xy + y^2 <= 3/2500`, the 4-step residual is below `(1/625)^3` times the 1-step residual, and the same map from `x = 1` escapes (`1 -> 27/20 -> 19783/6000 -> ...`).

### 4.5 Newton-Schulz polar iteration (Muon; `cartography/UNIFIED_OPERATOR_ATLAS.md` CONV-C99-02)

Scalar action `f(s) = s(3 - s^2)/2`. Exact error identity: `1 - f(s) = (s-1)^2 (s+2)/2`, i.e. quadratic convergence of the error `e -> e^2(3+e)/2`.

**Exact-Q verification** (F6): `1 - f(3/2) = 7/16 = (3/2 - 1)^2 (7/2)/2`; from `3/2` the iterates stay in `(0,1]` and reach within `1/100` of 1 in 7 steps, non-monotonically (`f(3/2) = 9/16`); `f(2) = -1` and `f(-1) = -1` is an absorbing wrong-sign fixed point; `f(0) = 0` is absorbing rank collapse; `(0, sqrt 3)` is invariant (`f(s) <= 1` from `-(s-1)^2(s+2)/2 <= 0`, verified at `1/3, 1, 5/4, 17/10`); and `s = 3` escapes (`3 -> -9 -> 351 -> -21621249`). The atlas records the Muon escape pair `(1.26372, 1.26373)` with `17 -> 0/96` FP8 and `66 -> 0/96` FP4 failures.

**Bare mechanism**: Newton-Schulz is a loop with an invariant interval and two absorbing false fixed points. Looping more does not fix a sign flip; it locks it in.

### 4.6 Sinkhorn scaling

`M_{t+1} = D_r M_t D_c`. The exact 2x2 invariant is the cross ratio `(M00 M11)/(M01 M10)`; the doubly stochastic limit for `K = [[1,2],[3,4]]` would need `a^2/(1-a)^2 = 2/3`, i.e. `a^2 + 4a - 2 = 0`, which has no rational root (verified: `a = -2 +- sqrt 6`). On non-total support `K = [[1,1],[1,0]]`, the tail is exactly `K00 = 1/(2t+3)` with ratios `(2t+3)/(2t+5) -> 1`: sublinear, no geometric contraction. The atlas records the gauge annihilation identity `D_r^{-1}(W D_flow)(D_c D_flow)^{-1} = D_r^{-1} W D_c^{-1}` (W10-OBS-27) and the `1/(2t+1)` collapse.

**Exact-Q verification** (F8): cross ratio `2/3` preserved over 6 rounds; margins `5/208, 5/20382, ...` strictly decreasing; six-point tail and ratio closed forms exact.

**Bare mechanism**: the loop converges to an object that exact rational arithmetic can never certify, because the limit is irrational. Any exact halting rule must stop on a tolerance, not on a fixed point.

### 4.7 `cmHC` averaged Birkhoff operator (`cartography/UNIFIED_OPERATOR_ATLAS.md`, `CONVERGENCE_WEAVES.md`)

`P_gamma = gamma P + (1-gamma) (1/n) J` is an exact Krasnosel'skii-Mann averaged Birkhoff operator, strictly `gamma`-contractive on `1^perp`, uniting `mHC`, M-matrix bisection, `S206` damped Euler (`eta = 3/8`) and Al-Kashi (`L = 1/625`).

**Bare mechanism**: averaging with the rank-one uniform projection turns a non-expansive map into a strict contraction on the mean-zero subspace, and the contraction factor is exactly `gamma`. This is the same `Pi_C` averaging trick as the sphere projection.

### 4.8 Diffusion integrators: FTCS, backward Euler, Crank-Nicolson (`aska-physical/heat-diffusion-cranknicolson-certs`)

`u^{k+1} = u^k + r L u^k` (FTCS), `(I + rL) v = u` (BE), `(I + rL/2) v = (I - rL/2) u` (CN), with `L` the positive graph Laplacian.

Exact guarantees: FTCS range/mass/energy for `0 <= r <= 1/2`; BE range/mass/energy for all `r > 0` (M-matrix, nonnegative inverse); CN mass and energy for all `r > 0`, range only for `r <= 1`. Exact energy losses: `E(u) - E(v) = 2r D(v) + E(v-u)` (BE) and `(r/2) D(u+v)` (CN). Modal factors `1-z`, `1/(1+z)`, `(2-z)/(2+z)` with `z = 4 r s`, `s = sin^2(theta/2)`; the CN identity `1 - G^2 = 8z/(2+z)^2 >= 0`.

Failure witnesses: periodic FTCS at `r = 3/5` sends `(1,0,1,0)` to `[-1/5, 6/5]` and the alternating component grows by `(7/5)^12 = 13841287201/244140625` in 12 steps; Neumann CN at `r = 2` on a unit impulse gives `(2,4,-1,4,2)/11`, mass 1, energy `41/121`, centre `-1/11` (energy contracted while positivity is violated); replacing the Neumann ghost by zero leaks one unit of mass; a 61-cell periodic impulse at `r = 1/4` over 4,096 steps changes binary32 mass by `+19/33554432` while integer mass with `2^48` ticks changes by zero.

**Bare mechanism for generative diffusion**: energy stability is not enough. CN is unconditionally energy-stable but can create negative mass, and the mode with `z > 2` has `G < 0`, i.e. a per-step sign flip (ringing) inside a stable envelope. The invariant that matters for a sampler is range/positivity plus energy, and the exact one that gives all three is backward Euler / M-matrix, at the cost of first-order accuracy.

### 4.9 `qwen-arc-loop` damped Euler (`K = 2`) and `qwen-arc-loop` results

`+3.16 pp` ARC-Easy accuracy (58.00% to 61.15%), falsifying the `heavy_ball` comparison `+0.13 pp` from the reference table, with MoE routing thrash cured by layer-mode damping (`+0.5` to `+1.7 pp`). Recorded in `cartography/UNIFIED_OPERATOR_ATLAS.md`.

**Bare mechanism**: damped Euler on a looped block is `x_{k+1} = x_k + eta (T(x_k) - x_k)`, the same averaged operator with `gamma = eta`.

---

## 5. Law-5 bare-operator table

No branding, no metaphors. `X` state space, `T_k` one scan, `r_k` the signal the loop actually reads.

### 5.1 hone and verge

| Source | `X` | `T_k` | `r_k` | Contraction / Lyapunov condition | Stop / latch | Exact failure mode |
| --- | --- | --- | --- | --- | --- | --- |
| hone H3 (`refine.py`) | `R^{B x T x d}` | `(1-alpha)x + alpha T_theta(x)`, then `Pi_C` | relative step norm | `L^2 I - A^T A >= 0`; or `B^T P B <= q P`, `q < 1` | `r_k < tau` or `sum p_k > 1 - halt_eps` | residual non-monotone under non-normal `J`; `rho(J) < 1` mistaken for contraction |
| hone ACT halting | halting distribution on `K_max` | `p_k = min(sigmoid(...), 1 - cum_p)` | `log r_k` | none (learned gate) | cumulative mass | gate can halt on a false fixed point; measured `K_exp` exceeds fixed depth FLOPs |
| hone delta-sparse (`H12`) | active coordinate set | `x + M Delta x` | `|Delta x_i| > eps rms` | settled coordinates invariant exactly | threshold | dead coordinates never revisited (irreversible mask) |
| hone JFB (`H14a`) | fixed point `x*` | phantom step at `x*` | implicit adjoint | requires `(I - J_T)^{-1}` to converge | `K` steps | measured `rho(J_T) ~ 1`: Neumann series diverges, PPL stalls at unigram floor |
| hone loopsplit (PR16) | slot table + header | 2-pass tied layer | doorbell + margins | `H_eff > 0`; mixing doubly stochastic | doorbell epoch/sequence | aliased slot adds stale error: eigenvalue `1/2 -> 3/2`; over-damping hurts |
| hone Tikhonov/DMO (PR19) | Hessian pair `(H1,H2)` | joint covariance `(H1+H2)/2 + aI` | pass loss | `2 H_joint >= H_k + aI`; minimax at `theta = 1/2` | depth marginalisation | calibrating on one pass leaves the other unbounded; DMO gap `KL(pi||r)` |
| hone Cayley-gap | rounding box | rational map with rounding | Jury/Schur score | corner stability does not imply box stability | budget or cover | interior point with `rho > 1`; coarse rounding creates a 2-cycle |
| hone Wishart (`H7`) | weight space | `Delta W P_a` | anchor leakage | `P_a = a(H+aI)^{-1}`, eigenvalues in `(0,1]` | one step | `a = 0` gives `P = 0` (plasticity collapse); matched-spectrum random `Q` leaks on anchors |
| hone gauge (`H2`) | activation/weight | `x sqrt(d)/(||x||+eps)` | none | idempotent, non-expansive | exact projection | radial gauge removed; no contraction by itself |
| verge Lakatos (`lakatos.py`) | `(alpha, V)` | `alpha' = max_w R(w)`, `V' = rref(V + w)` | `w^T M(alpha) w < 0` | `R(w) > alpha` if `w^T A w > 0` | `M(alpha) >= 0` (certified) | refuter sees only negative diagonals: exact stall on an indefinite pencil; `> 2000`-bit swell |
| verge buckling (`stability.py`) | tangent pencil `(M, G)` | Bloch phase scan | inertia `(n+, n0, n-)` | strict positivity in every sector | finite cover (Weyl/Gram) | single cell stable, doubled period buckles; sampled grid misses |
| verge EF (`ef_compression.py`) | proof DAG | quotient `S_N` then hash-cons | node delta `Delta K` | `Q o Q = Q` | deduplicated fixed point | non-invariant bank gives `Delta K < 0` |
| verge Krawczyk | interval box | `m - Y R(m) + (I - Y R'(X))(X-m)` | inclusion test | `K(X) subset int(X)` | strict inclusion | overlapping enclosures rejected; multiplier on the unit circle unclassified |

### 5.2 Sibling loops

| Source | `X` | `T_k` | `r_k` | Contraction / Lyapunov condition | Stop / latch | Exact failure mode |
| --- | --- | --- | --- | --- | --- | --- |
| FERN + Cayley | residual stream | anchored orthogonal mix | residual RMS | `SO(d)` exact orthogonality | fixed `T` | unanchored: `log10 RMS = 33.94` |
| LoopCD | hidden state | `m + omega(m - m_ref)` | norm ratio | extrapolation, guarded increment `rho_hat < phi^{-1}` | `T` / EchoLock hysteresis | extrapolation amplifies the orthogonal direction by design |
| M2ML-09 tied rounding | quantised weight | reuse same draw | transported sign | shared contractive metric required | depth `K` | sign reversal: reuse cancels in pairs, reversed error adds |
| Al-Kashi | `[0,1/50]` | `(c + 4x^3)/3` | `|x_{k+1}-x_k|` | `L = 1/625` | residual | outside the ball the map escapes |
| Newton-Schulz | singular values | `s(3-s^2)/2` | `|s-1|` | invariant `(0, sqrt 3)` | `|s-1| < tol` | `0` and `-1` absorbing; `s > sqrt 5` diverges |
| Sinkhorn | positive matrix | alternate row/col scaling | margin | Hilbert projective contraction on total support | margin tolerance | non-total support: sublinear `1/(2t+3)`; irrational limit |
| DMO | depth mixture | `sum_d pi_d p_d` | `KL(pi||r)` | `K_W >= 1`, equality iff constant | marginalisation | per-depth cross-entropy penalises specialisation |
| cmHC | Birkhoff polytope | `gamma P + (1-gamma) J/n` | none | `gamma`-contraction on `1^perp` | fixed point | none on `1^perp`; mean is preserved |
| heat CN | field | `(I + rL/2)^{-1}(I - rL/2)` | modal factor | `|G| < 1` for all `r > 0` | `K` steps | energy contracts while positivity fails (`-1/11`); ringing for `z > 2` |
| heat BE | field | `(I + rL)^{-1}` | M-matrix | range, mass, energy for all `r > 0` | `K` steps | first-order accuracy only |
| heat FTCS | field | `(I - rL)` | range | `0 <= r <= 1/2` | `K` steps | `r = 3/5`: `(7/5)^12` growth |

---

## 6. Mapping each stripped operator into a Diffusion Synchronous Scan Cycle

State: continuous canvas `x in R^{d}`, discrete latch vector `l in {0,1}^m` with committed values `y_hat`, and a scan counter `k`. One DSSC tick:

```
p^k      = model(x^k)                       # full-canvas sensor read, bidirectional
c^k      = confidence(p^k)                 # margin, entropy gap, verifier residual
x^{k+1}  = Pi_C( (1 - alpha) x^k + alpha v_theta(x^k, p^k) )     # flow valve + interlock
l^{k+1}  = Latch(l^k, c^k; theta_set, theta_reset, T_ON)         # SR coil + hysteresis + dwell
R^k      = Verifier(y_hat^{k+1}, p^k, x^{k+1})                  # cross-channel discrepancy
if R^k violates: unlatch the variables of the violated constraint  # contradiction reset
k        <- k + 1
```

Slot assignment, each from an excavated mechanism:

| DSSC slot | Operator | Exact property to enforce | Source |
| --- | --- | --- | --- |
| Sensor read | full canvas, bidirectional | global snapshot, no causal prefix | hone H4, diffusion structure |
| Flow valve `alpha` | damping | over-damping has a wrong end | loopsplit ablation; hone `ARCHITECTURE.md` |
| Projection `Pi_C` | sphere / affine / doubly stochastic | idempotent and non-expansive exactly | hone `gauge.py`, `refine.py`; cmHC Birkhoff |
| Latch + hysteresis | SR coil with deadband | `Delta > 2 delta` gives zero switches; `Delta <= 2 delta` chatters | F10 exact adversary; prior W19-FLOW receipt |
| Dwell timer | TON | switch cost `>= ceil(Delta/J)` | slew bound |
| Contradiction reset | unlatch on violated constraint | reconverges to a consistent assignment | F10 toy; verge Lakatos refutation |
| Verifier gate | cross-channel discrepancy | `det(J1 - J2) != 0` (injective) or `rho((I-V)J) < 1` | F10; F2 |
| Invariant interlock | range/positivity/energy | all three, not energy alone | heat CN witness |
| Scan clock | `K_max` + residual halt | halt only under certified `L < 1` | hone H3; `L_eff + delta_quant < 1` |
| Certificate per scan | Lakatos prove/refute | SOS or witness, never scalar `w^T M w >= 0` | verge `lakatos.py` |
| Rounding-box screen | Cayley-gap | corners stable does not imply box stable | Cayley-gap study |

The composite DSSC operator is therefore a hybrid map `(x, l) -> (x', l')` where the continuous part is a projected damped scan and the discrete part is a latched finite-state machine with a reset transition. This is exactly the structure of a PLC scan cycle, and exactly the structure of a masked diffusion decoder, which is the PI's convergence observation in operator form.

**Masked dLLM instantiation** (discrete diffusion: Dream, MDLM, LLaDA): `x` is the logit canvas, `Pi_C` is the simplex projection per masked position, the latch is the unmask/commit decision, hysteresis is on the confidence margin, the contradiction reset is a check of the arithmetic/logical constraints among committed tokens, and the verifier is a constraint residual computed independently of the model's own confidence. The exact negative result (F10) is that an irreversible commit keeps an error permanently (1 violation, 2 commits), while the contradiction-reset interlock repairs it (0 violations, 1 reset), and that a single-threshold commit chatters (8 switches) where a deadband settles (1 switch).

**Continuous flow-matching instantiation** (DiT / SiT): `x` is the latent or velocity field, `Pi_C` is a norm or conservation projection, the valve is an SNR- or curvature-dependent step gate, and the interlock is a positivity/range certificate. The exact negative result is Crank-Nicolson: energy can contract while a coordinate goes negative, so an energy-only interlock is unsound.

---

## 7. SOP-27 recursive peel: why some loops improve and others collapse

### T1: why can a loop improve anything at all?

Because the loop is a fixed-point solver and the fixed point can be strictly better than one step. The exact statement has two halves. First, if `T` is `L`-contractive in some metric and the fixed point `x*` is the unique solution of the constraint system, then `||x_k - x*|| <= L/(1-L) ||x_k - x_{k-1}||`, so the residual is a calibrated accuracy knob (hone's Banach envelope, machine-checked in `ContractiveRefinement.lean`). Second, when the objective is a mixture over depths, the marginalised objective is never worse than any single depth, and the excess is exactly `KL(pi || r)`, zero iff every depth is equally good (DMO, machine-checked in PR #19).

**Tag: CERTIFIED_BEDROCK.** Banach fixed point, the geometric series, AM-GM, and exact `LDL^T` are bedrock. The empirical claim that the fixed point is *useful* is not bedrock and is tested by the registered gates.

### T2: why do naive loops degrade?

Four independent exact mechanisms, each with a machine-checked witness:

1. **Rounding destroys the invariant.** The Cayley-gap study: all corners stable, an interior point with `rho > 1`; `22` box visits to exhibit it. The floor toy: `x' = floor(1 - x/2)` has the exact 2-cycle `0 <-> 1` while the exact map has fixed point `2/3`. Newton-Schulz: `s = 2` maps to `-1` and stays.
2. **Non-normality.** `rho(J) < 1` does not give a Lipschitz bound: `B = [[3/4,1/8],[0,3/4]]` has `rho = 3/4`, yet `L = 4/5` fails in the Euclidean norm and only `L = 9/10` certifies; the residual of `[[1/2,4],[0,1/2]]` grows from `1` to `65/4` before decaying.
3. **Switching.** Each factor stable, alternating product expansive: `A = [[1/2,2],[0,1/2]]`, `B = [[1/2,0],[2,1/2]]`, `rho(A) = rho(B) = 1/2` but `AB (1,1) = (21/4, 5/4) > (1,1)` by Collatz-Wielandt, so `rho(AB) > 1`; no common diagonal Lyapunov function exists since `q >= (16/3)p` and `p >= (16/3)q` are incompatible.
4. **The verifier is blind.** If the verifier is the loop's own map, the discrepancy is identically zero (`J1 - J2 = 0`), and `(I - V) J = diag(0, 2)` keeps the unstable channel untouched.

**Tags: T2.1 CERTIFIED_BEDROCK (exact rational witnesses), T2.2 CERTIFIED_BEDROCK, T2.3 CERTIFIED_BEDROCK (joint spectral radius theory), T2.4 CERTIFIED_BEDROCK (linear algebra).** The general claim "test-time looping degrades" is FALSE_BEDROCK_SUSPECT as a universal: it degrades exactly when one of these four conditions holds.

### T3: is "verified looping" actually verified?

Only if the verifier's information is not a function of the loop's own output. The exact algebraic separation:

```
e_{k+1} = (I - V) J e_k
contractive  iff  rho((I - V) J) < 1
echo chamber iff  ker V is J-invariant and J has an eigenvalue >= 1 there
```

In the echo case the verifier certifies a subspace the loop already controls, and the unverified complement evolves under `J` unchanged. This is the exact sense in which "self-refinement" is not refinement: `V` is computed from the same state as `J`, so `(I - V) J` has the same spectrum as `J` on the complement.

Two further false bedrocks:

- "residual small means converged": the floor toy has residual exactly `0` at `x = 1` while the true fixed point is `2` (distance `1`).
- "energy decreased means the state is valid": Crank-Nicolson takes energy `1 -> 41/121` while the centre goes `1 -> -1/11`.

**Tags: T3 contractive/echo criterion CERTIFIED_BEDROCK (linear algebra). "Residual halting is sound" FALSE_BEDROCK_SUSPECT unless `L < 1` is certified in a metric. "Energy stability implies sampler validity" FALSE_BEDROCK_SUSPECT.**

### T4: what survives after removing everything that does not?

A loop strictly improves quality only when it carries at least one invariant that the loop's own update cannot change:

1. a Lyapunov metric `P > 0` with `B^T P B <= q P`, `q < 1` (hone's `P = [[16/7,24/49],[24/49,884/343]]` is an exact instance);
2. a verifier whose discrepancy map is injective on the error, or whose orthogonal complement is contracted;
3. a monotone energy *plus* a range/positivity invariant (backward Euler's M-matrix; not Crank-Nicolson alone);
4. an exact projective invariant that cannot be gamed (doubly stochastic margin `0`; Sinkhorn cross ratio);
5. a finite rank expansion with exact certificates per step (Lakatos subspace; buckling inertia over a finite cover);
6. a quantisation margin `L_eff + delta_quant < 1` (hone's own registered line).

Everything else is a loop that reports its own agreement as evidence.

**Tags: items 1-6 CERTIFIED_BEDROCK as mathematical criteria. FALSE_BEDROCK_SUSPECT list: "more loop steps help", "residual below tau means converged", "rho(J) < 1 is a contraction", "all modes stable implies the loop is stable", "self-verification is verification", "energy stability is enough", "corner sampling covers the box", "the doubly stochastic margin is cosmetic".**

---

## 8. Exact-Q verification

File: `scripts/verify_hone_verge_diffusion_loops.py`.
Logs: `w19loops_r4/out_A.txt` (`-I -B`), `out_B.txt` (`-I -O -B`), `out_C.txt` (`-I -B -W error`).

| Family | Checks | What is verified |
| --- | ---: | --- |
| F1 hone H3 | 12 | exact Lipschitz certificates, Lyapunov `P`, envelopes, non-normal growth, limit cycle, affine fixed point |
| F2 loopsplit | 6 | doubly stochastic margin, `9/8` raw margin, aliasing factor 5, damping dial, negative damping, joint Hessian dominance |
| F3 Lakatos | 10 | strict progress, exact boundary, one-step multi-mode, first-only stall, hidden witness, bit growth `k = 1,4,8` |
| F4 switching | 6 | each factor stable, product expands, growth, no common diagonal Lyapunov, isometric positive case |
| F5 rounding | 5 | exact rate, 2-cycle, false fixed point, fooled residual gate |
| F6 Newton-Schulz | 9 | error factorisation, convergence, absorbing points, invariant interval, escape |
| F7 Al-Kashi | 5 | invariant ball, Lipschitz `1/625`, cubic factor, geometric envelope, escape |
| F8 Sinkhorn | 4 | cross ratio, margins, irrational fixed point, sublinear non-total-support tail |
| F9 DMO | 6 | four recorded `K_W`, reconstructed sweep, strict gap |
| F10 DSSC | 13 | projected contraction, sphere idempotence/non-expansiveness, hysteresis, commit vs reset, commit hysteresis, echo chamber, cross-channel detectability, shared-map blindness |
| **Total** | **76** | **76 PASS / 0 FAIL** |

Static audit of the verifier source: `0` float constants, `0` bare `assert` statements, `0` em dashes (AST scan).

---

## 9. Braid-ready integration blueprint

All experiments are CPU-feasible or single-GPU, with no weight download except where a frozen open-weight model is explicitly named. Each has a hard kill gate.

**S1. Contractive scan on a synthetic DiT (from-scratch, tiny).**
Build a 2-block DiT with a weight-tied core and a sphere projection. Measure, per batch, the exact relative residual sequence and the empirical Lipschitz estimate `hat L = max ||T(x) - T(y)|| / ||x - y||` over sampled pairs, plus the P-norm diagnostic with the calibrated `P`.
Kill gate: `hat L >= 1` on the measured batch, or residual non-monotone on `> 5%` of tokens (hone's own H3 kill gate, `PREREGISTRATION.md:152`), or no `>= 15%` FLOP saving at matched accuracy versus the fixed-depth null.

**S2. Loopsplit guards on a 2-pass tied layer.**
Enable the four guards independently (slot separation, dual-pass Hessian, doubly stochastic mixing, doorbell) as in the PR #16 ablation, with exact rational bookkeeping of the mixing margin.
Kill gate: stale-slot aliasing is not the dominant error term, or over-damping `a = 16` does not measurably hurt (the repo's own ablation says it does, so a null result would falsify the ablation), or any guard has zero effect on both rollout error and mutant rejection.

**S3. Rounding-box screen around the scan.**
For each linear block, enumerate rounding boxes as in the Cayley-gap study and test corners plus a rational grid. Then test the Krawczyk-style enclosure.
Kill gate: a box with all corners stable and an interior point with `rho > 1` (this is the positive discovery), or the screen finds no interior instability and no cover, in which case the screen is inconclusive and must be reported as such, not as stability.

**S4. Lakatos runtime verifier on a masked dLLM canvas.**
Every scan emits either an exact certificate (all constraints satisfied with a rational margin) or a counterexample witness (a violated constraint with an explicit assignment). Track subspace rank growth.
Kill gate: the same witness repeats for 3 consecutive scans (rank stall, the exact `naive_first_only` failure), or denominator bit width exceeds a fixed budget without a certificate.

**S5. Cross-channel verifier.**
Two independently parameterised heads estimate the same residual. Compute the exact discrepancy map `J1 - J2` on a calibration set.
Kill gate: numerical rank of `J1 - J2` is deficient (shared computation, blind verifier), or `rho((I - V) J) >= 1` on the committed subspace.

**S6. Frozen open-weight dLLM decoding with the full DSSC.**
Use a small frozen masked dLLM (no weight download beyond the already-cached checkpoint; zero paid API). Compare: plain unmasking, hysteresis commit, hysteresis plus contradiction reset, and full (reset plus cross-channel gate).
Kill gate: violation reduction `< 20%` at matched FLOPs, or switch rate `> K/4`, or any arm fails to beat the plain unmask baseline on exact constraint satisfaction. Report `PASS`, `FAIL` or `INCONCLUSIVE` with exact counts, never a scalar score alone.

A Stage-1 result is promotable only if all of S1-S6 report PASS. Any single FAIL kills the braid for that configuration, and the failure is recorded with its exact witness.

---

## 10. Scope, honest limits, and why the bedrock stops here

**What is established.** The exact rational identities and inequalities in Section 8 are machine-verified in this session. The repo claims in Sections 2 and 3 are read from source files at the cited commits and branches; their own verifiers and Lean audits are quoted, not re-run (no Lean toolchain or GPU was used here).

**What is not established.** No trained model was run. The verifier is a toy benchmark of the same bare operators, not the neural operators themselves. The Lakatos stall is a minimal exact model of the code's witness generator, not a replay of the 2,000-bit run. The DMO sweep family is reconstructed from the recorded values. The heat-integrator facts are read from the sibling repo's README, not re-derived here (they are elementary and the repo's own exact tests cover them).

**Why the peel stops at T4.** The remaining questions are of two kinds. The mathematical ones reduce to bedrock identities already named: associativity and distributivity of composition, the support function of a rectangular set, orthogonality of centred increments, the geometry of a grid midpoint, the Perron-Frobenius and joint-spectral-radius theorems, and the M-matrix property. The empirical ones (does a learned `T_theta` actually contract on real activations; does a real dLLM's confidence margin separate right from wrong commits) require runs that were not performed and cannot be settled by argument. Both are recorded as open, not as resolved.

The one structural conclusion that survives all four peels is this: **a loop increases quality exactly when it carries an invariant that its own update cannot change, and decreases quality when its only feedback is its own output.** In the DSSC this becomes a concrete design rule: every scan must produce either an exact certificate or an exact counterexample, the commit latch needs a deadband and a reset coil, and the verifier must read a channel the loop does not control.

---

## 11. Citation index

Repos and commits: `Moissanite-Labs/hone @ 33048ee` (main), PRs #16 `@ 0fe3946`, #19 `@ 273a08f`, #24 `@ 886257a`, #6 `@ 831c08d`, branch `feat/exact-quant-stability-cayley-gap @ 7c01a0c`; `Foundation-0/verge @ 4d22f22` (main), PR #26 `@ 626741b`; `siliconcordat/weft`; `aska-physical/heat-diffusion-cranknicolson-certs`.

hone files: `hone/refine.py`, `hone/gauge.py`, `hone/plasticity.py`, `lean/HoneCore/ContractiveRefinement.lean`, `docs/ARCHITECTURE.md`, `docs/PREREGISTRATION.md`, `docs/ENGINE_AND_SCALE1_RESULTS.md`, `docs/GATE_CHECKS.md`.

verge files: `verge/lakatos.py`, `verge/ef_compression.py`, `verge/stability.py`, `verge/periodic.py`, `verge/weyl.py`, `verge/gram.py`, `lean/VergeCore/Lakatos.lean`, `docs/ARCHITECTURE.md`, `docs/STABILITY.md`, `docs/ZONE.md`, `docs/GRAM.md`, `README.md`.

Local records: `scratch/FINDINGS_EXP_PORTAL_BRAID_FERN_IKEY_DEC14.md`, `scratch/PORTALS_P241_LOOPEDQWEN.md`, `scratch/m2ml09_looped_quant_resonance/SOP27_WHY_PEEL_M2ML09_LOOPED_QUANT_RESONANCE.md`, `cartography/UNIFIED_OPERATOR_ATLAS.md`, `cartography/CONVERGENCE_WEAVES.md`, `scratch/lpi206_ml_campaign/RECEIPT_W19_FLOW_FLASH_FRESH.md`, `scratch/lpi206_ml_campaign/REPORT_W19_FLOW_PLC_DIFFUSION_FRESH_FLASH.md`.

Heritage anchors: `Foundation-0/bayt-al-hikma @ 75db3cc` (Al-Kashi `L = 1/625`), Ghiyath al-Din Jamshid al-Kashi, *Risala al-Watar wa-l-Jayb* (1427 CE).

Verification artifacts: `scripts/verify_hone_verge_diffusion_loops.py`, `w19loops_r4/out_{A,B,C}.txt`, SHA-256 `4f51a6fa60bfc9953cc3b473ee0b0a7c4eed460dcc0e33e784135192fefb9bed`.
