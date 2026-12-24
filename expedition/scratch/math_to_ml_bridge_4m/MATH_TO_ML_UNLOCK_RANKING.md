# MATH -> ML UNLOCK RANKING — LPI-120

Ranking rule: `score = exact-operator validity x expected ML leverage / verification cost`
(sub-scores `1..5`; exact rational values, no rounding hides a tie). Only bridges whose two sides
are the *same typed operator* survive `STAGE_AB_OPERATOR_LEDGER.md` Part C.

| Rank | ID | Bridge | Repo | CLI | v | l | c | Score | Novelty |
|---|---|---|---|---|---|---|---|---|---|
| 1 | `M2ML-01` | Gauss-Markov fibre split + Haynsworth inertia -> anisotropic `PC-WSC` / LoRA projection | `SiliQuant` (`PC-WSC`), `transverse-interp` | `codex` | 5 | 5 | 2 | `25/2 = 12.5` | `N1` |
| 2 | `M2ML-02` | Wilkinson storage cliff + caustic fold locus -> low-bit PSD cliffs / logit flips / `FERN` fixed points | `SiliQuant`, `transverse-interp`, `FERN-Looped-LM` | `vibe` | 4 | 5 | 2 | `10` | `N1` |
| 3 | `M2ML-03` | Smith binary-jet precision law + weighted simplex sandwich -> mixed-precision bit budget / KV | `SiliQuant`, `EvolvingInfra` | `qwen4-max` | 5 | 4 | 2 | `10` | `N1` |
| 4 | `M2ML-04` | ISP invariant-subspace lattice + `A_safe` -> weight-edit interference shielding / post-training | `SiliQuant`, `transverse-interp` | `devin` (`fusion`) | 4 | 4 | 2 | `8` | `N1` |
| 5 | `M2ML-05` | Woodbury-Tikhonov AM-GM + `4^-b` law -> sleep-phase spectral consolidation | `sleep_paper`, `SiliQuant` | `codex` | 4 | 4 | 2 | `8` | `N1` |
| 6 | `M2ML-06` | Tropicalization / Newton polygon -> piecewise-linear ReLU / quantizer breakpoints | `HoloSphere`, `SiliKernels` | `muse-ember-1.1` | 4 | 3 | 2 | `6` | `N1` |
| 7 | `M2ML-07` | Trifference `T(8)=20`, balanced `(7,7,7)` -> ternary codebook / sparse routing | `SiliQuant` | `qwen4-max` | 2 | 3 | 2 | `3` | `N1` |
| 8 | `M2ML-08` | Reflected-norm variance `>= 7V/20` + Cerny reset -> FWHT noise floor / KV eviction horizon | `SiliQuant`, `HoloSphere` | `vibe` | 2 | 3 | 2 | `3` | `N1` |

`H4`: every CLI above is non-Claude (`codex gpt-6.3-astra`, `devin fusion/swe-2-1`, `qwen4-max`,
`vibe mistral-large-4-0`, `muse-ember-1.1`, `opencode/subq-savant-1.4-free`). No Claude is recommended
for any ML/RL/quantization/inference/WSP strike.

---

## M2ML-01 — Haynsworth fibre split = `PC-WSC` damping (verified `B1`)

**Exact operator map.**
`MATH:` `Hess Ftilde = (1/J)(2I - S^{-1}/d)`, `(1/alpha) Hess log V - Hess Ftilde = (1/(dJ)) S^{-1}(2dS-I)^2 >= 0`, `In(Hess Ftilde) = In(Hess V|Pi)`.
`ML:` `H_a = H + aI` (`PC-WSC`), `H = -(1/(dJ)) S^{-1}`, `a = 2/J`. Then `H_a = Hess Ftilde` identically; the gap is the `a`-dependent PSD margin; `In(H_a) = In(Hess V|Pi)` is the exact statement that damping preserves the sign count of the tangent Hessian while the fibre contributes exactly `k` negative directions (Haynsworth).
`LoRA/weight-edit:` if `H = sum h_j u_j u_j^T` and `U` is `H`-invariant, `u_1 in U`, `u_2 in U^perp` gives `u_1^T H u_2 = 0` exactly, so `Delta W = P_U Delta W P_V` has zero first-order interference.

**Target repo.** `Moissanite-Labs/siliquant` (`PC-WSC` path), `Moissanite-Labs/transverse-interp` (`GI-4` Wishart pullback).

**Stage-1 exact kill gate (CPU, `$0`).**
On `64` preregistered spectra (Wishart, heavy-tailed, rank-deficient, and `8` integer-scaled real layer spectra): compute `a_c = max(0, eps_H lambda_1 - lambda_min)` and exact inertia of `H_a` for `a in {0, 1/100, 3/20}`. Prediction: PD `<=> a > -lambda_min`, nothing stronger. Kill if (i) any layer has `a_c > 3/20` (fixed damping is then *unsafe*, not merely suboptimal), or (ii) the predicted PD/not-PD verdict differs from exact inertia, or (iii) the retained signal fraction `1 - sum_{lambda_i < -a} lambda_i^2 / sum lambda_i^2 < 0.99` at `a = 3/20`. Matched null: layer-permuted spectra must not change the inertia prediction (it cannot: inertia is spectral), but must change the measured per-layer KL ordering.
**Stage-2 GPU (only if Stage-1 passes).** `Qwen4-35B-A3B` 3-bit, per-layer `a_l*` vs fixed `0.15` vs 5-seed layer-permuted `a_l*`; primary: KL; Holm over 3 comparisons; kill if `a_l*` does not beat permuted null by `>= 10%` KL.

**Novelty.** `N1`: the identification `Hess Ftilde = H_a` with `a = 2/J` is new here; `N0` components (envelope theorem, Haynsworth additivity, Gauss-Markov).
**Failure risk.** `S` can be ill-conditioned so `a = 2/J` is data-dependent and may dwarf the useful statistical damping; inertia is sign-only and says nothing about magnitudes; real spectra are noisy and the exact identity is at an equilibrium point that a finite calibration only approximates.

---

## M2ML-02 — Wilkinson cliff + caustic fold = low-bit cliff (verified `B2`)

**Exact operator map.**
`MATH:` storage cliff `d* = 2^{e-54}` (`a = 2^e`) else `2^{e-53}`, inclusive iff significand even, `kappa* = a/d* in (2^53, 2^54]`; discriminant tube `dist_2(H, Sigma_PSD) = lambda_min(H)`; ejection `a > eps_H lambda_1 - lambda_min`.
`ML:` quantizer half-step `d_q = eps_q(b)/2`, `eps_q(b) = 2/2^b` on `[-1,1]`; the block keeps the sign iff `lambda_min(H) > d_q`. The exact prediction is `flip <=> kappa(H) > 2^b` (Wilkinson sharpened by the tie rule), not the naive `kappa > 2^53`.
Caustic fold `g <= (K eta/b)^2` is the normal form of the same discriminant crossing for the equilibrium map; in a looped LM `x_{t+1} = f(x_t)` the fixed-point branch is destroyed exactly when `det(Df - I)` changes sign, i.e. `1 in spec(Df)`.

**Target repo.** `SiliQuant` (FP4/INT4/2-bit kernels), `transverse-interp`, `FERN-Looped-LM`.

**Stage-1 exact kill gate (CPU).** Seeded exact integer matrices with prescribed spectra (`m <= 8`), exact round-to-nearest-even `b`-bit block quantization (`b in {2,3,4,8}`), `256` matrices per `b`. Metric: AUROC of the predicted margin `lambda_min / eps_q` against actual sign flip of `lambda_min`. Matched null: random orthogonal conjugation (same spectrum, different alignment). Kill if AUROC `< 0.90`, or if the inferred 50% flip threshold is outside `[2^{b-1}, 2^{b+1}]`, or if the conjugation null changes the flip rate by more than the Weyl tube allows. Also exact: `FERN` fixed point `x* = f(x*)` with rational `Df`; predict a branch switch exactly when `det(Df - I) = 0` (sign change), kill on any missed switch.

**Stage-2 GPU.** `Qwen4-35B-A3B` FP4/INT4: per-layer predicted cliff vs measured logit-flip count and KL; `FERN` loop `T in {1,2,4,8}` fixed-point basin shifts. Kill if Spearman `rho < 0.8` against the predicted layer order.

**Novelty.** `N1` for the exact composition (storage cliff x quantizer tube x loop fixed point); `N0` for the binary64 cliff itself (`f0#95`) and Weyl's inequality.
**Failure risk.** Per-16 block scaling makes `eps_q` block-dependent and defeats a single `kappa` threshold; the discriminant is a cone, not one hypersurface; nonlinear loop maps can have several eigenvalues crossing at once.

---

## M2ML-03 — SNF precision law + simplex sandwich = bit budget (verified `B4`, `B5`)

**Exact operator map.**
`MATH:` `A = U diag(p^{f_i}) V`, `U,V` unimodular `=> x = A^{-1} b` is determined mod `p^{L-f_max}` by `b mod p^L`, and `f_max` digits are lost (sharp). Early coefficients divisible by `p^v` give denominator order `v ceil(L/f)`, fresh precision `v floor(d/f)`. Counting: `T^N/(N! prod w) <= #{a >= 0 : sum w_i a_i < T} <= (T + sum w)^N/(N! prod w)`.
`ML:` an accumulator of width `L` bits for a layer with invariant-factor exponent `f_max` (equivalently `ceil(log_p kappa_int)`) retains `L - f_max` correct digits: **required width is `target_digits + f_max`, not `target_digits`**. The simplex count is the exact number of representable codes inside a per-group bit budget `T` with codebook weights `w_i`; it brackets the codebook size used by mixed-precision allocation.

**Target repo.** `SiliQuant` (mixed-precision / KV), `mit-han-lab/EvolvingInfra` (KV precision + PD scheduling).

**Stage-1 exact kill gate (CPU).** `1000` seeded unimodular `p`-adic examples per configuration; verify (i) determination mod `p^{L-f_max}`, (ii) sharpness (a perturbation with valuation exactly `L-f_max`), (iii) the sandwich for `N <= 5`. Then the ML proxy: exact fixed-point attention simulation with per-head `b_head = target + f_head`; metric = slope of log error vs `b_head`. Kill if the slope is outside `[0.9, 1.1]` or `R^2 < 0.95`, or if any single example violates the determination bound. Matched null: permute `f_head` across heads (destroys the per-head assignment while keeping the multiset).

**Stage-2 GPU.** `EvolvingInfra` PD run with per-head KV bits from `b_head` vs uniform bits at equal memory; primary TTFT and KL; kill if no `>= 5%` TTFT or KL win at equal bytes.

**Novelty.** `N1` for the width law as an ML allocation rule; `N0` for SNF and the simplex volume bound.
**Failure risk.** Real weight matrices over `Z` have almost all invariant factors `1`, so `f_max` is dominated by a few layers; IEEE carries are not `p`-adic (control `X7`); KV precision interacts with RoPE phases, not captured by an integer multiplier.

---

## M2ML-04 — ISP invariant lattice + `A_safe` = edit shielding

**Exact operator map.**
`MATH:` `ST = TS => ker(S - lambda I), im(S - lambda I)` are `T`-invariant; `J_3` invariant lattice is a 4-element chain; `[L,R] = P_0 != 0`; companion `[[0,-1],[1,0]]` has no 1-D rational invariant subspace.
`ML:` weight-edit interference on a quadratic model `L(W) = 1/2 tr((W-W*) H (W-W*)^T)` with two rank-1 edits `u_1, u_2` is `2 u_1^T H u_2`. If `H` is self-adjoint and `u_1 in U`, `u_2 in U^perp` for an `H`-invariant `U`, interference is exactly `0`. The `A_safe` guard `A_safe = min(0, r - rbar)` is the accept/reject predicate on the measured advantage `r` with reference `rbar`.

**Target repo.** `SiliQuant` (weight-edit / post-training path), `transverse-interp` (`S227` nulls).

**Stage-1 exact kill gate (CPU).** Random integer symmetric `H` (including non-normal `T` with `[T,T^T] != 0`), random rank-1 edits. Check (i) invariant-pair interference `= 0` exactly; (ii) non-invariant pair interference `!= 0` on `>= 95%` of pairs; (iii) `A_safe` clamp: on `10^4` synthetic advantages with `r - rbar` having mixed signs, the clamped policy must keep `100%` of positive-advantage edits and reject `100%` of negative ones. Kill if (i) fails, or (ii) `< 95%`, or (iii) any loss. Matched null: randomly rotated `U` (not `H`-invariant) must restore interference.

**Stage-2 GPU.** Two sequential LoRA/weight edits on `Qwen4-35B-A3B` with and without the invariant-subspace shield; primary: downstream task delta and KL; kill if the shield loses `> 1%` task gain or fails to reduce interference KL by `>= 10%`.

**Novelty.** `N1`; the commutant lemma and Jordan lattice are `N0` mathematics.
**Failure points.** Real Hessians are not exactly diagonalizable in the edit basis; `A_safe` needs a calibrated `rbar`; non-normal transient growth can make first-order interference a poor predictor.

---

## M2ML-05 — Woodbury-Tikhonov AM-GM = sleep consolidation (verified `B3`)

**Exact operator map.**
`MATH:` `W_WT(a,gamma) = W(H + gamma a I)(H + aI)^{-1}`, `L(W') - L(W_WT) = tr(Delta(H+aI)Delta^T) >= 0`, `lambda(1-F_WT)^2 = (1-gamma)^2 a^2 lambda/(lambda+a)^2 <= (1-gamma)^2 a/4` with equality iff `lambda = a`; uniform `b`-bit `sigma_q^2 = 4^{-b}/3` so `a*(b) ∝ 4^{-b}`.
`ML:` `WT-NREM` is the same filter with `H` the Fisher/Hessian; `REM` is its resolvent dual; `a = n/t` for sleep pressure, `a = sigma_q^2/sigma_sig^2` for quantization.

**Target repo.** `sleep_paper` (`scratch/sleep_paper`), `SiliQuant`.

**Stage-1 exact kill gate (CPU).** Exact-Q: (i) equality set of the AM-GM ceiling is exactly `{lambda = a}` for `gamma != 1`; (ii) variance ratio `sigma_q^2(b)/sigma_q^2(b+1) = 4` exactly; (iii) the optimal damping under the exact `L_min(a) = (1-gamma)^2 sum_i lambda_i w_i^2 a/(lambda_i+a)` plus noise term `sigma_q^2 sum_i 1/(lambda_i+a)` satisfies `a_opt(b+1)/a_opt(b) in [3,5]`. Kill if (i) or (ii) fail, or (iii) is outside the window. Matched null: a non-uniform `E2M1` grid must not satisfy the `4x` law (tested as control `B3-ctl4`).

**Stage-2 GPU.** Sleep-phase consolidation on `Qwen4-35B-A3B` with `WT-NREM` + `REM` braided vs Frobenius-matched null and vs `EWC`; primary: held-out KL and forgetting; kill if no `>= 10%` forgetting reduction at equal or better KL.

**Novelty.** `N1` for weaving `Hess Ftilde = H_a` into the sleep operator; the AM-GM ceiling itself is `N1` already recorded in `sleep_paper`.
**Failure risk.** `4^{-b}` is asymptotic uniform-quantizer variance; real quantizers are non-uniform and clipped; `a_opt` depends on the noise model; sleep experiments are expensive and noisy.

---

## M2ML-06 — Tropical Newton polygon = ReLU / quantizer regions

**Exact operator map.**
`MATH:` Newton polygon of a `p`-adic polynomial = Legendre transform of the valuation function; `E6 mu_crit(p) = (p-4)/(p-3)`; `q21` order classes are Newton-polygon slopes.
`ML:` a ReLU network with integer weights is a tropical rational map; its linear regions are the complement of the tropical hypersurface of the associated tropical polynomial, and the number of regions for generic coefficients is the mixed volume of the Newton polytopes (Bernshtein/Kushnirenko). Quantizer breakpoints are the vertices of the same polygon (a piecewise-linear quantizer is a tropical polynomial in the code index).

**Target repo.** `HoloSphere` (piecewise-linear kernels), `SiliKernels`.

**Stage-1 exact kill gate (CPU).** Enumerate all activation regions of small integer-weight ReLU chains (`d <= 3`, `2` layers, `n <= 3` units) and compute the mixed volume of the Newton polytopes. Kill on any generic instance where the region count differs from the mixed volume (that would mean the tropical model is misapplied), or if the quantizer breakpoint set is not the vertex set of the polygon on `>= 1` adversarial instance. Matched null: non-generic coefficients (region count `>` mixed volume with multiplicities) must be classified as non-generic, not counted as falsification.

**Stage-2 GPU.** Region/erank counts of a quantized attention head on `HoloSphere` vs the mixed-volume prediction; kill if the measured count is below the predicted generic count.

**Novelty.** `N1` application; tropical ReLU geometry is `N0`.
**Failure risk.** Real networks are non-generic and have multiplicities; mixed volume counts complex regions with multiplicity, not just real ones; quantization adds rounding boundaries that are not tropical.

---

## M2ML-07 — Trifference codes = ternary codebooks

**Exact operator map.**
`MATH:` `C subset {0,1,2}^n` trifferent iff every triple is separated in some coordinate; `T(8) = 20`; balanced columns `(7,7,7)`; `F <= 373/162 + 3(5/6)^n`.
`ML:` a ternary `{-1,0,+1}` weight codebook group of size `G`: three weight vectors that are not separated in any coordinate receive identical rounding error in every coordinate, so the group gradient is at most rank `2` there. `T(n)` is the largest group for which 3-wise coordinate separation is guaranteed.

**Target repo.** `SiliQuant` (1.58-bit / ternary packing), sparse attention routing.

**Stage-1 exact kill gate (CPU).** Brute-force `T(n)` for `n <= 4` (expected `3,4,6,9`), verify a balanced-column certificate for `n = 8` with the known `T(8) = 20` upper/lower sandwich `20 <= T(8) <= 21` (the unpartitioned optimum is still open). ML proxy: on a synthetic ternary routing task, fraction of separated triples must reach `T(d)/C(d,3) - 0.01`; kill otherwise. Matched null: random balanced codebook of the same size.

**Stage-2 GPU.** BitNet-style 1.58-bit fine-tune with trifferent-balanced groups vs random balanced groups; primary KL; kill if no `>= 5%` KL win.

**Novelty.** `N1`; `T(8)=20` is `N0` (Kurz).
**Failure risk. HIGH.** Combinatorial separation is not gradient separation (`X6`); the ternary codebook constraint may not bind in trained models; the exact optimum `T(8)` is already known so the only ML value is in the packing rule.

---

## M2ML-08 — Reflected-norm variance + Cerny = FWHT floor / KV horizon

**Exact operator map.**
`MATH:` reflected norm variance `>= 7V/20` for admissible `t <= 1/2`; `mu(1,3,4,H) = 2t/(7t+1)`; Cerny automaton `C_n` has shortest reset word `(n-1)^2`.
`ML:` `FWHT/Hadamard` sign flips are reflections; the variance lower bound is a floor on block-norm fluctuation under sign-flip randomization, hence on the quantization noise floor of a Hadamard-rotated block. KV eviction is a reset word on the cache automaton; `(n-1)^2` is the worst-case horizon for full synchronization.

**Target repo.** `SiliQuant` (`FWHT/H8`), `HoloSphere`.

**Stage-1 exact kill gate (CPU).** Exact enumeration over `2^d` signs for `d <= 12`, rational vectors, admissible `t in {1/4, 1/2}`: check variance `>= 7V/20`; exact BFS for `C_n`, `n <= 8`: shortest reset `= (n-1)^2`. Kill on any violation. Matched null: `t = 1` (non-admissible) must be allowed to violate the bound. ML proxy: forget horizon of a trained loop state; if it exceeds `(n-1)^2` for effective `n`, the automaton model is falsified.

**Stage-2 GPU.** KV eviction schedule at the predicted horizon vs shorter; measure retained-context accuracy; kill if no `>= 5%` memory win at equal accuracy.

**Novelty.** `N1`; `7V/20` and Cerny are `N0`.
**Failure risk.** The exact definition of the reflected norm and "admissible" must be pinned from the source before any Stage-1; eviction is a partial reset (`X9`), so Cerny is only a lower bound.
