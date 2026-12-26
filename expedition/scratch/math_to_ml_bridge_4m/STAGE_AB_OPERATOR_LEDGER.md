# STAGE A/B OPERATOR LEDGER — LPI-120 (4M-context math-to-ML bridge)

Model: `opencode/subq-savant-1.4-free` (4M context, non-Claude, `H4`-safe).
Every row is a typed triple `(Ambient R, Operator T, Invariant/Obstruction Cert C)` with the
vocabulary stripped. A row enters the bridge ranking only when the *same typed operator* appears
on both sides; domain nouns never count as evidence (`Law 5`).

---

## Part A — Recent math wave as bare operator triples

### A1. Riesz reduced quotient / exact Sylvester inertia (`math0#149`, FS-04)
- `R = {lambda > 0, sum lambda = 1, sum lambda_i a_i = x} x Pi`, `Pi` affine hull, `dim Pi = m`, fibre direction `K`, `k = N-1-m`, `d = alpha+1`, `J = sum_{i<j} |a_i-a_j|^2 lambda_i lambda_j`.
- `T = Hess F|_{K^perp}` with `F = (1/r) log G - log J`, `G = sum c_i lambda_i^r`, `r = 1-1/d`; `S = sum_i lambda_i b_i b_i^T / R_i`, `b_i = a_i - p`, `R_i = |b_i|^2`.
- `C = In(Hess Ftilde) = In(Hess V|Pi)`; `Hess Ftilde = (1/J)(2I - S^{-1}/d)`; `(1/alpha) Hess log V - Hess Ftilde = (1/(dJ)) S^{-1}(2dS-I)^2 >= 0`; `In(Hess F) = In(V) + (0,k,0)` (Haynsworth); `D Theta = 2dS`.
- Exact ML-relevant content: **`Hess Ftilde` is literally `H_a` with `H = -(1/(dJ)) S^{-1}` and `a = 2/J`** (verified in `B1`).

### A2. Triangle Riesz caustics / cusps (`math0#148`, FS-03)
- `R = labelled non-collinear sites x positive projective charges x alpha > 0`.
- `T = x -> equilibrium map` (critical points of `V = sum q_i R_i^{-alpha}`), shape Jacobian `DS`.
- `C =` one regular physical oval; exactly 3 ordinary charge cusps; total outside/inside/fold/cusp `= 2/4/3/2`; one strict planar minimum inside; `S(I) = I/2`, `H(I) = alpha I`; rational positive chart bijective on squared shape once per label; **919 nonzero Jacobian coefficients all negative**; integer witness `q = (2197,1690,10)` at `alpha = 1`; 90 exact eliminations, 5 negative controls rejected.

### A3. Q21 annihilator towers / Newton polygon (`math0#152`, FS-01)
- `R = p`-adic elliptic divisibility data `(E, P)`, `p >= 5`, `h = r + v_p(n)`.
- `T = Q_2 Q_1 Delta` annihilator (both stages zero on slots 0,1), `G = Q_2 Q_1 Delta`.
- `C = v_p(G_r) >= 3h-4` (sharp; `>= 8` at `r = 4`), full pair `P(p^2 L) P(pL)` gives `>= 3r-4g`; carry-digit iff test; Newton-polygon order classes. Counterexamples at `(5,8,1,1)`, `(5,12,1,1)`, `p = 2,3`.

### A4. Trifference codes (`math0#155`, FS-06)
- `R = {0,1,2}^n`, `T =` coordinate-wise restriction to triples, `C =` every triple separated in some coordinate.
- `C = T(1..8) = 3,4,6,9,10,13,16,20`; balanced column tables `(7,7,7)`; 25 orbits; 427,624,275 lift pairs; 0 completions at `n = 8`; unpartitioned `F <= 373/162 + 3(5/6)^n`; `20 <= T(8) <= 21` was open, `21` requires every column `(7,7,7)`.

### A5. Fermat quotient lifts (`math0#156`, FS-08)
- `R = F_p^2 x s x h`, `T = Delta(p^h)/p^h` (order of vanishing at first hits).
- `C = h* = 1 + max({0} union J)`; order `>= 3` iff `F_h/p = 0 mod p`; order `>= 4` iff a displayed congruence on third hits; 2119/1546798 first hits; `N0` 49/75791 with 36 misses above 29.
- **Explicit obstruction in the source**: depth-to-height filter transfer `(15 mod 25 at 5)` and the automatic third factor at `3109` (digit `125`) are OBSTRUCTED.

### A6. RationalAbc thresholds, simplex sandwich, Smith binary jet (`math0#151/#154`, portal 147)
- `R = Z_p^d` jet budget `L`, invariant factors `p^{f_1} | ... | p^{f_d}`.
- `T =` binary-jet linear system `T_L`; `C =` largest Smith factor = least denominator; early coefficients divisible by `p^v` give denominator order `v ceil(L/f)` and fresh precision `v floor(d/f)`; example `h = 2X+Y`, `kappa = 1`, chart denominators `4` and `1`, `Y` chart solvable mod `8`, fails mod `16`; 1772 charts, 270 local denominators, 186 modular probes.
- Weighted simplex: `T^N/(N! prod w) <= #{a >= 0 : sum w_i a_i < T} <= (T + sum w)^N/(N! prod w)`.
- Threshold inversion `B_j <= T_2(12j+62)` with `K = 12j+63` library bound; slope candidates `min(12j+59, 47j/4+67, 129j/11+3log2 j+53)`.

### A7. Wilkinson sign-flip cliffs (`f0#95`, VECTOR 4)
- `R =` IEEE binary64 lattice (round-to-nearest-even).
- `T =` block `[[a, a+d],[a-d, a]]` rounded entrywise (or `H + aI` congruence).
- `C =` PD lost iff both entries round to `a`; `d* = 2^(e-54)` if `a = 2^e` else `2^(e-53)`, inclusive iff significand even; `kappa* = a/d* in (2^53, 2^54]`, `= 2^54` iff `a` is a power of two; abstention exactly on `lambda_min(B) in (-rho, rho]`; 73 values, 6271 exact checks.

### A8. 1337 portfolio (`math0#146`)
- `R =` admissible parameter space `t <= 1/2`, `H` nonempty subsets.
- `T =` reflected norm / compound matrix / two-row shapes; `C = Var(reflected norm) >= 7V/20`; `mu(1,3,4,H) = 2t/(7t+1)`; `s = 2m` has `(m-1) floor(m/2)` exceptions; `33/107 <= mu(1,50,57,58) <= 287/920`; directed leading coefficient FAILS.

### A9. Affine prime triples (`math0#153`, FS-05)
- `R =` arithmetic progression `(6t+1, 8t+1, 12t+1)`, `T =` local-density sieve, `C =` exceptional `n <=> n = 24t-1`, `t != 1 mod 3`; `S in [11.432678904385404, 11.433021899615659]`; infinitude = Dickson/Bateman-Horn **open**.

### A10. Tao ISP companion / invariant-subspace lattice (`math0#135/#143`)
- `R = Mat_n(Q)` / finitely supported sequences `c_00(Q)`.
- `T =` shift `R`, `L`, weighted shift, companion matrix.
- `C =` `L o R = id`, `R o L != id`, `[L,R] = P_0 != 0` (rank-1), Beurling tail chain strictly descending, `R` has no nonzero finitely supported eigenvector; commutant lemma `ST = TS => ker(S-lambda I), im(S-lambda I)` are `T`-invariant; `J_3` has exactly 4 invariant subspaces vs `2^n` for diagonalizable; irreducible companion `[[0,-1],[1,0]]` has zero 1-D rational invariant subspace.

### A11. Other wave items kept typed
- `math0#134` sup reduction, `u*` minimiser (N0).
- `math0#145` D2-2 ISP integer atom count `D*int(9) = D*int(10) = 558`; 8 cuts exclude 620 orbits; `d >= 11 => D >= 2195`.
- `math0#137` tropical/Newton-polygon valuations; `E6 mu_crit(p) = (p-4)/(p-3)`.
- `math0#134..#156` Bayt al-Hikma corpus reads are `N0` historical (`SOP-16`) and enter no bridge as evidence.

---

## Part B — Active ML bottlenecks as bare operator triples

### B1. `SiliQuant` / `Weft` low-bit quantization
- `R =` weight matrix `W` x activation covariance cone `H = X^T X >= 0` x bit-width `b`.
- `T =` quantize-dequantize `Q_b(W)`; damped whitening `H_a = H + aI`; `W(I-(1-gamma)a(H+aI)^{-1})`.
- `C =` KL/PPL floor, `kappa(H)`; `sigma_q^2 ∝ 4^{-b}`; `siliquant#143/#144 hA16BG128 KL = .01787`, `H_a = (H + a hbar I)/(1+a)` (`-8.39/-15.63 dB`); `S220/222` Rope `R_t` block law `2.09 bpw`, `WT2 21.9k -> 14.24`; `P670` `FP4/INT4 = 343/144`, `r* = (38976+sqrt(16144128))/56448 ~ 0.7610`.

### B2. `PC-WSC` (post-training weight-space compression)
- `R =` layer Fisher/Hessian spectra; `T = H_a = H + aI` with `a = 0.15` (`N = 16384`); `C =` `tr = .995`, `cd = .0841` on Qwen3.5-9B, `507.9k -> 24.53` (3b); Gemma-4-E4B C2 `tr = .9784`, `cd = .2564`, 280 rejects.

### B3. `SGQ4` weight-edit advantage sign flip
- `R =` edit space of A2/A3B/A4/A5 adapters; `T =` `Delta W_A`; `C =` `cos(Delta W_A2, Delta W_A4) = -0.00085262`, `kappa_orth = 1.41391 <= sqrt2`; `A_wrong = +k/16 > 0 -> A_safe = min(0, r - rbar)` (`0/6561`).

### B4. `P537` weight-space Fisher projection
- `R = W in R^{d x k}`, `G_b` activation metric; `T = tr(L_ws Delta W G_b Delta W^T)`; `C =` top-1 `5.03x` (`.581`), R@3 `2.94x` (`.725`), `S^{d-1}` `37.5x -> 1`, KKT `{1, 9/25}`, `(1/M^2, 2/M^2)`.

### B5. `transverse-interp` (representation geometry)
- `R =` hidden-state manifold; `T =` pullback `g_a = J^T J + aI`; `C =` stability `.990/.956`, fidelity `.998/.999`, live KL `3.93x/2.67x` vs null (`p = .0072`), `a_rel = 0.05`, `kappa 10^6 -> 1.54` (`2162x`).

### B6. `sleep_paper` / `bi0#5` consolidation
- `R =` weight x curvature `H`; `T =` `WT-NREM` `W -> W(I-eta Pi_ker H)` / `W_WT(a,gamma) = W(H+gamma aI)(H+aI)^{-1}`; `REM` resolvent `G(t) = (1+t) Gbar^T (I + (t/n) Gbar Gbar^T)^{-1} Gbar`; `C =` exact variational excess `tr(Delta(H+aI)Delta^T) >= 0`, AM-GM ceiling `(1-gamma)^2 a/4`, bit-width `a*(b) ∝ 4^{-b}` (`5.0x` observed 4b -> 3b), `eta_* = sqrt(wd/(c kappa))`, `T_* = sqrt(beta/alpha)`.

### B6b. `HoloSphere` / `SiliKernels`
- `R =` tensor tiles, `SRAM/L2/L3`; `T =` `FWHT/Monarch2/BlockH4/A16` kernels; `C =` SOL, `0` spills, `746 GB/s` (`93.75%` SOL), `7.55 us` top-2 margin kernel, `Joint1b x 4/6` `2.8418x` decode.

### B7. `FERN` looped LM
- `R =` residual stream `x in R^d`, loop count `T`; `T =` `x -> f^T(x)` with Cayley `SO(d)` anchoring; `C =` unanchored residual explodes (`log10 RMS = 33.94`, cos `0.517`, rel `L2 = 0.950`), anchored `O(1)` (`0.237`, `cos 0.9960`, rel `L2 0.0898`, ortho defect `0.2632`), `Joint1b` `cos 0.9970`, sign-flip Holm `p = 3e-4`; gain sweep `0.0278 -> 0.1617` vs Cayley `[0.064, 0.100]`.

### B8. `ikey` (key-space editing)
- `R =` key matrix `K`, `d = 512`, rank `k = 512`; `T =` unpaired Procrustes / Woodbury-Tikhonov `gamma = 1.25`; `C =` `pinv_lambda0` collapses (`||R||_2 = 77.13`, `71.81%`, `-27.70 pp`), `woodbury_tikhonov` `||R||_2 = 1.25`, `99.28%`, `paired_procrustes 99.64%`, unpaired `99.64%`, 16-D core `95.79%`, random `O(d)` null `0.26%`, all exact `2^12` Holm `p = .001953`.

### B9. `EvolvingInfra` (PD disaggregation / KV)
- `R =` prefill/decode pools, shared-L2 RDMA KV; `T =` P<->D swap, online NNLS prefill + coupon-collector decode equalizer; `C =` `3.10x` SLO goodput (`8921` vs `2875 tok/s/GPU`), `5.67x` TTFT, `4.1x` E2E, `14x` P95; walls: 4 models, NVIDIA-only, hybrid attention refused, KV retention OFF in tested configs, hidden offline priors.

### B10. `TubeGuard` / Wilkinson tube (inference)
- `R =` logit/router margins, hidden states; `T =` tube indicator `dist(x, Sigma) <= rho`; `C =` `Delta_logit > rho` exact head-only; `W6` false-safe witness `W = (1,-1)^T`, `h = 1 -> htilde = -1`, `Delta~ = 2`, `rho_head = 0`; `H5` upstream-drift impossibility.

### B11. `nibbling` / post-training
- `R =` token distribution over 3 domain teachers; `T =` sampled-token MOPD `beta = 1/5`, lag `<= 16`; `C =` affine cost, budget hinge, centered returns, constrained projection, log ratio, route replay, XOR; 85,349 exact checks, `PY_3X_PARITY = PASS`.

### B12. `weight-edit-files` / `nibbling` / `hone`
- `R =` on-disk weight blocks; `T =` rank-1 edits + projection + merge; `C =` interference `2 u_1^T H u_2`, `rho_USWS = b^2/(ac) < 1`, `[R,S] = 0 <=> [H_blk, H_off] = 0`, `tr(D(H+aI)D^T) > 0`.

---

## Part C — FALSE BRIDGES / OBSTRUCTED TRANSFERS (rejected, `10`)

| # | Tempting bridge | Exact obstruction | Ruling |
|---|---|---|---|
| X1 | `p`-adic ultrametric -> real quantization "distance" | A `p`-adic absolute value is non-Archimedean and cannot be embedded in an ordered field; only the valuation (tropical/Newton polygon) descends. | REJECT direct; allow only via A3/A11 tropical slope. |
| X2 | FS-08 depth-to-height filter -> loop-iteration precision | The source receipt itself records the transfer OBSTRUCTED (`15 mod 25 at 5`, digit `125` at `3109`). | REJECT (`HOLD`). |
| X3 | Dickson prime triple -> finite grid code count | Dickson/Bateman-Horn is conditional and asymptotic; local densities are not an exact finite count. | REJECT as theorem; keep only as heuristic. |
| X4 | Caustic cusp count `3` -> loss-landscape cusp count | The caustic count is a degree-14 real elimination on a specific rational family; a diffeomorphism does not preserve cusp counts, and neural losses are not that family. | REJECT unless an exact normal form is exhibited. |
| X5 | Sylvester inertia -> quantization error magnitude | Inertia is invariant under congruence only; orthogonal quantization perturbations change eigenvalues, not just inertia. | REJECT magnitude claim; keep inertia as a *sign* certificate. |
| X6 | Trifference combinatorial separation -> gradient separation in ternary nets | A separating coordinate need not carry nonzero gradient (dead unit / zero activation), so the implication is one-way. | REJECT as training guarantee; keep as codebook packing bound. |
| X7 | Smith normal form over `Z_p` -> IEEE-754 accumulation | SNF is exact over a DVR; FP addition is non-associative and carries break the digit-loss bound. | REJECT FP transfer; keep exact fixed-point/integer transfer. |
| X8 | Krawtchouk/FWHT spectrum -> `p`-adic valuation slope | FWHT is an orthogonal real transform; valuations are non-Archimedean. Equality holds only after tropicalizing the Walsh polynomial. | REJECT spectral equality. |
| X9 | Cerny reset word -> KV eviction | Cerny synchronizes *all* states; eviction is a partial reset/selection, so the bound is only a lower bound on the horizon. | REJECT as exact horizon. |
| X10 | `hA16BG128` KL -> Wilkinson tube radius | KL is an average divergence; the tube radius is a sup-norm margin. No norm equivalence with matching constants is known. | REJECT; the exact statement is `W6` false-safe, not a KL bound. |

`OBSTRUCTED_REJECTED_COUNT = 10`.
