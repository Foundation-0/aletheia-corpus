# SOP-22b Braid Treatise: Continuous Answer-Directed Schur-EIG (Strike 3A Bayes x Strike 1 Woodbury/Ridge x Direction 5 Schur PSD)

**Exact-`Q` Oracle & 3-Mode R4 Receipt:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/braid_schur_eig/verify_schur_eig_braid.py` (stdlib exact `fractions.Fraction`, `0` bare `assert`s, `0` float literals/calls) passes **`24/24` checks**, **`7/7` planted faults caught**, 3-mode R4 (`-I -B`, `-I -O -B`, `-I -B -W error`) bit-identical stdout SHA-256 `4e86397b9889056384b5d61d368eafcfcdcbd9e90a6d8fb5c4a005a402e708f4`.

---

## 1. Law-4 Prior-Art Honesty Audit (`N0` vs. `N1`) & Scope Boundary

| Component | Classification | Exact Prior Art & What Is Genuinely New (`N1`) |
| :--- | :--- | :--- |
| Single-step Gaussian `D_s`- / `c`-optimality & generalized Rayleigh quotient | **`N0`** | Elfving (1952), Kiefer (1959), Fedorov (1972), Pukelsheim (1993), Chaloner & Verdinelli (1995); Fisher LDA (1936), Hotelling CCA (1936); Gaussian BED (Lindley 1956, Foster et al. 2019-2021). |
| Rank-1 sequential Gaussian covariance downdate (`Sigma' = Sigma - (Sigma a a^T Sigma)/(a^T Sigma a + sig^2)`) | **`N0`** | Woodbury-Sherman-Morrison (1950); Kalman filter (1960). |
| **`SEIG-1` Pure-`Q` Woodbury-Schur Commutation & Exact `T`-Step Multiplicative Determinant Chain Rule** | **`N1`** | Proves parallel `O(d^2)` Woodbury updates on `(Sigma_{XX}, Sigma_{X|Y})` commute bit-identically with joint conditioning + Schur complement, yielding exact log-free cumulative ratio `prod_{t=0}^{T-1} (1 + S_t) = det(Sigma_{YY}^{(0)})/det(Sigma_{YY}^{(T)})` (eliminating Strike 3A's `O(|W|)` table!). |
| **`SEIG-2` (Theorem 1) Correlated Nuisance Domination Collapse** | **`N1`** | Unifies Strike 3A's `+91.21 pp` nuisance-domination tax AND Strike 1's `100% vs 12.7%/2.7%` correlated-MQAR whitening wall in one exact rational formula: both World IG and Naive Target-Projection collapse to `O(1/M^2)` while `(Sigma_{X|Y} + sig^2 I)^{-1}` achieves `1/((1+rho^2) sig^2)` (`500.75x - 8,000x` exact SNR gains). |
| **`SEIG-3` (Theorem 2) Exact Counterfactual Reversal & `GL(k_Y) x O(d) x GL(k_N)` Sham Invariance** | **`N1`** | Continuous exact analogue of Strike 3A's `100%` reversal / `0` sham shifts (`GL(k_Y)` target transform, `O(d)` sensor rotation, `GL(k_N)` nuisance reparameterization leave all scores identically invariant; swapping target `Y <-> U` flips optimal probes `100%`). |
| **`SEIG-4` (Theorem 3) Closed-Form Noise-Misspecification Sensitivity Law** | **`N1`** | Directly addresses Mistral's Strike 3A fragility #3 (hardcoded `5%` noise): exact quadratic-in-`(hat_sig^2 - sig^2)` relative loss proving **asymmetric self-shielding** (`kappa -> 0^+` unconditionally bounded by `O(sig^2/M^2) < 5e-4`, whereas overestimating past geometric-mean scale `hat_sig^2_crit = M sig sqrt((1+rho^2)/rho^2)` collapses `>99%` back to unwhitened projection). |
| **`SEIG-5` (Theorem 4) Partial-Covariance Minimax Robust Probe (Direction 5 Bridge)** | **`N1` / `N2` candidate** | Bridges Direction 5 (`PsdCorrCompletion`) directly into active experimental design: exact pure-`Q` minimax saddle transition from boundary single-sensor (`K_3 - e`, `S^* = 8/5`) to interior super-additive fusion (`C_4` anchor `S^* = 482/145 > 2x`, and `PCC-6` mandatory negativity `c <= -1/3` delivering an **exact `6x`** worst-case SNR boost!). |

**Scope Honesty (Law 5):** Continuous Gaussian Schur-EIG replaces Strike 3A's `O(|W|)` discrete table with `O(d^2)` sequential Woodbury updates for linear-Gaussian (or locally Laplace-approximated) latents; for strongly multimodal non-Gaussian posteriors, a single Gaussian covariance is an approximation (requiring mixture-of-Laplace components or particle ensembles). Also, greedy 1-step Schur-EIG is exact for independent additive sensors in Gaussian BED only up to submodularity bounds; `SEIG-1`'s telescoping determinant identity lets small lookahead beams score exact `T`-step batches purely rationally.

---

## 2. Exact Pure-`Q` Derivations (`SEIG-1` through `SEIG-5`)

### 2.1 `SEIG-1`: Woodbury-Schur Commutation & Telescoping Determinant Chain Rule
Let sensor vector `X in R^d` and target vector `Y in R^{k_Y}` have joint positive definite covariance `Sigma = [[Sigma_{XX}, Sigma_{XY}], [Sigma_{YX}, Sigma_{YY}]]`. Define the conditional nuisance Schur complement and signal matrix:
$$\Sigma_{X|Y} := \Sigma_{XX} - B, \qquad B := \Sigma_{XY} \Sigma_{YY}^{-1} \Sigma_{YX} \succeq 0.$$
For a linear probe `o_t = a_t^T X + eps_t` (`eps_t ~ N(0, sigma_t^2)` independent of `(X, Y)`), Gaussian mutual information `I(Y; o_t | H_t)` is strictly monotonic in the pure-`Q` **Schur-SNR** `S_t(a_t)` and **gain ratio** `1 + S_t(a_t)`:
$$\exp\!\big(2 I(Y; o_t \mid H_t)\big) \;=\; 1 + S_t(a_t) \;=\; \frac{a_t^\top \Sigma_{XX}^{(t)} a_t + \sigma_t^2}{a_t^\top \Sigma_{X|Y}^{(t)} a_t + \sigma_t^2}, \qquad S_t(a_t) = \frac{a_t^\top B^{(t)} a_t}{a_t^\top \Sigma_{X|Y}^{(t)} a_t + \sigma_t^2}.$$
Under unit-norm probes `||a||_2 = 1` with fixed noise `sigma^2`, `a^T Sigma_{X|Y} a + sigma^2 = a^T (Sigma_{X|Y} + sigma^2 I) a` is homogeneous of degree 2, so maximizing `S(a)` over `||a||_2 = 1` is **exact unconstrained generalized Rayleigh maximization** `(Sigma_{X|Y} + sigma^2 I)^{-1} B` (`O(d^3)` once, or `O(d^2)` per probe via Woodbury!).

**Theorem (`SEIG-1`, Commutation & Multi-Step Telescoping):**
1. **Tower-Law Commutation:** Conditioning `(X, Y)` on `o_t = a_t^T X + eps_t` and then taking the Schur complement of `Y` equals running **two parallel `O(d^2)` rank-1 Woodbury downdates** on `Sigma_{XX}` and `Sigma_{X|Y}` directly (ZERO `O(|W|)` table!):
   $$\Sigma_{XX}^{(t+1)} = \Sigma_{XX}^{(t)} - \frac{\Sigma_{XX}^{(t)} a_t a_t^\top \Sigma_{XX}^{(t)}}{a_t^\top \Sigma_{XX}^{(t)} a_t + \sigma_t^2}, \qquad \Sigma_{X|Y}^{(t+1)} = \Sigma_{X|Y}^{(t)} - \frac{\Sigma_{X|Y}^{(t)} a_t a_t^\top \Sigma_{X|Y}^{(t)}}{a_t^\top \Sigma_{X|Y}^{(t)} a_t + \sigma_t^2}.$$
2. **Pure-`Q` `T`-Step Chain Rule:** For ANY probe sequence `A = [a_0; ...; a_{T-1}]` with `D_sig = diag(sigma_0^2, ..., sigma_{T-1}^2)`,
   $$\prod_{t=0}^{T-1} \big(1 + S_t(a_t)\big) \;=\; \frac{\det(\Sigma_{YY}^{(0)})}{\det(\Sigma_{YY}^{(T)})} \;=\; \frac{\det(D_\sigma + A \Sigma_{XX}^{(0)} A^\top)}{\det(D_\sigma + A \Sigma_{X|Y}^{(0)} A^\top)}.$$
*Verified in `verify_schur_eig_braid.py` (`SEIG1_*`): 3-step `5 x 5` joint (`d = 3, k_Y = 2`) bit-exact commutation and exact ratio `2648306/8281` across all 3 expressions.*

### 2.2 `SEIG-2` (Theorem 1): Correlated Nuisance Domination Collapse
Consider the oblique correlated-nuisance sensor model `X_1 = Y + rho M U`, `X_2 = M U` (`Y, U` iid `N(0, 1)`, nuisance scale `M >> 1`, coupling `rho != 0`, noise `sigma^2`):
$$\Sigma_{XX} = \begin{pmatrix} 1 + \rho^2 M^2 & \rho M^2 \\ \rho M^2 & M^2 \end{pmatrix}, \qquad B = \begin{pmatrix} 1 & 0 \\ 0 & 0 \end{pmatrix}, \qquad \Sigma_{X|Y} = M^2 \begin{pmatrix} \rho^2 & \rho \\ \rho & 1 \end{pmatrix}.$$
Compare all three policies under fixed unit-norm sensor noise `sigma^2`:
1. **World IG (`max a^T Sigma_{XX} a`, Strike 3A baseline):** Aligns with nuisance direction `a_world = (rho, 1)`, collapsing to `S(a_world) = rho^2 / [M^2 (1 + rho^2)^2 + sigma^2 (1 + rho^2)] = O(1/M^2)`.
2. **Naive Target-Correlation (`max a^T B a`, Strike 1 unwhitened analogue):** Picks `a_naive = (1, 0)` (ignoring `Sigma_{X|Y}`), collapsing to `S(a_naive) = 1 / (rho^2 M^2 + sigma^2) = O(1/(rho^2 M^2))`.
3. **Answer-Directed Schur-EIG (`(Sigma_{X|Y} + sigma^2 I)^{-1} e_1`):** Exact rational whitening probe `a^* = (sigma^2 + M^2, -rho M^2)^T` achieves the global maximum
   $$S(a^*) = \frac{\sigma^2 + M^2}{\sigma^2\big(\sigma^2 + M^2(1 + \rho^2)\big)} \xrightarrow{M \to \infty} \frac{1}{(1 + \rho^2)\sigma^2}, \qquad \frac{S(a^*)}{S(a_{\mathrm{naive}})} = 1 + \frac{\rho^2 M^4}{\sigma^2\big(\sigma^2 + M^2(1 + \rho^2)\big)}.$$
*Exact verified gains (`SEIG2_T1_*`): at `(rho=1, M=10, sig^2=1/10)`, `S^* = 10010/2001 ~ 5.0025` vs `S_naive = 10/1001` (`500.75x` speedup!) vs `S_world = 5/2001` (`2,002x` speedup!); at `(rho=2, M=50, sig^2=1/4)`, `S^*/S_naive = 400050001/50001 ~ 8,000.8x`!*

### 2.3 `SEIG-3` (Theorem 2): Exact Counterfactual Reversal & Zero Sham-Shift Invariance
1. **Zero Sham Shifts:** Under ANY invertible target transform `Y -> T_Y Y` (`T_Y in GL(k_Y, Q)`), `B(T_Y Y) = (Sigma_{XY} T_Y^T)(T_Y Sigma_{YY} T_Y^T)^{-1}(T_Y Sigma_{YX}) = B(Y)` identically; under ANY orthogonal sensor rotation `X -> Q X, a -> Q a` (`Q in O(d, Q)`), `S(Q a) = S(a)` identically; under ANY invertible nuisance reparameterization `U -> T_U U`, `Sigma_{X|U}` and `B_U` are identical. (Verified on `T_Y = [[3,-2],[1,5]]`, Pythagorean `Q = (1/5)[[3,-4],[4,3]]`, and `U -> (-7/3) U`.)
2. **Exact `100%` Counterfactual Reversal:** Keeping `Sigma_{XX}` fixed on `(rho=1, M=10, sig^2=1/10)` and swapping the requested target from `Y` to `U`:
   - Optimal probe flips from `a^*(Y) = (1001/10, -100)^T` to `a^*(U) = (rho sig^2, 1 + sig^2)^T = (1/10, 11/10)^T`.
   - On deck `{p_1 = (1, -1), p_2 = (0, 1)}`: target `Y` scores `S_Y(p_1) = 5 > 0 = S_Y(p_2)` (`100% p_1`); target `U` scores `S_U(p_1) = 0 < 1000 = S_U(p_2)` (`100% p_2`), matching Strike 3A's reversal/sham protocol in continuous geometry.

### 2.4 `SEIG-4` (Theorem 3): Exact Closed-Form Noise-Misspecification Law
If true noise is `sigma^2` and assumed noise is `hat_sigma^2 = kappa * sigma^2`, the misspecified probe `hat_a = (hat_sigma^2 + M^2, -rho M^2)^T` suffers the **exact pure-`Q` relative SNR loss**:
$$1 - \frac{S_{\mathrm{true}}(\hat{a})}{S^*} \;=\; \frac{\rho^2 M^4 \, (\hat{\sigma}^2 - \sigma^2)^2}{(\sigma^2 + M^2)\Big[\rho^2 M^2 \hat{\sigma}^4 + \sigma^2\big((\hat{\sigma}^2 + M^2)^2 + \rho^2 M^4\big)\Big]} \;\underset{\sigma^2, \hat{\sigma}^2 \ll M^2}{\sim}\; \frac{\rho^2}{1 + \rho^2}\, (\kappa - 1)^2\, \frac{\sigma^2}{M^2}.$$
- **Asymmetric Self-Shielding Law:** Underestimating noise (`kappa -> 0^+`) is **unconditionally safe**, with loss capped by `<= (rho^2/(1+rho^2)) (sigma^2/M^2)` (`27000000/55152069427 < 5e-4` even at `100x` underestimate!). Conversely, overestimating noise crosses the `50%`-loss threshold at the geometric-mean scale `hat_sigma^2_crit = M sigma sqrt((1+rho^2)/rho^2)` (`kappa = 10`: `3.82%` loss; `kappa = 100`: `80.19%` loss; `kappa = 10000`: `99.76%` collapse back to unwhitened projection, matching Strike 1's `lambda`-overregularization break!).

### 2.5 `SEIG-5` (Theorem 4): Partial-Covariance Minimax Robust Probe (Direction 5 Bridge)
When two unit-variance sensors `(X_1, X_2)` have known target correlations `r = (r_1, r_2)` (`s_i = sqrt(1 - r_i^2)`) and **unobserved cross-sensor correlation `c = Corr(X_1, X_2)`**, `a^T Sigma_{X|Y}(c) a = s_1^2 a_1^2 + s_2^2 a_2^2 + 2 a_1 a_2 (c - r_1 r_2)` is affine in `c`, so the minimax SNR over any Direction 5 PSD completion interval `c in [c^-, c^+]` is evaluated exactly at the endpoints `{c^-, c^+}`:
- **Regime 1 (Unconstrained `K_3 - e`, `r = (4/5, 3/5), sig^2 = 1/25`, PSD iff `c in [0, 24/25]`):** Naive `c = 0` plug-in `a_+ = (1, 1)` claims `49/3 = 16.33` yet collapses at valid `c = 24/25` to **`49/51 = 0.961` (`-40%` below single sensor `e_1 = 8/5 = 1.600`!)**. Exact pure-`Q` KKT derivatives at `a_2 = 0` (`-36/25 < 0 < +156/25`) prove **`a^* = e_1 = (1, 0)`** (`S^* = 8/5`) is the unique global minimax saddle optimum!
- **Regime 2 (`C_4` Anchor Tightening, `Z` with `d = (3/5, -3/5)` -> `c in [0, 7/25]`):** Direction 5 `C_4` feasibility shifts the minimax saddle **strictly into the interior** at **`a^* = (83, 50)^T`** (`worst c = 7/25`), achieving **`S^* = 482/145 = 3.324` (`> 2.08x` above `e_1 = 8/5`!)**.
- **Regime 3 (`PCC-6` Mandatory-Negativity Super-Additive Boost):** On `r = (1/2, 1/2), sig^2 = 1/10`, unconstrained `c in [-1/2, 1]` caps combined worst-case SNR at `5/16` (barely above `e_1 = 5/17`), whereas Direction 5 `PCC-6` forced negativity `c <= -1/3` boosts `S(a_+)` to **`15/8`: an EXACT `6x` worst-case minimax gain!**

---

## 3. Stage-2 Engineering Blueprint (`O(d^2)` Drop-In Kernel)

### 3.1 Core `O(d^2)` Sequential Schur-EIG Loop (PyTorch / CPU Reference, Zero `O(|W|)` Table)
Maintain `(Sigma_XX, Sigma_XgY)` in `fp32` (or square-root Cholesky factors `(L_XX, L_XgY)` via Strike 1 `qr_root` to prevent `lam -> 0` PSD drift; default small `hat_sigma^2 << M^2` per Theorem 3!):
1. **Score Candidate Probes `{a_j}_{j=1}^M` in One Batched Solve (`O(M d^2)`):**
   Compute `S(a_j) = (a_j^T Sigma_XX a_j + hat_sig^2 ||a_j||^2) / (a_j^T Sigma_XgY a_j + hat_sig^2 ||a_j||^2) - 1` (or for continuous probing, extract top eigenvector of `(Sigma_XgY + hat_sig^2 I)^{-1} (Sigma_XX - Sigma_XgY)` via `5` steps of preconditioned power iteration!).
2. **Robust Partial-Covariance Guard (Direction 5):** Whenever off-diagonal entries of `Sigma_XX` are estimated from disjoint batches/masks, apply `PsdCorrCompletion` interval endpoints `[c^-, c^+]` (or worst-case `Sigma_XgY + eps_psd I`) and select `argmax_j min_{c in {c^-, c^+}} S(a_j; c)`.
3. **Acquire Observation `o_t` & Apply Parallel `O(d^2)` Woodbury Downdates (`SEIG-1`):**
   Downdate BOTH `Sigma_XX` and `Sigma_XgY` with `(a_{j^*}, hat_sig^2)` in `O(d^2)` (`16 KiB` SRAM at `d = 64`!), update target posterior mean `mu_Y`, and halt when `det(Sigma_YY^{(t)}) / det(Sigma_YY^{(0)}) <= tau`.

### 3.2 Concrete Drop-In Targets Across Our Stack
1. **`transverse-interp` (Weight-Cloud Active Causal Steering):**
   - *Latent split:* `Y` = target causal circuit / behavioral readout (`k_Y = 1..8` logit differences or SAE task concepts); `N` = high-variance orthogonal/correlated nuisance activations (`M >> 1`: syntax, position, formatting norms); probes `a_j` = candidate weight-group ablations / steering vectors / linear SAE features.
   - *Why standard probes fail (Theorem 1):* High-variance nuisance (`World IG`) picks formatting/norm directions; naive gradient/correlation alignment (`a_naive`) picks directions confounded by correlated nuisance (`rho != 0`).
   - *Drop-in win:* Maintaining `(Sigma_XX, Sigma_XgY)` over `d = 64..256` PCA/SAE feature groups selects nuisance-whitened steering interventions `a^* propto (Sigma_XgY + hat_sig^2 I)^{-1} Sigma_XY` in `< 0.5 ms/step`, directly passing Astra's counterfactual target-reversal & sham-invariance audits!
2. **Aletheia / Verge Experiment-Gate Selection (`SOP-29` Active Router):**
   - *Latent split:* `Y` = binary/low-dim decision verdict (`PASS/FAIL` of a structural hypothesis, e.g., `TC^0` wall vs T1 bug); `N` = nuisance hyperparameters (seed variance, tokenizer quirks, padding length); candidate probes `a_j` = preregistered ablations (`cost c_j` in RTX 3080 GPU-minutes).
   - *Drop-in rule:* Select the next ablation maximizing **cost-normalized Answer-Directed EIG**: `j^* = argmax_j (1/(2 c_j)) log(1 + S_t(a_j))`, updated sequentially via `SEIG-1` Woodbury downdates as each gate completes, preventing GPU budgets from burning `10/10` probes on high-variance nuisance metrics (`BPB` noise) that carry zero information about the scientific verdict `Y`!
