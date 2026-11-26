# Preregistration `PREREG-W11` — Wave-11 Frontier Operator Synthesis (`EXP-Q25a`..`EXP-Q25e`, Portals `127–135`)

- **Protocol ID:** `PREREG-W11`
- **Locked Date (UTC):** `2026-11-26`
- **Governance:** `SOP-12` (Zero-HARKing Automatic Steelmanned Preregistration), `CS-08` (Compute / Parameter / Token Parity), `CS-25` (Zero-Drop Value Capture), `Law 3` (`R5` Tamper-Refusal Oracles), `Law 4` (Literal Grading — Zero Mid-Flight Gate Mutation), `Law 5` (Explicit Non-Commutativity Obstructions `W11-OBS-1..9`).
- **Source Portals (`notes/portals_wave11_2026_11_25/`):**
  1. `01_arxiv_2610_02185v1.txt` — *Decoding Looped Transformers Better for (Almost) Free* (`LoopCD`, Weihao Liu et al., Apple, `arXiv:2610.02185v1`, Oct 2026) -> `Portal 127` / `EXP-Q25a`
  2. `02_jyopari_attn_simplicity.txt` — *Simplicity Bias in Attention* (Jyo Pari et al., MIT, 2026) -> `Portal 128` / `EXP-Q25c`
  3. `03_hazy_platos_key.txt` — *Plato's Key* (Vivien Cheng, Jerry Liu, Morris Yau, Chris Ré, Hazy Research, Stanford, Nov 25, 2026) -> `Portal 129` / `EXP-Q25b`
  4. `04_five_pde_physics_quote.txt` — Canonical Five-PDE Continuum Operator Quintet (Heat, d'Alembert Wave, Maxwell Dipole, Inviscid Navier–Stokes / Joukowski Kutta Circulation, Free Schrödinger Dispersion) -> `Portal 130`
  5. `05_lookatmyquant_self_editing.txt` — *Recursive Self-Improvement at 4B via Self-Play Weight Editing* (Shin Megami Boson, Nov 2026) -> `Portal 131` / `EXP-Q25d`
  6. `06_arxiv_2611_34924v1.txt` — *An Algebraic Quantization of Gravity from the Null Cone* (Venkatesa Chandrasekaran, Stanford, `arXiv:2611.34924v1`, Nov 2026) -> `Portal 132`
  7. `07_rybin_astra_opt.txt` + `08_gurobi_llm_mip.txt` — *GPT 6.2 Astra Mathematical Optimization* (Dmitry Rybin, Nov 23, 2026) & *LLMs for Mixed-Integer Programming* (Edward Rothberg, Gurobi, Nov 17, 2026) -> `Portal 133` / `EXP-Q25e`
  8. `gh_lsernau_grh-lean.txt` — `lsernau/grh-lean @ 72fead102f` (Unreviewed `76k`/`300k`-line Lean 4.35.0 + Mathlib GRH artifact) -> `Portal 134` / `EXP-Q25e`
  9. `gh_stutxo_gaupenov-guyon-venier.txt` — `stutxo/gaupenov-guyon-venier @ cea3ae285e` (Verified Lean 4.19.0 vacuous-orbit Rickroll prank `dQw4w9WgXcQ`) + `SOP-10` genuine siblings `stutxo/codex32_lean` (`BIP 93`) & `stutxo/sapio_tee` (Nitro Enclave `ProgramOracle`) -> `Portal 135` / `EXP-Q25e`

---

## 1. Hypothesis `H17a` (`EXP-Q25a`) — `LoopCD-Hidden` Spherical Chord vs. Geodesic SLERP & $SU(2)$ Holonomy Extrapolation on `HoloSphere` `SafeHopf-CayleyDecay`

### 1.1 Mathematical Formulation
Let $h_1, h_R \in S^{d-1}$ ($\|h_1\|_2 = \|h_R\|_2 = 1$) denote the unit-sphere recurrent states after iteration $1$ (or warm post-noise reference $r_0$) and final iteration $R$, separated by geodesic angle $\theta = \arccos\langle h_1, h_R\rangle \in (0, \pi)$.
1. **Spherical Chord Extrapolation (`LoopCD-Hidden` + Spherical Projection, `0` Extra Output Passes):**
   $$h_{\mathrm{chord}}(\omega) = \frac{(1+\omega)h_R - \omega h_1}{\|(1+\omega)h_R - \omega h_1\|_2}, \qquad \omega \ge 0.$$
   In the oriented plane $\operatorname{span}(h_1, h_R)$, the extrapolated angle $\alpha_{\mathrm{chord}}(\omega; \theta) = \arccos\langle h_R, h_{\mathrm{chord}}(\omega)\rangle$ satisfies the exact identity:
   $$\tan\alpha_{\mathrm{chord}}(\omega; \theta) = \frac{\omega\sin\theta}{1 + \omega(1 - \cos\theta)}, \qquad \lim_{\omega\to\infty} \alpha_{\mathrm{chord}}(\omega; \theta) = \frac{\pi - \theta}{2} < \frac{\pi}{2}.$$
   Thus Euclidean chord contrast followed by `RMSNorm`/spherical projection is **intrinsically self-damping** (`W11-OBS-1`), whereas geodesic SLERP extrapolation $h_{\mathrm{slerp}}(\omega) = \frac{\sin((1+\omega)\theta)}{\sin\theta} h_R - \frac{\sin(\omega\theta)}{\sin\theta} h_1$ advances linearly as $\alpha_{\mathrm{slerp}}(\omega; \theta) = \omega\theta$ and suffers antipodal wraparound overshoot whenever $\omega\theta > \frac{\pi}{2}$.
2. **Non-Abelian Spinor-Holonomy Contrastive Extrapolation ($SU(2)$):**
   Given reference holonomy $U_1 \in SU(2)$ and final holonomy $U_R \in SU(2)$ on the `SafeHopf-CayleyDecay` loop trajectory (`OBS-S114-03`, $t_r = t_0 / (1 + r/\tau_d)$), define right-relative refinement holonomy $\Delta U_{1\to R} = U_1^{-1} U_R \in SU(2)$ and guided holonomy:
   $$U_{\mathrm{guide}}(\omega) = U_R \left(U_1^{-1} U_R\right)^\omega \in SU(2),$$
   contrasted against SFU-free Cayley-tangent linear extrapolation $w_{\mathrm{guide}} = (1+\omega)w_R - \omega w_1$, $q_{\mathrm{cayley}}(w) = \frac{(1-\|w\|^2,\, 2w)}{1+\|w\|^2}$, measuring exact Baker–Campbell–Hausdorff non-commutativity residual $\|U_{\mathrm{guide}}(\omega) - q_{\mathrm{cayley}}(w_{\mathrm{guide}})\|_F$.

### 1.2 Explicit Controls & `CS-08` Parity
- **Compute / Parameter Parity (`CS-08`):** Zero parameter change (`0` extra weights); `LoopCD-Hidden` and `SU2-Holonomy-LoopCD` execute the LM head **once** (`0` extra coda/head FLOPs); half-depth arm ($R_{\mathrm{half}} = \lfloor R/2 \rfloor$) must save $\ge 22.5\%$ forward FLOPs relative to unguided full depth $R$.
- **Negative Controls:** (C1) Batch/position-permuted reference $h_1^{\mathrm{perm}}$ (isolating true directional refinement from norm/temperature perturbation); (C2) intra-iteration uncompleted mid-block layer state (`W11-OBS-1`, expected to degrade accuracy); (C3) geodesic `SLERP-LoopCD` at large $\omega \in \{1.0, 2.0\}$ testing wraparound overshoot.

### 1.3 Preregistered Falsification / Kill Gate
- **`CONFIRMED`:** (1) Pure-`Fraction`/exact CPU oracle (`verify_loopcd_sphere_geometry.py`, `3`-mode `-I` parity) certifies the exact $\tan\alpha_{\mathrm{chord}}$ law, strict $\alpha_{\mathrm{chord}} < (\pi-\theta)/2$ self-damping bound vs. SLERP overshoot, and exact $SU(2)$ BCH deviation bounds; **AND** (2) on live converged `HoloSphere` looped evaluation, half-depth $R/2$ with `LoopCD-Hidden` or `SU2-Holonomy-LoopCD` matches within $+0.010\text{ BPB}$ or beats unguided full-depth $R$ ($p_{\mathrm{Holm}} < 0.05$) while strictly outperforming $h_1^{\mathrm{perm}}$ and intra-iteration controls.
- **`PARTIAL`:** Gate (1) passes `100%` and full-depth $R$ improves significantly ($p_{\mathrm{Holm}} < 0.05$), while half-depth $R/2$ misses the $+0.010\text{ BPB}$ full-depth parity threshold.
- **`FALSIFIED`:** Neither full-depth nor half-depth `LoopCD-Hidden` / `SU2-Holonomy-LoopCD` significantly beats unguided decoding and $h_1^{\mathrm{perm}}$ ($p_{\mathrm{Holm}} \ge 0.05$).

---

## 2. Hypothesis `H17b` (`EXP-Q25b`) — `Plato's Key` Closed-Form $O(d)\times\mathbb{R}_+$ Procrustes Transfer & Sub-256 PC Geometry Across `Row3_HoloSphereV3` vs. `Row0_RoPE_nGPT`

### 2.1 Mathematical Formulation
Given donor hidden keys $Z_A \in \mathbb{R}^{d\times N_{\mathrm{cal}}}$ and recipient hidden keys $Z_B \in \mathbb{R}^{d\times N_{\mathrm{cal}}}$ ($N_{\mathrm{cal}} < 5{,}000$ strictly held-out-disjoint calibration contexts) from matched converged `Row3_HoloSphereV3_UnifiedCellOp` ($15.23\text{M}$, `0` input-emb params, native $S^3$ holonomy + `A_16 Block-H4`) and `Row0_RoPE_nGPT` ($15.41\text{M}$, FlashAttn RoPE), let $\tilde{Z}_A = Z_A - \mu_A \mathbf{1}^\top$, $\tilde{Z}_B = Z_B - \mu_B \mathbf{1}^\top$. Compute in closed form (`0` gradient steps):
$$\tilde{Z}_B \tilde{Z}_A^\top = U \Sigma V^\top, \qquad R = U V^\top \in O(d), \qquad s = \frac{\|\tilde{Z}_B\|_F}{\|\tilde{Z}_A\|_F}, \qquad \hat{z}_B = \mu_B + s R (z_A - \mu_A).$$
Evaluate bidirectional (`Row3 -> Row0` and `Row0 -> Row3`) single-state key swaps across layer pairs $(\ell_A, \ell_B)$, 3-way rotation chaining ($A \to B \to C$), top-$k$ PCA subspace projections $k \in \{16, 32, 64, 128, 256, 512\}$, and **dark-memory unlocking** (swapping donor keys on held-out sequences where donor recalls target token top-1, recipient misses under greedy prompt, yet recipient stores target under top-50 / few-shot / paraphrase probe).

### 2.2 Explicit Controls & `CS-08` Parity
- **Matched Training Provenance (`CS-08`):** Both `Row3_HoloSphereV3` and `Row0_RoPE_nGPT` are trained on the identical `19.66M`-token (`600` steps $\times$ `32,768` tok/step) SHA-disjoint corpus (`CS-08 <= 0.31%` param delta).
- **Controls:** (C1) Recipient self-swap upper reference; (C2) Haar-random $R_{\mathrm{rand}} \in O(d)$ with matched scale $s$; (C3) sample-shuffled donor pairing; (C4) unrescaled least-squares / ridge regression (`W11-OBS-3` scale-shrinkage test); (C5) `mKNN`-selected layer pair vs. validation-transfer-selected layer pair (`22–38%` depth test).

### 2.3 Preregistered Falsification / Kill Gate
- **`CONFIRMED`:** Closed-form $O(d)\times\mathbb{R}_+$ transfer between `Row3_HoloSphereV3` and `Row0_RoPE_nGPT` retains $\ge 50\%$ of recipient self-swap transfer accuracy (and beats Haar-random + shuffled controls at Holm-corrected $p_{\mathrm{Holm}} < 0.01$), **AND** either (a) native $S^3$-structured `Row3` achieves $\ge 70\%$ of full-rank transfer at $k \le 128$ principal components (sub-256 rank compression) or (b) rotated donor keys unlock $> 5\times$ more recipient dark memories than random-rotation controls.
- **`FALSIFIED`:** Cross-architecture `Row3 <-> Row0` Procrustes swap fails to retain $\ge 50\%$ of self-swap accuracy or fails to beat controls at $p_{\mathrm{Holm}} < 0.01$ (indicating `0`-embedding `H_256 x bent4` + non-Abelian $SU(2)$ holonomy induces a non-isometric representation manifold relative to RoPE-nGPT).

---

## 3. Hypothesis `H17c` (`EXP-Q25c`) — Linear-Initialized Polynomial Attention $G(s)/H(s)$ with Cauchy–Schwarz Denominator Projection Inside `HoloSphere` `V_ring`

### 3.1 Mathematical Formulation
For L2-normalized queries/keys $\hat{\mathbf{q}}, \hat{\mathbf{k}}_i \in S^{d_h-1}$ and positive multiplier $g = e^\gamma > 0$ ($\gamma_0 = 0 \implies g_0 = 1$, $|s_i| = |g\,\hat{\mathbf{q}}^\top \hat{\mathbf{k}}_i| \le g$), parameterize `V_ring` attention as:
$$A_{\mathrm{poly}}(\mathbf{q}) = \frac{\sum_{i=1}^n G(s_i)\mathbf{v}_i}{\sum_{i=1}^n H(s_i)}, \qquad G(s) = \sum_{r=0}^P a_r s^r, \qquad H(s) = 1 + \sum_{r=1}^P b_r s^r \quad (P = 8).$$
Initialize strictly at signed linear attention ($a_1 = 1$, $a_{r\ne 1} = 0$, $b_{r\ge 1} = 0$). After every optimizer step, enforce the **Cauchy–Schwarz Denominator Projection** (`W11-OBS-2`) with fixed budget $\rho = 0.5 \in (0, 1)$:
$$m = \sum_{r=1}^P |b_r| g^r; \qquad \text{if } m > \rho,\quad b_r \leftarrow \frac{\rho}{m}\,b_r \;\;\forall r \in \{1,\dots,P\},$$
guaranteeing $|H(s_i) - 1| \le m \le \rho \implies n(1-\rho) \le \sum_{i=1}^n H(s_i) \le n(1+\rho)$ (`0` denominator cancellations without forward clamping).

### 3.2 Explicit Controls & `CS-08` Parity
- **Matched Capacity & Budget (`CS-08`):** Identical block width, depth, batch size, step count, and 15-point LR grid across seeds `{0, 1, 2}` (`+119` scalar polynomial coeffs, zero weight decay on $(a_r, b_r)$).
- **Controls:** (C1) Fixed signed linear readout ($G(s)=s, H(s)=1$); (C2) fixed `softmax` readout ($G(s)=H(s)=e^s$); (C3) truncated-exponential initialization $G = H = T_8(s) = \sum_{r=0}^8 s^r / r!$ at $\rho = 0.5$ and $\rho = 1.8$ (testing initialization simplicity bias at identical expressive capacity); (C4) unprojected polynomial readout ($\rho = \infty$, reproducing denominator-zero NaN rate).

### 3.3 Preregistered Falsification / Kill Gate
- **`CONFIRMED`:** Projected linear-initialized $G(s)/H(s)$ (`rho = 0.5`) records `0 / 45` non-finite runs across LR sweeps, beats both `softmax` and $T_8$-initialized polynomial attention on in-context linear regression MSE across all `3/3` seeds, and stays within `2.0 pp` of `softmax` accuracy on `8x8` shuffled lookup / `M_S3` scoped macro recall.
- **`FALSIFIED`:** Any projected `rho = 0.5` run diverges (`NaN`/`Inf`), OR linear-initialized $G(s)/H(s)$ fails to beat $T_8$-initialization on regression across all `3/3` seeds, OR drops `> 2.0 pp` below `softmax` on `8x8` lookup / `M_S3`.

---

## 4. Hypothesis `H17d` (`EXP-Q25d`) — Multi-Generation Self-Play Specialist Editor Training with `Weft` `16 B` $\Pi_{t_0}$ Rollback Gate to Cure `H11b` Falsification

### 4.1 Mathematical Formulation
To cure `Track S111` `H11b`'s single-shot `Weft-Smith` $G_\psi$ falsification (`#3339`), separate three roles over base parameters $\theta_0$:
1. **Bit-identical reference $\theta_0$** (supplying prose-KL and anchor checks),
2. **Evolving modular plate/adapter solver $\theta_t$** (`d <= 128` fluid plates), and
3. **Frozen RL-trained specialist editor $\phi_{\mathrm{gen}}$** (`Gen 0 -> Gen 1 -> Gen 2` trained across self-play editing episodes without merging solver task deltas $\Delta\theta_t$ back into $\phi_{\mathrm{gen}}$, avoiding `W11-OBS-5` `-9.0 pp` closed-loop interference).

At cumulative round $t$, a proposed edit $\Delta\theta_t$ commits to $\theta_{t+1} = \theta_t + \Delta\theta_t$ **if and only if** all four atomic `Weft` reserve-commit clauses pass:
$$\mathrm{Acc}_{\mathrm{res}}(\theta_t + \Delta\theta_t) > \mathrm{Acc}_{\mathrm{res}}(\theta_t) \;\land\; \mathrm{Acc}_{\mathcal{B}_0}(\theta_t + \Delta\theta_t) = 1.0 \;\land\; \mathrm{KL}\!\left(p_{\theta_0} \,\|\, p_{\theta_t + \Delta\theta_t}\right) \le 0.005\text{ nats} \;\land\; C_{\mathrm{row}}\!\left(\sum_{k\le t}\Delta W_k\right) \le \tau_{\mathrm{row}};$$
otherwise execute hardware-atomic `Weft` `16 B` $\Pi_{t_0}$ holonomy/state rollback (`post_rollback_drift == 0.0`).

### 4.2 Explicit Controls & `CS-08` Parity
- **Equal Rollout Compute (`CS-08`):** Match total practice rollout budget (`512` episodes) between `Gen-2` recursive self-play (`2 x 256` episodes) and the 1-round flat `Gen-0` control (`1 x 512` `Gen-0` episodes); disable all Python/external tools at test time; enforce strict 8-gram / SHA-256 disjointness between practice, reserve $\mathcal{D}_{\mathrm{res}}$, and sealed holdout $\mathcal{D}_{\mathrm{test}}$.
- **Controls:** (C1) Untrained `Gen-0` editor (`0` editor-RL rollouts, reproducing `0/3` reserve-gate failure); (C2) equal-compute 1-round flat `Gen-0` control (`512` rollouts); (C3) naive closed-loop shared-weight editor-solver merge; (C4) sibling-bleed & contradiction-trap refusal suite.

### 4.3 Preregistered Falsification / Kill Gate
- **`CONFIRMED`:** Frozen `Gen-2` specialist editor beats **both** untrained `Gen-0` and equal-compute flat `Gen-0` control by $\ge +5.0\text{ pp}$ ($p_{\mathrm{Holm}} < 0.01$) on sealed tool-free unseen holdout tasks while holding `0` anchor regressions on $\mathcal{B}_0$, general-prose $\mathrm{KL} \le 0.005\text{ nats}$, sibling bleed $\le 3.5\%$, and `0.0` `Weft` `16 B` rollback drift on rejected rounds.
- **`FALSIFIED`:** `Gen-2` fails to beat equal-compute flat `Gen-0` by $\ge +5.0\text{ pp}$ at $p_{\mathrm{Holm}} < 0.01$, breaches $\mathrm{KL} > 0.005\text{ nats}$, or regresses any $\mathcal{B}_0$ anchor.

---

## 5. Hypothesis `H17e` (`EXP-Q25e`) — `W4-OBS-2` Statement-Fidelity Audit (`lsernau/grh-lean` & `stutxo/*`) + Exact-$\mathbb{Q}$ Farkas/Delsarte Dual-Certificate Optimization Benchmark

### 5.1 Mathematical Formulation
1. **Part A — Zero-Build Formal Statement-Fidelity vs. Kernel-Validity Scanner (`W4-OBS-2` / `W11-OBS-8..9`):**
   Audit the declaration AST, imported Mathlib definitions, hypothesis non-vacuity, and `#print axioms` scripts of:
   - `lsernau/grh-lean @ 72fead102f` (`grh-compact/` `76k` L & `grh/` `300k` L, `5` main RH / Dirichlet-$L$ GRH theorems),
   - `stutxo/gaupenov-guyon-venier @ cea3ae285e` (positive vacuity/prank calibration target: `def transition (state : Int) : Int := state` + base-256 Rickroll `dQw4w9WgXcQ`), and
   - `stutxo/codex32_lean` (`SOP-10` genuine BIP-93 `GF(32)` Shamir/BCH pure `Lean 4.34.0` + `Std` proofs),
   without running a `24 GB` / `2 h` local Mathlib build. Classify each theorem into `(KERNEL_AXIOM_CLEAN, CANONICAL_DEF_BOUND, NON_VACUOUS_PREMISE, STATEMENT_FIDELITY_VERDICT)`.
2. **Part B — Exact-$\mathbb{Q}$ Farkas / Delsarte / SDP Dual-Certificate Optimization Benchmark (`W11-OBS-7`):**
   Require every heuristic or LLM-proposed bound on LP/MIP/coding instances $P: \min\{c^\top x : A x \ge b, x \ge 0\}$ to emit an **exact rational dual witness** $y \in \mathbb{Q}_{\ge 0}^m$ verified in zero-float `Fraction` arithmetic ($A^\top y \le c \implies c^\top x \ge b^\top y$ identically, `0` `1e-6` solver-tolerance escapes). Benchmark structured LNS + dual cutting-plane synthesis against out-of-the-box solver baselines across (a) hard/open symmetry-rich combinatorial instances and (b) row/column-permuted obfuscated copies (`Gurobi` obfuscation control) plus (c) tractable benchmark instances (`W11-OBS-7` overhead check) under strict `CS-08` wall-clock parity (`<= 300 s` CPU, `OPENBLAS_NUM_THREADS=1`).

### 5.2 Preregistered Falsification / Kill Gate
- **`CONFIRMED`:** (1) Statement-fidelity scanner flags `100%` of vacuous/aliased definitions (`gaupenov-guyon-venier` + synthetic alias/premise trojans) with `0` false positives on `codex32_lean` and produces an auditable declaration-by-declaration fidelity table for all `5/5` `grh-lean` theorems; **AND** (2) exact-$\mathbb{Q}$ dual verifier kills `100%` of float-infeasible / tampered dual certificates (`R5` fail-closed) while demonstrating certified dual-bound improvement on hard structured instances (retaining $\ge 50\%$ gain under row/column permutation obfuscation) and honestly reporting any slowdown on tractable controls.
- **`PARTIAL`:** Gate (1) and `100%` exact-$\mathbb{Q}$ `R5` dual verification pass, while permuted-instance dual-bound retention falls below `50%`.
- **`FALSIFIED`:** Any vacuous/tampered certificate escapes (`R5` breach) or structured dual synthesis fails to improve any hard-instance bound under `CS-08` wall-clock parity.
