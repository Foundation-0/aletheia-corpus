# `PREREG_Q129_ARM3B` (`Track S261 / EXP-Q129`) — Plato's Key Base $\leftrightarrow$ Instruct Geometric Bridge & Curl Crossover

- **Track / Experiment / Sub-Arm ID:** `Track S261` / `EXP-Q129` / `arm3b_platos_key_bridge` (`Q129-Arm3-B`)
- **Preregistration Lock Timestamp (UTC):** `2026-12-02T15:55:00Z` (`SOP-12` / `SOP-16` / `SOP-19` / `SOP-20` + `#5631` / `#5655`)
- **Novelty Accounting (`Law 4`):** **`N0`** (strictly locked at `N0` until all kill gates `KG_3B_1..4` close and any claimed advantage over *Plato's Key* Orthogonal Procrustes $sR$ clears independent non-Claude R2 verification; honest negatives stay `N0`).
- **Scope & Parent-Anchor Immutability:**
  - Exclusive write directory: `$HOME/Projects/expedition/track-s261-transverse-interpretability/arm3b_platos_key_bridge/`.
  - Parent sealed anchors (`PREREG_Q129.md`, `PRIOR_ART_AND_GAP_AUDIT_Q129.md`, `PRIOR_ART_ADDENDUM_Q129_BOOST.md`, and sibling `arm3_real_llm_tomography/` receipts) are strictly **read-only and untouched**.
  - **`SmolLM2` is SKIPPED** (`smollm2_skipped = true`).
  - **Hard `H4` Policy:** ZERO Claude on neural probing/inference/R2 auditing.
  - **Zero Weight / Binary Footprint in `expedition/`:** `WEIGHTS=0 / ELF=0 / .pyc=0 / .npy=0 / .npz=0 / .pt=0 / .pkl=0 / CRLF=0 / symlinks=0`. Temporary cross-process hidden-state staging lives strictly in `/tmp/q129_arm3b_staging/` during live GPU runs and is deleted before final assembly and verification.
  - **Host Serialization Guard (`K-06` + `#5631`):** Every live GPU worker loads **strictly 1 model per fresh OS process** directly onto `cuda:0` via `meta` + `safetensors.safe_open` (peak worker CPU RAM `VmHWM < 2.5 GiB`, peak VRAM `<= 6.5 GiB`, `post_teardown_allocated_bytes == 0`, CUDA-free parent post-exit `nvidia-smi < 50 MiB`), wrapped in:
    `time env HF_HUB_OFFLINE=1 $HOME/.venvs/aletheia-gpu/bin/python3 -I -B $HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py --exec --min-mem-gib 5 --require-gpu-idle --timeout-seconds 900 -- <cmd>`

---

## 1. Verified Read-Only Anchors & Prior-Art Boundary (`Law 4` / `SOP-16`)

| Anchor Artifact (`$HOME`-Rooted Path) | Verified SHA-256 | Role |
|---|---|---|
| `$HOME/Projects/expedition/track-s261-transverse-interpretability/PREREG_Q129.md` | `6bde60c6e17cd03fa931ae68c4a3d83d4daf5486a6bfb2636e43e8b9e30b0d55` | Untouched parent `EXP-Q129` preregistration |
| `$HOME/Projects/expedition/track-s261-transverse-interpretability/PRIOR_ART_AND_GAP_AUDIT_Q129.md` | `d808ca3bb43ca40b9ecb4627f09f6b9ba730d643e8213b815bca1d0c4ee8518c` | Untouched sealed 5-cluster prior-art anchor |
| `$HOME/Projects/expedition/track-s261-transverse-interpretability/PRIOR_ART_ADDENDUM_Q129_BOOST.md` | `92304afda20e7a287d94b6eb65360b9e384b6f7f4b05142b7fdafb30183c2bc5` | `/boost` `Portal 129` (*Plato's Key* + `PRH v5` + `S121`) `N0` boundary |
| `$HOME/Projects/expedition/track-s261-transverse-interpretability/arm3_real_llm_tomography/metrics_qwen_base.json` | `0a473e5a7d74637f4d246a40d263dafe2f98612c3c6bb26ca9fcc4e1aef15914` | Read-only Arm 3 `Qwen2.5-1.5B` Base tomography cross-check |
| `$HOME/Projects/expedition/track-s261-transverse-interpretability/arm3_real_llm_tomography/metrics_qwen_inst.json` | `50aef85d3d0e1c09253559096060b1db92e5de395a2cef31e6a1c1437db4ebcd` | Read-only Arm 3 `Qwen2.5-1.5B-Instruct` tomography cross-check |

- **Critical `N0` Boundary (`Portal 129`):** *Plato's Key* (Cheng, Liu, Yau, & Ré, 2026) already establishes closed-form $O(d)\times\mathbb{R}_+$ Orthogonal Procrustes cross-model key transport (`38–43%` factual swap involving `Qwen2.5-1.5B` Base) and observes the `mKNN` early-depth peak (`~5%` depth, `4.5%` swap) vs. functional middle-depth peak (`~22–38%` depth). Clean local `Track S121` Probe B falsifies `SphereMap` quadrupole removal (`-6.69 pp` vs Procrustes) and shows `Frob = OLS` when $N_{\mathrm{train}} \le 49$.
- **Exact Open Questions Targeted by `Q129-Arm3-B`:**
  1. On **`Qwen2.5-1.5B` Base $\leftrightarrow$ `Qwen2.5-1.5B-Instruct`** (`L=28`, `H=1536`, `I=8960`, `SwiGLU`, `V=151936`, identical `tokenizer.json`) with well-conditioned strict entity-disjoint `Train / Val / Test` splits, does an **Oblique Biorthogonal / Spectral+Skew Bridge ($P_{\mathrm{obl}}$)** outperform **Orthogonal Procrustes ($sR$)** and rival or outperform **Unconstrained Ridge/OLS ($W_{\mathrm{lin}}$)**?
  2. Does the layer-by-layer ($\ell = 0, \dots, 27$) **Procrustes-vs-Oblique gap** (and the `mKNN`-vs-functional depth crossover) track post-training **antisymmetric tangent curl ($D_{\mathrm{skew}}^{\mathrm{tan}}$ / $\rho_{\mathrm{skew}}$)**, **Henrici non-normality ($\eta_{\mathrm{NN}}$)**, and **SwiGLU order-3 transverse bending / gate-up commutator ($D_3$, $[J_{\mathrm{up}}, J_{\mathrm{gate}}]$)** shifts?
  3. Under **zero-shot cross-model hidden-state grafting** (`Base -> Inst` AND `Inst -> Base`) on strictly held-out prompts, what are exact full-vocab held-out **KL divergence**, **Top-1 agreement**, and **IOI / Factual clean & counterfactual swap recovery** across all 28 layers for `Identity`, `MeanShift`, `Procrustes (sR)`, `Ridge (W_lin)`, `Oblique (P_obl)`, `RandomOrth`, and `LayerPerm`?
- **`SOP-16` (`NO_FORCED_BRIDGE`):** All LLM bridge/grafting constructs remain purely mechanistic/linear-algebraic (`NO_FORCED_BRIDGE` to historical or unrelated tracks).

---

## 2. Deterministic Entity-Disjoint Corpus & Split Protocol

All prompts are generated deterministically (zero external network fetches, `HF_HUB_OFFLINE=1`) and validated so every Factual/IOI target and foil token encodes to **strictly 1 token** in the shared `Qwen2.5-1.5B` tokenizer. Subject entities, IOI person names, and prompt strings are **strictly disjoint** across `Train`, `Val`, and `Test` (zero string/entity leakage verified programmatically).

| Split | Composition | Exact Role |
|---|---|---|
| **`Train`** (`N_train = 1,600`) | `160` Factual (8 relations, Train-only entities) + `120` IOI (Train-only names) + `1,320` diverse syntactic/semantic/arithmetic/science/induction prompts | Fit ONLY $(\mu_A, \mu_B)$, active PCA subspace $Q_m$ ($m=256$), `sR`, `W_lin(lambda)`, `P_obl(k, beta)`, and `PairPerm` null |
| **`Val`** (`N_val = 160`) | `48` Factual (Val-only entities) + `32` IOI (Val-only names) + `80` General prompts | Select ONLY hyperparameters ($\lambda$ for `W_lin`, $(k, \beta)$ for `P_obl`) and Val-optimal grafting layer $\ell_{\mathrm{val}}^*$ (zero `Test` peeking) |
| **`Test`** (`N_test = 128` Protocol-A + `64` Protocol-B swap pairs) | `64` Factual (8 relations, Test-only entities -> `32` same-relation counterfactual swap pairs) + `32` IOI (Test-only names -> `32` counterfactual indirect-object swap pairs) + `32` General held-out prompts | Strictly held-out evaluation of geometric metrics (`R^2`, cosine, NMSE, `mKNN(k=10)`), full-vocab KL, Top-1 agreement, IOI/Factual clean recovery, and Plato's Key counterfactual swap recovery |
| **`Tomography Subset`** (`N_tomo = 32`) | `16` Factual + `16` IOI held-out prompts | Per-layer ($\ell = 0, \dots, 27$) exact autograd VJP projected Jacobian (`r=12` orthonormal probes), full-dim Hutchinson JVP-VJP $D_{\mathrm{skew}}^{\mathrm{tan}}$, $\rho_{\mathrm{skew}}$, $\eta_{\mathrm{NN}}$, Jacobian `obl_orth_gap`, and SwiGLU order-3 $D_3$ + $[J_{\mathrm{up}}, J_{\mathrm{gate}}]$ |

---

## 3. Exact Mathematical Formulations of Bridges & Matched Nulls

At each layer $\ell \in \{0, \dots, 27\}$ and direction $A \to B \in \{\text{Base}\to\text{Inst},\, \text{Inst}\to\text{Base}\}$, let $\mu_A, \mu_B \in \mathbb{R}^{1536}$ be `Train`-only means and $\tilde{Z}_A = Z_A^{\mathrm{tr}} - \mathbf{1}\mu_A^\top$, $\tilde{Z}_B = Z_B^{\mathrm{tr}} - \mathbf{1}\mu_B^\top$:

1. **`identity`** (same-init reference): $\hat{z}_B = z_A$.
2. **`mean_shift`** (translation reference): $\hat{z}_B = \mu_B + (z_A - \mu_A)$.
3. **`procrustes_sr`** (`sR`, Plato's Key `N0` baseline):
   $$M = \tilde{Z}_A^\top \tilde{Z}_B = U \Sigma V^\top, \quad R = V U^\top \in O(d), \quad s = \frac{\operatorname{tr}(\Sigma)}{\|\tilde{Z}_A\|_F^2}, \quad \hat{z}_B^{\mathrm{proc}}(z_A) = \mu_B + s R (z_A - \mu_A).$$
4. **`ridge_wlin`** (`W_lin`, Unconstrained Ridge/OLS):
   $$W_{\mathrm{lin}}(\alpha) = \tilde{Z}_B^\top \tilde{Z}_A \Bigl(\tilde{Z}_A^\top \tilde{Z}_A + \alpha \tfrac{\|\tilde{Z}_A\|_F^2}{d} I_d\Bigr)^{-1}, \quad \alpha \in \{10^{-4}, 10^{-3}, 10^{-2}, 10^{-1}, 0.5, 1, 5, 20, 100\},$$
   selected strictly by minimum `Val` MSE (with unregularized OLS $\alpha = 10^{-8}$ logged separately for `S121` continuity).
5. **`oblique_pobl`** (`P_obl`, Oblique Biorthogonal / Spectral+Skew Bridge):
   In the Procrustes-aligned training coordinates $U_A = \tilde{Z}_A (sR)^\top$ with Procrustes residual $E = \tilde{Z}_B - U_A$:
   - Let $Q_m \in \mathbb{R}^{d \times m}$ ($m = 256$) be the top-$m$ orthonormal principal subspace of `Train` $U_A$.
   - Fit compressed non-normal residual operator $\Delta_Q(\beta) = E_m^\top U_m \bigl(U_m^\top U_m + \beta \tfrac{\|U_m\|_F^2}{m} I_m\bigr)^{-1} \in \mathbb{R}^{m \times m}$, decomposed into symmetric spectral stretch $S_Q = \frac{1}{2}(\Delta_Q + \Delta_Q^\top)$ and antisymmetric curl/skew $\Omega_Q = \frac{1}{2}(\Delta_Q - \Delta_Q^\top)$.
   - Compute the exact real-respecting top-$k$ biorthogonal eigendecomposition $\Delta_Q^{(k)} = R_k \Lambda_k L_k^\top$ ($L_k^\top R_k = I_k$, complex conjugate eigenpairs retained intact so $\tilde{R}_k = Q_m R_k, \tilde{L}_k = Q_m L_k$ produce a strictly real oblique projector $P_{\mathrm{obl},k} = \tilde{R}_k \tilde{L}_k^\top$ satisfying $P_{\mathrm{obl},k}^2 = P_{\mathrm{obl},k}$, $\|P_{\mathrm{obl},k}\|_2 \ge 1$).
   - Select $(k, \beta)$ strictly on `Val` MSE from $k \in \{8, 16, 32, 64, 128, 256\}$, $\beta \in \{10^{-3}, 10^{-2}, 10^{-1}, 1.0, 10.0\}$:
     $$\hat{z}_B^{\mathrm{obl}}(z_A) = \mu_B + \Bigl(I_d + \tilde{R}_k \Lambda_k \tilde{L}_k^\top\Bigr)\, sR\,(z_A - \mu_A).$$
   - Ablations `oblique_sym_only` ($S_Q$ only) and `oblique_skew_only` ($\Omega_Q$ only) are logged verbatim on `Test`.
6. **Matched Adversarial Nulls:**
   - **`random_orth_null`:** Haar-random $R_{\mathrm{rand}} \in O(d)$ with matched Procrustes scale $s$ and `Train` means $(\mu_A, \mu_B)$ (5 seeded draws averaged for geometric metrics; fixed seeded draw for live grafting).
   - **`layer_perm_null`:** Deterministic antipodal layer derangement $\pi(\ell) = (\ell + 14) \bmod 28$, fitting a Procrustes bridge from mismatched donor layer $\pi(\ell)$ to recipient layer $\ell$ (strictly tests layer-specific alignment vs. generic residual correlation).
   - **`pair_perm_null`:** Shuffled-pairing `Train` null $(Z_A^{\mathrm{tr}}, \Pi Z_B^{\mathrm{tr}})$ testing semantic correspondence vs. marginal distribution matching.

---

## 4. Falsifiable Kill Gates (`KG_3B_1..KG_3B_4`) — Zero Waivers

All thresholds below are locked prior to live GPU execution and enforced verbatim in `arm3b_verify.py --check`. Permutation p-values use exact $(1+k)/(B+1)$ ($B = 2,000$); multiple tests use Holm–Bonferroni correction; paired bootstrap CIs use $B_{\mathrm{boot}} = 2,000$ seeded resamples.

| Gate | Sub-Clauses & Exact Preregistered Thresholds | Pass Condition |
|---|---|---|
| **`KG_3B_1`**<br>*(Held-Out Geometric Bridge & Oblique-vs-Procrustes Gap)* | **(1a) Real-vs-Null Validity:** Across functional middle layers $\ell \in [5, 22]$ in BOTH `Base -> Inst` and `Inst -> Base`, each learned bridge (`procrustes_sr`, `ridge_wlin`, `oblique_pobl`) beats BOTH `random_orth_null` and `layer_perm_null` (and `pair_perm_null`) on held-out Test $R^2$ and cosine similarity with paired Cohen's $d \ge 0.8$ and Holm $p < 0.01$.<br>**(1b) Oblique-vs-Procrustes Superiority:** Across all 28 layers in BOTH directions, `oblique_pobl` improves held-out Test $R^2$ over `procrustes_sr` by **`>= +0.02`** (OR reduces held-out Test NMSE by **`>= 5.0%`** relative) with paired bootstrap `95% CI > 0` and Holm $p < 0.01$, while staying within `<= 0.01` $R^2$ of `ridge_wlin`. | `null_sep_pass AND oblique_beats_procrustes_pass` |
| **`KG_3B_2`**<br>*(Layer-Wise Curl & SwiGLU $D_3$ Shift Tracking + `mKNN` Crossover)* | **(2a) Curl / $D_3$ Shift Tracking:** Across $\ell \in \{0, \dots, 27\}$, test Spearman $\rho_s$ between the layer-wise Procrustes-vs-Oblique gap ($\Delta R^2_{\mathrm{obl-proc}}(\ell)$ or grafting $\Delta \mathrm{KL}_{\mathrm{proc-obl}}(\ell)$) and the layer-wise post-training shifts $\{|\Delta \rho_{\mathrm{skew}}(\ell)|, |\Delta D_{\mathrm{skew}}^{\mathrm{tan}}(\ell)|, |\Delta \eta_{\mathrm{NN}}(\ell)|, |\Delta D_3(\ell)|, |\Delta C_{\mathrm{gate,up}}(\ell)|\}$ against $B=2,000$ layer-permutation nulls (Holm-corrected across predictors). Requires at least one predictor with **$|\rho_s| \ge 0.45$**, Holm perm $p < 0.05$, and consistent sign in BOTH `Base -> Inst` and `Inst -> Base`.<br>**(2b) `mKNN` vs. Functional Crossover Diagnostic:** Log `mKNN(k=10)` peak depth vs. functional grafting peak depth and test early-vs-functional curl/$D_3$ separation (reported verbatim alongside `2a`). | `tracking_pass` (consistent across both directions) |
| **`KG_3B_3`**<br>*(Zero-Shot Cross-Model Hidden-State Grafting)* | **(3a) Functional Grafting Validity:** At the `Val`-selected grafting layer $\ell_{\mathrm{val}}^*$ in BOTH `Base -> Inst` and `Inst -> Base`, both `procrustes_sr` and `oblique_pobl` satisfy held-out full-vocab `KL <= 0.50` nats (beating `random_orth_null` & `layer_perm_null` by `>= 0.50` nats, Holm $p < 0.01$), held-out Top-1 agreement `>= 70%`, IOI+Factual clean accuracy/logit-diff recovery `>= 70%`, AND counterfactual Plato's Key swap recovery `>= 25%` (vs `< 10%` for `random_orth_null`, Holm $p < 0.01$).<br>**(3b) Oblique-vs-Procrustes Causal Advantage:** Across functional middle layers $\ell \in [5, 22]$ (or at $\ell_{\mathrm{val}}^*$) in BOTH directions, `oblique_pobl` beats `procrustes_sr` by **`>= 10.0%` relative held-out KL reduction** (`95% CI > 0`, Holm $p < 0.01$) OR **`>= +3.0 pp` held-out Top-1 / IOI-Factual recovery** (`95% CI > 0`, Holm $p < 0.01$), without regressing below `identity` on held-out KL or recovery. | `functional_graft_valid AND oblique_causal_beats_procrustes` |
| **`KG_3B_4`**<br>*(Engineering Integrity, Teardown, NVML, & Hygiene)* | Serialized 1-model-per-proc `host_resource_guard.py` (`--min-mem-gib 5 --require-gpu-idle --timeout-seconds 900`), peak VRAM `<= 6.5 GiB`, peak worker CPU RSS `VmHWM < 2.5 GiB`, `post_teardown_allocated_bytes == 0`, parent post-exit `nvidia-smi < 50 MiB`, real NVML (`telemetry_complete == True`, `poll_ok >= 10`, `poll_fail == 0`, `thr_ok >= 10`, `thr_fail == 0`, laptop disclaimer), untouched parent/prereg SHAs, `3x -I --check --test` exact parity, `audit-check --safety-scan --include-host-hygiene PASS`, and `0` weights/binaries/`.pyc`/symlinks/CRLF in `expedition/` + `/tmp/q129_arm3b_staging/` cleaned. | ALL engineering, telemetry, SHA, and hygiene invariants hold |

---

## 5. Honest Verdict Classification Rule

- **`PASS_OBLIQUE_AND_CURL_CONFIRMED`** (`overall_pass = True`): ALL four gates `KG_3B_1`, `KG_3B_2`, `KG_3B_3`, `KG_3B_4` PASS.
- **`PARTIAL_PROCRUSTES_SUFFICIENT_OR_NO_CURL_LINK`** (`overall_pass = False`): `KG_3B_4` PASSES and real-vs-null validity (`1a`/`3a`) PASSES, but one or more of oblique superiority (`1b`/`3b`) or curl/$D_3$ tracking (`2a`) FAILS (honest scientific negative — do NOT inflate or waive!).
- **`FAIL_INTEGRITY_OR_NULL_COLLAPSE`** (`overall_pass = False`): `KG_3B_4` FAILS or bridges fail to clear matched nulls (`1a` or `3a` FAILS).
