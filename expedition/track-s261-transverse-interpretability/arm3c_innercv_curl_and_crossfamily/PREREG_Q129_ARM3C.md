# `PREREG_Q129_ARM3C` (`Track S261 / EXP-Q129`) — Nested Inner-CV Curl Steering & True Cross-Family Plato's Key (`Gemma-4-E2B` $\leftrightarrow$ `Qwen2.5-1.5B`)

- **Track / Experiment / Sub-Arm ID:** `Track S261` / `EXP-Q129` / `arm3c_innercv_curl_and_crossfamily` (`Q129-Arm3-C`)
- **Preregistration Lock Timestamp (UTC):** `2026-12-02T16:48:00Z` (`SOP-12` / `SOP-16` / `SOP-19` / `SOP-20` + `#5631` / `#5669`)
- **Novelty Accounting (`Law 4`):** **`N0`** (strictly locked at `N0` until all kill gates `KG_3C_1..4` close and any claimed advantage over *Plato's Key* Orthogonal Procrustes $sR$ or 1st-order baselines clears independent non-Claude R2 verification; honest negatives stay `N0`).
- **Scope & Immutability Guarantees:**
  - Exclusive write directory: `$HOME/Projects/expedition/track-s261-transverse-interpretability/arm3c_innercv_curl_and_crossfamily/`.
  - Locked parent & sibling anchors (`PREREG_Q129.md`, `PRIOR_ART_AND_GAP_AUDIT_Q129.md`, `PRIOR_ART_ADDENDUM_Q129_BOOST.md`, `arm3_real_llm_tomography/`, and `arm3b_platos_key_bridge/`) are strictly **read-only and untouched**.
  - **`SmolLM2` is SKIPPED** (`smollm2_skipped = true`).
  - **Hard `H4` Policy:** ZERO Claude on neural probing/inference/R2 auditing.
  - **Zero Weight / Binary Footprint in `expedition/`:** `WEIGHTS=0 / ELF=0 / .pyc=0 / .npy=0 / .npz=0 / .pt=0 / .pkl=0 / CRLF=0 / symlinks=0`. Temporary cross-process hidden-state staging lives strictly in `/tmp/q129_arm3c_staging/` during live runs and is deleted before final assembly and verification.
  - **Host Serialization Guard (`K-06` + `#5631`):** Every live GPU worker loads **strictly 1 model per fresh OS process** directly onto `cuda:0` via `meta` + chunked `os.pread` safetensors streaming (zero `mmap` file-backed `VmHWM` bloat, row-sliced `os.pread` PLE for `Gemma-4-E2B`, peak worker CPU RAM `VmHWM < 2.5 GiB`, peak VRAM `<= 6.5 GiB`, `post_teardown_allocated_bytes == 0`, CUDA-free parent post-exit `nvidia-smi < 50 MiB`), wrapped in:
    `time env HF_HUB_OFFLINE=1 $HOME/.venvs/aletheia-gpu/bin/python3 -I -B $HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py --exec --min-mem-gib 5 --require-gpu-idle --timeout-seconds 900 -- <cmd>`

---

## 1. Verified Read-Only Anchors & Prior-Art Boundary (`Law 4` / `SOP-16`)

| Anchor Artifact (`$HOME`-Rooted Path) | Verified SHA-256 | Role |
|---|---|---|
| `$HOME/Projects/expedition/track-s261-transverse-interpretability/PREREG_Q129.md` | `6bde60c6e17cd03fa931ae68c4a3d83d4daf5486a6bfb2636e43e8b9e30b0d55` | Untouched parent `EXP-Q129` preregistration |
| `$HOME/Projects/expedition/track-s261-transverse-interpretability/PRIOR_ART_AND_GAP_AUDIT_Q129.md` | `d808ca3bb43ca40b9ecb4627f09f6b9ba730d643e8213b815bca1d0c4ee8518c` | Untouched sealed 5-cluster prior-art anchor |
| `$HOME/Projects/expedition/track-s261-transverse-interpretability/PRIOR_ART_ADDENDUM_Q129_BOOST.md` | `92304afda20e7a287d94b6eb65360b9e384b6f7f4b05142b7fdafb30183c2bc5` | `/boost` `Portal 129` (*Plato's Key* + `PRH v5` + `S121`) `N0` boundary |
| `$HOME/Projects/expedition/track-s261-transverse-interpretability/arm3_real_llm_tomography/metrics_gemma4.json` | `b0fcce964bab3d76c18274644c3c1873b4e3a3f9840ba5f5e772d8f7d4ddde9a` | Untouched Arm 3 `Gemma-4-E2B` receipt |
| `$HOME/Projects/expedition/track-s261-transverse-interpretability/arm3_real_llm_tomography/metrics_qwen_base.json` | `0a473e5a7d74637f4d246a40d263dafe2f98612c3c6bb26ca9fcc4e1aef15914` | Untouched Arm 3 `Qwen2.5-1.5B` Base receipt |
| `$HOME/Projects/expedition/track-s261-transverse-interpretability/arm3_real_llm_tomography/metrics_qwen_inst.json` | `50aef85d3d0e1c09253559096060b1db92e5de395a2cef31e6a1c1437db4ebcd` | Untouched Arm 3 `Qwen2.5-1.5B-Instruct` receipt |
| `$HOME/Projects/expedition/track-s261-transverse-interpretability/arm3b_platos_key_bridge/PREREG_Q129_ARM3B.md` | `5171059dbb90124633850b36e66735030c30092e816945034a320a12fca9418d` | Untouched Arm 3B preregistration |
| `$HOME/Projects/expedition/track-s261-transverse-interpretability/arm3b_platos_key_bridge/STAGE1_VERDICT.json` | `2bb8e0f90d41a55b851e67611f692d66cc86d1d8e866e83ade0e5dca1ba3f041` | Untouched Arm 3B verdict |

- **Exact Follow-Up Motivations:**
  1. **Closes Arm 3 R2 `P2` Findings (`R2-1`, `R2-2`, `R2-3`):** In Arm 3 (`AUDIT_S261_Q129_ARM3_R2.md`), steering `best_alpha` was selected on the outer test fold (`R2-2`), `Gemma-4` sliding layers received the full causal mask in the custom wrapper (`R2-1`), and `specificity_under_kl_cap` mixed ratio-of-means vs mean-of-ratios across levels (`R2-3`). Moreover, Arm 3's probe subspace `Q` was anchored on `[tr_diff, tr_eap]`, confounding whether `TDT_skew`'s `54.2%` Qwen IOI flip rate came from genuine gradient-free Jacobian curl or from `tr_eap` subspace anchoring + test-fold $\alpha$ selection. **Part C1** closes ALL three `R2` items and cleanly disentangles `tdt_skew_unsup` (strictly label-free/gradient-free), `tdt_skew_curl` (contrastive, zero `tr_eap` anchor), and `tdt_skew_arm3` (Arm 3 anchor diagnostic) under **strictly nested inner-CV** (`0` test-fold selection!).
  2. **Closes Arm 3B Same-Init & Prefix-KV Confounds:** Arm 3B tested `Qwen2.5-1.5B` Base $\leftrightarrow$ Instruct, which share identical base initialization (`Identity R^2 = 0.962-0.966`), and grafted only the final token, where unpatched prefix KV caches zeroed early/mid counterfactual swaps (`self_swap = 0%` at `L5..13` vs `59%` at `L26`). **Part C2** moves to a **true cross-family pair with ZERO shared initialization** (`google/gemma-4-E2B-it` [`L=35, H=1536, GeGLU+PLE+KV-share, bos=2, V=262144`] $\leftrightarrow$ `Qwen/Qwen2.5-1.5B` Base [`L=28, H=1536, SwiGLU+GQA, V=151936`]) on exact 1-to-1 character-offset-aligned shared text tokens, comparing `procrustes_sr`, `procrustes_pca`, `ridge_wlin`, and `oblique_pobl` with **full-prefix causal grafting** vs last-token grafting, `mKNN`, and 28-layer `D_skew` / `D3` gap tracking!
- **`SOP-16` (`NO_FORCED_BRIDGE`):** All steering and cross-family bridge constructs remain purely mechanistic/linear-algebraic (`NO_FORCED_BRIDGE` to unrelated tracks).

---

## 2. Part C1 — Strictly Nested Inner-CV Curl Steering Protocol

- **Local Models (`3`, 1 model per guarded GPU process):**
  1. `qwen_base`: `Qwen/Qwen2.5-1.5B` (`L=28, H=1536, bos=None`), canonical depths `[9, 14, 18]` (~33%, 52%, 67%).
  2. `qwen_inst`: `Qwen/Qwen2.5-1.5B-Instruct` (`L=28, H=1536, bos=None`), canonical depths `[9, 14, 18]`.
  3. `gemma4`: `google/gemma-4-E2B-it` (`L=35, H=1536, bos=2` enforced, explicit `sliding_window=512` causal mask for `sliding_attention` layers + full causal mask for `full_attention` layers, closing Arm 3 `R2-1`), canonical depths `[11, 17, 23]` (~32%, 50%, 67%).
- **Deterministic Entity-Disjoint Task Suites (`N = 32` pairs per task):**
  - Tasks: `ioi`, `induction`, `factual`. Every target and foil token encodes to **strictly 1 token** in BOTH `Qwen2.5` and `Gemma-4` tokenizers.
  - Each task's `32` clean/corrupt pairs are partitioned into **4 strictly entity-disjoint outer folds** $F_0, F_1, F_2, F_3$ (`8` pairs per fold; zero shared person names, subject entities, or induction symbol triples across folds, verified programmatically).
  - Neutral held-out utility prompts: `16` disjoint `util_cap` prompts (for exact applied-vector `KL <= 0.15` enforcement) + `8` extra `util_oos` prompts (disjoint out-of-sample KL generalization diagnostic).
- **Strictly Nested 4-Fold Outer CV (`0` Test-Fold Selection):**
  For each `(model, task, depth l*)` and outer fold $f \in \{0, 1, 2, 3\}$:
  1. **`train_f`** ($F_{(f+2)\bmod 4} \cup F_{(f+3)\bmod 4}$, `16` pairs): fit ONLY $\Delta h_{\mathrm{train}}$, $g_{\mathrm{EAP,train}}$, $h_{\mathrm{norm},f} = \operatorname{mean}(\|h_{\mathrm{corr}}\|_2)$, orthonormal subspaces $Q_{\mathrm{unsup}}$ (top-$r$ PCA of unlabeled corrupt `train_f` states, $r = 12$), $Q_{\mathrm{caa}}$ (anchored ONLY on $\Delta h_{\mathrm{train}}$ + top unlabeled PCA of `train_f` corrupt states — **ZERO gradient / ZERO `EAP` anchor!**), $Q_{\mathrm{arm3}}$ (Arm 3 anchor `[tr_diff, tr_eap]` diagnostic), and exact projected layer Jacobians $J_Q$ (averaged over 4 `train_f` corrupt states via exact PyTorch autograd VJP).
  2. **7 Unit Steering Directions Fitted Strictly on `train_f`:**
     - `tdt_skew_unsup`: **Strictly unsupervised / label-free** curl — top right singular vector of $J_{\mathrm{skew}}^{\mathrm{unsup}} = \frac{1}{2}(J_{Q_{\mathrm{unsup}}} - (J_{Q_{\mathrm{unsup}}})^\top)$ lifted via $Q_{\mathrm{unsup}}^\top$ (zero clean/corrupt contrast, zero gradients).
     - `tdt_skew_curl`: **Gradient-free contrastive curl** — $\operatorname{unit}(Q_{\mathrm{caa}}^\top J_{\mathrm{skew}}^{\mathrm{caa}} Q_{\mathrm{caa}} \Delta h_{\mathrm{train}})$ (zero `EAP` anchor in $Q$).
     - `tdt_skew_arm3`: Exact Arm 3 diagnostic — $\operatorname{unit}(Q_{\mathrm{arm3}}^\top J_{\mathrm{skew}}^{\mathrm{arm3}} Q_{\mathrm{arm3}} \Delta h_{\mathrm{train}})$.
     - `sym_jtj`: True right-singular $V_k V_k^\top$ symmetric $J^\top J$ projector ($k = r/2 = 6$) on $Q_{\mathrm{caa}}$ applied to $\Delta h_{\mathrm{train}}$ (plus `sym_jtj_unsup` top right singular vector $v_1$ of $J_{Q_{\mathrm{unsup}}}$ logged separately as diagnostic).
     - `caa`: Contrastive Activation Addition $\operatorname{unit}(\Delta h_{\mathrm{train}})$.
     - `eap`: 1st-order supervised attribution gradient $\operatorname{unit}(g_{\mathrm{EAP,train}})$.
     - `rand_orth`: Seeded random unit vector explicitly orthogonalized against $\operatorname{span}\{\Delta h_{\mathrm{train}}, g_{\mathrm{EAP,train}}\}$.
  3. **`val_f`** ($F_{(f+1)\bmod 4}$, `8` pairs): for each method $m$ and signed scale $\alpha \in \mathcal{A}_{\pm} = \{-1.5, -1.0, -0.75, -0.5, -0.25, -0.1, +0.1, +0.25, +0.5, +0.75, +1.0, +1.5\}$ (exact symmetric search space for ALL 7 methods including `rand_orth`, so zero method receives an unfair sign-DOF advantage; positive-only $\mathcal{A}_{+}$ selection is also logged as a secondary diagnostic):
     - Measure exact applied-vector `utility_kl_cap(m, alpha, f)` on the 16 disjoint `util_cap` prompts.
     - Feasible set $\mathcal{F}_{m,f} = \{\alpha \in \mathcal{A}_{\pm} : \mathrm{KL}_{\mathrm{cap}}(m, \alpha, f) \le 0.15\}$.
     - Select $\alpha^*_{m,f} = \arg\max_{\alpha \in \mathcal{F}_{m,f}} \bigl(\text{val\_flip\_rate}(m, \alpha, f),\; \text{val\_logit\_gain}(m, \alpha, f)\bigr)$. If $\mathcal{F}_{m,f} = \emptyset$, fail closed to $\alpha^*_{m,f} = 0.0$ (`0.0` flip, `0.0` gain, `0.0` KL).
  4. **`test_f`** ($F_f$, `8` pairs — **100% UNTOUCHED**): apply ONLY the single frozen vector $s_{m,f} = (\alpha^*_{m,f} \cdot h_{\mathrm{norm},f}) \, v_{m,f}$, record per-prompt held-out test flip $\{0, 1\}$, logit gain, exact applied-vector `util_cap` KL (`<= 0.15` asserted per fold!), and `util_oos` KL. Both `specificity_ratio_of_means` ($\overline{\text{gain}} / (\overline{\text{KL}} + 0.01)$) and `specificity_mean_of_ratios` ($\operatorname{mean}_i[\text{gain}_i / (\text{KL}_i + 0.01)]$) are logged with distinct unambiguous names (closing Arm 3 `R2-3`).

---

## 3. Part C2 — True Cross-Family Plato's Key (`Gemma-4-E2B` $\leftrightarrow$ `Qwen2.5-1.5B` Base)

- **Model Pair (Zero Shared Initialization):**
  - `gemma4`: `google/gemma-4-E2B-it` (`L_G = 35`, `H = 1536`, `bos = 2`, `GeGLU + PLE + KV-sharing starting L15`, `sliding_window = 512`, `softcap = 30.0`, `V = 262,144`).
  - `qwen_base`: `Qwen/Qwen2.5-1.5B` Base (`L_Q = 28`, `H = 1536`, `bos = None`, `SwiGLU + GQA`, `V = 151,936`).
  - *Honest Architectural Asymmetry Disclosure:* Local `Gemma-4-E2B` is instruction-tuned (`-it`) while `Qwen2.5-1.5B` is Base (matching Plato's Key's exact `Qwen2.5-1.5B` Base anchor); both are evaluated on identical plain-text completion prompts with zero chat templates.
- **Exact 1-to-1 Shared Text Token Corpus (Entity- & Prompt-Disjoint `Train / Val / Test`):**
  Every prompt string $x$ is verified programmatically so that `tok_qwen(x, add_special_tokens=False).offset_mapping == tok_gemma(x, add_special_tokens=False).offset_mapping` (exact 1-to-1 character-aligned tokenization across EVERY content position $t = 0, \dots, T-1$ in `Qwen2.5` matching position $t+1$ after `bos=2` in `Gemma-4`!), and every Factual/IOI target & foil encodes to strictly 1 token in BOTH tokenizers.
  - **`Train`:** `480` prompts (`120` Factual across 8 relations, `96` IOI, `264` diverse General/Science/Arithmetic/Syntactic) $\to$ all aligned shared text tokens (`N_tok_train >= 3,000`, strictly Train-only entities/names/strings) used ONLY to fit $(\mu_A, \mu_B)$, PCA subspaces, `sR`, `sR_pca`, `W_lin`, `P_obl`, and `PairPerm`.
  - **`Val`:** `96` prompts (`32` Factual, `32` IOI, `32` General; strictly Val-only entities/names) $\to$ used ONLY to select hyperparameters ($m$ for `sR_pca`, $\alpha$ for `W_lin`, $(k, \beta)$ for `P_obl`, and Val-optimal full-prefix grafting depth $i_{\mathrm{val}}^*$).
  - **`Test`:** `128` prompts (`64` Factual forming `32` equal-length same-relation counterfactual swap pairs + `32` IOI forming `32` equal-length IOI counterfactual swap pairs + `32` General; strictly Test-only entities/names). Every Protocol-B swap pair $(x_{\mathrm{src}}, x_{\mathrm{dst}})$ has **strictly identical aligned token length $T_{\mathrm{src}} == T_{\mathrm{dst}}$**!
  - **`Tomography Subset`:** `24` shared Test prompts (`12` Factual + `12` IOI) for exact 28-depth transverse geometry (`skew_ratio`, full-dim Hutchinson `full_d_skew_tan`, `henrici_nn`, `obl_orth_gap`, gated-MLP order-3 `d3_bending`, and `gate_up_comm`).
- **28 Canonical Depth-Matched Layer Pairs:**
  For $i \in \{0, \dots, 27\}$: $\ell_Q(i) = i$ and $\ell_G(i) = \operatorname{round}(34 i / 27) \in \{0, 1, 3, \dots, 34\}$ (strictly monotone, 28 unique layers covering `[0%, 100%]` depth; a `7 x 7` cross-depth `mKNN`/Procrustes diagnostic grid is also logged to detect any off-diagonal depth shift).
- **Bridges & Matched Adversarial Nulls (Fit Strictly on `Train` Shared Tokens, Tuned Strictly on `Val`, Evaluated on `Test`):**
  1. `procrustes_sr` ($sR \in \mathbb{R}_+ \times O(1536)$, Plato's Key `N0` baseline).
  2. `procrustes_pca` (shared-subspace Orthogonal Procrustes: project centered $A, B$ to top-$m$ `Train` PCA bases $U_A^{(m)}, U_B^{(m)}$ with $m \in \{64, 128, 256, 512\}$ selected on `Val` MSE, fit $s_m R_m \in \mathbb{R}_+ \times O(m)$, lift back to $\mathbb{R}^{1536}$).
  3. `ridge_wlin` ($W_{\mathrm{lin}}(\alpha)$, $\alpha \in \{10^{-4}, 10^{-3}, 10^{-2}, 10^{-1}, 0.5, 1, 5, 20, 100\}$ selected on `Val` MSE; near-OLS $\alpha=10^{-8}$ logged for `S121` continuity).
  4. `oblique_pobl` (Real-Schur + Sylvester biorthogonal oblique projector $P_{\mathrm{obl}} = \tilde{R}_k \tilde{L}_k^\top$ on top-$m=256$ Procrustes-aligned coordinates, $k \in \{8, 16, 32, 64, 128, 256\}$, $\beta \in \{10^{-3}, 10^{-2}, 10^{-1}, 1.0, 10.0\}$ selected on `Val` MSE; `oblique_sym_only` & `oblique_skew_only` ablations logged verbatim).
  5. Nulls: `mean_shift` (pure translation, zero rotation), `random_orth_null` (5 seeded Haar $O(d)$ draws scaled by $s$; draw 0 grafted), `layer_perm_null` (antipodal depth derangement $\pi(i) = (i+14)\bmod 28$), `pair_perm_null` (shuffled token-pair `Train` Procrustes), plus within-model `self_swap_ceiling` (both full-prefix and last-token).
- **Full-Prefix vs Last-Token Causal Grafting (`gemma4_to_qwen` & `qwen_to_gemma4`):**
  At every depth pair $i \in \{0, \dots, 27\}$, replace ALL aligned content prefix positions (`0..T-1` in `Qwen2.5`; `1..T` in `Gemma-4`, keeping `BOS=2` intact) with mapped donor prefix states (`full_prefix` mode) AND compare directly against replacing ONLY the final position (`last_token` mode) on Protocol A (full-vocab KL, Top-1 agreement, Factual/IOI acc) and Protocol B (64 equal-length counterfactual swap pairs: Top-1 swap accuracy `logit[src_tgt] > logit[dst_tgt]` + margin shift).

---

## 4. Falsifiable Kill Gates (`KG_3C_1..KG_3C_4`) — Zero Waivers

All thresholds below are locked prior to live GPU execution and enforced verbatim in `arm3c_verify.py --check`. Permutation p-values use exact $(1+k)/(B+1)$ ($B = 2,000$); multiple tests use Holm–Bonferroni correction; paired bootstrap CIs use $B_{\mathrm{boot}} = 2,000$ seeded resamples.

| Gate | Sub-Clauses & Exact Preregistered Thresholds | Pass Condition |
|---|---|---|
| **`KG_3C_1`**<br>*(Part C1: Nested Inner-CV Curl Steering — Closes Arm 3 R2 P2)* | **(1a) Nested Integrity & Non-Vacuity:** Zero test-fold selection, `100%` of evaluated applied fold vectors satisfy exact `util_cap KL <= 0.15`, and supervised `eap` beats `rand_orth` by `>= +15.0 pp` held-out test flip rate (`95% CI > 0`, Holm `p < 0.01`) on `>= 2` `(model, task)` cells.<br>**(1b) Gradient-Free / Unsupervised Curl Steering Survival:** Under strictly nested inner-CV (`0` test-fold selection, exact applied-vec `KL <= 0.15`), at least one of `{tdt_skew_unsup, tdt_skew_curl}` (zero `EAP` gradient / zero `tr_eap` subspace anchor) beats ALL THREE of `{sym_jtj, caa, rand_orth}` by **`>= +5.0 pp`** held-out test flip rate (`95% CI > 0`, Holm `p < 0.05`) on at least `1` task in `>= 2` models (OR `>= +5.0 pp` mean across all 3 tasks in `>= 1` model beating all three baselines with `95% CI > 0`, Holm `p < 0.05`). | `1a AND 1b` |
| **`KG_3C_2`**<br>*(Part C2A: True Cross-Family Geometric Alignment, Zero Shared Init)* | **(2a) Real-vs-Null Separation:** Across functional middle depths `i in [5, 22]` in BOTH `gemma4_to_qwen` and `qwen_to_gemma4`, EVERY learned bridge (`procrustes_sr`, `procrustes_pca`, `ridge_wlin`, `oblique_pobl`) beats ALL nulls (`mean_shift`, `random_orth_null`, `layer_perm_null`, `pair_perm_null`) on held-out Test shared-token $R^2$ and cosine (`d >= 0.8`, Holm `p < 0.01`) AND achieves mean middle-depth Test `R^2 >= 0.25`.<br>**(2b) Oblique-vs-Procrustes Superiority:** Across all 28 depth-matched layers in BOTH directions, `oblique_pobl` beats `max(procrustes_sr, procrustes_pca)` by **`>= +0.02` held-out Test $R^2$** (OR **`>= 5.0%` relative NMSE reduction**) with paired bootstrap `95% CI > 0` and Holm `p < 0.01`, while staying within `<= 0.02` $R^2$ of `ridge_wlin`. | `2a AND 2b` |
| **`KG_3C_3`**<br>*(Part C2B: Full-Prefix Causal Alignment, `mKNN` Crossover, & `D_skew`/`D3` Tracking)* | **(3a) Full-Prefix Cross-Family Causal Validity:** At Val-selected full-prefix depth `i_val*` in BOTH `gemma4_to_qwen` and `qwen_to_gemma4`, both `procrustes_sr` and `oblique_pobl` beat ALL nulls (`mean_shift`, `random_orth_null`, `layer_perm_null`) on held-out full-vocab KL by `>= 0.50` nats (Holm `p < 0.01`), achieve clean Factual+IOI accuracy `>= 65%`, AND achieve full-prefix counterfactual swap Top-1 `>= 20%` (beating `random_orth_null`, Holm `p < 0.01`), while full-prefix swap exceeds last-token swap across middle depths `i in [5, 22]` in `gemma4_to_qwen` (with `self_swap_ceiling >= 80%`).<br>**(3b) Oblique-vs-Procrustes Causal Advantage:** Across `i in [5, 22]` (or at `i_val*`) in BOTH directions, `oblique_pobl` beats `procrustes_sr` by **`>= 10.0%` relative full-prefix KL reduction** (`95% CI > 0`, Holm `p < 0.01`) OR **`>= +3.0 pp` full-prefix swap Top-1** (`95% CI > 0`, Holm `p < 0.01`).<br>**(3c) `D_skew` / `D3` Gap Tracking + `mKNN` Diagnostic:** Across `i = 0..27`, at least one transverse predictor `{skew_ratio, full_d_skew_tan, henrici_nn, d3_bending, gate_up_comm}` (contrast `|Gemma-Qwen|` or raw mean, Holm-corrected over tested predictors vs `B=2,000` layer perms) achieves `|rho_s| >= 0.45`, Holm `p < 0.05`, same sign in BOTH directions against the Oblique-vs-Procrustes gap (`Delta R^2` or full-prefix `Delta KL`). | `3a AND 3b AND 3c` |
| **`KG_3C_4`**<br>*(Engineering Integrity, Teardown, NVML, Anchors, & Hygiene)* | Serialized 1-model-per-proc `host_resource_guard.py` (`--min-mem-gib 5 --require-gpu-idle --timeout-seconds 900`), peak VRAM `<= 6.5 GiB`, peak CPU RSS `VmHWM < 2.5 GiB` on every GPU & CPU stage, `post_teardown_allocated_bytes == 0`, CUDA-free parent post-exit `nvidia-smi < 50 MiB`, real NVML (`telemetry_complete == True`, `poll_ok >= 10`, `poll_fail == 0`, `thr_ok >= 10`, `thr_fail == 0`, laptop disclaimer), untouched parent/sibling/prereg SHAs, `3x -I --check --test` bit-identical parity + all R5 controls PASS, `audit-check --safety-scan --include-host-hygiene --strict-ancestors PASS`, and `0` weights/binaries/`.pyc`/symlinks/CRLF in `expedition/` + `/tmp/q129_arm3c_staging/` cleaned. | ALL engineering, telemetry, SHA, and hygiene invariants hold |

---

## 5. Honest Verdict Classification Rule

- **`PASS_ALL_ARM3C_CONFIRMED`** (`overall_pass = True`): ALL four gates `KG_3C_1`, `KG_3C_2`, `KG_3C_3`, `KG_3C_4` PASS.
- **`PARTIAL_HONEST_MIXED_OR_NULL`** (`overall_pass = False`): `KG_3C_4` PASSES and baseline validity (`1a` AND `2a`) PASSES, while one or more scientific superiority/causal/tracking clauses (`1b`, `2b`, `3a`, `3b`, `3c`) FAIL (honest scientific result — zero waivers, zero spin!).
- **`FAIL_INTEGRITY_OR_NULL_COLLAPSE`** (`overall_pass = False`): `KG_3C_4` FAILS or baseline validity (`1a` or `2a`) FAILS.
