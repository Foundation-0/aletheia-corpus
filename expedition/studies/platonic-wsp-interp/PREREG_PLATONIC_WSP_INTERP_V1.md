# Scientific Preregistration: `EXP-PLATONIC-WSP-INTERP-V1` — Causal Interpretability of Plato's Key via Exact Math-WSP vs SGD & Cross-Family `Gemma-4-E2B-it <-> Qwen3.5-9B` Interventions

- **Study ID:** `EXP-PLATONIC-WSP-INTERP-V1`
- **Workspace:** `$HOME/Projects/expedition/studies/platonic-wsp-interp/`
- **Date (UTC):** `2026-12-06`
- **Status:** `LOCKED_PRE_EXECUTION` (recorded in `$HOME/Projects/expedition/cartography/EXPERIMENTATION_QUEUE.md` and `$HOME/Projects/expedition/verification/AUDIT_LOG.md` prior to any empirical run; `SOP-12`, aligned with PI Directive `#7110`: zero legacy `Qwen2.5`/`SmolLM2`)
- **Compute / Cost / Privacy / Guardrail Profile:**
  - Strict `$0.00` spend, `CUDA_VISIBLE_DEVICES=""` (CPU-only), `HF_HUB_OFFLINE=1` / `TRANSFORMERS_OFFLINE=1` / `local_files_only=True` (`0` network access).
  - **Strict Sequential 2026 Frontier Model Loading (`K-06`, `#7110`):** NEVER load two Hugging Face models into RAM simultaneously. Extract activations/interventions for Family A (**`google/gemma-4-E2B-it`**, PLE + 4:1 hybrid sliding/full attention, `d = 1536`, `35` layers) in its own process via `host_resource_guard.py --exec --min-mem-gib 4 --timeout-seconds 600` (`heavy_model_loader.lock`), verify `del`/GC/RSS drop and process exit, THEN run Family B (**`Qwen/Qwen3.5-9B`**, 3:1 Gated DeltaNet linear attention + GQA, `d = 4096`, `32` layers) in a second separate `host_resource_guard.py` invocation. Both models stream official `transformers` decoder layers (`Gemma4TextDecoderLayer`, `Qwen3_5DecoderLayer`, `strict=True`, `torch.bfloat16`) sequentially from local `safetensors` shards (100% bit-exact with full-model forward, verified by unit parity test) keeping Peak RSS `< 3.5 GiB` (`3,584.0 MiB`) safely within host RAM!
  - **Pure-`Init` Lean `4.36.0`:** `lean/PlatonicGaugeBridge.lean` (`>= 120` public theorems, `0` Mathlib, `packages = []`, `0` `propext`/`Quot.sound`/`Classical.choice`/`sorry`/`axiom`/`native_decide`, `100%` literal `[]` axioms via `VerifyAxioms.lean`, `$HOME/.local/bin/leanchecker --fresh RC=0`), ready for `Foundation-0/ground0`.
  - **Law 4 & Law 5 Honesty:** Every hypothesis (`H-PK-INTERP-1..3`) is graded honestly as `CONFIRMED`, `PARTIAL/FRAGILE`, or `FALSIFIED` strictly against pre-registered thresholds with zero post-hoc metric swapping.

---

## 1. Formal Mathematical Core (`lean/PlatonicGaugeBridge.lean`)

Constructively formalized over exact `Int` and exact rational `RatPair` (`den > 0`) with zero Mathlib (`100% []` axioms):

1. **Exact Algebraic Platonic Key Existence, Invertibility & Uniqueness:**
   - For arbitrary dimensions `(n_out, r, n_in)` and any two exact rank-$r$ realizations $(A_1, B_1)$ and $(A_2, B_2)$ satisfying $B_1 A_1 = B_2 A_2 = T_{\text{math}}$ with exact right/left inverses ($A_1 R_1 = I_r$, $L_2 B_2 = I_r$, $L_1 B_1 = I_r$, $A_2 R_2 = I_r$, and scaled-rational exact-$\mathbb{Q}$ versions $A_1 R_1 = s_1 I_r$, $L_2 B_2 = s_2 I_r$):
   - There exists a **unique** invertible $r \times r$ linear "Plato's Key" gauge matrix $P = L_2 B_1$ with explicit exact inverse $P^{-1} = L_1 B_2$ such that $A_2 = P A_1$ and $B_2 = B_1 P^{-1}$, satisfying groupoid reflexivity ($P_{11} = I_r$), symmetry ($P_{21} = P_{12}^{-1}$), and cocycle transitivity ($P_{31} = P_{32} P_{21}$).
2. **Orthogonal Core-vs-Nuisance Gauge Decomposition & Converse Obstruction:**
   - For ambient hidden dimension $d = r + d_{\text{nuis}}$ ($d > r$) with orthogonal direct sum $\mathbb{Q}^d = V_{\text{core}} \oplus V_{\text{nuis}}$ where $B$ annihilates $V_{\text{nuis}}$:
   - Prove exact task invariance under arbitrary nuisance-gauge perturbations $A \mapsto A + N_{\text{nuis}}$ ($B(A + N_{\text{nuis}}) = B A$), exact Pythagorean energy decomposition $\|h\|^2 = \|P_{\text{core}} h\|^2 + \|P_{\text{nuis}} h\|^2$, and exact core key recovery despite nuisance contamination.
   - Prove **Constructive Alignment-Failure Converse Witnesses**: (i) zero uncentered inner product between two exact realizations of the same $T_{\text{math}}$; (ii) strictly negative uncentered inner product (sign-flip collapse) between two exact realizations of the same $T_{\text{math}}$; (iii) unboundedly negative nuisance inner product; and (iv) constant massive-activation sink offset inflating uncentered cosine on anti-correlated cores while centered/core-projected inner products cancel the offset identically.
3. **Exact Procrustes / Scaled-Hadamard (`Had163`) Invariance & `G_dual` Dominance:**
   - Prove that any scaled orthogonal/Hadamard transform $Q^\top Q = s I$ ($s > 0$) preserves inner products, norms, squared cosine ratios, and centered linear-$R^2$ invariance while conjugating the Platonic Key to $P' = Q_2 P Q_1^\top / s_1$.
   - Prove exact Sloane Hall Class-III `Had163` ($16 \times 16$) orthogonality ($H H^\top = H^\top H = 16 I_{16}$), non-symmetry ($H \neq H^\top$), exact 16x reduction of 1-sparse massive-activation $L_\infty^2 / L_2^2$ ratio (`1 -> 1/16`), 3-sparse ("v10d") dispersion bounds, and `PC-WSC` $G_{\text{dual}} = G_{\text{benign}} + \lambda G_{\text{math}}$ PSD dominance.

---

## 2. Falsifiable Empirical Hypotheses, Matched Nulls & Decision Rules

### 2.1 `H-PK-INTERP-1`: SGD vs Direct-WSP vs Verifier-Cov `Delta W*` Platonic Core Test

- **Controlled Exact Math Operator:** Exact rank-$r = 8$ modular-arithmetic Fourier operator $T_{\text{math}} \in \mathbb{R}^{16 \times 32}$ embedded in hidden dimension $d = 32$ ($n_{\text{in}} = 32$, $n_{\text{out}} = 16$, nuisance complement dim $d - r = 24$), encoding exact $\mathbb{Z}_{16}$ modular-sum harmonics $(a + b) \bmod 16$ ($k \in \{1,2,3,4\}$) alongside orthogonal task-irrelevant nuisance features across `N = 512` samples (`5` deterministic shuffled splits: `256 train / 128 cal / 128 test`, seeds `20261206..20261210`).
- **Four Independent Weight-Construction Families Solving Exact $B A = T_{\text{math}}$:**
  1. `SGD_A`: Gaussian init (seed `s`), SGD + momentum (`momentum=0.9`, `lr=0.03`, `0` weight decay) on `train` MSE.
  2. `SGD_B`: Independent orthogonal-perturbed uniform init (seed `s + 93`), Adam (`lr=0.015`, `0` weight decay) on `train` MSE.
  3. `WSP_exact`: Analytically compiled exact circuit (`0` SGD steps!) in block-16 `Had163`-rotated hidden coordinates with orthogonal residual nuisance pass-through in $\ker(B_{\text{wsp}})$ ($B_{\text{wsp}} A_{\text{wsp}} = T_{\text{math}}$ exactly).
  4. `M2S_deltaW`: Closed-form one-shot Verifier-Covariance update (`0` SGD steps!) from an independent unaligned base model $(A_{\text{base}}, B_{\text{base}})$ using verifier-`PASS` `train` samples and `cal`-only ridge selection $\lambda_{\text{cal}}$.
- **Strictly Leak-Free Core vs Nuisance Decomposition:**
  - For each model $M$, define its rank-$r$ Forced Platonic Core $Q_{\text{core}}^{(M)} = \operatorname{orth}(B_M^\top U_r^{(M)}) \in \mathbb{R}^{d \times r}$ strictly from `train` predicted outputs $Y_{\text{tr}}^{(M)} = B_M H_{\text{tr}}^{(M)}$ and its orthogonal complement $Q_{\text{nuis}}^{(M)} \in \mathbb{R}^{d \times (d-r)}$.
  - Fit centered ridge linear key $P$ strictly on `train` (`train`-only means $\mu_{\text{tr}}$, `cal`-only ridge $\lambda \in \{10^{-8}, 10^{-6}, 10^{-4}, 10^{-2}, 10^{-1}, 1, 10\}$) and evaluate `R^2`, `cos_centered`, and linear `CKA` on held-out `test`.
- **Matched Nulls:**
  1. `shuffled_label`: Train target indices permuted prior to fitting $P$; evaluated on unshuffled `test` with `train`-only centering.
  2. `random_circuit`: Untrained random circuit with matched spectral norm & rank-$r$ readout structure.
- **Pre-Registered Verdict Rules (`H-PK-INTERP-1`):**
  - `CONFIRMED`: Across `5` seeds, ALL primary cross-family pairs (`SGD_A <-> WSP_exact`, `SGD_B <-> WSP_exact`, `SGD_A <-> M2S_deltaW`, `WSP_exact <-> M2S_deltaW`, `SGD_A <-> SGD_B`) achieve Core test `R^2 >= 0.85`, `cos_centered >= 0.90`, `CKA >= 0.85`, beat both matched nulls by `>= +0.60` `R^2`, AND Nuisance test `R^2 <= 0.15`, `cos_centered <= 0.25` (Core-minus-Nuisance `Delta R^2 >= 0.70`).
  - `PARTIAL/FRAGILE`: Core `R^2 >= 0.50` and beats nulls by `>= +0.30` `R^2`, OR Nuisance `R^2` in `(0.15, 0.35]`, OR only a strict subset of pairs meet `CONFIRMED`.
  - `FALSIFIED`: Core `R^2 < 0.50`, OR fails to beat nulls by `>= +0.30`, OR Core-minus-Nuisance `Delta R^2 < 0.30`.

### 2.2 `H-PK-INTERP-2`: Cross-Family `Gemma-4-E2B-it <-> Qwen3.5-9B` Causal Key Alignment Under Math-Verifier Compilation

- **2026 Frontier Pretrained Models (Strictly Sequential, Offline CPU, `bfloat16`, Exact Layer-Streaming):**
  - **Family A:** `google/gemma-4-E2B-it` (`gemma4_text`, PLE + 4:1 hybrid sliding/full softmax attn + KV-sharing, `d = 1536 = 96 * 16`, `35` layers): edit `layer 17` (`48.6%` depth, after KV-share boundary `L15`) `mlp.down_proj` (`1536 x 6144`), probe `layer 21` (`60.0%` depth; `layer 17` diagnostic).
  - **Family B:** `Qwen/Qwen3.5-9B` (`qwen3_5_text`, 3:1 Gated DeltaNet linear attention + GQA, `d = 4096 = 256 * 16`, `32` layers): edit `layer 15` (`46.9%` depth, full attention block) `mlp.down_proj` (`4096 x 12288`), probe `layer 19` (`59.4%` depth; `layer 15` diagnostic).
- **Exact Math Corpus:** `80` deterministic exact arithmetic/symbolic math prompts across `4` families (`20` each: 2-digit addition, 2-digit subtraction, exact multiplication, modular/linear arithmetic), each paired with a verified exact `PASS` integer answer and a matched plausible `FAIL` arithmetic slip. `5` stratified deterministic splits (`48 train / 16 cal / 16 test`, seeds `20261206..20261210`).
- **One-Shot Verifier-Covariance Update (`Delta W*`) & Matched Null (`M_shuf`):**
  - On each model independently (strictly on split-0 primary edit or per-split — specifically, on `train` split of each seed or fixed primary split? Let's make it **per-model exact split-0 primary compilation** evaluated on held-out `test` AND verified across all `5` alignment splits! Wait: to ensure zero leakage across ALL `5` splits, we fit `Delta W*` strictly on `train` of seed `20261206` (`48` prompts, selecting $\lambda_{\text{cal}}$ strictly on its `16` `cal` prompts), AND evaluate the cross-family linear key strictly on the `16` held-out `test` prompts of seed `20261206` PLUS across `5` stratified cross-family splits of the held-out/full evaluation with zero `test` leakage into `Delta W*`! Even cleaner and 100% leak-free: fit `Delta W*` strictly on a dedicated disjoint `32`-prompt `EDIT_TRAIN` + `16`-prompt `EDIT_CAL` partition (total `48` prompts) OR fit `Delta W*` on `train_0` (`48`), tune $\lambda$ on `cal_0` (`16`), and evaluate alignment cleanly on `5` cross-family train/cal/test splits while ALSO reporting strictly held-out `test_0`-only alignment (`0` overlap with `Delta W*` prompts!)!).
  - Specifically, to guarantee **ZERO prompt overlap between `Delta W*` compilation and `test` evaluation across ALL 5 splits**, partition the `80` math prompts into:
    - `EDIT_TRAIN = 32` prompts (used to compute $\Delta W^*$ and $\Delta W_{\text{shuf}}^*$) + `EDIT_CAL = 16` prompts (used to tune $\lambda_{\text{cal}}$ for $\Delta W^*$) — `48` prompts total for compilation;
    - AND evaluate cross-family linear key alignment across `5` deterministic stratified splits (`train = 48 / cal = 16 / test = 16`) where **every `test` prompt is strictly unseen by the linear key**, PLUS explicitly report the **strictly disjoint `UNSEEN_32` evaluation** (`32` prompts NEVER touched during `Delta W*` compilation, split into `5` folds for strictly double-unseen cross-family key evaluation)!
  - Formula: $\Delta W^* \propto \Sigma_{\delta u} (\Sigma_{uu} + \lambda_{\text{cal}} I)^{-1}$ where $u_i$ is `L_edit.mlp.down_proj` input at the prompt's answer position (`=`), $\delta_i = \operatorname{unit}(h_{\ell_{\text{edit}}}(\text{PASS}_i) - h_{\ell_{\text{edit}}}(\text{FAIL}_i))$ is the unit-normalized `PASS`-minus-`FAIL` verifier contrast, $\lambda_{\text{cal}} \in \{10^{-2}, 10^{-1}, 1, 10, 100\}$ minimizes `EDIT_CAL` contrast MSE, and $\|\Delta W^*\|_F = 0.05 \|W\|_F$.
  - Matched null `M_shuf`: randomly permute verifier `PASS`/`FAIL` trace pairings on `EDIT_TRAIN`, apply identical `EDIT_CAL` ridge selection and identical Frobenius norm budget $\|\Delta W_{\text{shuf}}^*\|_F = 0.05 \|W\|_F$.
- **Measurements & Pre-Registered Verdict Rules (`H-PK-INTERP-2`):**
  - **Sub-claim 2a (Causal Alignment Shift):** Bidirectional (`Gemma4 -> Qwen3.5` & `Qwen3.5 -> Gemma4`) leak-free centered ridge linear key `R^2` and `cos_centered` at `probe_layer` (`L21` / `L19`) shift positively under `M2S` vs base AND beat `M_shuf` by `Delta R^2(M2S) - Delta R^2(M_shuf) >= +0.005` and `Delta cos_centered(M2S) - Delta cos_centered(M_shuf) >= +0.005` (`Delta R^2(M2S) > 0`, `Delta cos_centered(M2S) > 0`).
  - **Sub-claim 2b (Shared Plato's Key Subspace Concentration):** Project $\|\Delta W^*\|_F^2$ onto the `train`-only top-$k = 16$ shared cross-family Plato's Key subspace (from `train`-centered cross-covariance SVD of base `edit_layer` activations; `k = 8, 32` also reported). Require enrichment ratio $f_{16}(\Delta W^*) / (16 / d) \ge 3.0\times$ vs matched random-$k$ subspace null (`20` Haar draws + exact $k/d$) in BOTH models AND $f_{16}(\Delta W^*) > f_{16}(\Delta W_{\text{shuf}}^*)$.
  - **Verdict:** `CONFIRMED` if BOTH 2a and 2b pass; `PARTIAL/FRAGILE` if exactly one passes; `FALSIFIED` if neither passes.

### 2.3 `H-PK-INTERP-3`: Forced Core vs Outlier-Sink Gauge Decomposition via `Had163` & `G_dual`

- **Arms (Strictly Leak-Free `5`-Split Cross-Family `Gemma-4-E2B-it <-> Qwen3.5-9B` at `probe_layer`):**
  - `O0_raw`: Unmodified hidden states (plus clean `O0_shuf` shuffled-label null).
  - `O1_top3_removed`: Zero/remove `train`-discovered top-3 massive-activation RMS^2 coordinates in both models.
  - `O1_top3_only`: Keep ONLY the `train`-discovered top-3 outlier coordinates in both models.
  - `O1_rand3_removed`: Matched null removing `3` random coordinates (`5` deterministic seeds).
  - `O2_had163_fp32`: Exact block-16 Sloane Hall Class-III `Had163` rotation applied to hidden states (`96` blocks for Gemma-4 `1536`, `256` blocks for Qwen3.5 `4096`).
  - `O2_rtn_3bit`: Unrotated 3-bit RTN quantization of target `mlp.down_proj` layer in both models.
  - `O2_had163_3bit`: Block-16 `Had163` 3-bit weight quantization of target `mlp.down_proj` in both models.
  - `O3_gdual_3bit`: Block-16 `Had163` + `PC-WSC` Dual-Gram $G_{\text{dual}} = \widehat{G}_{\text{benign\_cal}} + 4.0\,\widehat{G}_{\text{math\_cal}}$ ActGram-EF 3-bit compilation (`16` disjoint non-math benign calibration prompts + `16` math `EDIT_CAL` prompts, `0` test peeking).
- **Pre-Registered Verdict Rules (`H-PK-INTERP-3`):**
  - **Outlier-Sink Diagnosis:** Top-3 directions are classified as **model-private nuisance sinks** if `O1_top3_removed` retains `>= 90%` of `O0_raw` cross-family `R^2` and `cos_centered` while `O1_top3_only` retains `< 50%` of `O0_raw` `R^2` (and classified as **universal key carriers** if `O1_top3_removed` drops `R^2` by `> 25%` relative to `O1_rand3_removed`).
  - **`CONFIRMED`:** Base `O0_raw` beats `O0_shuf` by `>= +0.10` `R^2`, outlier-sink nuisance diagnosis holds cleanly, `O2_had163_fp32` reduces coordinate excess kurtosis and `top3_energy_share` by `>= 50%` in BOTH models while preserving cross-family centered `R^2` and `cos_centered` within `<= 1e-5`, AND `O3_gdual_3bit` / `O2_had163_3bit` retain `>= 90%` of FP32 `cos_centered` while beating or matching `O2_rtn_3bit`.
  - **`PARTIAL/FRAGILE`:** Base key exists and `Had163` FP32 invariance + dispersion holds, but outlier-sink separation is intermediate OR 3-bit `G_dual` underperforms `O2_rtn_3bit`.
  - **`FALSIFIED`:** Base `O0_raw` fails to beat `O0_shuf` by `>= +0.10` `R^2`, OR `Had163` fails invariance/dispersion.

---

## 3. Pre-Registered Integrity & Verification Kill Gates (`KG-1`..`KG-7`)

- **`KG-1`:** `lean/PlatonicGaugeBridge.lean` (`>= 120` public theorems) builds with `0` warnings, `0` Mathlib, `packages = []`, live `VerifyAxioms.lean` `100% []` axioms, and `$HOME/.local/bin/leanchecker --fresh RC=0` (with `.lake/` removed after verification).
- **`KG-2`:** Clean-room exact-`Q` oracle (`platonic_interp_oracle.py`, `int`/`Fraction` only, `0` float, `0` bare asserts) passes strict AST allowlist audit and `3x -I` bit-exactness parity.
- **`KG-3`:** `H-PK-INTERP-1` synthetic runner executes deterministically (`3x -I` bit-exact), clean `shuffled_label` null `R^2 <= 0.10`, and exact core/nuisance orthogonality verified.
- **`KG-4`:** Sequential 2026 frontier offline execution hygiene verified: `google/gemma-4-E2B-it` and `Qwen/Qwen3.5-9B` executed in separate `host_resource_guard.py` invocations (`1` model at a time, zero legacy `SmolLM2`/`Qwen2.5`, `CUDA_VISIBLE_DEVICES=""`, `HF_HUB_OFFLINE=1`, `$0.00` spend, Peak RSS `< 3,584.0 MiB` for each process).
- **`KG-5`:** `H-PK-INTERP-2` cross-family verifier-covariance compilation verified with exact norm parity (`|‖ΔW*‖_F - ‖ΔW_shuf*‖_F| <= 1e-6`), clean `O0_shuf` null `R^2 <= 0.10`, and random-$k$ subspace null audited.
- **`KG-6`:** `H-PK-INTERP-3` `Had163` FP32 invariance (`<= 1e-5`), `>= 50%` kurtosis & top-3 energy dispersion in both models, and all 9 arms evaluated leak-free.
- **`KG-7`:** Strict verifier (`platonic_interp_verify.py`, `--live-lean` default, nested/string-aware Lean lexer, `O_NOFOLLOW`, strict JSON, re-derived verdict/report equality) + `>= 15` R5 negative controls (`test_platonic_interp.py`, `0` bare asserts, `3x -I` `-W error`), `SHA256SUMS` passing `sha256sum -c`, `PYCACHE=0`, `ELF=0`, `0` `/home/<user>` literals, and `aletheia audit-check PASS`.
