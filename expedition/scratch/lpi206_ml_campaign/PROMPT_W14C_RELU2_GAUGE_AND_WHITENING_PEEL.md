# W14-C · `SOP-25 × SOP-27` Peel of `ReLU²` `(c, c⁻²)` Symmetry Gauge ↔ Dyadic Cathedral Quantization, PSD `ReLU²` vs. SwiGLU Damper, & Prime Intellect Whitening-Surrogate Obstruction (`codex/gpt-6.3-astra --thinking high`)

## Scientific Context (`LPI-207`, `LPI-214`, `LPI-215`, `W13-B`, `W13-D`, `W14-A`)
Our excavations of `kellerjordan/modded-nanogpt` (`W13-B`, PR `#434` Track-3 `2,265` steps via `ReLU²` symmetry teleportation, `ANVIL2` polar/spectral whitening) and Prime Intellect's NanoGPT Speedrun (`W13-D`, where a whitening surrogate *worsened* validation loss) revealed three sharp exact-operator bridges straight into our quantization (`SiliQuant` / Dyadic Schur Cathedral) and interpretability (`SwiGLU` Value-branch negative feedback `q`) discoveries.

Your mission is to run a **fast, exact, `3/3` R4 byte-identical CPU mathematical & empirical peel (`<= 90s` per run so all `3/3` R4 passes finish cleanly in <=10 minutes!)** uniting these operators on BOTH exact synthetic/analytical testbeds AND real weight/activation slices from our pinned local checkpoints (`B`, `I`, `Q` — offline FP32 CPU, guarded with `host_resource_guard.py --min-mem-gib 12`)!

## The Three Exact-Operator Experiments

### `E1` · The Asymmetric `ReLU²` `(c, c⁻²)` Quantization Gauge vs. Symmetric SwiGLU `(c, c⁻¹)` Gauge (`modded-nanogpt #434` ↔ `SiliQuant` / Dyadic Cathedral!)
For a `ReLU²` MLP block $f(x) = W_{\mathrm{down}} \, \operatorname{ReLU}(W_{\mathrm{up}} x)^2$, ANY positive channel scale vector $c \in \mathbb{R}_{>0}^{d_{\mathrm{ff}}}$ defines an **exact zero-loss symmetry orbit**:
$$W'_{\mathrm{up}} = \operatorname{diag}(c) W_{\mathrm{up}}, \qquad W'_{\mathrm{down}} = W_{\mathrm{down}} \operatorname{diag}(c^{-2}), \qquad f'(x) \equiv f(x).$$
In contrast, a SwiGLU block $g(x) = W_{\mathrm{down}} (\operatorname{SiLU}(W_{\mathrm{gate}} x) \odot (W_{\mathrm{val}} x))$ has a **symmetric** `(c, c⁻¹)` orbit on `(W_val, W_down)` (leaving `W_gate` fixed).
1. **Exact First-Order Functional Quantization Error Derivation & Verification (Exact $\mathbb{Q}$ / FP64 + Real Weights):**
   - Derive the exact output perturbation $\Delta f(x)$ under per-row / group-16 / Dyadic-Cathedral weight quantization $(\Delta W_{\mathrm{up}}, \Delta W_{\mathrm{down}})$ along the `(c, c⁻²)` orbit vs the `(c, c⁻¹)` orbit!
   - Specifically test TWO distinct gauge objectives:
     - **(a) Static Weight-Norm / Dynamic-Range Balance:** $\min_c \sum_j (\|W_{\mathrm{up},j}\|_\infty^2 c_j^2 + \|W_{\mathrm{down},:,j}\|_\infty^2 c_j^{-4})$ → exact **cubic/sixth-root** scaling $c^*_j \propto (\|W_{\mathrm{down},:,j}\|_\infty / \|W_{\mathrm{up},j}\|_\infty)^{1/3}$ (compare against naive SmoothQuant $1/2$ exponent!).
     - **(b) True Functional Hessian / Output-MSE Optimal Gauge (`Δf(x)`):** Under uniform quantization step sizes $\delta_u(c_j) \propto c_j \|W_{\mathrm{up},j}\|_\infty$ and $\delta_d(c_j) \propto c_j^{-2} \|W_{\mathrm{down},:,j}\|_\infty$, compute the **exact first-order output MSE** $\mathbb{E}[\|\Delta f(x)\|_2^2]$! Notice the **SURPRISE TO CHECK (`SOP-25`!):** does $c_j$ **CANCEL OUT** of first-order relative error (because $\delta_u / c_j$ and $\delta_d / c_j^{-2}$ are invariant under *per-channel* quantization!) while **NON-TRIVIALLY CHANGING** error under **shared-scale / per-tensor / cross-channel group-16 / Dyadic Cathedral** quantization AND under **activation quantization**?!
   - **Test BOTH per-channel AND cross-channel group-16 / per-tensor / Dyadic-Cathedral (`Cathedral5`) quantization** across:
     - Heavy-tailed Zipfian-channel synthetic `ReLU²` & SwiGLU blocks (with matched norms & polar-whitened weights), AND
     - Real `W_val`/`W_down`/`W_gate` MLP layers from pinned local checkpoints (`B`, `I`, `Q` — layers 0, 12, 23; testing real SwiGLU `(c, c⁻¹)` AND counterfactual `ReLU²` `(c, c⁻²)` built on the exact same real `W_up`/`W_down` weights & real activations!).
   - Compare: un-gauged baseline, naive exponent `1/2`, exact `1/3` static gauge, exact output-MSE optimal gauge, Hadamard rotation, and **Gauge + Dyadic Cathedral / Group-16**! Explicitly identify WHERE `(c, c⁻²)` gives genuine lossless quantization gains vs WHERE scale-invariance makes per-channel gauge a `FALSE_BEDROCK_SUSPECT` mirage!!

### `E2` · Exact Operator Comparison: PSD `ReLU²` Gate vs. SwiGLU Value-Branch Negative Feedback (`W7-B` & `W14-A` `Q +7` Bridge!)
- On real input activations from pinned `B`, `I`, `Q` arithmetic prompts (reusing exact `W14-A` prompts at layers 0, 11, 20, 23):
  1. Decompose SwiGLU MLP output $h = W_{\mathrm{down}}(\operatorname{SiLU}(g) \odot v)$ vs counterfactual `ReLU²` MLP output $h_{\mathrm{sq}} = W_{\mathrm{down}} \operatorname{ReLU}(u)^2$ into per-neuron contributions $c_j \in \mathbb{R}^d$ and measure the exact signed cancellation ratio ($\|\sum_j c_j\|_2^2 / \sum_j \|c_j\|_2^2$, constructive vs destructive inner-product fractions with input $x$, and negative-gate/negative-value shares!).
  2. Formally prove & empirically check the **structural sign theorem**: in `ReLU²`, the post-activation vector $a = \operatorname{ReLU}(u)^2 \in \mathbb{R}_{\ge 0}^{d_{\mathrm{ff}}}$ lies strictly in the **non-negative orthant** with PSD Jacobian $D = 2\operatorname{diag}(\operatorname{ReLU}(u)) \succeq 0$, so **ZERO** single-neuron sign flip (`Value-branch sign inversion`) can occur — ALL negative feedback (`⟨Δh, x⟩ < 0`) MUST be encoded in the **static cone geometry** of $W_{\mathrm{down}}$ against $W_{\mathrm{up}}$ (`⟨W_down[:,j], x⟩ < 0` when `⟨W_up[j,:], x⟩ > 0`)! Measure the exact fraction of SwiGLU negative feedback in `B`, `I`, `Q` that comes from dynamic `v_j < 0` sign flips vs static `W_down`/`W_up` opposition!

### `E3` · `SOP-25` Peel of the Prime Intellect Whitening-Surrogate Obstruction (`W13-D`) & Polar Rotation Blindness (`W13-B`)
- Prime Intellect Track 3 (`W13-D`) observed that a **spectral whitening surrogate worsened validation loss**, while our `W13-B` audit highlighted polar whitening (`σ ← σ(a + bσ² + cσ⁴)`) causing Hadamard rotation blindness (`0.01441` vs `0.01439`).
- On real weight matrices (`W_q, W_k, W_v, W_o, W_gate, W_val, W_down`) and real activation covariances $\Sigma_x = \mathbb{E}[x x^\top]$ from pinned `B`, `I`, `Q` (layers 0, 11, 23), test the exact **weighted Frobenius / output distortion operator**:
  $$\mathcal{E}(\Delta W; \Sigma_x) = \operatorname{tr}(\Delta W \, \Sigma_x \, \Delta W^\top)$$
  across four spectral maps applied to $W = U \Sigma V^\top$:
  1. **Raw $W$** (baseline),
  2. **Isotropic Whitening** ($W_{\mathrm{white}} = U V^\top$, all $\sigma_i \to 1$),
  3. **Radius-Matched Polar Projection** ($W_{\mathrm{polar}} = \bar{\sigma}\, U V^\top$, matching $\|W\|_F$ or spectral radius),
  4. **Activation-Covariance-Aware (Hessian/Schur) Shrinkage** ($W_{\mathrm{schur}}$ preserving top-$\Sigma_x$ directions!).
- Measure BOTH: (i) direct forward output distortion $\mathcal{E}(W_{\mathrm{map}} - W; \Sigma_x) / \mathcal{E}(W; \Sigma_x)$ and logit KL divergence on real prompts, AND (ii) **quantization error under RTN vs Hadamard vs Group-16 vs Dyadic Cathedral** on raw vs polar-whitened weights!
- Nail the exact mathematical condition (`T4` certificate!) explaining:
  - WHY blind isotropic/polar whitening destroys output quality on trained anisotropic weights (quantifying the exact **alignment factor** between $W$'s top right singular vectors and $\Sigma_x$'s top eigenvectors!), AND
  - WHY Hadamard rotation loses its edge specifically on polar-whitened matrices while **Group-16 / Dyadic Cathedral** keeps winning!

## Engineering, Host Guard & `3/3` R4 Discipline
- Offline CPU FP32 via `[REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3` (`CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1`).
- Wrap ALL runs with `python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py" --exec --min-mem-gib 12 -- ...` (**NO `--require-gpu-idle`**).
- Keep 1 full run `<= 120s` CPU so **ALL `3/3` R4 modes (`-I -B`, `-I -O -B`, `-I -B -W error`)** pass byte-for-byte (`cmp` + `sha256sum`) inside ONE session!
- **ZERO bare `assert`s** (verify AST Assert count = 0!).
- Strictly enforce **`T1`–`T4` false-bedrock sieve** (`CERTIFIED_BEDROCK` / `FALSE_BEDROCK_SUSPECT` / `OPEN_BOUNDARY`) so any mirage (like per-channel scale invariance!) is explicitly exposed!

## Deliverables
1. `scratch/lpi206_ml_campaign/scripts/probe_w14c_relu2_gauge_and_whitening.py` (`0` bare asserts, `3/3 R4` byte-identical PASS!).
2. `scratch/lpi206_ml_campaign/w14c_results.json` (verified `3/3` SHA-256 match).
3. `scratch/lpi206_ml_campaign/SOP27_WHY_PEEL_W14C_RELU2_GAUGE_AND_WHITENING.md` (full `T1`–`T4` peel, exact derivations & empirical tables for `E1`, `E2`, `E3`, and `T4` certificate ledger).
4. `scratch/lpi206_ml_campaign/RECEIPT_W14C.md` (`<=22` lines: `3/3 R4` status + SHA-256 + wall times, crisp `E1` `(c, c⁻²)` vs `(c, c⁻¹)` quantization gauge verdict, `E2` `ReLU²` vs SwiGLU cone-sign verdict, `E3` whitening obstruction + Hadamard blindness exact mechanism, and `T4` ledger).
