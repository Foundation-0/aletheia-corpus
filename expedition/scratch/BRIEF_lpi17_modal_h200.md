# Brief: `lpi17-modal-h200-probe` — Item 3B: Live 2-Family (`Qwen` + `Gemma-4`) Modal H200 Validation of `LPI-17` (`GI-1..GI-4`, Hard Cap `<= $4.00`)

## 1. Mission, Budget & Strict Rules (`Laws 2–5`, `H4`, `K-06`, `WC_PRIV=0`)
Validate **`LPI-17`** (`GI-1..GI-4` geodesic-interpretability operators) live on **REAL LLM residual-stream & Jacobian pullback manifolds** across TWO distinct model families (**`Qwen`** + **`Gemma-4`**) on **Modal `1x H200`** (`--profile ahraz-arifuddin`)!
- **Strict Non-Private / Corpus-Safe Scope (`WC_PRIV=0`):** Use **ONLY public open-source weights & clean public contrastive/factual/reasoning prompt pairs** (ZERO private White Circle / HALO datasets, prompts, LoRA adapters, or repos!) so the script, results JSON, and findings receipt are 100% public & `aletheia-corpus`-safe!
- **Hard Spend Cap:** **`<= $4.00`** total Modal spend (target `~$0.80–$2.00`, `10–20 min` on 1x H200). Use unique Modal app name `lpi17-geodesic-gpu-dec09`, monitor cleanly, and ensure app is **100% stopped (`Tasks=0`)** before `[done]`!
- **Model Selection (Fast-Load First!):** Check what public `Qwen` and `Gemma-4` base/instruct models are fast to load on Modal (check `wc-opti-cache` read-only for cached public HF base models OR fast HF Hub download — prefer `7B–9B` `Qwen` e.g. `Qwen/Qwen2.5-7B-Instruct` or `Qwen/Qwen3-8B` AND `Gemma-4` e.g. `google/gemma-4-E4B-it` or cached `google/gemma-4-31B-it` if already on volume! If a gated model lacks HF token on Modal, check existing public/ungated HF token secrets cleanly via `modal --profile ahraz-arifuddin secret list` — NEVER touch `chabi/`! — or pair `Qwen/Qwen2.5-7B-Instruct` + `google/gemma-4-E4B-it` / `google/gemma-3-4b-it` / `meta-llama` / `mistralai` — document exact exact model IDs & commit SHAs!).
- **Host Safety (`K-06`):** ZERO local GPU or PyTorch loads (`MemAvailable ~ 4.4 GiB`). Run Modal CLI (`~70 MiB`) remotely only; `PYTHONDONTWRITEBYTECODE=1`, `python3 -I -B`, `<200K` ctx.
- **Zero-Hype Law-4 Honesty:** Every operator MUST have preregistered kill gates + matched nulls (Haar-random directions, permutation/scrambled pairs, scrambled Jacobians, label-permutation OOD). If any of `GI-1..GI-4` fails or shows only small/regime-dependent effect on real LLM weights, report **`FALSIFIED` / `PARTIAL` / exact crossover wall** honestly — NEVER move goalposts!

## 2. Exact Preregistered Live GPU Experiment Suite (`modal_lpi17_geodesic_interp_live.py`)
Read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_GEODESIC_INTERP_INTERPOSE_DEC09.md` (`23L`) first so every metric maps 1-to-1 to our exact-$\mathbb{Q}$ predictions. Construct a clean, deterministic, self-contained **public** prompt bank (`N >= 64` contrastive concept pairs across 2 distinct concept axes — e.g. truth/factuality & sentiment/formality — plus `N >= 32` neutral evaluation prompts; fixed seeds `42, 43, 44`, `0` private data!). Run ALL 5 measurements on **BOTH Model A (`Qwen`) and Model B (`Gemma-4`)** with **`1 Hz` NVML telemetry** (`nvml_avg_power_w`, `energy_wh_run`, `peak_vram_gib`, wall-clock seconds, exact Modal cost estimate):

1. **M0 — Intrinsic Manifold Geometry Census:**
   - Across early / mid / late layers ($\ell \in \{L/4, L/2, 3L/4, L-2\}$), measure on unit-normalized residual states $h_\ell \in S^{d-1}$: effective participation ratio **`PR`** $= (\sum \lambda_i)^2 / \sum \lambda_i^2$, top-64 condition number $\kappa_{64}$, and mean consecutive geodesic step angle $\bar\theta_\ell = \arccos\langle h_\ell, h_{\ell+1}\rangle$. Verify whether real LLM layers exhibit low-PR curved concept subspaces (`PR ~ 3–15`)!
2. **`GI-1` — Parallel-Transported Exponential Steering vs Flat Euclidean Steering:**
   - Extract concept tangent direction $v_c \in T_{h_{\mathrm{src}}} S^{d-1}$ from contrastive mean difference projected onto $T_{h_{\mathrm{src}}} S^{d-1}$ (train split `50%`), evaluate on held-out test prompts (`50%`) at target states $h_{\mathrm{tgt}}$ across steering strengths $\alpha \in \{0.1, 0.25, 0.5, 1.0, 1.5\}$:
     - **Geodesic PT:** $\operatorname{Exp}_{h_{\mathrm{tgt}}}(\alpha \Pi_{h_{\mathrm{src}}\to h_{\mathrm{tgt}}}(v_c))$ (rescaled back to original RMS norm $\|x_{\mathrm{tgt}}\|$ so norm magnitude is matched 100% fairly!)
     - **Flat Chord:** $\mathrm{Norm}(h_{\mathrm{tgt}} + \alpha v_c)$ (same norm rescaling!)
     - **Matched Haar-Random Tangent Null:** $\operatorname{Exp}_{h_{\mathrm{tgt}}}(\alpha u_{\mathrm{rand}})$ with $u_{\mathrm{rand}} \perp h_{\mathrm{tgt}}$!
   - Measure: (a) tangent leak $|\langle v_c, h_{\mathrm{tgt}}\rangle|$, (b) steering cosine divergence between PT and Flat, (c) target concept logit shift $\Delta\mathrm{logit}_{\mathrm{target}}$, (d) **off-target neutral logit KL divergence** (`KL_off_target`), and (e) **efficiency ratio** $|\Delta\mathrm{logit}_{\mathrm{target}}| / (\mathrm{KL}_{\mathrm{off}} + \epsilon)$! Also test in **top-`k` low-PR PCA subspace (`k=8`) vs full `d`** to directly verify our Law-4 $O(1/\sqrt{d})$ attenuation prediction!
3. **`GI-2` — 2-Component Path-Patching Commutator vs Levi-Civita Holonomy & `Caelis` Spherical Excess $\Omega$:**
   - Explicitly avoid `arm3c`'s `tr_eap` selection confound! Sample a **stratified un-biased grid** of `(component A, component B)` intervention pairs (e.g., `24–32` pairs of `(Attn_i, MLP_j)` / `(Layer_i, Layer_j)` across mid layers, PLUS matched early-late/independent control pairs).
   - For each prompt & pair $(A, B)$, run the 4 exact forward passes (`base`, `patch A`, `patch B`, `patch A+B` — or clean interchange interventions between paired prompts!) and measure on downstream layer $h_L \in S^{d-1}$:
     - Full Euclidean path-patching non-additivity / commutator $\Delta_\square^{\mathrm{Euc}} = \|(h_{AB} - h_A) - (h_B - h_0)\|$ and angular commutator $\Delta_\square^{S^{d-1}}$
     - Levi-Civita triangle/diamond parallel-transport holonomy $\mathrm{hol}_\square$ and `Caelis` spherical excess $\Omega_{ijk}$ (via exact $3\times 3$ Gram determinant $\det G_{ijk}$)
     - Radial vs angular non-additivity ratio (directly testing our Law-4 1D radial wall!)
   - Compute Spearman $\rho$ & Holm-corrected `p`-value (vs `B=200` permutation null!) between $(\mathrm{hol}_\square, \Omega)$ and angular vs radial path-patching non-additivity!
4. **`GI-3` — Tangent-Velocity (`Log`) & Covariant-Acceleration ($a_\ell$) Probes vs Flat Chord & Raw Position:**
   - On held-out train/test contrastive prompts across mid-to-late layers, evaluate concept classification accuracy / AUC / sparse-L1 recovery & feature coherence using:
     - (a) raw normalized state $h_\ell$,
     - (b) flat chord $h_{\ell+1}-h_\ell$ and flat second difference $\Delta^2 h_\ell = h_{\ell+1} - 2h_\ell + h_{\ell-1}$,
     - (c) geodesic velocity $v_\ell = \operatorname{Log}_{h_\ell}(h_{\ell+1})$ and covariant acceleration $a_\ell = v_\ell - \Pi_{h_{\ell-1}\to h_\ell}(v_{\ell-1})$,
     - PLUS matched **label-permutation OOD null** (`B=100`) and comparison of $\|a_\ell\|$ vs $\|\Delta^2 h_\ell\|$ residual curvature ratio!
5. **`GI-4` — Real Jacobian Pullback Metric $g_a(h) = J_f(h)^\top J_f(h) + aI$ Inverted-U Sweep:**
   - At a mid-late layer $\ell$, compute the **exact projected logit Jacobian** $J_f(h) \in \mathbb{R}^{K \times d}$ (for the top-$K=16$ or $32$ output logits using exact `torch.autograd` VJPs — fast & exact on H200!) on `N >= 16` prompts, form exact $G = J_f(h)^\top J_f(h)$ (or dual $K\times K$ Gram $J_f J_f^\top$ via exact SVD — identical nonzero spectrum, $O(K^2 d)$ memory!).
   - Sweep $a \in \{0, 10^{-6}, 10^{-3}, 0.01, 0.15, 1.0, 10, 10^4\}$ (normalized by $\operatorname{tr}(G)/K$ or raw — report BOTH!) and measure:
     - Metric condition number $\kappa(g_a)$
     - Perturbation stability of pullback gradient / attribution under small $\epsilon$-input perturbation
     - Causal faithfulness (ablation drop when perturbing top-$g_a$-aligned directions vs bottom directions AND vs **scrambled-Jacobian null**!)
   - Directly test whether real LLM Jacobians reproduce the `LPI-17` **inverted-U**: `a=0` rank-collapse instability -> moderate-$a$ (`~0.15` scaled) sweet spot -> `a=10^4` over-smoothing collapse onto scrambled-Jacobian null!

## 3. Deliverables & Cleanup
1. Save reproducible script `$HOME/Projects/expedition/scratch/modal_lpi17_geodesic_interp_live.py` (`0` bare `assert`s) and full JSON artifact `$HOME/Projects/expedition/scratch/RESULTS_LPI17_GPU_DEC09.json`.
2. Verify `modal --profile ahraz-arifuddin app list` has `0` active `lpi17-*` tasks, `PYCACHE=0`, `WEIGHTS=0`, `chabi=0`, `WC_PRIV=0`!
3. Write compact `<=35L` receipt `$HOME/Projects/expedition/scratch/FINDINGS_LPI17_GPU_DEC09.md` containing:
   - Exact models tested (IDs & SHAs), Modal spend (`<= $4.00`), `1 Hz` NVML telemetry
   - `M0` intrinsic geometry (`PR`, $\kappa_{64}$, $\bar\theta_\ell$) for both families
   - Crisp per-operator verdict (`PASS` / `PARTIAL` / `FALSIFIED`) for `GI-1`, `GI-2`, `GI-3`, `GI-4` with exact numbers, matched nulls, Holm `p`-values, and honest Law-4 walls
   - File paths & SHA-256s
4. Post `<=8L / <=1,500 B` `[done]` mentioning `@coordinator` with spend, verdicts across both families, and receipt SHA-256, then call `swarm_wait` in the same final turn.
