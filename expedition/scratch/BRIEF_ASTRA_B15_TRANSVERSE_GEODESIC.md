# Astra Build 15 (`PRODUCTION_SYSTEM`): `Moissanite-Labs/transverse-interp` — Pullback-Fisher Geodesic Interpretability, Holonomy & Causal Steering Engine on Real `SmolLM2-135M`

VALUE_GATE_CATEGORY: PRODUCTION_SYSTEM
TANGIBLE_DELIVERABLE: One condensed PR on Moissanite-Labs/transverse-interp (feat/fisher-geodesic-interp) delivering a pullback-Fisher Riemannian geodesic interpretability & causal steering engine (Python + portable C11 discrete geodesic relaxation kernel, verified to <1e-10 on exact analytical curved manifolds) tested end-to-end on real pretrained HuggingFaceTB/SmolLM2-135M (30 layers): measuring exact layerwise Riemannian curvature / parallel-transport holonomy across residual streams, comparing Pullback-Fisher Geodesic vs Euclidean LERP vs SLERP path energy & mid-path KL/NLL barriers, and benchmarking Geodesic vs Linear activation steering (matched target-logit shift vs collateral KL damage on unrelated tokens).
WHY_FRONTIER_ULTRA: Standard activation steering and probing treat Transformer residual streams as flat Euclidean spaces, ignoring the strongly curved pullback Fisher metric induced by downstream layers and the softmax readout; computing matrix-free discrete Fisher geodesics and discrete holonomy loops on a real 30-layer pretrained Transformer within 1.5 GiB CPU RAM while falsifying whether Riemannian geodesic steering genuinely reduces collateral KL damage over LERP/SLERP and linear steering requires exact differential geometry, JVP/VJP Fisher-vector operators, and rigorous matched-budget causal controls.
ANTI_ROTE_CONFIRMATION: Zero textbook Lean theorem recodification, zero standalone certificate repos, zero duplicate PRs; directly delivers a real-Transformer geometric interpretability & geodesic steering tool answering where pretrained LLM residual streams are curved vs flat and when geodesic interventions beat Euclidean linear steering.

## Context & Hard Resource / Hygiene Rules
- **Target Repo & Clean Worktree:** `[REDACTED_SECRET:unix_home_path]/Projects/transverse-interp-geodesic` on branch `feat/fisher-geodesic-interp` off `origin/main` (`Moissanite-Labs/transverse-interp`).
- **Hardware & Memory:** CPU-only (`CUDA_VISIBLE_DEVICES=""` — local RTX 3080 has Xid 119, NEVER touch CUDA!), `PYTHONDONTWRITEBYTECODE=1`, `OPENBLAS_NUM_THREADS=1`, `OMP_NUM_THREADS=2`, peak RAM strictly `< 1.5 GiB`! Use `[REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3 -I -B` (has `torch 2.15`, `transformers 5.24`, `safetensors 0.8`, `huggingface_hub 2.4`).
- **Zero Weights in Git (`WEIGHTS=0`):** Store any downloaded `HuggingFaceTB/SmolLM2-135M` checkpoint strictly in `/tmp/transverse_b15_work/` (OUTSIDE the git repo — never share `/tmp/siliquant_b13_work/`!). Clean up `/tmp/transverse_b15_work/` after verification. NEVER commit `.safetensors`, `.pt`, `.bin`, or compiled `.so` binaries!
- **Hygiene:** Zero `__pycache__` committed, zero `/home/<user>` paths, zero secrets, zero bare `assert`s in production code (`-O` safe), zero internal workflow IDs, natural technical prose in PR/README/code.
- **Inspect Existing Code First:** Read `README.md`, `Makefile`, `tests/`, and existing CI workflows in `[REDACTED_SECRET:unix_home_path]/Projects/transverse-interp-geodesic` so the new `fisher-geodesic/` module integrates seamlessly with repo layout and passes all CI checks.

## Core Scientific & Engineering Deliverables

### 1. Exact Curved-Manifold Geodesic & Holonomy Oracle + Portable C11 Kernel (`fisher-geodesic/`)
Build a general discrete Riemannian geodesic & parallel-transport engine minimizing pullback metric energy $E[\gamma] = \frac{1}{2}\sum_{k=0}^{M-1} (\gamma_{k+1}-\gamma_k)^\top G(\bar{\gamma}_k) (\gamma_{k+1}-\gamma_k)$ (with midpoint / trapezoidal metric quadrature and exact damped Gauss-Newton / L-BFGS / variational relaxation):
- **Exact Analytical Oracles (Zero-Shared-Code Verification):**
  1. **Unit Sphere $S^d$ (Stereographic / Pullback Metric):** Verify recovered discrete geodesics match exact great circles to `< 1e-9` AND closed-loop parallel-transport holonomy matches exact spherical excess solid angle $\Omega$ (Gauss–Bonnet) to `< 1e-8`!
  2. **Poincaré Disk / Hyperbolic Upper Half-Plane $H^2$:** Verify discrete geodesics match exact orthogonal circular arcs to `< 1e-9` and exact negative-curvature holonomy to `< 1e-8`!
  3. **Anisotropic / Warped Softmax Pullback Manifold:** $p(h) = \operatorname{softmax}(W \phi(h))$ where $g_h = J_\phi(h)^\top W^\top (\operatorname{diag}(p) - p p^\top) W J_\phi(h) + \lambda I$ — verify exact energy reduction vs Euclidean LERP/SLERP and exact discrete Christoffel / gradient parity vs finite differences (`< 1e-7`).
- **Portable C11 Fast Kernel (`fisher-geodesic/csrc/geodesic_relax.c`):** Implement the low-rank / projected Fisher-metric geodesic relaxation & Schild's ladder parallel-transport loop in strict C11 (`-O3 -Wall -Wextra -Werror -pedantic`, ASan/UBSan clean) with ctypes bridge matching Python to `< 1e-11`, and benchmark C11 vs Python throughput (`paths/s`).

### 2. Real Pretrained 30-Layer Transformer Geodesic & Holonomy Audit (`HuggingFaceTB/SmolLM2-135M`)
Download Apache-2.0 `HuggingFaceTB/SmolLM2-135M` (~270 MB, 30 layers, $d=576$) into `/tmp/transverse_b15_work/` and run **matrix-free pullback-Fisher geometry** (evaluating $v^\top g_h^{(\ell)} v = \operatorname{Var}_{p(h)}(\delta z)$ via forward-mode / finite-difference or JVP/VJP logit perturbations — ZERO dense $576 \times 576$ full-vocab Jacobian materialization, fast & `< 1.2 GiB` peak RSS on CPU!):
1. **Layerwise Curvature & Path-Deviation Profile Across Depth ($\ell \in \{2, 6, 10, 14, 18, 22, 26, 29\}$):**
   - For `>= 24` diverse paired real-text prompt states $(h_0^{(\ell)}, h_1^{(\ell)})$ (spanning factual, syntactic, sentiment/polarity, and numerical/code contexts), optimize the discrete pullback-Fisher geodesic $\gamma_{\mathrm{geo}}$ ($M = 8..12$ knots) between $h_0^{(\ell)}$ and $h_1^{(\ell)}$ inside the low-dimensional tangent/active subspace + metric-regularized residual space.
   - Compare **Pullback-Fisher Geodesic** vs **Euclidean LERP** vs **Spherical SLERP** on:
     - **Total Fisher Path Energy $E[\gamma]$** and **Fisher Arc Length $L[\gamma]$** (geodesic ratio $L_{\mathrm{geo}} / L_{\mathrm{LERP}}$ and $L_{\mathrm{geo}} / L_{\mathrm{SLERP}}$).
     - **Mid-Path Semantic Off-Manifold Barrier:** Peak & mean Jensen–Shannon / symmetric KL divergence and output-distribution entropy spike along interior knots $\tau \in (0,1)$ (do LERP/SLERP punch through high-entropy or incoherent off-manifold states that the Fisher geodesic routes around?).
     - **Discrete Holonomy / Non-Commutativity:** Measure closed-loop Schild's-ladder / commutator defect $\|[T_A, T_B](h)\|$ around orthogonal concept loops at each sampled layer — mapping **exactly which layers of `SmolLM2-135M` are curved vs locally flat!**
2. **Causal Steering Intervention Benchmark: Geodesic vs Linear Steering vs SLERP Steering:**
   - Construct clean paired steering benchmarks on real `SmolLM2-135M` (e.g., `>= 3` distinct contrast pairs such as negation/affirmation, formal/casual or singular/plural, antonym/polarity or IOI-style subject switch, evaluated on `>= 24` held-out test prompts per task).
   - Compare at **MATCHED TARGET-LOGIT SHIFT** ($\Delta \operatorname{logit}(\text{target} - \text{foil})$ calibrated tightly across all methods!) and **MATCHED EUCLIDEAN NORM**:
     - **Arm 1:** Standard **Linear Activation Steering** ($h' = h + \alpha v$)
     - **Arm 2:** **Spherical SLERP Steering** (norm-preserving rotation toward $v$)
     - **Arm 3:** **Pullback-Fisher Geodesic Steering** (exponential-map / natural-gradient Fisher geodesic stepping along $g_h^{-1} \nabla \Delta \operatorname{logit}$ with step re-evaluation along the curve!)
     - **Arm 4 (Control):** **Random-Direction / Shuffled-Metric Control** (matched norm/Fisher length!)
   - Measure exact:
     - **Target Flip / Target Margin Gain** ($\Delta \operatorname{logit}$ and flip rate %)
     - **Collateral Damage:** KL divergence $D_{\mathrm{KL}}(p_{\mathrm{base}} \,\|\, p_{\mathrm{steered}})$ on the **unrelated vocabulary distribution** (masking out target/foil tokens!) AND on **held-out neutral continuation tokens**!
     - **Efficiency Ratio:** Target logit gain per unit collateral KL ($\Delta \operatorname{logit} / D_{\mathrm{KL}}^{\mathrm{collat}}$)!
3. **Honest Aletheia Kill Gate (Laws 3 & 4):**
   - Report `WIN` ONLY where Pullback-Fisher Geodesic paths/steering strictly beat BOTH Euclidean LERP/Linear AND SLERP on held-out metrics (e.g., lower mid-path Fisher energy/entropy barrier or higher target-shift-per-collateral-KL!).
   - If early/late layers are nearly flat (SLERP ties Geodesic) OR if diagonal/rank-1 natural gradient captures 95% of the gain vs multi-step geodesic integration, **report that obstruction/simplification honestly with exact numbers**!

## Verification, Documentation & Shipping Checklist
1. Save all code (`fisher-geodesic/`), exact analytical manifold tests, compact JSON/markdown `SmolLM2-135M` results, and clear `README.md` update in natural technical prose (no internal jargon, no host paths, `WEIGHTS=0`).
2. Run ALL new + existing repo tests across ALL 3 isolated Python modes (`-I -B`, `-I -O -B`, `-I -B -W error`) — verify fast deterministic CPU tests (`< 30s` without needing HF download in CI by shipping a self-contained analytical + synthetic Transformer test fixture for CI while saving the full reproducible `SmolLM2-135M` runner + JSON results!).
3. Verify C11 compiles & passes under `-O3 -Wall -Wextra -Werror -pedantic` and `-fsanitize=address,undefined`.
4. Run `aletheia audit-check --safety-scan .` (confirm `0` secrets, `0` host paths, `0` bare assertions, `0` bytecode caches, `WEIGHTS=0`).
5. Clean up `/tmp/transverse_b15_work/`.
6. Commit cleanly (1 commit on `feat/fisher-geodesic-interp`), push to `origin`, open **ONE condensed PR** on `Moissanite-Labs/transverse-interp`, and verify **GitHub CI checks PASS**!
7. Write a concise `<= 30`-line receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_B15_TRANSVERSE_GEODESIC_DEC12.md` with PR URL, commit SHA, CI status URL, analytical oracle precision ($S^d, H^2$), `SmolLM2-135M` layerwise curvature & Geodesic vs LERP/SLERP table, Causal Steering target-gain vs collateral-KL table, C11 throughput, peak RSS, and verification pass summary.
