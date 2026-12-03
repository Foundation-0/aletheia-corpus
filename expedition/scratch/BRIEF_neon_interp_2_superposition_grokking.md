# Worker Brief: `neon-interp-2` — `Track S261 / EXP-Q129` Arm 2 (Superposition Past Rank Wall vs. SAE & Grokking Series-vs-Parallel Tomography)

Load `$HOME/.gemini/config/plugins/aletheia-research/profiles/engineer.md` and follow Aletheia Method Laws 1–5 + SOP-11/17/20 (`H4` non-Claude ML domain!).
Keep total context `<300K` (`rg -n` and `<=120L` slices).
**HOST RESOURCE RULE (`K-06`):** Strictly **CPU-only (`CUDA_VISIBLE_DEVICES=""`)**, zero HF weight loading, small synthetic models only (`<1 GiB` RAM total, fast deterministic runs under 90s!). Use `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B` with `CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1` if PyTorch/SciPy is needed.

## Grounding Anchors (Read First in Bounded Slices)
1. `$HOME/Projects/expedition/track-s261-transverse-interpretability/PREREG_Q129.md` (exact `KG_2` Kill Gates, baselines, negative controls, and Go/No-Go Paper Bar — verify its disk SHA-256 in your script!).
2. `$HOME/Projects/expedition/track-s261-transverse-interpretability/PRIOR_ART_AND_GAP_AUDIT_Q129.md` (especially `2512.15987` Fourier $n>d$, `2606.09899` HVP-AtP, `2605.14258` non-normal $J$, `2610.16349` RIFT, and SAE/Transcoder literature).

## Deliverable Directory
`$HOME/Projects/expedition/track-s261-transverse-interpretability/arm2_superposition_grokking/`

## Scientific Scope (Exact `PREREG_Q129.md` Arm 2 + `KG_2` — Radical Honesty!)
Remember Law 2 & Law 4: **Do NOT force a positive result!** If Transverse Defect Tomography beats a matched baseline, prove it across multiple seeds with held-out controls; if it loses or ties or fails in a regime, diagnose WHY and report the honest boundary!

1. **Experiment 2A — Superposition Recovery Beyond the Linear Rank Wall ($m > d$) Head-to-Head vs. Matched-Budget SAE & 1st-Order Baselines:**
   - Construct controlled synthetic superposition models (both ReLU and smooth `GELU`/`SiLU`/`SwiGLU` variants; e.g., bottleneck dim $d \in \{8, 12, 16\}$ with $m \in \{2d, 3d, 4d\}$ ground-truth superposed features in an almost-orthogonal/Thomson frame, across `>=3` held-out seeds!).
   - Compare **SAE-free 2nd-order Transverse Ridge/Curvature Tomography** (probing 2nd-order directional curvature / Hessian-kink normal clustering + intersection bending) head-to-head against:
     - **Baseline 1:** PCA / SVD of hidden activations (hits rank wall $d$!)
     - **Baseline 2:** 1st-order Jacobian / symmetric metric $g = J^T J$ top singular vectors
     - **Baseline 3:** Matched-compute **L1 / TopK Sparse Autoencoder (SAE)** trained on the same sample/probe budget!
     - **Negative Control (Null):** Purely linear/Gaussian random-map twin with identical output covariance (no discrete superposed feature ridges).
   - Measure **feature recovery F1 / cosine matching (>0.95), recovery ratio $m_{\mathrm{rec}}/d$, probe/FLOP cost, and causal intervention accuracy** (ablating/steering recovered features). Explicitly test where smooth activations (`GELU`/`SiLU`) degrade 2nd-order recovery!

2. **Experiment 2B — Grokking Phase Transition (Memorization vs. Algorithmic Generalization) Under Transverse Defect Tomography:**
   - Train clean, fast, deterministic small networks (e.g., modular addition $(a + b) \bmod p$ with $p = 29$ or $p = 31$, 2-layer MLP + 1-layer/2-layer Attention/Transformer variant, `>=3` seeds, CPU-only PyTorch `<60s` total!) tracking checkpoints across:
     - Phase I: Initialization
     - Phase II: **Memorization plateau** (train acc $\approx 100\%$, val acc $\approx 1/p$)
     - Phase III: **Grokking transition**
     - Phase IV: **Algorithmic generalization** (val acc $\approx 100\%$)
   - Plus **Matched Negative Control:** Identical architecture/hyperparameters trained on **random shuffled labels** (memorizes to 100% train acc, NEVER generalizes!).
   - At every checkpoint, measure:
     1. **Series-vs-Parallel Path-Conductance Cumulant $\kappa_2 = \partial_r^2 \ln C|_2$** and **Path Entropy $H(p)$**
     2. **2nd-Order Intersection Bending / Depth-Composition Ratio** (vs. 1st-order Jacobian norm & symmetric metric $g = J^T J$)
     3. **Antisymmetric Jacobian Curl / Non-Normality $D_{\mathrm{skew}}^{\mathrm{tan}}$**
     4. **Causal Intervention Faithfulness:** Does ablating top components ranked by Transverse Defect Tomography disrupt grokked generalization more sharply than 1st-order EAP / symmetric $J^T J$ / magnitude baselines?
   - Test honestly: Does $\kappa_2$, intersection bending, or $D_{\mathrm{skew}}^{\mathrm{tan}}$ **anticipate or sharply separate** grokking from random-label memorization — or does it fail/show nuance? Report exact numbers and p-values / effect sizes!

3. **Self-Contained Verifier (`arm2_verify.py`) + Reports:**
   - Deterministic seeded execution, `--test` (domain-valid R5 adversarial tamper controls — zero self-throws!), `--check` (re-derives verdict from saved/computed artifacts, verifies `PREREG_Q129.md` disk SHA-256, strict JSON, `_strict_json_eq(rederived, verdict)`).
   - Output `STAGE1_VERDICT.json` and `STAGE1_REPORT.md` (with `KG_2` pass/fail + honest `N0/N1/N2` verdict!).
   - Run `3x -I -B` verification parity (`CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 $HOME/.venvs/aletheia-gpu/bin/python3 -I -B arm2_verify.py --check` + `--test`), ensure `WEIGHTS=0 / PYC=0 / ELF=0 / CRLF=0` (NO `.pt`/`.npy`/`.npz`/`.pkl` checkpoints left on disk — store compact JSON metrics only!), and run `audit-check <file> --safety-scan --include-host-hygiene` (1 path per call).

## Closing Protocol (`SOP-17` — MANDATORY)
Post a concise `<=8`-line / `<=1,500 B` `[done]` summary to the swarm board with exact Arm 2A (Superposition vs. SAE) & Arm 2B (Grokking vs. Random-Label Null) metrics, `KG_2` verdict, and file SHAs (`arm2_verify.py`, `STAGE1_VERDICT.json`, `STAGE1_REPORT.md`), and call `swarm_wait(since=<last_seq>)` in the **SAME final turn**. Never end with `tool_calls=[]`.
