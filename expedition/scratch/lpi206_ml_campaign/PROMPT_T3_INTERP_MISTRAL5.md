Execute Track 3 of `LPI-206`: **Deep New Mechanistic & Geometric Interpretability Breakthroughs — Unifying `muat`, `JEPA-PRH (2610.39302)`, `Yang–Poggio (2510.02670)`, `the-platonic-manifold`, `FERN`, `inky`, `CS 221M` with `abc`/`HasFullNorm`/`NeDO SO(3)`/`continuum` Schur-Complement Math — PLUS Live Local Model Probes!**

PI Mandate: *"i also want some deep new insights into interpretability using all our new math, techniques, and the plethora of relevant portals to this i gave you."*

STRICT RULES:
- ZERO Claude models, ZERO downloads, ZERO network training!
- All measurements MUST run locally on REAL cached models on disk (e.g., `Qwen2.5-0.5B` vs `ahrazzle/Qwen2.5-0.5B-Siliquant-...` or `Qwen2.5-1.5B` vs `Qwen2.5-1.5B-Instruct` or `SmolLM2-360M` or `Hone-0-v2-600Cell-Muon-125M` — check `~/.cache/huggingface/hub/` and `~/hf-releases/` first! Use `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B` on CPU `CUDA_VISIBLE_DEVICES=""` or safe short GPU forward passes with `host_resource_guard.py --min-mem-gib 12`!).
- Every interpretability claim MUST have a **matched null control** (e.g., random orthogonal rotation, permutation shuffle, scrambled input) and **exact mathematical operator** (ZERO metaphorical handwaving!).

Steps:
1. Skim the key findings in `$HOME/Projects/expedition/scratch/portals/ml_wave_dec20/SOP27_WHY_PEEL_ML_WAVE_DEC20.md` (Sections 1, 4, 5) and `RECEIPT_BATCH_A.md` / `RECEIPT_BATCH_D.md` (for `muat`, `JEPA-PRH 2610.39302`, `Yang–Poggio 2510.02670`, `the-platonic-manifold`, `CS 221M`).
2. Design and implement a **4-Probe Mathematical Interpretability Tomography Suite** in:
   `$HOME/Projects/expedition/scratch/lpi206_ml_campaign/probe_t3_interp_tomography.py`
   (0 bare `assert`s, runs cleanly under 3× R4 `-I -B`, `-I -O -B`, `-I -B -W error`, `HF_HUB_OFFLINE=1`!) testing **FOUR GENUINELY NEW DIAGNOSTIC OPERATORS** on real cached Base vs Instruct (e.g., `Qwen2.5-1.5B` vs `Qwen2.5-1.5B-Instruct`) AND FP16 vs Quantized (`Qwen2.5-0.5B` vs `Qwen2.5-0.5B-Siliquant-...`) model pairs on disk:
   - **Probe 1 — `NeDO` $SO(d)$ Chirality vs Gram-Only Blindspot (`O(k)` vs `SO(k)` Diagnostic):**
     - `JEPA-PRH (2610.39302)` and `the-platonic-manifold` identify representations up to $O(k)$ via Gram/CKA/Procrustes ($G = \hat X \hat X^\top$). Our `NeDO` operator $M(X) = \frac{1}{N}\hat U^\top F(X)$ satisfies $\det M(XQ^\top) = \det(Q)\det M(X)$, distinguishing **proper rotations $SO(k)$ from reflections $O(k)\setminus SO(k)$**!
     - Measure Procrustes alignment determinant $\mathrm{sign}(\det Q_\ell)$ and top-$k$ signed orientation alignment across every layer $\ell$ between Base vs Instruct and FP16 vs Quantized — **do real layers exhibit hidden reflection/chirality flips where CKA stays `>0.95`?!** Compare against matched random-permutation and random-$O(k)$ nulls!
   - **Probe 2 — `muat` Empirical Quotient-Section Decomposition ($E_{\mathrm{obs}}, E_{\mathrm{rep}}, E_{\mathrm{sel}}$):**
     - Convert `muat`'s theoretical `QuadraticWidth` non-section barrier into an **empirical layer-by-layer probe**: on a deterministic structured prompt battery (e.g., arithmetic parity, negation, syntactic role, factual recall), measure exact nearest-neighbor behavioral fiber diameter $E_{\mathrm{obs}}$, linear-probe representation floor $E_{\mathrm{rep}}$, and rank-$r$ readout selection gap $E_{\mathrm{sel}}(r) - E_{\mathrm{obs}}$ across layers $\ell = 0..L$! Does post-training (`Base -> Instruct`) collapse $E_{\mathrm{obs}}$ (behavioral separability) OR shrink the selection gap $E_{\mathrm{sel}} - E_{\mathrm{rep}}$ (linearizing an already-present fiber)?
   - **Probe 3 — `Yang–Poggio (2510.02670)` Local Bi-Lipschitz Topological Breakdown Index:**
     - Measure layer-to-layer local Lipschitz distortion $\kappa_\ell = \max_{i\neq j} \frac{\|h_{\ell+1}(x_i)-h_{\ell+1}(x_j)\|}{\|h_\ell(x_i)-h_\ell(x_j)\|} \cdot \max_{i\neq j} \frac{\|h_\ell(x_i)-h_\ell(x_j)\|}{\|h_{\ell+1}(x_i)-h_{\ell+1}(x_j)\|}$ (identifying exact layers where representation topology tears/folds vs stays bi-Lipschitz invariant!) and test whether **quantization error (`SiliQuant`) concentrates disproportionately at topological-breakdown layers**!
   - **Probe 4 — `HasFullNorm` Multi-Scale Filtration & Holospheric Radial-vs-Angular Decomposition (`abc` × `FERN` × `inky`):**
     - Decompose every layer's residual update $\Delta h_\ell = h_{\ell+1} - h_\ell$ into its **holospheric angular component** (orthogonal to $h_\ell$ on $S^{d-1}$) vs **radial scale-gauge component** (parallel to $h_\ell$), plus multi-scale dyadic singular-value filtration entropy (matching `HasFullNorm`'s scale-invariant $d\mu/\mu$ profile!) across Base vs Instruct and FP16 vs Quantized!
3. Run `probe_t3_interp_tomography.py` end-to-end on real cached local models (verify 3× R4 cleanly, save raw JSON metrics to `scratch/lpi206_ml_campaign/t3_interp_results.json`)!
4. Write a deep, publication-grade synthesis report (including `SOP-27` Why-Peeling on any unexpected empirical findings!) to:
   `$HOME/Projects/expedition/scratch/lpi206_ml_campaign/REPORT_T3_INTERP_BREAKTHROUGHS.md`
5. Write a concise `<=30`-line receipt to:
   `$HOME/Projects/expedition/scratch/lpi206_ml_campaign/RECEIPT_T3.md`
   highlighting the strongest verified empirical discoveries, exact numbers vs matched nulls, and actionable hooks for `SiliGlimmer`/`SiliKling` optimization!
