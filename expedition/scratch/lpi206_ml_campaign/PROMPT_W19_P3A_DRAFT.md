# Task: W19-P3A — Draft Short Focused Interpretability Paper 3 (Tangential–Kronecker RMSNorm Clipping & Operator Unification)

You are drafting a crisp, tight, publication-grade **short research paper (~7–10 pages)** that captures all newly verified discoveries since Paper 2 (*When a Value Brake Fails to Predict Bit Allocation in Qwen2.5*, live at `https://www.alphaxiv.org/abs/2612.value-brake-bit-allocation-qwen25`).

## 0. Mandatory Voice & Reference Setup (Read First!)
1. Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` and `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/references/source-examples.md` FIRST so the prose is written in Ahraz Arifuddin's voice from the start (direct causal movement of thought, honest uncertainty, British spelling consistent with Paper 2, zero marketing fluff, zero stock transitions, zero AI clichés).
2. Inspect the exact styling, citation format, metadata, figure conventions, and PDF build pipeline of Paper 2 in:
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/interp_headline_paper/paper.md` (header/frontmatter/structure only — keep Paper 3 shorter & sharper!)
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/interp_headline_paper/generate_figures.py`
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/interp_headline_paper/build_pdf.py`
   - Note: `interp_headline_paper/vendor/` already contains vendored KaTeX 0.16.22 — reuse or copy it cleanly into your output directory so PDF compilation is 100% offline and deterministic.

## 1. Primary Verified Evidence Files (Read Directly — Zero Guessing!)
Every equation, theorem, obstruction, and empirical number in Paper 3 MUST be read directly from these verified files (never invent or round inconsistently):
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/REPORT_W18BRIDGE1_HOLOSPHERIC_MATH_ML.md`
2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/scripts/verify_w18bridge1_operators.py` (verify exact formulas & rational check count `345`)
3. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/RECEIPT_W18_S1S2_LIVE.md`
4. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/w18_s1s2_radial_kronecker_results.json` (read exact numbers, seeds, sample sizes, clip grid, KL & arithmetic tables — use a short python script if large!)
5. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/SOP27_WHY_PEEL_W18BRIDGE1_RADIAL_KRONECKER.md`
6. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/RECEIPT_W18_TRAIN1_SPEEDRUN.md` (and check `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/scripts/probe_w18_s1s2_radial_kronecker.py` for exact experimental protocol details if needed)

## 2. Output Directory & Required Deliverables
Write ALL outputs inside:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/interp_paper3_tangential_kronecker/`

Required files:
1. `paper.md` — Complete, tight short-form paper (~3,500–5,500 words, crisp sections, tables, theorems, proofs/sketches, obstructions, and scope boundaries).
2. `paper.tex` — Matching clean LaTeX source (`article`, `amsmath`, `amssymb`, `amsthm`, `booktabs`, `hyperref`, `\bibliography{references}`), structurally aligned with `paper.md`.
3. `references.bib` — Verified BibTeX bibliography citing:
   - Paper 1: Ahraz Arifuddin (2026), *Sleep Consolidation as Spectral Filtering: Woodbury–Tikhonov Resolvent Bounds for Continual Adaptation*, AlphaXiv `https://www.alphaxiv.org/abs/2612.sleep-consolidation-woodbury-tikhonov-filtering`, GitHub `https://github.com/Moissanite-Labs/interp`
   - Paper 2: Ahraz Arifuddin (2026), *When a Value Brake Fails to Predict Bit Allocation in Qwen2.5*, AlphaXiv `https://www.alphaxiv.org/abs/2612.value-brake-bit-allocation-qwen25`, GitHub `https://github.com/Moissanite-Labs/interp`
   - `Moissanite-Labs/quant` (`https://github.com/Moissanite-Labs/quant/pull/205` and the Tangential–Kronecker companion study PR `https://github.com/Moissanite-Labs/quant/pull/207`, commit `698cb122a840`)
   - `Moissanite-Labs/train` (`https://github.com/Moissanite-Labs/train/pull/6` speedrun operator map)
   - `kellerjordan/modded-nanogpt` (`https://github.com/kellerjordan/modded-nanogpt`, commit `4ea6b93`)
   - Prime Intellect NanoGPT Speedrun (`https://www.primeintellect.ai/research/nanogpt-speedrun`) and Epoch AI speedrun dataset (`https://epoch.ai/data/nanogpt-speedrun-record-time`)
   - Core mathematical & quantization foundations (Zhang & Sennrich 2019 RMSNorm; Amari 2016 Information Geometry; Sherman & Morrison 1950 / Woodbury 1950; Frantar et al. 2023 GPTQ; Lin et al. 2024 AWQ; Xiao et al. 2023 SmoothQuant; Qwen Team 2024 Qwen2.5; Shazeer 2020 GLU Variants / SwiGLU; So et al. 2021 Primer / Squared ReLU).
   - ONLY cite real verified entries — no invented arXiv IDs or DOIs!
4. `generate_figures.py` — Pure Python stdlib script generating **3 clean publication-grade vector SVG figures** inside `figures/`:
   - `fig1_operator_bridge.svg`: Clean architectural/geometric diagram unifying the Tikhonov–Woodbury RMSNorm Jacobian $J_x = \rho^{-1}(I + xx^\top/(d\varepsilon))^{-1}$, the $\varepsilon \to 0$ radial annihilation on $S^{d-1}$, and the non-cancelling Softmax–Hellinger Fisher curvature ($1/4$, inertia $(V-1,0,1)$).
   - `fig2_radial_vs_tangential.svg`: Exact empirical plot from `w18_s1s2_radial_kronecker_results.json` showing radial-vs-tangential perturbation KL ratio (`9.22e-15` Base, `-1.85e-14` Instruct vs theoretical $(\varepsilon/\rho^2)^2 \approx 3.01 \times 10^{-16}$ and kill gate `0.1`) alongside the tangential energy dominance of actual 2-bit `L27 W_down` error (`99.75%` / `99.78%` tangential).
   - `fig3_tang_kron_benchmark.svg`: Exact held-out 2-bit `L27 W_down` KL and exact arithmetic recovery (`140/142` Base, `141/142` Instruct) comparing `RTN` (`0.617648`/`0.636181`), `RAW`, `ACT_DIAG`, `KRON_SIGMA` (input-only failure!), `SHUFFLED_SIGMA` (3 nulls), and **`TANG_KRON`** (`0.116443` Base `-5.58%`, `0.118210` Instruct `-5.71%`).
   - Run `generate_figures.py` across 3 Python flag modes (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) and confirm byte-identical SHA-256 outputs! Zero bare `assert`s!
5. `build_pdf.py`, `paper_print.html`, `paper.pdf`, and `cover.jpg` (720px wide cover rendered from page 1 via PyMuPDF `fitz` using `$HOME/.venvs/aletheia-gpu/bin/python3` or system python if `fitz` is installed — check which python has `fitz`).
   - Use Chromium headless `--print-to-pdf` with vendored KaTeX exactly like Paper 2.
   - Verify with `fitz` / `pdftotext` that `paper.pdf` has **0 raw LaTeX leaks** (`\frac`, `\operatorname`, `\sum`, `$$`), **0 KaTeX errors**, crisp page count (~8–11 pages), and clean visual page 1 (`cover.jpg`).

## 3. Core Scientific Narrative (Tight, Complete, Honest)
Author: **Ahraz Arifuddin** (Moissanite Labs, `ahraz.arifuddin@gmail.com`).
Suggested Title (refine in Raz's voice if sharper):
**RMSNorm as a Tikhonov Resolvent: Tangential–Kronecker 2-Bit Clipping and Geometric Bounds Beyond Value-Brake Diagnostics**

Structure (clean, tight, high signal-to-noise):
1. **Abstract** — Crisp summary of the exact operator identity unifying our previous two papers, the radial-vs-tangential cancellation law, the negative results on input-only covariance and per-block MSE, the live `Qwen2.5-1.5B` Base/Instruct `TANG_KRON` breakthrough (`0.116443` / `0.118210` held-out KL; exact FP32 arithmetic `140/142` and `141/142` at 2 bits with zero custom loader), and architectural transfer to `modded-nanogpt`.
2. **Introduction** — Why Paper 1 (spectral Tikhonov resolvent filtering) and Paper 2 (final-layer RMSNorm + softmax Fisher + 2-bit `L27 W_down` clipping) turn out to be two slices of one exact operator, and why naive explanations (per-block MSE, diagonal input covariance, or blanket "spherical geometry") break under exact testing.
3. **Exact Operator Unification and Cancellation Laws** — Present the verified rational identities (`345` exact zero-float checks):
   - Theorem 1: Final RMSNorm Jacobian as a rank-1 Woodbury–Tikhonov resolvent; $\varepsilon \to 0$ radial projection limit and $(\varepsilon/\rho^2)^2$ KL suppression.
   - Theorem 2: Softmax Fisher congruence & Hellinger $4\times$ isometry (curvature $1/4$, Sylvester inertia $(V-1, 0, 1)$) — why Hellinger curvature does NOT cancel when radial projection does.
   - Proposition 3: Exact $2^{-2b}$ bit-exchange criterion ($S_1 > 4 S_2$, $17/8$ barrier) recovering all six empirical Gate/Value bit-allocation orderings from Paper 2 ($S_G < S_V < 4 S_G$).
   - Proposition 4 (Two Exact Obstructions): (a) Diagonal-$\Sigma_a$ proxy strictly reverses true Kronecker risk ranking; (b) Per-block Frobenius MSE drop fails to explain the $4.87\times / 5.07\times$ KL collapse, and the perplexity/KL inversion follows the exact $\Delta\mathrm{NLL}$ identity rather than a better output distribution.
4. **Live Empirical Validation on Qwen2.5-1.5B (Base and Instruct)** — Exact experimental design (zero evaluation leakage, calibration vs held-out prose + 142-item arithmetic suite, CPU FP32/FP64 exact):
   - Experiment 1: Matched-$\ell_2$ radial vs tangential residual perturbations (`9.22e-15` Base, `-1.85e-14` Instruct — machine zero vs `0.1` kill gate).
   - Experiment 2: Tangential dominance of real 2-bit `L27 W_down` error (`0.0025` / `0.0022` radial fraction) and KL($c$) tracking tangential Fisher–RMSNorm risk (`0.617648` / `0.636181` at RTN).
   - Experiment 3: Coupled Tangential–Kronecker clipping (`TANG_KRON`) vs `RAW`, `ACT_DIAG`, `KRON_SIGMA` (input-only degrades!), and 3 `SHUFFLED_SIGMA` matched nulls — full exact table showing `-5.58%` / `-5.71%` KL reduction over `ACT_DIAG` (`5.30×`/`5.38×` over RTN) and exact FP32 arithmetic recovery (`140/142`, `141/142`) at 2 bits with zero custom loader.
5. **Architectural Transfer to Training Speedruns and Scope Boundaries** — Map the exact operator boundary onto `modded-nanogpt` (`4ea6b93`), Prime Intellect (`153` runs / `18` models), and Epoch AI (`67.7×`):
   - Exact matches: value-residual paths preserve the affine-numerator / quadratic-RMSNorm-denominator interval-winner theorem; squared-ReLU (`ReLU²`) has PSD Jacobian diagonal eliminating the SwiGLU gate-switch mechanism.
   - Honest obstructions & non-claims: ANVIL filters gradient Gram (not Fisher curvature); degree-6 polynomials cannot equal a Tikhonov resolvent beyond 7 spectral points; softcap/MUDD gates break frozen-gate linearity; current live `TANG_KRON` validation is single-tensor (`L27 W_down`) CPU exact FP32/FP64 with no GPU throughput or packed-memory claims yet.
6. **Conclusion & Next Experiments** — Tight wrap-up with falsifiable next checks (multi-layer coupled clipping, third model family exchange test, value-residual prefix hoisting).

## 4. Strict Hygiene Rules (Zero Violations Allowed!)
- **ZERO internal IDs** anywhere in `paper.md`, `paper.tex`, `references.bib`, `figures/*.svg`, `paper.pdf`: NO `W18`, `W19`, `LPI-*`, `SOP-*`, `CS-*`, `EXP-Q*`, `AUDIT-*`, `S1S2`, `BRIDGE1`, `TRAIN1`, `A5C`, `R4`, `B1..B7`, `Q1/Q2`, `T1..T4`, `Track S*`, `KG-*`, `#45xx`. Use clean mathematical labels (Theorem 1, Proposition 2, Experiment 1, Calibration/Held-out split, multi-flag deterministic verification).
- **ZERO host paths** (`[REDACTED_SECRET:unix_home_path]`, `[REDACTED_SECRET:macos_users_path]`, `shahid`) anywhere in paper sources, scripts, or PDF!
- **ZERO bare `assert` statements** in `generate_figures.py` or `build_pdf.py` (use explicit `if ...: raise RuntimeError(...)`).
- **DO NOT** write to `/tmp` — keep all intermediates inside `interp_paper3_tangential_kronecker/`.
- **DO NOT** touch git repos yet — this task only builds the complete Paper 3 bundle in `interp_paper3_tangential_kronecker/`.

## 5. Receipt Requirement
Write a compact receipt (`<=18 lines`) to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/RECEIPT_W19P3A_DRAFT.md`
Include: title, word count, page count, SHA-256 of `paper.pdf` and `cover.jpg`, 3-flag SVG determinism SHA-256, raw-TeX leak check (`0`), internal-ID/host-path leak check (`0`), and any subtle edge cases for Astra 6.3's proofread pass.
