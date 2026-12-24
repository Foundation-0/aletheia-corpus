# Task: W19-V2A — Fold Post-Paper-2 Discoveries into Unified Paper 2 v2 (ZERO Em Dashes, Local Staging ONLY — Do NOT Publish!)

Raz rejected Paper 2 v1 because it went out publicly containing em dashes (`—`), violating the `apros` voice gate. He directed us to:
1. **Fold all new post-Paper-2 breakthroughs directly into Paper 2 as Version 2 (v2)** (NOT a separate Paper 3).
2. **Eliminate EVERY em dash (`—`, `---`, `\textemdash`, `&mdash;`) and every spaced en-dash / double-hyphen substitute** across the entire paper (prose, abstract, title, captions, tables, footnotes, TeX, Markdown, and rendered PDF), while genuinely matching Raz's voice from the hardened `apros` skill.
3. **Stage STRICTLY LOCALLY** in a clean new folder `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/interp_headline_paper_v2/` (do NOT touch `interp_headline_paper/` v1, do NOT push to AlphaXiv, do NOT push to git — Raz will review the final v2 draft and PDF BEFORE anything goes public!).

## 0. Mandatory First Reads
1. Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` (NOTE the new **Hard punctuation and pre-publish gates** section — ZERO em dashes anywhere!) and `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/references/source-examples.md`.
2. Read Paper 2 v1 sources in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/interp_headline_paper/`:
   - `paper.md`
   - `paper.tex`
   - `references.bib`
   - `generate_figures.py`
   - `build_pdf.py`
   (Copy `vendor/` KaTeX assets cleanly into `interp_headline_paper_v2/vendor/` so PDF compilation is 100% self-contained.)
3. Read ALL newly verified post-Paper-2 primary evidence files directly (zero guessing, zero hallucinated numbers!):
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/REPORT_W18BRIDGE1_HOLOSPHERIC_MATH_ML.md`
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/scripts/verify_w18bridge1_operators.py` (`345` zero-float rational checks)
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/RECEIPT_W18_S1S2_LIVE.md`
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/w18_s1s2_radial_kronecker_results.json`
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/SOP27_WHY_PEEL_W18BRIDGE1_RADIAL_KRONECKER.md`
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/RECEIPT_W18_TRAIN1_SPEEDRUN.md`
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/RECEIPT_W18_S1S2_QUANT_PR.md` (`Moissanite-Labs/quant#207`, commit `698cb122a840`)

## 1. What to Fold Into Paper 2 v2 (Seamless Unified Narrative, Not a Bolted-On Appendix!)
Keep ALL verified results, theorems, tables, figures (Figs 1–4), and citations of Paper 2 v1 intact (keeping its core identity and AlphaXiv lineage `2612.value-brake-bit-allocation-qwen25`), while seamlessly integrating the new findings as the **resolution of why the value-brake heuristic failed and what exact operator replaces it**:

1. **Exact Operator Unification (RMSNorm as a Tikhonov Resolvent & Cancellation Laws — `345` zero-float rational checks):**
   - Show that the final RMSNorm Jacobian $J_x = \rho^{-1}(I_d + xx^\top/(d\varepsilon))^{-1}$ is literally a rank-1 **Woodbury–Tikhonov / Sherman–Morrison resolvent**, directly unifying Paper 1 (*Sleep Consolidation as Spectral Filtering*, `2612.sleep-consolidation-woodbury-tikhonov-filtering`) with Paper 2's final-layer readout geometry!
   - Separate what cancels from what does not: in the $\varepsilon \to 0$ limit, $J_x \to \rho^{-1}\Pi_{S^{d-1}}$ suppresses radial perturbations by factor $\varepsilon/\rho^2$ in amplitude and $(\varepsilon/\rho^2)^2$ in KL; by contrast, the Softmax Fisher $F_p = \operatorname{diag}(u)(I_V - uu^\top)\operatorname{diag}(u)$ (Sylvester inertia $(V-1, 0, 1)$) pulls back via the Hellinger $4\times$ isometry to constant curvature $1/4$ and does NOT cancel.
   - Include the exact $2^{-2b}$ exchange criterion ($S_1 > 4 S_2$, $17/8$ barrier) predicting all six empirical Gate/Value bit-allocation orderings ($S_G < S_V < 4 S_G$).
   - State the two exact negative obstructions explicitly: (a) replacing input covariance $\Sigma_a$ with its diagonal strictly reverses true Kronecker risk ranking; (b) per-block Frobenius MSE drop fails to explain the $4.87\times / 5.07\times$ KL collapse (and the PPL-vs-KL inversion follows the exact $\Delta\mathrm{NLL}$ identity).
2. **Live `Qwen2.5-1.5B` (Base & Instruct) Validation of Coupled Tangential–Kronecker Clipping (`TANG_KRON`, `Moissanite-Labs/quant#207`):**
   - **Radial annihilation test:** Matched-$\ell_2$ radial vs tangential pre-RMSNorm perturbations give median $\mathrm{KL}_{\text{radial}}/\mathrm{KL}_{\text{tangential}} = 9.22 \times 10^{-15}$ (Base) and $-1.85 \times 10^{-14}$ (Instruct) — float64 machine zero (predicted $(\varepsilon/\rho^2)^2 \approx 3.01 \times 10^{-16}$, clearing the $0.1$ falsification gate by $>12$ orders of magnitude).
   - **Tangential error dominance:** Actual 2-bit `L27 W_down` quantization error has radial energy fraction only `0.0025` (Base) and `0.0022` (Instruct) at RTN (`0.617648` / `0.636181`), and `KL(c)` tracks tangential Fisher–RMSNorm risk on both models.
   - **Coupled `TANG_KRON` breakthrough (zero eval leakage, zero custom loader):** Full table on 2-bit `L27 W_down` (`c in [0.35, 1.00]`):
     - `RAW` (`FROB_MSE`): `0.126903` (B) / `0.139366` (I), arith `135` / `139` of `142`
     - `ACT_DIAG` (best prior baseline from v1): `0.123329` (B) / `0.125367` (I), arith `138` / `140`
     - `KRON_SIGMA` (input covariance alone, without tangential output Fisher): `0.128243` (B) / `0.130359` (I) — **worse than `ACT_DIAG`**, proving empirically that input covariance without output geometry hurts!
     - **`TANG_KRON` (coupled $\Sigma_a \otimes F_{\text{tang}}$):** **`0.116443` (B, `-5.58%` vs `ACT_DIAG`, `5.30×` vs RTN)** and **`0.118210` (I, `-5.71%` vs `ACT_DIAG`, `5.38×` vs RTN)**, beating ALL THREE `SHUFFLED_SIGMA` matched nulls (`B: 0.122603, 0.148661, 0.122522`; `I: 0.136302, 0.148863, 0.132601`) AND recovering **exact FP32 arithmetic (`140/142` Base, `141/142` Instruct)** at 2 bits with zero custom loader!
3. **Architectural Transfer & Scope Limits (`Moissanite-Labs/train#6`, `modded-nanogpt` `4ea6b93`, Prime Intellect `153` runs / `18` models, Epoch AI `67.7×`):**
   - Value-residual paths share the affine-numerator / quadratic-RMSNorm-denominator structure of Theorem 1, preserving exact interval winner sets under fixed readout (`4` exact rational checks).
   - Squared-ReLU (`ReLU²`) has PSD Jacobian diagonal, removing the SwiGLU gate-switch sign-flip source.
   - Honest non-claims & obstructions: ANVIL filters gradient Gram (not activation/Fisher curvature); degree-6 polynomials cannot match a Tikhonov resolvent beyond 7 spectral points; softcap/MUDD gates break frozen-gate linearity; current `TANG_KRON` evaluation is single-tensor (`L27 W_down`) CPU exact FP32/FP64 with no GPU throughput or packed-memory claims yet.
4. **Update Abstract, Introduction, Conclusion, and Bibliography (`references.bib`):**
   - Cite Paper 1 (`2612.sleep-consolidation-woodbury-tikhonov-filtering`), `Moissanite-Labs/quant#205` & `Moissanite-Labs/quant#207`, `Moissanite-Labs/train#6`, `kellerjordan/modded-nanogpt`, Prime Intellect, Epoch AI, Shazeer (SwiGLU), So et al. (Squared ReLU), Amari (Information Geometry), Sherman–Morrison / Woodbury — ONLY verified real citations!
   - Keep the existing Paper 2 title (`When a Value Brake Fails to Predict Bit Allocation in Qwen2.5`) or lightly refine subtitle ONLY if natural (keeping exact AlphaXiv continuity with `2612.value-brake-bit-allocation-qwen25` — best to keep the exact main title and note the expanded scope cleanly in the abstract and version note!).

## 2. Figures (`generate_figures.py`, Pure Stdlib, `3×` Multi-Flag Byte-Identical!)
Preserve Figs 1–4 from Paper 2 v1 (checking ALL SVG text labels in Figs 1–4 for em dashes and removing any!) and add **2 crisp new vector SVGs** (zero em dashes in titles/captions/labels!):
- `figures/fig_05_radial_vs_tangential.svg`: Matched-$\ell_2$ radial vs tangential KL ratio (`9.22e-15` B, `-1.85e-14` I vs theoretical `3.01e-16` and `0.1` kill gate) + 2-bit `L27 W_down` tangential vs radial error energy (`99.75%`/`99.78%` tangential).
- `figures/fig_06_tang_kron_benchmark.svg`: Held-out 2-bit `L27 W_down` KL and exact arithmetic (`140/142` B, `141/142` I) comparing `RTN`, `RAW`, `ACT_DIAG`, `KRON_SIGMA`, `SHUFFLED_SIGMA` (3 nulls), and `TANG_KRON`.

## 3. Strict `apros` Punctuation & Hygiene Rules (HARD FAIL IF VIOLATED!)
- **ZERO em dashes (`—`, `U+2014`, `&mdash;`, `---` in prose, `\textemdash`)** in `paper.md`, `paper.tex`, `references.bib`, `figures/*.svg`, `paper_print.html`, AND extracted text of `paper.pdf`! Replace every existing em dash from Paper 2 v1 cleanly with natural commas, parentheses, semicolons, colons, or split sentences in Raz's voice!
- **ZERO spaced en dashes (` – `)** and **ZERO spaced double hyphens (` -- `)** in prose!
- **ZERO stock AI clichés** (`delve into`, `serves as a testament`, `paves the way`, `underscores the importance`, `it is worth noting that`, etc.).
- **ZERO internal IDs** (`W18`, `W19`, `LPI-*`, `SOP-*`, `CS-*`, `EXP-Q*`, `AUDIT-*`, `S1S2`, `BRIDGE1`, `TRAIN1`, `A5C`, `B1..B7`, `Q1/Q2`, `T1..T4`, `R4`) and **ZERO `/home/` paths** anywhere!
- **ZERO bare `assert`s** in `generate_figures.py` or `build_pdf.py`.
- Compile `paper.pdf` (Chromium headless + vendored KaTeX) and `cover.jpg` (720px via PyMuPDF `fitz` under `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B`).
- Verify `0` raw LaTeX leaks in `paper.pdf`, `0` em dashes in `paper.md`, `paper.tex`, `figures/*.svg`, AND `paper.pdf` (if `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py` exists by the time you finish, run it directly on `paper.md`, `paper.tex`, `paper.pdf` and confirm `rc=0`!).

## 4. Receipt
Write a `<=18L` receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/RECEIPT_W19V2A_FOLD.md` with word count, page count, SHA-256 of `paper.pdf` & `cover.jpg`, 3-flag SVG determinism SHA-256 for all 6 figs, exact em-dash count (`0` in `.md`, `.tex`, `.svg`, `.pdf`), and raw-TeX/hygiene leak count (`0`).
