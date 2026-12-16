# Task: Weave Wave-1 Exact-Operator Breakthroughs & Post-NeurIPS 2026 Citations into Local `sleep_paper` Draft (Unpublished)

You are updating the local manuscript draft in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/siliquant-v33-sleep-fwht` on its existing branch **`feat/exact-operator-braid-weave`**.

## Hard Constraints (Zero Exceptions)
1. **DO NOT PUBLISH TO ALPHAXIV!** Leave **`ALPHAXIV_PUBLISHED=NO`**. Do NOT call any AlphaXiv publish/upload tools or scripts, and do NOT force-push or push to `main`. Commit cleanly on local branch `feat/exact-operator-braid-weave` ONLY (or verify whether `origin` already tracks it; do NOT push to `main`!).
2. **Strict `apros` Voice & Hygiene Gate:** Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` before editing any manuscript prose. Author commit as `Ahraz Arifuddin <shahid@askaconsult.com>`. Zero internal IDs (`M2ML-*`, `LPI-*`, `SOP-*`, `Track S*`, `EXP-*`, `CS-*`, `K-*`, `AUDIT-*`, `Braid 1/2/3`, `#45xx`, `PR #96`), zero host paths (`[REDACTED_SECRET:unix_home_path]`), zero secrets, zero AI/model/vendor names, zero `Co-Authored-By` trailers in `.tex`, `.bib`, comments, or PDF metadata!
3. **Typography & PDF Defect Prevention:** The PI explicitly flagged prior AlphaXiv PDFs for narrow/compressed margins and long titles/headings bleeding off the right margin (`Overfull \hbox`). Maintain the clean A4 `163 mm` single-column layout already established in `sleep_paper/PAPER_DRAFT.tex` and guarantee:
   - **`0` total / `0` severe overfull `\hbox`** in the LaTeX `.log` (fix every single overfull `\hbox`, including titles, equations, inline math, tables, and bibliography URLs!).
   - **`0` unresolved citations or undefined references** (`??` count = `0`).
   - Clean, balanced page fill with zero orphan/widow layout breaks.
4. **Resource Caps:** CPU-only (`< 150 MiB` RAM), `GPU_RUNS=0`, `LAKE_BUILDS=0`, `SPEND_USD=0`, `THIRD_PARTY_PRS=0`.

## Local Primary Sources to Read First (Verbatim Truth — Never Invent Numbers or Citations!)
- Existing manuscript & build files in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/siliquant-v33-sleep-fwht/sleep_paper/` (inspect `git status`, `git log -n 3`, `PAPER_DRAFT.tex`, `.bib`, build scripts).
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/m2ml_braid_sleep_paper_receipt.txt`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/m2ml09_looped_quant_receipt.txt`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/m2ml11_neurips26_audits_receipt.txt`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/tangential_phys_wilkinson_receipt.txt`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/neurips26_portal_sweep/NEURIPS26_CONVERGENCE_REPORT.md`

## Exact Scientific Content to Weave Cleanly into `PAPER_DRAFT.tex` & `.bib`
Keep all already-verified theorems, numbers, and tables intact, and integrate these four new verified results with honest `N0`/`N1` scope & failure-mode accounting (matching the paper's existing exact-operator voice):

1. **Weight-Tied Looped-LM Coherent Quantization Resonance & Jordan Destabilization:**
   - Coherent weight-tied error amplification vs fresh untied quantization (`FP4` `6.64x`, `INT3` `10.43x`; fresh beats tied `480/480` linear & `2,817/2,880` gated trials).
   - Non-normal Jordan-block destabilization threshold $c = \delta^2 / K$, cubic neutral growth $K^2 \binom{T}{3}$, exact shear trichotomy, Walsh $H = I - mm^\top/2$ error negation, and exact damped contraction criterion $\|(1-\eta)I + \alpha W\|_2 + |\alpha|\varepsilon \le q < 1$.
2. **Exact-Operator Audits of Concurrent Post-NeurIPS 2026 Methods:**
   - **Loop-Dropout Second-Moment Boundary:** Exact second-moment radius $\rho_2 = \max_z (1 + 2\operatorname{Re} z + |z|^2/(1-p))$, strict decay iff $p < p_{\max} = 1 - \max_z |z|^2 / (-2\operatorname{Re} z)$ (e.g., $z = -3/2$ diverges at $p = 1/4$ despite contractive mean $-1/2$), and sharp damped clamp $s^* = \min(1/(1-p), (2-\eta/2)/(2-\eta))$ (`0/540` unstable vs `540/540` outside bracket).
   - **Rotated Low-Bit Quantization PSD Cliff (OSCAR / Flash-Hadamard):** Exact $2\times 2$ rotated non-PD iff $R(B)^2 \ge R(A)R(D)$ (`INT2` negative above $\tan\delta = 15 - \sqrt{209}$); eigenbasis quantization preserves PSD `60/60` yet strict PD only `1/60` (`INT2`) / `33/60` (`FP4`) vs Haar `40/39`; un-dithered `FWHT` hits coherence $H = d > \text{Haar}$ almost surely.
   - **Spectral / Mixed-Precision Bit Allocation Rounding Gaps (SpectralQuant):** Sharp feasible nearest/DP $\le 2^g$, greedy/DP $< 4^g$; ranked nearest overflows `198/960`, greedy loses `390/960` (worst `7.064x`), exact DP overflows `0/1,920`.
3. **Cross-Domain Inverse-Distortion Envelope (Isotropic Shift vs Principal-Axis Factored Storage):**
   - From our exact matrix-conditioning bridge across power-grid / orbital covariance ellipsoids and Hessian preconditioning: exact quadratic-form ratio bound $d^2 \text{ ratio} \in [1/(1 + E(C,B)),\, 1 + E(B,C)]$ with $E^2 = \operatorname{tr}((C^{-1}B - I)^2)$.
   - Highlight the honest structural tradeoff directly relevant to `PC-WSC` ($H_a = H + aI$): isotropic diagonal shift eliminates `100%` of Cholesky/non-PD failures (`0/480`), yet on extreme aspect-ratio ellipsoids incurs up to `3.75x–16.94x` max radial inverse distortion, whereas principal-axis factored storage achieves `0.02644 / 1.61e-7 / 1.99e-16` (`FP16/FP32/FP64`). Explain cleanly why diagonal ridge repair is optimal for single-pass quantized Hessian inversion (`PC-WSC`) while factored storage dominates when preserving exact Mahalanobis geometry under severe anisotropy.
4. **Verified Post-NeurIPS 2026 Bibliography:**
   - Add properly verified citations (ONLY authors, titles, venues/years/URLs verified from `NEURIPS26_CONVERGENCE_REPORT.md` or local repo files — NEVER fabricate or guess author names, page numbers, or arXiv IDs! If a work is a public repository/preprint, cite it accurately as a public repository/preprint with verified metadata).

## Compilation, Audit & Receipt
1. Recompile `sleep_paper/PAPER_DRAFT.pdf` cleanly (full BibTeX + multi-pass `pdflatex` / `latexmk`).
2. Inspect the `.log` file and confirm:
   - `OVERFULL_HBOX_TOTAL=0` and `OVERFULL_HBOX_SEVERE=0`
   - `UNRESOLVED_CITATIONS=0` and `UNDEFINED_REFS=0`
3. Extract text via `pdftotext` + `pdfinfo` to a temporary file in `/tmp` (deleted after scan) and run `$HOME/.local/bin/aletheia audit-check` with `--safety-scan` on `sleep_paper/` AND verify `0` findings, `0` internal IDs, `0` host paths, `0` AI vendor names across `.tex`, `.bib`, and extracted PDF text/metadata.
4. Commit cleanly on local branch `feat/exact-operator-braid-weave` (`Ahraz Arifuddin <shahid@askaconsult.com>`). Keep working tree clean and **`ALPHAXIV_PUBLISHED=NO`**.
5. Write a concise `<=25` line receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sleep_paper_wave2_weave_receipt.txt` with `BRANCH`, `COMMIT_SHA`, `PAGES`, `CITATIONS`, `OVERFULL_HBOX_TOTAL`, `OVERFULL_HBOX_SEVERE`, `UNRESOLVED_CITATIONS`, `SAFETY_SCAN=PASS (0 findings)`, `ALPHAXIV_PUBLISHED=NO`, `SPEND_USD=0`, `GPU_RUNS=0`, `LAKE_BUILDS=0`.
