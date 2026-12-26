# W18-P3 — Stage 3 Finish, `apros` Polish, Vector Figures & Publication PDF (`vibe/mistral-5-0-flash`)

## Role & Mandate
You are executing **Stage 3 (`vibe/mistral-5-0-flash` + `apros`)** of our new headline interpretability research paper for **AlphaXiv** and **`Moissanite-Labs/interp`**.

Stage 1 (`mistral-5-0-nano`) wrote the initial draft (`paper.tex`, `references.bib`, `paper.md`).
Stage 2 (`codex/gpt-6.3-astra`) produced a thorough `92.8 KB` mathematical, empirical, and citation referee report:
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/interp_headline_paper/REVIEW_W18P2_ASTRA63.md` (`6 CRITICAL`, `8 MAJOR`, `3 MINOR`, complete drop-in tables, exact proofs, verified BibTeX additions, 4-figure spec, and §8 restructuring plan).

Your job is to **close EVERY SINGLE ONE of Astra's 17 findings (`C1–C6`, `M1–M8`, `N1–N3`)**, polish the entire manuscript in **Raz's authentic `apros` voice**, generate the **4 deterministic vector figures** directly from the archived JSON files, and compile a **publication-grade, visually verified `paper.pdf`** ready for Stage 4 (`deepseek-v4.1-flash` light proofread without changing writing style), AlphaXiv upload, and the `Moissanite-Labs/interp` GitHub Pages rebuild!

## Step 1 — Mandatory `apros` Skill Load (`SOP-24`)
BEFORE drafting or editing prose, read ALL files under `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/` (specifically `SKILL.md` and any reference examples in `references/`).
Apply `apros` faithfully to research-paper register:
- Preserve Raz's movement of thought, causal density, exact technical honesty, and calibrated uncertainty.
- Cut stock academic intros ("In recent years...", "Large language models have revolutionized..."), empty filler, hype adjectives, and robotic LLM cadence.
- Never alter verified numbers, exact theorem hypotheses, or honest scope limits for stylistic flair.

## Step 2 — Mandatory 100% Integration of `REVIEW_W18P2_ASTRA63.md` (`C1–C6`, `M1–M8`, `N1–N3`)
Read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/interp_headline_paper/REVIEW_W18P2_ASTRA63.md` completely (`§§1–8`) and integrate **every single fix** into BOTH:
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/interp_headline_paper/paper.tex`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/interp_headline_paper/paper.md`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/interp_headline_paper/references.bib`

Double-check these non-negotiable acceptance criteria:
1. **`C1`:** Both checkpoints correctly identified as **`Qwen2.5-1.5B`** (Base `B` and Instruct `I`); complete drop-in `B + I` `3× R4` tables integrated; **ZERO** `[PENDING_W18A5C_REPLICATION]` or `PENDING` markers remaining anywhere!
2. **`C2`:** Exact intervention positions, XOR denominator, random counts, and Q direction labels per §3 with separate counts per model/direction and explicit denominators.
3. **`C3`:** Replace Theorem 1 with Astra §5.1 (convexity of winner regions, tie-priority specification, separating endpoint deductions from actual replay, no strict logit gaps inferred from IDs).
4. **`C4`:** Replace bit-allocation argument with Astra §5.2 (**Proposition 1: Bit-allocation convexity barrier**, conditional `17/8` and `>4` threshold — **ZERO** cross-metric prose-KL vs arithmetic-accuracy threshold test!).
5. **`C5`:** Integrate Astra §§4 & 5.3 (**Proposition 2: Final-layer logit metric and gain-weighted Gram surrogate** — explicitly including final RMSNorm, softmax Fisher matrix, implemented Gram proxy vs KL, and explicitly ruling out an exact temperature-only explanation for `3-bit ACT_EGAMMA_CAL` below-FP32 PPL!).
6. **`C6`:** Zero causal overclaims (no unique knee, no universal division of labor, no claimed mechanism inside ChainSearch, no implied quantization gain from freezing); foreground the paper's sharp headline finding: **the gap between an effective live activation intervention and an unsuccessful equal-bit precision prescription**, plus the two failed naive steering stories!
7. **`M1–M8` & `N1–N3`:**
   - All exact definitions (`M1`, `M2`, `M3`, `M4`), exact scope boundaries (`M7`), shortened crisp headline title & verified byline `Ahraz Arifuddin` (`Moissanite Labs`) & synchronized date (`N1`), zero-based layer numbering `L0–L27` & consistent rounding (`N2`), clean section/theorem/citation cross-references (`N3`).
   - Apply ALL metadata corrections, `6` verified additions (including `lxe/qfnx` framed honestly as engineering precedent for late `down_proj` precision!), and `2` replacements from §6 (`M6`), keeping clean `Moissanite-Labs/interp` and `Moissanite-Labs/quant` repo links (ZERO stale `transverse-interp` or `siliquant` names except an optional 1-line parenthetical if strictly needed for git history).
   - **Hygiene (`0` tolerance):** ZERO internal tracking IDs (`W#-X`, `LPI-*`, `SOP-*`, `CS-*`, `EXP-Q*`, `KG-*`, `AUDIT-*`), ZERO `/home/` paths, ZERO AI/model/CLI mentions in the paper text (AI disclosure belongs ONLY in AlphaXiv submission metadata!).

## Step 3 — Generate All 4 Deterministic Vector Figures (`M5` / Astra §7)
Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/interp_headline_paper/generate_figures.py` (**pure Python stdlib**, ZERO bare `assert`s, zero matplotlib dependency needed — emits ultra-crisp, publication-grade vector SVGs with clean editorial color palette, clear axes, gridlines, legends, and legible typography!):
- Read ONLY the verified archived JSON data files referenced in Astra §7.
- Generate `figures/fig_01.svg`, `figures/fig_02.svg`, `figures/fig_03.svg`, `figures/fig_04.svg` matching every constraint in Astra `M5` & §7 (NO unmeasured clipping losses, NO interpolated switching times, NO fabricated error bars!).
- Verify **`3× R4` byte-identical SHA-256** of `generate_figures.py` outputs under `-I -B`, `-I -O -B`, and `-I -B -W error`!
- Reference all 4 figures cleanly in BOTH `paper.tex` (`\begin{figure}...\end{figure}`) and `paper.md`.

## Step 4 — Compile & Visually Verify Publication-Grade `paper.pdf` + `cover.jpg`
`pdflatex` is not installed on this host, while **`chromium` (`155.0`)**, **`playwright`**, **`pandoc`**, and **`pymupdf` (`fitz` in `$HOME/.venvs/aletheia-gpu/bin/python3`)** ARE installed!
Build a clean, deterministic script `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/interp_headline_paper/build_pdf.py` (`0` bare `assert`s):
1. Generate a self-contained publication-grade academic print HTML (`paper_print.html`) from the finalized paper text, tables, theorem/proposition/proof environments, all 4 embedded vector SVGs (`figures/fig_01..04.svg`), numbered references, and KaTeX math (`https://cdn.jsdelivr.net/npm/katex@0.16.22/dist/katex.min.css` & `katex.min.js` + `auto-render` — verify network fetch succeeds, or inline cleanly so rendering is 100% deterministic!).
2. Style `paper_print.html` to look indistinguishable from a top-venue LaTeX/JMLR/NeurIPS typeset PDF:
   - US Letter (`8.5in × 11in`), crisp `0.9in` margins, classic academic serif typography (`Georgia`/`DejaVu Serif`/`Liberation Serif`), crisp `booktabs`-style horizontal-rule tables, clean numbered Theorem/Proposition/Proof boxes with `□` QED symbol, clean figure captions, proper `break-inside: avoid` on figures/tables/proofs, page numbers in footer (`@page`).
3. Render **`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/interp_headline_paper/paper.pdf`** via `playwright` (Chromium headless, `wait_until="networkidle"`, wait for KaTeX render completion, `print_background=True`, `prefer_css_page_size=True`).
4. **Mandatory PDF Quality Audit via `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B` + `pymupdf` (`fitz`) + `pdfinfo`:**
   - Extract text from EVERY page of `paper.pdf` and assert (via explicit `if ... raise`, ZERO bare `assert`s!) that:
     - `0` KaTeX error elements or raw unrendered LaTeX commands (`\frac`, `\begin{`, `\cite{`, `$$`, `PENDING`) appear in extracted PDF text!
     - `0` internal tracking IDs (`W18-`, `LPI-`, `SOP-`, `CS-`, `EXP-Q`, `KG-`) and `0` `/home/` paths appear!
     - Every table and all 4 figures are present and non-empty!
     - Clean page count (reasonable ~10–18 pages, no orphan single-line trailing page).
   - Render page 1 to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/interp_headline_paper/cover.jpg` (`720px` wide) and inspect page text/bounding boxes for any clipped or overflowing elements, fixing any layout flaws immediately before finishing!

## Outputs Required
1. Updated, finalized `paper.tex`, `references.bib`, `paper.md` in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/interp_headline_paper/`
2. `generate_figures.py` + `figures/fig_01.svg` .. `fig_04.svg` (`3× R4` verified!)
3. `build_pdf.py` + `paper_print.html` + **`paper.pdf`** + `cover.jpg` (audited with `pymupdf` + `pdfinfo`!)
4. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/interp_headline_paper/STAGE3_INTEGRATION_MATRIX.md` — concise table proving every single Astra ID (`C1–C6`, `M1–M8`, `N1–N3`) is closed with exact line/section pointers.
5. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/RECEIPT_W18P3_FLASH_FINAL.md` — strictly **`<= 18 lines`**: finalized title, word counts (`tex`/`md`), `17/17` Astra items closed, `apros` checklist verified, `4/4` figures `3× R4` SHAs, `paper.pdf` page count + byte size + SHA-256 + `pymupdf` text/math audit (`0` raw LaTeX, `0` internal IDs, `0` `/home/` paths), and readiness for Stage 4 (`deepseek-v4.1-flash` style-preserving proofread).
