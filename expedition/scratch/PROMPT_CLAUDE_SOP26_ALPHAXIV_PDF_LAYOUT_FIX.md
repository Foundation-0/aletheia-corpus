You are a LaTeX typography, PDF layout forensics, and software engineering specialist executing a systemic root-cause fix (`SOP-26`) on two pure-mathematics AlphaXiv papers that suffer from compressed narrow-column page layout and right-margin character bleed.

# Pure-Math Scope
ONLY touch the two pure-mathematics number-theory papers below, the shared `math0` paper template if affected, and our permanent `scripts/pdf_layout_audit.py` gate.

# Target Papers
1. **Paper A (Flagship All-r Fuss–Catalan Quasimodular Tower):**
   - Source: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/alphaxiv_allr_fcq_weierstrass/paper.tex`
   - Current PDF: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/alphaxiv_allr_fcq_weierstrass/paper.pdf`
   - Live URL: `https://www.alphaxiv.org/pdf/2612.all-r-fuss-catalan-quasimodular-weierstrass-p2`
2. **Paper B (Binomial Supercongruences mod p^{3r} Classification):**
   - Source: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/track1a_aty_bala/alphaxiv_paper/paper.tex`
   - Current PDF: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/track1a_aty_bala/alphaxiv_paper/paper.pdf`
   - Live URL: `https://www.alphaxiv.org/pdf/2612.binomial-supercongruences-mod-p3r-classification`
3. **Also inspect shared template (read-only audit + report if vulnerable):**
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/repos/math0/templates/paper.tex` (if present)

# Step 1: Forensic Diagnosis of BEFORE State (Exact Measurements)
Before editing a single line:
- Inspect the existing `paper.pdf` and `.tex` compile logs for BOTH Paper A and Paper B:
  - Record page size (`pdfinfo`), exact text bounding-box min-x / max-x / span-fraction per page (`pdftotext -bbox` or `gs -sDEVICE=bbox` or `pdfplumber`/`pypdf`), EVERY `Overfull \hbox` warning in the LaTeX `.log` (exact line numbers, overflow pt sizes, and offending strings — especially running headers, long `\title`, `\section`/`\subsection`/`\begin{theorem}[...]`, long `\texttt{...}`, tables, and display/inline equations!).
  - Confirm why BOTH papers look compressed (`\documentclass[11pt]{amsart}` hardcodes `\textwidth=360pt` = `5.0 in` = `58.8%` width / `1.75 in` side margins!) AND why Paper B bleeds characters off the right edge (check both the unshortened `\title{...}` running header on even pages AND every long section/theorem title, equation, or table!).

# Step 2: Build Permanent Automated PDF Layout & Overflow Gate (`scripts/pdf_layout_audit.py`)
Create `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/pdf_layout_audit.py` (clean standalone Python, ZERO bare `assert`s, passes `3x -I`: `python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`):
- CLI: `python3 -I -B scripts/pdf_layout_audit.py <pdf_path> [--tex <tex_path>] [--log <log_path>] [--min-span-ratio 0.68] [--min-margin-pt 36.0] [--max-overfull-pt 1.0] [--render-dir <dir>] [--json]`
- Hard checks (exit code `0` ONLY if ALL pass; exit non-zero on ANY failure):
  1. **Page Geometry & Span Check (via `pdftotext -bbox` or `gs -sDEVICE=bbox` / `pdfinfo`):**
     - Measures actual content `x_min`, `x_max`, `y_min`, `y_max` on EVERY page against physical MediaBox `[0, W] x [0, H]`.
     - **Right/Left Edge Bleed Gate (FAIL-CLOSED):** FAILS if ANY word/glyph/box on ANY page has `x_max > W - min_margin_pt` (default `36pt = 0.5in`, and critically catches ANY character bleeding near/past `W`!) or `x_min < min_margin_pt`!
     - **Compressed Narrow-Column Gate (FAIL-CLOSED):** Computes median body-page horizontal fill ratio `(max_x - min_x) / W` across pages with >= 10 lines; FAILS if `< min_span_ratio` (default `0.68`, which immediately catches bare `amsart`'s `0.588` compressed layout!).
  2. **LaTeX `.log` Overfull Box Gate (FAIL-CLOSED if `--log` given):** Parses all `Overfull \hbox (X.XXpt too wide)` warnings; FAILS if max overflow `> max_overfull_pt` (default `1.0pt`).
  3. **Source `.tex` Guard (if `--tex` given):** Checks `amsart` without `geometry`, checks `\title{...}` > 55 chars lacking `\title[...]` short running head, and checks for missing `microtype`/`xurl`.
  4. **Optional PNG Page Render (`--render-dir`):** Renders every page via `pdftoppm -png -r 150` so visual inspection is one command away.
- Run `pdf_layout_audit.py` on the BEFORE PDFs of Paper A and Paper B and verify it **FAILS** and catches BOTH exact defects (proving the gate is genuinely sensitive, not vacuous!).

# Step 3: Apply Option A (Publication-Grade Full-Width `amsart` + `geometry` + Safe Wrapping) to BOTH Papers
Save timestamped backups (`paper.tex.v1_bak`, `paper.pdf.v1_bak`) in each paper directory, then upgrade BOTH `paper.tex` files while keeping **100% of mathematical content, theorem numbers, formulas, tables, references, and prose IDENTICAL**:
- Keep `\documentclass[11pt]{amsart}` (classic mathematics journal aesthetics) AND add:
  - `\usepackage[letterpaper,margin=1in,headheight=14pt]{geometry}` (expands `\textwidth` cleanly from `5.0 in` (`58.8%`) to `6.5 in` (`76.5%`), giving crisp `1.0 in` margins all around so content spans the page cleanly without looking cramped or edge-to-edge!).
  - `\usepackage[T1]{fontenc}`, `\usepackage{lmodern}`, `\usepackage{microtype}`, `\usepackage{xurl}`.
  - Clean concise short running titles `\title[...]` (strictly `<= 52` chars so even-page `amsart` headers NEVER overflow!):
    - Paper A: `\title[All-$r$ Fuss--Catalan Quasimodular Tower]{...}`
    - Paper B: `\title[Binomial Supercongruences Modulo $p^{3r}$]{...}`
  - Fix EVERY single `Overfull \hbox` in BOTH papers (long `\section`/`\subsection`/`\begin{theorem}[...]`, long `\texttt{...}`, wide `tabular` tables using `\resizebox` or `tabularx` or proper column breaks, and long display/inline equations using `align`/`multline`/`\allowbreak`).
  - Preserve clean PDF metadata (`\hypersetup{pdfauthor={Ahraz Arifuddin},pdfcreator={},pdfproducer={}}`, zero AI/vendor strings or `[REDACTED_SECRET:unix_home_path]` paths!).
  - Compile cleanly (2 passes of `pdflatex` or `xelatex` — whichever the directory already uses cleanly — verify cross-refs resolved, 0 `Overfull \hbox`, 0 undefined citations/refs!).
  - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/pdf_layout_audit.py` on BOTH rebuilt PDFs and confirm **100% PASS** (`0` Overfull `\hbox > 1.0pt`, fill ratio `>= 0.72`, `0` edge bleeds, `min_right_margin >= 55pt`).
  - Render ALL pages of BOTH rebuilt PDFs to PNGs under `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/pdf_layout_audit_renders/{paper_a,paper_b}/` using `pdftoppm -png -r 150`.
  - **VISUALLY INSPECT THE RENDERED PNGs** (use `read_file` on key rendered PNG pages — page 1, page 2 [even running header!], any page with long titles/tables/equations, and last page of BOTH papers!) to confirm with your own eyes that:
    - Content spans the full page width with clean balanced `1 in` margins,
    - ZERO characters bleed off the right margin anywhere,
    - Running headers fit cleanly with generous breathing room,
    - Tables, theorem boxes, and display math look crisp and journal-ready.

# Step 4: Write Compact Report & Receipt
- Write a concise diagnostic + before/after report to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/pdf_layout_audit_renders/SOP26_PDF_LAYOUT_REPORT.md` (include BEFORE vs AFTER metrics for Paper A & Paper B, every offending line fixed, template audit result, and `3x -I` parity SHA of `scripts/pdf_layout_audit.py`).
- Write a compact `<=20L` receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sop26_alphaxiv_pdf_fix_receipt.txt` with:
  - `STATUS`, `ROOT_CAUSE`, `GATE_SCRIPT`, `GATE_3XI_PARITY`, `BEFORE_A_VERDICT`, `BEFORE_B_VERDICT`, `AFTER_A_SPAN_RATIO`, `AFTER_A_MAX_OVERFULL_PT`, `AFTER_A_MIN_RIGHT_MARGIN_PT`, `AFTER_A_PAGES`, `AFTER_B_SPAN_RATIO`, `AFTER_B_MAX_OVERFULL_PT`, `AFTER_B_MIN_RIGHT_MARGIN_PT`, `AFTER_B_PAGES`, `VISUAL_PNG_CHECK`, `TEMPLATE_AUDIT`, `PAPER_A_PDF`, `PAPER_B_PDF`.
