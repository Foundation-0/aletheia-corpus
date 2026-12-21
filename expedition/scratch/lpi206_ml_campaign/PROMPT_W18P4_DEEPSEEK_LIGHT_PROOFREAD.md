# W18-P4 — Stage 4 Final Light Proofread (ZERO Style Changes! — `deepseek-v4.1-flash`)

## Strict Mandate (CRITICAL — READ FIRST!)
Stage 3 (`mistral-5-0-flash` + **`apros`**) has finalized the author's prose voice across our new headline interpretability paper:
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/interp_headline_paper/paper.tex`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/interp_headline_paper/references.bib`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/interp_headline_paper/paper.md`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/interp_headline_paper/paper_print.html`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/interp_headline_paper/paper.pdf`

**DO NOT CHANGE THE WRITING STYLE, VOICE, RHYTHM, DICTION, OR STRUCTURE!** The author explicitly instructed: *"one final quick proofread (without changing writing style) by deepseek flash."*

## Allowed Edits ONLY (Surgical Micro-Fixes)
1. **Spelling & Grammar Typos:** Unambiguous typos, duplicated words ("the the"), missing closing parentheses/brackets, broken punctuation (preserve British/author spelling consistency — do NOT "Americanize" or "smooth" deliberate prose!).
2. **LaTeX / BibTeX / KaTeX Syntax & Cross-Reference Integrity:**
   - Every `\ref{...}` matches an existing `\label{...}`; every `\cite{...}` matches an existing key in `references.bib`; every `\begin{...}` matches `\end{...}`; balanced braces/dollar signs.
   - Zero raw LaTeX/KaTeX rendering artifacts in `paper.pdf` (check with `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B` + `fitz`).
3. **Number & Table Consistency:**
   - Spot-check that inline numbers in abstract/body match the exact table cells in `paper.tex`, `paper.md`, and `paper_print.html` (sync ONLY if an unambiguous copy/transcription mismatch exists, checking against `REVIEW_W18P2_ASTRA63.md` and `w18a5c_results_complete.json`!).
4. **Hygiene Gate (`0` Failures):**
   - Verify `0` internal tracking IDs (`W1[0-9]-`, `LPI-`, `SOP-`, `CS-`, `EXP-Q`, `KG-`, `AUDIT-`), `0` `PENDING` markers, `0` `/home/` paths, `0` stale `transverse-interp` or `siliquant` links (except any explicit historical note), and `0` AI/CLI/model self-mentions in the manuscript body.
5. **Re-Build `paper.pdf` ONLY If Edits Were Applied:**
   - If you applied any typo/syntax/consistency fix, mirror the exact micro-fix cleanly into `paper.tex`, `paper.md`, and `paper_print.html`, re-run `build_pdf.py` to regenerate `paper.pdf` and `cover.jpg`, and re-run the `fitz`/`pdfinfo` audit verifying `0` errors!
   - If zero errors are found, leave files untouched!

## Outputs Required
1. Any strictly surgical typo/syntax/number-consistency fixes applied cleanly (ZERO stylistic rewrites — record exact `diff` count of lines changed!).
2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/RECEIPT_W18P4_DEEPSEEK_PROOFREAD.md` — strictly **`<= 18 lines`**: exact count of edits made (`typos`, `syntax/refs`, `table-inline-sync`, `style_changes=0`), list of each micro-fix (or `CLEAN_PASS_0_EDITS`), final `paper.pdf` page count + byte size + SHA-256, `paper.tex`/`paper.md`/`references.bib` SHA-256s, hygiene gate `0/0/0`, and `READY_FOR_ALPHAXIV_AND_SITE_REBUILD`.
