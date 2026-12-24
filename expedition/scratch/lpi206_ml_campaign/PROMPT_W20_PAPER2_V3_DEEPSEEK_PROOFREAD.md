# W20-PAPER2-V3-DEEPSEEK-PROOFREAD: Final Proofread (Zero Style Changes) of Paper 2 v3

You are performing a fast, surgical final proofread of Paper 2 v3 staged at:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/interp_headline_paper_v3/`

## Rules (Strict)
1. **DO NOT rewrite or change the author's writing style or voice.** Only fix genuine typos, grammar slips, broken markdown/LaTeX syntax, punctuation glitches, mismatched cross-references/table numbers, or `TITLE_OPTIONS.md` / `ALPHAXIV_V3_META.json` mismatches against `paper.md`.
2. **ZERO em dashes (`—`, `---`, `\textemdash`, `&mdash;`)** anywhere. Preserve British spelling (`quantiser`, `minimising`, `normalisation`, `generalisation`, `behaviour`) consistently throughout.
3. **NEVER alter any verified experimental number, theorem, or Law-4 scope caveat.**
4. **DO NOT publish to AlphaXiv or push to GitHub.**

## Files to Check
- `interp_headline_paper_v3/paper.md`
- `interp_headline_paper_v3/ALPHAXIV_V3_META.json`
- `interp_headline_paper_v3/TITLE_OPTIONS.md`
- `interp_headline_paper_v3/paper.tex`
- `interp_headline_paper_v3/paper.pdf` (check text via PyMuPDF `fitz` for any garbled symbols, broken table renders, or stray em dashes)

## Rebuild & Gate (If Any Fix Is Made, Always Re-Run Gate Either Way!)
If you fix any typo in `paper.md`, `ALPHAXIV_V3_META.json`, or `TITLE_OPTIONS.md`, regenerate `paper.tex` (`md_to_tex.py`) and `paper_print.html` + `paper.pdf` (`build_pdf.py`) inside `interp_headline_paper_v3/`.
Then run fail-closed:
```bash
PYTHONDONTWRITEBYTECODE=1 "$HOME/.venvs/aletheia-gpu/bin/python3" -I -B "$HOME/Projects/expedition/scripts/verify_apros_gate.py" --dupes \
  "$HOME/Projects/expedition/scratch/lpi206_ml_campaign/interp_headline_paper_v3/paper.md" \
  "$HOME/Projects/expedition/scratch/lpi206_ml_campaign/interp_headline_paper_v3/paper.tex" \
  "$HOME/Projects/expedition/scratch/lpi206_ml_campaign/interp_headline_paper_v3/paper_print.html" \
  "$HOME/Projects/expedition/scratch/lpi206_ml_campaign/interp_headline_paper_v3/paper.pdf" \
  "$HOME/Projects/expedition/scratch/lpi206_ml_campaign/interp_headline_paper_v3/ALPHAXIV_V3_META.json" \
  "$HOME/Projects/expedition/scratch/lpi206_ml_campaign/interp_headline_paper_v3/TITLE_OPTIONS.md" \
  "$HOME/Projects/expedition/scratch/lpi206_ml_campaign/interp_headline_paper_v3/figures/"*.svg
```
Confirm exit code `0` and PyMuPDF `0` em dashes (`\u2014`), `0` internal IDs, `0` `/home/` paths.

## Deliverable Receipt (`<=15 lines`)
Write to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/RECEIPT_W20_PAPER2_V3_PROOFREAD.md`:
- Verdict (`CLEAN` / `FIXED_TYPOS`) + bullet list of exact typos fixed (if any)
- Final SHA-256 of `paper.md`, `paper.pdf`, `paper.tex`, `ALPHAXIV_V3_META.json`
- PDF pages, PyMuPDF em-dash count (`0`), `verify_apros_gate.py --dupes` exit code (`0`)
- Ready-for-author-review confirmation (NOT published).
