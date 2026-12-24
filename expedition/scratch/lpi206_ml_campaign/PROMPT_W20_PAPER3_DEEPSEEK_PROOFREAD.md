# W20-PAPER3-DEEPSEEK-PROOFREAD: Final Proofread (Zero Style Changes) of Paper 3

You are performing a fast, surgical final proofread of **Paper 3** staged at:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/paper3_diffusion_dssc/`

## Rules (Strict)
1. **DO NOT rewrite or change the author's writing style or voice.** Only fix genuine typos, grammar slips, broken markdown/LaTeX syntax, punctuation glitches, US-vs-UK spelling inconsistencies, mismatched cross-references/table/figure numbers, or `TITLE_OPTIONS.md` / `ALPHAXIV_PAPER3_META.json` mismatches against `paper.md`.
2. **ZERO em dashes (`—`, `---`, `\textemdash`, `&mdash;`)** anywhere. Preserve British spelling (`relaminarisation`, `normalisation`, `normalised`, `minimising`, `generalisation`, `behaviour`, `modelling`, `quantisation`) consistently throughout.
3. **NEVER alter any verified experimental number, theorem, or Law-4 scope caveat.**
4. **DO NOT publish to AlphaXiv or push to GitHub.**

## Files to Check
- `paper3_diffusion_dssc/paper.md`
- `paper3_diffusion_dssc/ALPHAXIV_PAPER3_META.json`
- `paper3_diffusion_dssc/TITLE_OPTIONS.md`
- `paper3_diffusion_dssc/paper.tex`
- `paper3_diffusion_dssc/paper.pdf` (check text via PyMuPDF `fitz` for any garbled symbols, broken table renders, or stray em dashes)
- `paper3_diffusion_dssc/figures/*.svg`

## Rebuild & Gate (If Any Fix Is Made, Always Re-Run Gate Either Way!)
If you fix any typo in `paper.md`, `ALPHAXIV_PAPER3_META.json`, `TITLE_OPTIONS.md`, or SVGs, regenerate `paper.tex` (`md_to_tex.py`) and `paper_print.html` + `paper.pdf` + `cover.jpg` (`build_pdf.py`) inside `paper3_diffusion_dssc/`.
Then run fail-closed:
```bash
PYTHONDONTWRITEBYTECODE=1 "$HOME/.venvs/aletheia-gpu/bin/python3" -I -B "$HOME/Projects/expedition/scripts/verify_apros_gate.py" --dupes \
  "$HOME/Projects/expedition/scratch/lpi206_ml_campaign/paper3_diffusion_dssc/paper.md" \
  "$HOME/Projects/expedition/scratch/lpi206_ml_campaign/paper3_diffusion_dssc/paper.tex" \
  "$HOME/Projects/expedition/scratch/lpi206_ml_campaign/paper3_diffusion_dssc/paper_print.html" \
  "$HOME/Projects/expedition/scratch/lpi206_ml_campaign/paper3_diffusion_dssc/paper.pdf" \
  "$HOME/Projects/expedition/scratch/lpi206_ml_campaign/paper3_diffusion_dssc/ALPHAXIV_PAPER3_META.json" \
  "$HOME/Projects/expedition/scratch/lpi206_ml_campaign/paper3_diffusion_dssc/TITLE_OPTIONS.md" \
  "$HOME/Projects/expedition/scratch/lpi206_ml_campaign/paper3_diffusion_dssc/figures/"*.svg
```
Confirm exit code `0` and PyMuPDF `0` em dashes (`\u2014`), `0` internal IDs, `0` `/home/` paths, `0` KaTeX/LaTeX errors.

## Deliverable Receipt (`<=15 lines`)
Write to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/RECEIPT_W20_PAPER3_PROOFREAD.md`:
- Verdict (`CLEAN` / `FIXED_TYPOS`) + bullet list of exact typos fixed (if any)
- Final SHA-256 of `paper.md`, `paper.pdf`, `paper.tex`, `ALPHAXIV_PAPER3_META.json`
- PDF pages, figure count (`4`), PyMuPDF em-dash count (`0`), `verify_apros_gate.py --dupes` exit code (`0`)
- Ready-for-author-review confirmation (NOT published).
