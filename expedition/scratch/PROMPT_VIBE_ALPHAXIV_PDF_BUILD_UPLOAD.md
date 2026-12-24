# Compile Publication-Grade PDF & Upload Audited AlphaXiv Paper v3.1 (Bala Classification + All-r CM Modular ASD)

## Objective
Compile our blinded-`PASS` (`0` blocking, `0` minor) paper at `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/track1a_aty_bala/alphaxiv_paper/` (`paper.tex`, `references.bib`, `METADATA.json`) to a clean, publication-grade PDF, verify zero TeX/citation/layout errors, upload it to AlphaXiv's PDF upload endpoint to obtain `pdfId`, and inventory any other pending AlphaXiv paper drafts on disk.

## Step 1 — Compile `paper.tex` + `references.bib` to Real LaTeX PDF
1. Inspect `paper.tex`, `references.bib`, and `METADATA.json` in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/track1a_aty_bala/alphaxiv_paper/`. Do NOT alter any mathematical content or citations (the text already passed blinded verification). Only fix strictly LaTeX-engine syntax quirks if compilation reveals a TeX macro error (and if you must make any minimal TeX fix, log the exact diff cleanly).
2. Obtain a real LaTeX engine without needing sudo:
   - Check if `tectonic` is available or download the official prebuilt `tectonic` x86_64-unknown-linux-gnu tarball from GitHub releases (`tectonic-typesetting/tectonic`) into `/var/tmp/tectonic_bin/tectonic` (or `$HOME/.local/bin/tectonic`) and run `tectonic -X compile paper.tex` (or `tectonic paper.tex`).
   - Run full BibTeX/biber bibliography resolution so every `\cite{...}` resolves cleanly with ZERO `[?]` or `??` undefined references!
   - Only if `tectonic` is genuinely unavailable/blocked, fall back to clean MathJax/KaTeX + `/usr/bin/chromium --headless --print-to-pdf` from `paper.md` (with print CSS matching AMS/arXiv academic layout) and explicitly note the renderer in the receipt. Prefer real `tectonic` LaTeX compilation strongly!
3. Verify the resulting `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/track1a_aty_bala/alphaxiv_paper/paper.pdf`:
   - Confirm file exists, size > 20 KB and < 50 MB, valid PDF (`pdfinfo` or `python3` check).
   - Extract text (`pdftotext` or `pypdf`/`fitz`) and verify:
     - ZERO `[?]`, `??`, `Undefined`, `\cite{`, or raw LaTeX leaks
     - ZERO `/home/` host paths, ZERO internal track/SOP/ticket IDs
     - Exact title, author (`Ahraz Arifuddin`), and abstract match `METADATA.json` (`v3.1`).
   - Render page 1 (and check page count + last page) via `pdftoppm` if available to confirm clean pagination and zero broken layout.

## Step 2 — Upload Verified PDF to AlphaXiv
Run:
```bash
curl -sS -X POST 'https://api.alphaxiv.org/papers/v3/submissions/pdf-uploads' \
  -H 'Content-Type: application/pdf' \
  --data-binary @[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/track1a_aty_bala/alphaxiv_paper/paper.pdf
```
Save the exact JSON response (containing `pdfId`) to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/track1a_aty_bala/alphaxiv_paper/upload_response.json`.

## Step 3 — Quick Inventory of Any Other Pending AlphaXiv Paper Drafts
Check `[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/transverse-interp/` and `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/` for any other paper drafts intended for AlphaXiv (e.g. Sleep-Based Interpretability/Optimization paper, All-r Fuss-Catalan paper, etc.) — list exact paths, file sizes, and whether each has a `.tex`/`.md`/`.pdf` and blinded audit report. Do NOT upload un-audited drafts.

## Step 4 — Write Receipt
Write a crisp `<= 24`-line receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/alphaxiv_bala_pdf_upload_receipt.txt` containing:
- Renderer used (`tectonic` version or fallback), PDF path, byte size, page count, SHA-256
- Zero-defect verification results (`??`=0, `[?]`=0, host_paths=0, internal_ids=0, any minimal TeX diff if applied)
- Exact `pdfId` returned by AlphaXiv
- Exact `title`, `authors`, `url_slug`, and `abstract` (from `METADATA.json` / `paper.tex`)
- Inventory of any other pending AlphaXiv drafts found on disk
