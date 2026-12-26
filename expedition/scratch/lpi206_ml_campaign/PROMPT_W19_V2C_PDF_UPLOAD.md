# W19-V2C — Upload Paper 2 v2 PDF to AlphaXiv

Run the single AlphaXiv PDF upload command on the verified Paper 2 v2 PDF:
```bash
curl -sS -X POST 'https://api.alphaxiv.org/papers/v3/submissions/pdf-uploads' \
  -H 'Content-Type: application/pdf' \
  --data-binary @"$HOME/Projects/expedition/scratch/lpi206_ml_campaign/interp_headline_paper_v2/paper.pdf" \
  -o "$HOME/Projects/expedition/scratch/lpi206_ml_campaign/interp_headline_paper_v2/alphaxiv_pdf_upload_v2.json" \
  -w 'HTTP=%{http_code}\n'
```
Verify HTTP status `200`, valid JSON containing `pdfId`, and SHA-256 of `paper.pdf` (`bed2072319f6536287616bb479f05197311447856059b4699a55a2a1316b775d`).
Write a 5-line receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/RECEIPT_W19V2C_PDF_UPLOAD.md` with exact `pdfId`, HTTP status, and SHA-256. Do nothing else.
