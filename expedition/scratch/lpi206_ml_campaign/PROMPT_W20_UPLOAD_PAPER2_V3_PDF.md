Upload the approved Paper 2 v3 PDF to alphaXiv using the exact curl command from alphaXiv upload instructions and write the response JSON to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/interp_headline_paper_v3/alphaxiv_pdf_upload_v3.json`:
```bash
curl -sS -X POST 'https://api.alphaxiv.org/papers/v3/submissions/pdf-uploads' \
  -H 'Content-Type: application/pdf' \
  --data-binary @[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/interp_headline_paper_v3/paper.pdf \
  -o [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/interp_headline_paper_v3/alphaxiv_pdf_upload_v3.json
```
Verify the JSON contains a valid UUID `pdfId`, and write a 4-line receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/RECEIPT_W20_UPLOAD_PAPER2_V3.md` containing the `pdfId` and SHA-256 of `paper.pdf`. Do nothing else.
