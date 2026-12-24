# W18-P5A — Upload Finalized `paper.pdf` to AlphaXiv PDF Upload Endpoint

Run this exact single upload command from the shell (`alphaxiv:get_upload_instructions`):
```bash
curl -sS -X POST 'https://api.alphaxiv.org/papers/v3/submissions/pdf-uploads' -H 'Content-Type: application/pdf' --data-binary @[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/interp_headline_paper/paper.pdf
```
Save the exact JSON response to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/interp_headline_paper/alphaxiv_pdf_upload.json` and write the exact `pdfId` (and HTTP status / SHA-256 of `paper.pdf`) in `<= 6 lines` to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/RECEIPT_W18P5A_PDF_UPLOAD.md`.
