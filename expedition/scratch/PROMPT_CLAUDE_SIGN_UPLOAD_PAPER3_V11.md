Pure-mathematics final pre-publication blinded referee sign-off for a revised number-theory manuscript (`v1.1`), with conditional AlphaXiv PDF upload ONLY upon a clean `PASS`. Zero ML/RL/inference scope.

Strict Speed, Blinded & Hygiene Rules:
- Never mention any AI model, vendor, CLI, or internal tracking IDs in your audit report or receipt.
- Zero bare `assert` statements in any verification script you run or write.
- Do NOT render PDF pages to PNG/images (use `pdftotext` and `tectonic.log` only!) — complete the entire audit, report, conditional upload, and receipt cleanly within 180 seconds.
- Do NOT edit `paper.tex`, `paper.md`, `references.bib`, `METADATA.json`, or `paper.pdf`.

Files to audit:
1. Prior v1.0 audit checklist: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/verification/reports/BLIND_AUDIT_ALPHAXIV_ALLR_FCQ_V1.md` (`B1`–`B4`, `N1`–`N6`)
2. Revised v1.1 manuscript directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/alphaxiv_allr_fcq_weierstrass/` (`paper.tex`, `paper.md`, `references.bib`, `METADATA.json`, `tectonic.log`, `paper.pdf`)

Fast Verification Checklist:
1. Verify EVERY prior blocking finding (`B1`–`B4`) and minor finding (`N1`–`N6`) from `BLIND_AUDIT_ALPHAXIV_ALLR_FCQ_V1.md` is accurately and consistently fixed across `paper.tex`, `paper.md`, `references.bib`, `METADATA.json`, and `pdftotext paper.pdf -` (confirm `??=0`, `[?]=0`, `overfull=0` in `tectonic.log`, no raw `\cite` leaks, no `/home/` paths, no internal IDs).
2. Run a fast (<10s) exact-rational (`fractions.Fraction`, `int`) spot-check script `/var/tmp/verify_paper3_v11_blind.py` (`3× -I`, 0 bare asserts) confirming $p=23$ valuations (`(-1, 1)` gap 2 derivative splitting vs `(-1, 2)` gap 3 depth splitting), $k=21$ composite behavior, and key column/congruence numbers.
3. Run `$HOME/.local/bin/aletheia audit-check` on `paper.tex` and `paper.md` (`PASS`, 0 leaks/paths), and verify `sha256sum paper.pdf` matches `3fedf1b3da2c1147142ae9f3d5c17ccfef74426976127ad3d50f2f4c5d8a6bb3` (134,798 B, 9 pages via `pdfinfo`).
4. Write blinded referee report to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/verification/reports/BLIND_AUDIT_ALPHAXIV_ALLR_FCQ_V1_1.md` with clear verdict: `PASS (0 BLOCKING, 0 MINOR)` or `FAIL` (with exact blocking/minor items).
5. **CONDITIONAL UPLOAD (ONLY IF VERDICT IS `PASS` WITH `0 BLOCKING` AND `0 MINOR`):**
   - Run: `curl -sS -w "\nHTTP_STATUS:%{http_code}\n" -X POST 'https://api.alphaxiv.org/papers/v3/submissions/pdf-uploads' -H 'Content-Type: application/pdf' --data-binary @[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/alphaxiv_allr_fcq_weierstrass/paper.pdf`
   - Save the JSON response body to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/alphaxiv_allr_fcq_weierstrass/upload_response.json` and record HTTP status and `pdfId`. (Do NOT call publish — the coordinator calls `alphaxiv:publish_paper`.)
6. Write a compact `<=12`-line receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/paper3_v11_signoff_upload_receipt.txt` with Verdict, Blocking/Minor counts, `B1..B4` & `N1..N6` checklist, exact-$\mathbb{Q}$ SHA-256, `paper.pdf` bytes/pages/SHA-256, Upload HTTP status + `pdfId` (or `NOT_UPLOADED`), and Report path.
