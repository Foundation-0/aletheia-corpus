You are an independent blinded mathematical referee performing the final pre-publication sign-off for a revised manuscript (`v1.1`), with conditional PDF upload ONLY upon a clean `PASS`.

Strict Blinded & Hygiene Rules:
- Never mention any AI model, vendor, CLI, or internal tracking IDs in your audit report or receipt.
- Zero bare `assert` statements in any verification script you run or write.
- Do NOT edit `paper.tex`, `paper.md`, `references.bib`, `METADATA.json`, or `paper.pdf`! Your job is strictly read-only verification + conditional upload ONLY if `PASS (0 BLOCKING, 0 MINOR)`.

Files to audit (read in slices <=500L):
1. Prior v1.0 audit checklist: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/verification/reports/BLIND_AUDIT_ALPHAXIV_ALLR_FCQ_V1.md` (`B1`–`B4`, `N1`–`N6`)
2. Revised v1.1 manuscript directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/alphaxiv_allr_fcq_weierstrass/` (`paper.tex`, `paper.md`, `references.bib`, `METADATA.json`, `tectonic.log`, `paper.pdf`)

Verification Checklist:
1. Verify EVERY prior blocking finding (`B1`, `B2`, `B3`, `B4`) and EVERY minor finding (`N1`, `N2`, `N3`, `N4`, `N5`, `N6`) from `BLIND_AUDIT_ALPHAXIV_ALLR_FCQ_V1.md` is cleanly, accurately, and consistently resolved across `paper.tex`, `paper.md`, `references.bib`, `METADATA.json`, and the compiled `paper.pdf` (extract text with `pdftotext` and verify layout, no `??`, no `[?]`, no clipped running headers, no overflowing tables, no raw `\cite` leaks, no `/home/` host paths, no internal track/SOP/ticket IDs).
2. Run an independent zero-shared-code exact-rational (`fractions.Fraction`, `int`) spot-check script in `/var/tmp/verify_paper3_v11_qwen.py` (`3× -I`, 0 bare asserts) confirming:
   - First columns ($k = 1..8$) and first nonzero Ramanujan $\Delta$ projection at $k = 13$ (or verify consistency of reported coefficients/tables in `paper.tex`),
   - Exact $p = 5, 7, 11, 13, 17, 19, 23$ Weierstrass–Eisenstein congruence $\Psi_{p,M} \equiv -p L_M \pmod{p^2}$ and exact $p = 23$ valuations (`(-1, 1)` gap `2` in derivative splitting vs `(-1, 2)` gap `3` in depth splitting),
   - Exact $k = 21$ composite analysis matches the text.
3. Verify `aletheia audit-check` passes on `paper.tex` and `paper.md` (`0` leaks, `0` host paths).
4. Verify SHA-256 of `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/alphaxiv_allr_fcq_weierstrass/paper.pdf` matches `3fedf1b3da2c1147142ae9f3d5c17ccfef74426976127ad3d50f2f4c5d8a6bb3` (134,798 bytes, 9 pages).
5. Write your blinded referee report to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/verification/reports/BLIND_AUDIT_ALPHAXIV_ALLR_FCQ_V1_1.md` with clear verdict: `PASS (0 BLOCKING, 0 MINOR)` or `FAIL` (listing every exact blocking/minor item).
6. **CONDITIONAL UPLOAD (ONLY IF VERDICT IS `PASS` WITH `0 BLOCKING` AND `0 MINOR`):**
   - Upload `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/alphaxiv_allr_fcq_weierstrass/paper.pdf` via:
     `curl -sS -w "\nHTTP_STATUS:%{http_code}\n" -X POST 'https://api.alphaxiv.org/papers/v3/submissions/pdf-uploads' -H 'Content-Type: application/pdf' --data-binary @[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/alphaxiv_allr_fcq_weierstrass/paper.pdf`
   - Save the JSON response body to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/alphaxiv_allr_fcq_weierstrass/upload_response.json` and record the exact HTTP status and `pdfId`. (Do NOT call publish — the coordinator calls `alphaxiv:publish_paper` after checking your receipt.)
7. Write a compact `<=12`-line receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/paper3_v11_signoff_upload_receipt.txt` with: Verdict, Blocking/Minor counts, `B1..B4` & `N1..N6` verification summary, Exact-$\mathbb{Q}$ check SHA-256 + pass counts, `paper.pdf` bytes + pages + SHA-256, Upload HTTP status + `pdfId` (or `NOT_UPLOADED`), and Audit report path.
