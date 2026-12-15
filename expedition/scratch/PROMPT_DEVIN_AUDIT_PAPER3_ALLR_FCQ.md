# Blinded Cross-Family Verification of AlphaXiv Paper #3 (`All-r Fuss-Catalan Quasimodular Tower + Weierstrass-Eisenstein p² Cusp-Form Congruences`)

You are performing a strict, independent, blinded verification of a mathematical preprint before public AlphaXiv submission. Do NOT mention model, vendor, or CLI names in your audit report, and include ZERO `[REDACTED_SECRET:unix_home_path]` host paths or internal track/SOP/ticket IDs in the report.

## Files Under Audit
- Directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/alphaxiv_allr_fcq_weierstrass/`
  - `paper.tex`, `paper.md`, `references.bib`, `METADATA.json`, `paper.pdf`
- Ground-truth formalization sources (inspect read-only, do NOT run `lake build` — RAM cap):
  - `/var/tmp/math0_allr_paper_src` (or `Foundation-0/math0` branches `palomar/all-r-fcq` @ `bb2f250e2ebd0c4d0298f21e966a91a6d15c0ad6` and PR `#112` WeierstrassPadic)

## Verification Checklist (Fail-Closed on Any Substantive Error)
1. **Theorem & Scope Fidelity Against Lean Source:**
   - Check EVERY theorem statement, hypothesis, quantifier, Lean theorem count, module name, and axiom disclosure in `paper.tex` and `paper.md` directly against the actual Lean files (`Challenge.lean`, `AllRFCQ`, `WeierstrassPadic`).
   - Confirm exact distinction between:
     - Completed algebra $\mathbb{Q}[[E_2, E_4, E_6]]$ vs bounded-weight ring $\mathbb{Q}[E_2, E_4, E_6]$
     - Fuss–Catalan constant term at $q=0$ (e.g. $C_3(0)=1$) vs `QPoly.weightProj 0` $= 25/24$
     - $\beta_k(r)^{k-3}/(k-3)!$ for $k \ge 3$ with single-root claim strictly restricted to $k \ge 4$
   - Confirm EVERY prime/weight/coprimality hypothesis in the $p^2$ cusp-form congruence theorems matches the Lean proofs with zero overclaiming.
2. **Independent Exact-$\mathbb{Q}$ Spot-Check:**
   - Run a small standalone exact-rational Python spot-check (in `/var/tmp/check_paper3_fcq.py`, `0` bare asserts, `int`/`Fraction`) checking key published formulas/coefficients (Columns 1–5 of $A_r$, $C_3(0)=1$ vs $25/24$, prime-column $p^2$ cusp-form congruence spot-checks) against every numeric table/formula in `paper.tex`.
3. **Live Citation & Attribution Verification:**
   - Verify EVERY arXiv ID and DOI in `references.bib` against live `export.arxiv.org` / Crossref metadata (zero misattributed papers or titles).
   - Confirm accurate, generous credit to Paul D. Hanna (OEIS A355350/A355360) and Lucas Daniel Flowers (`github.com/lflowers01/oeis-a355350`, Purdue University).
4. **PDF, Parity & Strict Hygiene Verification:**
   - Verify `paper.pdf` text has ZERO `??`, `[?]`, `Undefined`, raw `\cite`, broken formulas, `/home/` host paths, internal IDs, or AI/vendor/CLI names.
   - Verify `paper.tex`, `paper.md`, `paper.pdf`, and `METADATA.json` agree on title, author (`Ahraz Arifuddin`), version, abstract, and every numerical claim.
   - Run `$HOME/.local/bin/aletheia audit-check [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/alphaxiv_allr_fcq_weierstrass`.

## Conditional Upload Rule
- **ONLY IF verdict is strictly `PASS` (`0` BLOCKING and `0` MINOR issues):**
  Upload `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/alphaxiv_allr_fcq_weierstrass/paper.pdf` via:
  ```bash
  curl -sS -X POST 'https://api.alphaxiv.org/papers/v3/submissions/pdf-uploads' \
    -H 'Content-Type: application/pdf' \
    --data-binary @[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/alphaxiv_allr_fcq_weierstrass/paper.pdf
  ```
  Save the JSON response to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/alphaxiv_allr_fcq_weierstrass/upload_response.json` and include the exact `pdfId` in your receipt.
- **IF ANY BLOCKING or MINOR issue exists:** Do NOT upload! List every exact `BLOCKING` / `MINOR` item with `file:line` and concrete fix.

## Outputs
1. Full blinded audit report: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/verification/reports/BLIND_AUDIT_ALPHAXIV_ALLR_FCQ_V1.md`
2. Concise `<= 22`-line summary receipt: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/blind_audit_paper3_allr_fcq_receipt.txt`
