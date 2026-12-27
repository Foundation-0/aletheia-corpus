# Ship Sealed `blood-continuum-ai` Exact-Rational IR Verifier PR to `[REDACTED_SECRET:private_org_ref]`

You are working in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_blood_ir_continuum_verifier`.
CPU-only (`CUDA_VISIBLE_DEVICES=""`), `PYTHONDONTWRITEBYTECODE=1`.

## Source Deliverable (Already Cross-Family Audited & Sealed!)
Source directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_blood_ir_continuum_verifier/deliverable/`
Contains:
- `abstract_domains.py`, `blood_continuum_ir.py`, `verify_continuum_suite.py`, `check_certificate.py`, `mutation_tests.py`, `certificates/` (`18` exact-rational certificates `T01..T18`), `README.md`, `THEOREMS.md`, `FINDINGS.md`, `SHA256SUMS` (`26/26` verified).
- Verified results: `18/18` certified nonlinear/hybrid/continuum systems, `42/42` independently verified claims, `21/21` false controls refuted, `54/54` forged certs rejected, `144/144` tamper edits rejected, `88/88` adversarial probes passed, `163/163` mutants killed (`0` survivors, `0` excuses), `3/3` R4 byte-identical, `0` bare assertions.

## Steps to Ship Clean PR to `[REDACTED_SECRET:private_org_ref]`
1. Clone `[REDACTED_SECRET:private_org_ref]` freshly into `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_blood_ir_continuum_verifier/definition_pr_clone` (do NOT modify any pre-existing workspace checkout!). Inspect its top-level directory structure, `README.md`, and recent PRs (`gh pr list --repo [REDACTED_SECRET:private_org_ref] --state all --limit 10`) to match repo folder conventions (e.g., `verifiers/blood-continuum-ai/` or matching existing folder pattern).
2. Create a clean feature branch `feat/blood-continuum-ai-ir-verifier` from `main`.
3. Copy the entire `deliverable/` contents into the chosen folder inside `definition_pr_clone` (ensure ZERO `__pycache__`, ZERO `.pyc`, ZERO `/home/` paths, ZERO secrets, ZERO internal IDs like `SOP-*`, `EXP-*`, `LPI-*`, `Track S*`, `CS-*`, `KG-*`, `Wave-*`, `Round 3` internal prompt jargon — check `README.md`, `THEOREMS.md`, `FINDINGS.md` and clean any internal IDs or em dashes U+2014 if present, then re-seal `SHA256SUMS` inside the target folder!).
4. Run full verification INSIDE the cloned repo folder:
   - `sha256sum -c SHA256SUMS` (100% OK)
   - `python3 -I -B verify_continuum_suite.py` (or matching invocation per `README.md`)
   - `python3 -I -B check_certificate.py` across `-I -B`, `-I -O -B`, `-I -B -W error` (confirm byte-identical stdout!)
   - `python3 -I -B mutation_tests.py` (confirm `163/163` killed!)
   - Check `README.md` and `THEOREMS.md` and `FINDINGS.md` with `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py <file> --dupes --strict` — fix any prose/em-dash/internal-ID violations (without altering mathematical formulas or code logic!) and re-seal `SHA256SUMS` if edited.
5. Commit cleanly (no secrets, no `/home/` paths, `git status` clean) and push branch `feat/blood-continuum-ai-ir-verifier` to `[REDACTED_SECRET:private_org_ref]`.
6. Draft `PR_BODY.md` in crisp, publication-grade prose (ZERO em dashes U+2014, ZERO `/home/` paths, ZERO internal IDs, exact verified table & SHA-256 receipts, ending with `> Automated posting by agentic team with human oversight.`) and verify with `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py PR_BODY.md --dupes --strict` (`0/0` PASS!).
7. Open the PR via `gh pr create --repo [REDACTED_SECRET:private_org_ref] --base main --head feat/blood-continuum-ai-ir-verifier --title "..." --body-file PR_BODY.md`, then fetch the live PR body back via `gh pr view <num> --repo [REDACTED_SECRET:private_org_ref] --json body --jq .body` and run `verify_apros_gate.py --dupes --strict` on the live body to confirm `0/0` PASS!
8. Write a compact `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_blood_ir_continuum_verifier/PR_SHIP_RECEIPT.md` (`<=20` lines) with the live PR URL, commit SHA, target path, `SHA256SUMS` count, `3x R4` SHA-256, `163/163` mutation count, and live `apros 0/0` verdict.
