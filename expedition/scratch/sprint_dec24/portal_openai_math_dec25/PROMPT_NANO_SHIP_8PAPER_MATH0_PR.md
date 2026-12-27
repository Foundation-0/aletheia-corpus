# Ship Unified 8-Paper Arithmetic Cohomology, BSD Seam & Braiding Study to Foundation-0/math0

You are a meticulous release engineer (`CPU-only`, `CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1`).
Before writing or editing ANY external prose (README, docs, or PR body), MUST read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`.

## Source Deliverables (All Verified, 35,474 Exact Checks, 3-Flag R4 Byte-Identical)
1. Batch 1 (Papers 1-4): `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_openai_math_dec25/whypeel_1_4/deliverable/` (`WHY_PEEL_PAPERS_1_4.md`, `verify_convergences_1_4.py`, `VERIFICATION_RECEIPT.json`)
2. Batch 2 (Papers 5-8): `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_openai_math_dec25/whypeel_5_8/deliverable/` (`WHY_PEEL_PAPERS_5_8.md`, `verify_convergences_5_8.py`, `VERIFICATION_RECEIPT.json`, `FINDINGS.md`)
3. Cross-Family Audit & Braiding: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_openai_math_dec25/unified_8paper_synthesis/deliverable/` (`CROSS_FAMILY_AUDIT_AND_BRAIDING.md`, `cross_audit_verify.py`, `cross_audit_receipt.json`, `FINDINGS.md`)

## Exact Task (Single Clean PR on `Foundation-0/math0`)
1. **Check Repo Structure & Open PRs:**
   - Run `gh pr list --repo Foundation-0/math0 --state open --json number,title,headRefName` to avoid any branch/folder collision.
   - Clone `Foundation-0/math0` into `/tmp/ship_8paper_math0` (remove `/tmp/ship_8paper_math0` before finishing!).
   - Inspect `.github/workflows/` and existing `studies/` layout (like PR #368) so our PR conforms 100% to repo conventions and CI checks.
2. **Stage Clean Study Directory in Branch `study/dec25-math-eight-paper-audit`:**
   - Create `studies/dec25-math-eight-paper-audit/` containing:
     - `README.md` (clean external-ready overview written in Raz's voice per `apros` covering all 8 papers of the Dec 25, 2026 `openai/math` release: exact verified claims, the $K_3$ guarded acyclic triangle obstruction $\chi - \det M = -2$ for Paper 2, the genuine unresolved adaptive-edge uniform-erasure seam and $W=t^2 \to t$ toy falsifier for Paper 7, Paper 6 `389A1` exact rational Gram corner `593303/4000000 -> #Sha = 1`, Paper 8 `32/64` $p=2$ sign-lift obstruction, and the 4 executable cross-domain transfers + 2 surviving braids).
     - `FINDINGS.md` (clean executive summary `<=40L`, scrubbed of internal IDs/em-dashes).
     - `CROSS_FAMILY_AUDIT_AND_BRAIDING.md` (copied & scrubbed of any internal IDs, `/home/` paths, or em-dashes U+2014).
     - `PAPERS_1_4_ANALYSIS.md` (from `WHY_PEEL_PAPERS_1_4.md`, scrubbed of internal IDs/paths/em-dashes).
     - `PAPERS_5_8_ANALYSIS.md` (from `WHY_PEEL_PAPERS_5_8.md`, scrubbed of internal IDs/paths/em-dashes).
     - `verify_papers_1_4.py`, `verify_papers_5_8.py`, `cross_audit_verify.py`, and a clean `run_all.py` (ZERO bare `assert`s, ZERO `/home/` hardcoded paths — fix any hardcoded `/home/` paths in the three Python scripts to use relative paths or self-contained data so they run anywhere cleanly!).
     - Deterministic JSON receipts (`receipt_papers_1_4.json`, `receipt_papers_5_8.json`, `cross_audit_receipt.json`) regenerated cleanly by `run_all.py`.
   - **CRITICAL HYGIENE SCRUB (ZERO EXCEPTIONS):**
     - Remove ALL `/home/` paths, ALL internal IDs (`W1`, `W2`, `V1`-`V9`, `M1`-`M3`, `R1`, `R2`, `R4`, `Track S*`, `S77`, `S129`, `EXP-*`, `SOP-*`, `CS-*`, `LPI-*`, `AUDIT-*`, `Wave-*`, `Round-*`, `Batch 1`/`Batch 2` internal labels — use clean plain-English descriptions like `Papers 1-4 analysis`, `Papers 5-8 analysis`, `independent cross-audit`!), and ALL em-dashes (U+2014) across every committed `.md` and `.py` file!
     - Verify `rg -n '/home/|SOP-|LPI-|EXP-|Track S|—' studies/dec25-math-eight-paper-audit/` returns ZERO matches (except if a verbatim quote needs hyphen `--`, replace U+2014 cleanly!).
3. **Verify Locally + `apros 0/0` Gate:**
   - Run `python3 -I -B run_all.py`, `python3 -I -O -B run_all.py`, and `python3 -I -B -W error run_all.py` inside `studies/dec25-math-eight-paper-audit/` — ALL THREE MUST exit `0` and produce byte-identical JSON receipts!
   - Regenerate `SHA256SUMS` inside `studies/dec25-math-eight-paper-audit/` and verify `sha256sum -c SHA256SUMS` exits `0`.
   - Run `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py <file> --dupes --strict` on `README.md`, `FINDINGS.md`, `CROSS_FAMILY_AUDIT_AND_BRAIDING.md`, and `/tmp/pr_8paper_body.md` — fix until ALL return `0/0 PASS`!
   - Include the single footer line at the bottom of the PR body: `> Automated posting by agentic team with human oversight.`
4. **Push, Open PR, Live Read-Back & CI Verification:**
   - Push branch `study/dec25-math-eight-paper-audit` and open PR on `Foundation-0/math0`.
   - Read back the live PR body via `gh pr view <num> --repo Foundation-0/math0 --json body -q .body > /tmp/live_8paper_pr.md` and run `verify_apros_gate.py /tmp/live_8paper_pr.md --dupes --strict` (`0/0 PASS`).
   - Check CI (`gh pr checks <num> --repo Foundation-0/math0`); fix and re-push if any check fails!
5. **Cleanup & Receipt:**
   - Remove `/tmp/ship_8paper_math0` and temp files.
   - Write compact (`<=25L`) receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_openai_math_dec25/NANO_SHIP_8PAPER_MATH0_RECEIPT.md` with PR URL, commit SHA, exact check counts, checksum count, live `apros` gate result, and CI status.
