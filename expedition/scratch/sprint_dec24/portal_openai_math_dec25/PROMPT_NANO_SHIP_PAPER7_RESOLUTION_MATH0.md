# Ship Cross-Family Verified Paper 7 Adaptive-Erasure Resolution to `Foundation-0/math0`

You are shipping a cross-family verified follow-up mathematical study (`RESOLVED_IN_TEXT` + sharp fixed-cut `2m` rank-halving theorem + convex visibility-weight theorem + 9 fresh-verified Lean 4 theorems + independent zero-shared-code audit) to `Foundation-0/math0` via a clean branch PR, explicitly noting the honest correction to `Foundation-0/math0#369`'s initial Paper 7 seam note.

## Mandatory Prerequisites
1. Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` before writing or editing ANY external prose (`README.md`, `FINDINGS.md`, `PAPER7_ADAPTIVE_ERASURE_REPORT.md`, `audit/AUDIT_REPORT.md`, `audit/FINDINGS.md`, and the PR body).
2. ZERO internal tracking IDs anywhere in committed files or PR body (no `Track S*`, `EXP-Q*`, `KG-*`, `SOP-*`, `CS-*`, `LPI-*`, `AUDIT-*`, `#45xx`, or model/vendor/CLI names like Astra/GPT/Mistral/Opus/Claude/Gemini/Codex/Vibe/Qwen).
3. ZERO `/home/` local paths, ZERO secrets, ZERO em-dashes (`—`, U+2014) in external prose (replace U+2014 in prose with clean punctuation without altering verbatim `.tex` quotes in `source_lines.txt` or code/math semantics; note `verify_apros_gate.py` checks markdown files).
4. Preserve honest scope statements verbatim in natural prose: the `RESOLVED_IN_TEXT` verdict covers the adaptive selection/erasure step conditional on the paper's cited arithmetic inputs (companion papers I-IV and RH); 9 Lean 4.34.1 theorems cover the algebraic selection/erasure/convex-visibility inequalities with core axioms `{propext, Classical.choice, Quot.sound}` only.

## Source Directories
- Deliverable: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_openai_math_dec25/paper7_adaptive_erasure_strike/deliverable/`
- Independent Audit: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_openai_math_dec25/paper7_adaptive_erasure_strike/audit/`

## Exact Steps
1. Clone `Foundation-0/math0` fresh into `/tmp/ship_paper7_resolution_math0` (`gh repo clone Foundation-0/math0 /tmp/ship_paper7_resolution_math0 -- --depth 1`), create branch `study/dec25-paper7-adaptive-erasure-resolution`.
2. Copy all files from `deliverable/` into `studies/dec25-paper7-adaptive-erasure-resolution/` and all files from `audit/` into `studies/dec25-paper7-adaptive-erasure-resolution/audit/` (skip `__pycache__`).
3. Audit every markdown file and script for zero `/home/` paths, zero internal IDs, zero model/vendor names, and zero em-dashes (U+2014) in markdown prose.
4. Re-verify `verify_paper7_seam.py`, `independent_check.py`, and `audit/audit_paper7.py` under `-I -B`, `-I -O -B`, and `-I -B -W error` (confirm 0 exit code, clean stderr, byte-identical deterministic outputs).
5. Regenerate `SHA256SUMS` cleanly inside `studies/dec25-paper7-adaptive-erasure-resolution/` (covering all files in the study directory and `audit/` except `SHA256SUMS` itself; remove nested `audit/SHA256SUMS` if superseded or keep both valid — confirm `sha256sum -c SHA256SUMS` exits 0!).
6. Run `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py <file> --dupes --strict` on EVERY markdown file in the staged study directory AND on `/tmp/pr_body_paper7_res.md` (all MUST pass `0` failures, `0` warnings; include `> Automated posting by agentic team with human oversight.` once at the bottom of the PR body).
7. Commit cleanly, push branch to `origin`, open PR against `Foundation-0/math0` `main` (referencing `#369` cleanly in the PR body), verify LIVE PR body read-back passes `verify_apros_gate.py --dupes --strict` (`0/0`), wait up to 180s for CI checks (`gh pr checks`), and clean up `/tmp/ship_paper7_resolution_math0` and temp files.
8. Write a concise `<=20`-line receipt to:
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_openai_math_dec25/NANO_SHIP_PAPER7_RESOLUTION_RECEIPT.md`
   with exact PR URL, branch, commit SHA, file count, 3-flag parity result, `sha256sum -c` result, live `apros` gate result, and CI check statuses.
