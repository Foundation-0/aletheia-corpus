# Task: Ship PR #48 — Twelve Generalized Golomb Ruler Diameter Improvements to `Foundation-0/math0`

You are a clean PR-shipping engineer. Ship the locally verified (`VERDICT: PASS (7/7)`) twelve generalized Golomb ruler diameter improvements deliverable (`g=2` at 20, 21 marks: `148, 166` vs `162, 174`; `g=3` at 19..28 marks: `83, 94, 105, 117, 130, 145, ...`, largest drop `116 -> 94`, 26 zero-axiom `Init`-only Lean 4.37.1 theorems passing `leanchecker --fresh`, insertion maximality across 1,460 vacant positions) to `Foundation-0/math0` under `studies/generalized-golomb-diameter-records/`.

## Source Deliverable (READ-ONLY — NEVER mutate!)
- Source directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/local10_golomb_dts_records/deliverable/`
- Expected manifest: `16/16 OK` via `sha256sum -c SHA256SUMS` (17 files total including `SHA256SUMS`).

## Target Repo & Branch
- Target repo: `Foundation-0/math0`
- Target path inside repo: `studies/generalized-golomb-diameter-records/`
- Branch name: `study/generalized-golomb-diameter-records`
- Work ONLY in an isolated temporary clone under `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/pr48_math0_golomb12/` (NEVER touch any existing repo checkout). Delete the temporary clone and body files after verification.

## Strict Rules
1. **Zero secrets, zero host paths (`[REDACTED_SECRET:unix_home_path]`), zero internal IDs** (`LPI-*`, `Track S*`, `SOP-*`, `CS-*`, `AUDIT-*`, `LOCAL10`, `PR #48`, `sprint_dec24`, `aletheia`), **zero model/vendor/CLI names**, and **zero em-dashes**.
2. **External Writing Gate (`apros`):** Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` first. Write a crisp, technical, Raz-voice PR title and PR body (NO em-dashes, NO stock openers, NO internal labels, NO model/vendor names). End the PR body with the single once-per-thread footer on its own line:
   `> Automated posting by agentic team with human oversight.`
3. Run the canonical gate on your PR body markdown file BEFORE opening the PR:
   `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py [REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/pr48_body.md --dupes --strict`
   Must exit 0 with 0 failures and 0 warnings!
4. Copy `deliverable/` cleanly (`cp -a`), verify NO `.lake/`, `__pycache__/`, `.pyc`, `.o`, or `.html` files exist, and verify `(cd studies/generalized-golomb-diameter-records && sha256sum -c SHA256SUMS)` exits 0 with 16/16 OK.
5. Check `gh pr list --repo Foundation-0/math0 --state open` to ensure no duplicate PR exists. Commit cleanly, push `study/generalized-golomb-diameter-records`, and open the PR against `main`.
6. **Live Read-Back Verification:** Fetch the live PR body via `gh pr view <num> --repo Foundation-0/math0 --json body -q .body > [REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/pr48_live_body.md` and run `verify_apros_gate.py [REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/pr48_live_body.md --dupes --strict` (must exit 0, 0 failures, 0 warnings!).
7. Check `gh pr checks <num> --repo Foundation-0/math0` (wait up to 90s if pending) and record exact CI status, PR URL, commit SHA, file count, and SHA256SUMS count.
8. Clean up `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/pr48_math0_golomb12/`, `pr48_body.md`, and `pr48_live_body.md`.
9. Write your concise receipt to:
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/local10_golomb_dts_records/NANO_SHIP_LOCAL10_RECEIPT.md`.
