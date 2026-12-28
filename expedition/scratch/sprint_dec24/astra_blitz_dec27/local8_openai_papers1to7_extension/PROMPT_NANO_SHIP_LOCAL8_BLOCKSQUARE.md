# Task: Ship PR #47 — Sharp BlockSquare Arrangement Thresholds (`84/84` Axiom-Free Lean 4.37.1 Theorems) to `Foundation-0/math0`

You are a clean PR-shipping engineer. Ship the locally verified (`VERDICT: PASS (7/7)`) BlockSquare arrangement sharp thresholds deliverable (exact least side $\lceil\sum_i\lceil 2\sqrt{n_i}\rceil/2\rceil$, sharp existing-square guarantee $\sum_i\sqrt{P_i}\le \sqrt{3}/2$, sharp obstruction `(3,5)` on side 4, dyadic rescue `(12,20)` on side 8, `84/84` completely axiom-free `Init`-only Lean 4.37.1 theorems passing `leanchecker --fresh BlockSquare`) to `Foundation-0/math0` under `studies/block-square-arrangement/`.

## Source Deliverable (READ-ONLY — NEVER mutate!)
- Source directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/local8_openai_papers1to7_extension/deliverable/`
- Expected manifest: `13/13 OK` via `sha256sum -c SHA256SUMS` (14 files total including `SHA256SUMS`).

## Target Repo & Branch
- Target repo: `Foundation-0/math0`
- Target path inside repo: `studies/block-square-arrangement/`
- Branch name: `study/block-square-arrangement`
- Work ONLY in an isolated temporary clone under `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/pr47_math0_blocksquare/` (NEVER touch any existing repo checkout). Delete the temporary clone and body files after verification.

## Strict Rules
1. **Zero secrets, zero host paths (`[REDACTED_SECRET:unix_home_path]`), zero internal IDs** (`LPI-*`, `Track S*`, `SOP-*`, `CS-*`, `AUDIT-*`, `LOCAL8`, `PR #47`, `sprint_dec24`, `aletheia`), **zero model/vendor/CLI names**, and **zero em-dashes**.
2. **External Writing Gate (`apros`):** Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` first. Write a crisp, technical, Raz-voice PR title and PR body (NO em-dashes, NO stock openers, NO internal labels, NO model/vendor names). End the PR body with the single once-per-thread footer on its own line:
   `> Automated posting by agentic team with human oversight.`
3. Run the canonical gate on your PR body markdown file BEFORE opening the PR:
   `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py [REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/pr47_body.md --dupes --strict`
   Must exit 0 with 0 failures and 0 warnings!
4. Copy `deliverable/` cleanly (`cp -a`), verify NO `.lake/`, `__pycache__/`, `.pyc`, `.o`, or `.html` files exist, and verify `(cd studies/block-square-arrangement && sha256sum -c SHA256SUMS)` exits 0 with 13/13 OK.
5. Check `gh pr list --repo Foundation-0/math0 --state open` to ensure no duplicate PR exists. Commit cleanly, push `study/block-square-arrangement`, and open the PR against `main`.
6. **Live Read-Back Verification:** Fetch the live PR body via `gh pr view <num> --repo Foundation-0/math0 --json body -q .body > [REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/pr47_live_body.md` and run `verify_apros_gate.py [REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/pr47_live_body.md --dupes --strict` (must exit 0, 0 failures, 0 warnings!).
7. Check `gh pr checks <num> --repo Foundation-0/math0` (wait up to 90s if pending) and record exact CI status, PR URL, commit SHA, file count, and SHA256SUMS count.
8. Clean up `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/pr47_math0_blocksquare/`, `pr47_body.md`, and `pr47_live_body.md`.
9. Write your concise receipt to:
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/local8_openai_papers1to7_extension/NANO_SHIP_LOCAL8_RECEIPT.md`.
