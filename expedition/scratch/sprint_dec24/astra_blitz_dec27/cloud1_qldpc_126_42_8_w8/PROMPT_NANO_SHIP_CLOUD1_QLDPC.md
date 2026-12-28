# Task: Ship PR #42 — Exact-Certified `[[126, 42, 8]]` Weight-8 CSS qLDPC Code to `Foundation-0/math0`

You are a clean PR-shipping engineer. Ship the locally verified (`VERDICT: PASS`) `[[126, 42, 8]]` weight-8 coupled quasi-cyclic CSS qLDPC code deliverable to `Foundation-0/math0` under `studies/qldpc-126-42-8-weight8/`.

## Source Deliverable (READ-ONLY — NEVER mutate!)
- Source directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/cloud1_qldpc_126_42_8_w8/deliverable/`
- Expected manifest: `21/21 OK` via `sha256sum -c SHA256SUMS` (22 files total including `SHA256SUMS`).

## Target Repo & Branch
- Target repo: `Foundation-0/math0`
- Target path inside repo: `studies/qldpc-126-42-8-weight8/`
- Branch name: `study/qldpc-126-42-8-weight8`
- Work ONLY in an isolated temporary clone under `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/pr42_math0_qldpc126/` (NEVER touch any existing repo checkout). Delete the temp clone after PR creation + CI check.

## Strict Rules
1. **Zero secrets, zero host paths (`[REDACTED_SECRET:unix_home_path]`), zero internal IDs** (`LPI-*`, `Track S*`, `SOP-*`, `CS-*`, `AUDIT-*`, `CLOUD1`, `PR #42`, `sprint_dec24`, `aletheia`, model/vendor/CLI names).
2. **External Writing Gate (`apros`):** Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` first. Write a crisp, technical, Raz-voice PR title and PR body (NO em-dashes, NO stock intros, NO internal IDs, NO model/vendor names, include honest qualification vs `[[128, 20, 12]]` `kd^2/n = 22.5` and honest decoder note) ending with the exact once-per-thread footer:
   `> Automated posting by agentic team with human oversight.`
3. Run the canonical gate on your PR body markdown file BEFORE opening the PR:
   `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py [REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/pr42_body.md --dupes --strict`
   Must exit 0 with 0 failures and 0 warnings!
4. Copy `deliverable/` cleanly (`cp -a`), verify NO `.lake/`, `__pycache__/`, `.pyc`, `.o`, or `.html` files exist, and verify `(cd studies/qldpc-126-42-8-weight8 && sha256sum -c SHA256SUMS)` prints 21/21 OK.
5. Check `gh pr list --repo Foundation-0/math0 --state open` to ensure no duplicate PR exists. Commit cleanly, push `study/qldpc-126-42-8-weight8`, and open the PR via `gh pr create`.
6. **Live Read-Back Verification:** Fetch the live PR body via `gh pr view <num> --repo Foundation-0/math0 --json body -q .body > [REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/pr42_live_body.md` and run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py [REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/pr42_live_body.md --dupes --strict` (must exit 0, 0 failures, 0 warnings!).
7. Check `gh pr checks <num> --repo Foundation-0/math0` (wait up to 90s if pending) and record exact CI status, PR URL, commit SHA, file count, and SHA256SUMS count.
8. Clean up `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/pr42_math0_qldpc126/`, `pr42_body.md`, and `pr42_live_body.md`.
9. Write your concise receipt to:
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/cloud1_qldpc_126_42_8_w8/NANO_SHIP_CLOUD1_RECEIPT.md`.
