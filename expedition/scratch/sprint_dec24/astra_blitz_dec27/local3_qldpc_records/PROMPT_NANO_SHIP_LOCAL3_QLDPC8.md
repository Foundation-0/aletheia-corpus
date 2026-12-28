# Task: Ship PR #46 — Eight Exact-Certified CSS qLDPC Code Improvements (`[[158,44,9]]` w=8 `kd^2/n = 1782/79` + 7 more) to `Foundation-0/math0`

You are a clean PR-shipping engineer. Ship the locally verified (`VERDICT: PASS (7/7)`) eight exact-certified CSS qLDPC code improvements deliverable (`[[158,44,9]]` w=8 `kd^2/n=1782/79`, `[[152,16,11]]` w=7, `[[120,12,11]]` w=7, `[[138,12,11]]` w=6, `[[96,16,9]]` w=8, `[[94,26,7]]` w=8, `[[118,10,10]]` w=6, `[[116,8,11]]` w=6 — 91 axiom-free `Init`-only Lean 4.37.1 theorems passing `leanchecker --fresh -v Astra`, C++ + dual 3-mode Python exact distance proof) to `Foundation-0/math0` under `studies/qldpc-eight-exact-css-improvements/`.

## Source Deliverable (READ-ONLY — NEVER mutate!)
- Source directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/local3_qldpc_records/deliverable/`
- Expected manifest: `53/53 OK` via `sha256sum -c SHA256SUMS` (54 files total including `SHA256SUMS`).

## Target Repo & Branch
- Target repo: `Foundation-0/math0`
- Target path inside repo: `studies/qldpc-eight-exact-css-improvements/`
- Branch name: `study/qldpc-eight-exact-css-improvements`
- Work ONLY in an isolated temporary clone under `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/pr46_math0_qldpc8/` (NEVER touch any existing repo checkout). Delete the temporary clone and body files after verification.

## Strict Rules
1. **Zero secrets, zero host paths (`[REDACTED_SECRET:unix_home_path]`), zero internal IDs** (`LPI-*`, `Track S*`, `SOP-*`, `CS-*`, `AUDIT-*`, `LOCAL3`, `PR #46`, `sprint_dec24`, `aletheia`), **zero model/vendor/CLI names**, and **zero em-dashes**.
2. **External Writing Gate (`apros`):** Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` first. Write a crisp, technical, Raz-voice PR title and PR body (NO em-dashes, NO stock openers, NO internal labels, NO model/vendor names). Scope honesty: state clearly that Lean 4.37.1 proves CSS commutation, exact ranks, row weights, and logical witnesses, while exact distance minimality is established by C++ and two independent 3-mode Python exhaustive searches. End the PR body with the single once-per-thread footer on its own line:
   `> Automated posting by agentic team with human oversight.`
3. Run the canonical gate on your PR body markdown file BEFORE opening the PR:
   `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py [REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/pr46_body.md --dupes --strict`
   Must exit 0 with 0 failures and 0 warnings!
4. Copy `deliverable/` cleanly (`cp -a`), verify NO `.lake/`, `__pycache__/`, `.pyc`, `.o`, or `.html` files exist, and verify `(cd studies/qldpc-eight-exact-css-improvements && sha256sum -c SHA256SUMS)` exits 0 with 53/53 OK.
5. Check `gh pr list --repo Foundation-0/math0 --state open` to ensure no duplicate PR exists. Commit cleanly, push `study/qldpc-eight-exact-css-improvements`, and open the PR against `main`.
6. **Live Read-Back Verification:** Fetch the live PR body via `gh pr view <num> --repo Foundation-0/math0 --json body -q .body > [REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/pr46_live_body.md` and run `verify_apros_gate.py [REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/pr46_live_body.md --dupes --strict` (must exit 0, 0 failures, 0 warnings!).
7. Check `gh pr checks <num> --repo Foundation-0/math0` (wait up to 90s if pending) and record exact CI status, PR URL, commit SHA, file count, and SHA256SUMS count.
8. Clean up `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/pr46_math0_qldpc8/`, `pr46_body.md`, and `pr46_live_body.md`.
9. Write your concise receipt to:
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/local3_qldpc_records/NANO_SHIP_LOCAL3_RECEIPT.md`.
