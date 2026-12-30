# Ship Verified `KrawtchoukZero` Study to `Foundation-0/math0` + Comment on `google-deepmind/formal-conjectures#12691`

All 7 blinded audit gates passed (`BLINDED_AUDIT_KRAWTCHOUK_ZERO_V4.md`: `# VERDICT: PASS`, `SHA256SUMS` SHA-256 `149f90964929405c5084780d7b8051c5500aab840b1d8214a7037aff729c83cd`). Standing PI approvals cover our public org `Foundation-0/math0` (`SOP-11b`) and verified 3rd-party peer comments (`LPI-416`).

Inputs (READ-ONLY — NEVER modify `deliverable/`):
- Deliverable: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/opus56_krawtchouk_zero/deliverable`
- Comment template (`apros 0/0`): `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/opus56_krawtchouk_zero/FORMAL_CONJECTURES_12691_COMMENT.md`

## Exact Steps
1. Verify `cd [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/opus56_krawtchouk_zero/deliverable && sha256sum -c --strict SHA256SUMS` exits 0 and `sha256sum SHA256SUMS` matches `149f90964929405c5084780d7b8051c5500aab840b1d8214a7037aff729c83cd`.
2. Clone `Foundation-0/math0` into task-local `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/opus56_krawtchouk_zero/ship_work/math0` (NEVER `/tmp`).
3. Inspect the most recent merged/open PR style (`gh pr view 450 --repo Foundation-0/math0 --json files,title,body`, plus `.github/workflows/` and `studies/` in the clone) so `studies/krawtchouk-zero/` follows the exact spotless `math0` convention (check if any CI manifest/index needs an entry or if standalone `studies/krawtchouk-zero/` matches `#450`!).
4. Create branch `study/krawtchouk-zero` from `main`. Copy `deliverable/` cleanly into `studies/krawtchouk-zero/` (`cp -a`, excluding any stray `.lake`/`__pycache__`). Verify `cd studies/krawtchouk-zero && sha256sum -c --strict SHA256SUMS` exits 0 with all 21 entries OK.
5. Verify zero `/home/`, `/Users/`, internal IDs (`LPI-*`, `SOP-*`, `Track S*`, `EXP-Q*`, `CS-*`, `KG-*`, `AUDIT-*`), em dashes (`—`), or secrets in all staged files.
6. Commit with:
   - `GIT_AUTHOR_NAME="shahid arifuddin"` `GIT_AUTHOR_EMAIL="shahid@askaconsult.com"`
   - `GIT_COMMITTER_NAME="shahid arifuddin"` `GIT_COMMITTER_EMAIL="shahid@askaconsult.com"`
   - Commit message: `Add KrawtchoukZero Lean 4 study for MathOverflow 515696` (ZERO `Co-Authored-By`!)
7. Draft a concise, `apros 0/0` PR body at `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/opus56_krawtchouk_zero/math0_pr_body.md` (run `verify_apros_gate.py --dupes --strict` -> MUST be `0/0`!). Push branch `study/krawtchouk-zero` to `origin` and open PR against `Foundation-0/math0` `main`. Record live PR URL (`MATH0_PR_URL`) and PR number!
8. Wait briefly (check `gh pr checks <PR_NUM> --repo Foundation-0/math0` — wait up to ~90s if fast checks are finishing, or record exact check status).
9. Prepare the live comment for `google-deepmind/formal-conjectures#12691`:
   - First check `gh pr view 12691 --repo google-deepmind/formal-conjectures --json state,title,url,comments` to verify PR #12691 exists and we have NOT already posted a comment on it.
   - Create `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/opus56_krawtchouk_zero/live_fc12691_comment.md` from `FORMAL_CONJECTURES_12691_COMMENT.md`, updating ONLY the first 2 lines so it links the actual live `MATH0_PR_URL` (e.g., `I opened a Lean 4 study, \`KrawtchoukZero\`, of the coefficient in \`Mathoverflow515696.coeff_ne_zero\` at \`studies/krawtchouk-zero\`: [Foundation-0/math0#<N>](<MATH0_PR_URL>).`).
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py --dupes --strict [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/opus56_krawtchouk_zero/live_fc12691_comment.md` -> MUST exit 0 with `0 failure(s), 0 warning(s)` and ZERO em dashes / host paths / internal IDs!
   - Post the comment via `gh pr comment 12691 --repo google-deepmind/formal-conjectures --body-file .../live_fc12691_comment.md` and record the live comment URL!
10. Re-fetch BOTH the live `Foundation-0/math0` PR body AND the live `formal-conjectures#12691` comment body via `gh` and run `verify_apros_gate.py --dupes --strict` on BOTH -> confirm `0/0` on both!
11. Delete `ship_work/` completely (`rm -rf .../ship_work`).
12. Update `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/UPSTREAM_PR_QUEUE.md` with the live `Foundation-0/math0` PR URL + commit SHA and live `formal-conjectures#12691` comment URL!

## Output
Write a concise receipt (`<= 25 lines`) to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/opus56_krawtchouk_zero/SHIP_KRAWTCHOUK_ZERO_RECEIPT.md`
containing `# STATUS: SHIPPED`, live `Foundation-0/math0` PR URL & commit SHA & CI check status, live `formal-conjectures#12691` comment URL, live re-fetched `apros` scores (`0/0` on both), `ship_work` removed, and `UPSTREAM_PR_QUEUE.md` updated.
