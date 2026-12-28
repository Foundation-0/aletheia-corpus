You are shipping an already independently audited (7/7 PASS) pure-mathematics deliverable to `Foundation-0/math0`.

### Source Deliverable (READ-ONLY — do NOT modify the source directory!)
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz2_dec27/local51_fast_ultra_budnitz_and_qldpc_break150/deliverable`
- Verified `99/99` files in `SHA256SUMS`, `95` zero-axiom Init-only Lean 4.37.1 theorems (`4/4` modules `leanchecker --fresh` PASS), `626`-entry Budnitz portal audit, `[[990,110,22]]` (`w=6`, `53.78`), Break-65 `[[6660,740,25]]` (`69.44444`) & cyclic product (`82.87277`), Break-150 `[[6448,1616,26]]` (`169.41935`) & cyclic product (`171.90123`), `124` tamper checks, `0/0` strict `apros` on all 3 markdown docs.

### Target Repo & Branch
- Repo: `Foundation-0/math0`
- Branch: `feat/qldpc-rectangular-products-and-budnitz-audit` (branch fresh off `origin/main`)
- First check existing `Foundation-0/math0` directory conventions and CI workflows (e.g., `experiments/` or `research/` or `studies/` and whether any `README.md`/index script exists!). Place the deliverable in the canonical experiment/study directory matching recent merged/open PRs in `Foundation-0/math0` (for example `experiments/qldpc-rectangular-products-and-budnitz-audit/`, or match whatever top-level folder recent PRs use — inspect `git log -n 10 --stat` and `.github/workflows/`!).
- Exclude any `.log`, `AUDIT_FLASH_*`, `PROMPT_*`, `NANO_SHIP_*` files — copy ONLY the exact 99 hashed files + `SHA256SUMS` (100 files total) from the source deliverable!

### Exact Protocol
1. Clone `Foundation-0/math0` into `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/pr91_math0_qldpc_budnitz`.
2. Inspect `git log -n 8 --stat` and `.github/workflows/` to match directory layout and any index/README requirement.
3. Verify source baseline `sha256sum -c SHA256SUMS` is `99/99 OK` before copying.
4. Copy the exact 100 files (99 hashed + `SHA256SUMS`) into the chosen folder inside the clone. Confirm zero `__pycache__`, `.o`, `.lake/`, or ELF binaries; preserve only `reproduce.sh` exec bit if set.
5. Check hygiene across all added files (excluding external URLs inside `data/portal/*.jsonl`): ZERO internal IDs (`LOCAL51`, `local51`, `sprint_dec`, `LPI-`, `EXP-Q`, `SOP-`, `Track S`, `[REDACTED_SECRET:unix_home_path]`, `Co-Authored-By`, vendor/model/CLI names).
6. Run `python3 -I -B "$HOME/.agents/skills/apros/scripts/verify_apros_gate.py" <file> --dupes --strict` on every `.md` file in the copied deliverable (must be `0` failures, `0` warnings).
7. Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` briefly and draft a crisp, honest PR body `/tmp/pr91_body.md` in Raz's voice (British/clean prose, zero em dashes, zero internal IDs, zero `/home/` paths, zero `.html` links, zero vendor/model/CLI names, explicit scope limits: Break-65/150 codes have `n > 1,600`, only `[[990,110,22]]` fits schema `n <= 1,000`, formal proofs cover finite algebraic identities and do not claim exhaustive lower bounds). End with exactly one footer line:
   `> Automated posting by agentic team with human oversight.`
   Run `verify_apros_gate.py /tmp/pr91_body.md --dupes --strict` (`0/0` required!).
8. Stage via `git add -f`, commit with `git commit --author="shahid arifuddin <shahid@askaconsult.com>"` (zero `Co-Authored-By` trailer!).
9. Verify `git archive HEAD:<dest_rel_path> | tar -x -C /tmp/pr91_check && (cd /tmp/pr91_check && sha256sum -c SHA256SUMS)` passes **99/99 OK**!
10. Push branch `git push -u origin feat/qldpc-rectangular-products-and-budnitz-audit` and open PR with `gh pr create --repo Foundation-0/math0 --head feat/qldpc-rectangular-products-and-budnitz-audit --base main --title "..." --body-file /tmp/pr91_body.md`.
11. Re-fetch live PR body via `gh pr view <PR_NUM> --repo Foundation-0/math0 --json body -q .body > /tmp/pr91_live.md` and run `verify_apros_gate.py /tmp/pr91_live.md --dupes --strict` (`0/0` required!).
12. Watch CI via `gh pr checks <PR_NUM> --repo Foundation-0/math0 --watch` (up to 5 min). Fix any index/CI formatting issue cleanly if triggered, re-verify archive & gate, and push.
13. Clean up `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/pr91_math0_qldpc_budnitz` (`chmod -R u+w` first), `/tmp/pr91_body.md`, `/tmp/pr91_live.md`, `/tmp/pr91_check`. Re-verify source tree `sha256sum -c SHA256SUMS` is still `99/99 OK` untouched.
14. Write a concise receipt (`<=35` lines) to:
    `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz2_dec27/local51_fast_ultra_budnitz_and_qldpc_break150/NANO_SHIP_LOCAL51_RECEIPT.md`
    with PR URL, branch, commit SHA, path in repo, `99/99` archive check, `apros` 0/0 live check, and CI check status.
