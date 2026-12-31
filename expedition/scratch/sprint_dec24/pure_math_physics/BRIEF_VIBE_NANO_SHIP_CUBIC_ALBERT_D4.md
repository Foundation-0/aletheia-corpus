# Ship Audited Study Bundle to `Foundation-0/math0`: `studies/cubic_surface_27_lines_albert_d4_lifting_obstruction/`

## Mandatory Reading FIRST
Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` before drafting the PR body!
Gate script: `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py`

## Mission
Ship a clean Pull Request to `Foundation-0/math0` from a fresh shallow clone in `/dev/shm/ship_math0_cubic_albert_d4` (NEVER modify any repo checkout outside `/dev/shm`!):
- Source directory (exact 9 files): `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/cubic_surface_27_lines_albert_d4_lifting_obstruction/`
- Target path in repo: `studies/cubic_surface_27_lines_albert_d4_lifting_obstruction/`
- Branch: `feat/cubic-surface-27-lines-albert-d4-lifting-obstruction`
- Title: `Add exact 27 lines, split Albert cubic norm, and D4 signed W(E6) lifting obstruction study`

## Strict Shipping Procedure
1. `rm -rf /dev/shm/ship_math0_cubic_albert_d4 && git clone --depth 1 https://github.com/Foundation-0/math0.git /dev/shm/ship_math0_cubic_albert_d4`
2. Check `gh pr list -R Foundation-0/math0 --state all --limit 40` to verify `studies/cubic_surface_27_lines_albert_d4_lifting_obstruction` does not already exist on `main` or an open PR.
3. Read the bundle's `README.md`, `BUNDLE_RECEIPT.json`, and `CERTIFICATES.json` top keys so EVERY exact figure and SHA in the PR body comes directly from the live bundle (zero stale figures!).
4. Create branch `feat/cubic-surface-27-lines-albert-d4-lifting-obstruction`, copy ONLY the 9 files into `studies/cubic_surface_27_lines_albert_d4_lifting_obstruction/`, verify `find studies/cubic_surface_27_lines_albert_d4_lifting_obstruction -type f | wc -l == 9`, `PYCACHE=0`, and `(cd studies/cubic_surface_27_lines_albert_d4_lifting_obstruction && sha256sum -c SHA256SUMS.txt)` passes `8/8`.
5. Draft PR body in `/dev/shm/pr_body_cubic_albert_d4.md` in Raz's crisp voice (NO internal IDs like `LPI-`, `SOP-`, `ASTRA-`, `OPUS-`, `SOL-`, `Track S`, `AUDIT-`; NO model/vendor/CLI names; NO `/home/` paths; NO em-dashes `—` or en-dashes `–`!). Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict /dev/shm/pr_body_cubic_albert_d4.md` -> MUST pass `0` failures, `0` warnings!
6. Commit, `git push -u origin feat/cubic-surface-27-lines-albert-d4-lifting-obstruction`, open PR with `gh pr create -R Foundation-0/math0 --base main --head feat/cubic-surface-27-lines-albert-d4-lifting-obstruction --title "Add exact 27 lines, split Albert cubic norm, and D4 signed W(E6) lifting obstruction study" --body-file /dev/shm/pr_body_cubic_albert_d4.md`.
7. Fetch live PR body back with `gh pr view <num> -R Foundation-0/math0 --json body -q .body > /dev/shm/live_pr_cubic_albert_d4.md` and re-run `verify_apros_gate.py --dupes --strict /dev/shm/live_pr_cubic_albert_d4.md` -> MUST pass `0/0`!
8. Clean up `/dev/shm/ship_math0_cubic_albert_d4`, `/dev/shm/pr_body_cubic_albert_d4.md`, `/dev/shm/live_pr_cubic_albert_d4.md`.
9. Write a concise `<= 14`-line receipt with PR number, URL, commit SHA, `8/8` SHA check, live stdout SHA (`8c2d6e241cc2`), and staged+live `apros 0/0` confirmations to:
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/SHIP_CUBIC_ALBERT_D4_PR_RECEIPT.md`
