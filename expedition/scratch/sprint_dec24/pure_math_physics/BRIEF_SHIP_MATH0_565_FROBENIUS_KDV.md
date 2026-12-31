# Ship Sealed Study Bundle to `Foundation-0/math0` (`studies/frobenius_chain_ring_defect_moving_legs_and_kdv_cusp_kernel/`)

## Authoritative Inputs
1. Verified 9-file sealed bundle (DO NOT MODIFY any of these 9 files!):
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/frobenius_chain_ring_defect_moving_legs_and_kdv_cusp_kernel/`
2. Mandatory external writing skill (`apros` — READ BEFORE drafting the PR title/body!):
   `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`
   Gate: `python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict <file>` (MUST return `0 failure(s), 0 warning(s)`!).

## Exact Shipping Procedure
1. Shallow-clone `Foundation-0/math0` into `/dev/shm/ship_math0_565_$$`:
   `git clone --depth 1 https://github.com/Foundation-0/math0.git /dev/shm/ship_math0_565_$$`
2. Create branch:
   `git checkout -b feat/frobenius-chain-ring-defect-moving-legs-kdv-cusp-kernel`
3. Copy the exact 9 files into `studies/frobenius_chain_ring_defect_moving_legs_and_kdv_cusp_kernel/` (verify exact 9 files, `PYCACHE=0`, `sha256sum -c SHA256SUMS.txt` `8/8 OK`, `apros --dupes --strict README.md MANUSCRIPT.md` `0/0`, `0` internal/vendor/host-path leaks!).
4. Run live `--check` inside the cloned target directory (`TMPDIR=/dev/shm PYTHONDONTWRITEBYTECODE=1 python3 -I -B verify_bundle.py --root . --check`) and confirm `exit=0`, `0 B` stderr, and exact stdout SHA-256 `813d56500de69c325e6b056bf7608969fb26f8040a384a24838476e357dc19e2`!
5. Commit cleanly (NO internal IDs, NO model/vendor names, NO `/home/` paths in commit message!) and push branch:
   `git push -u origin feat/frobenius-chain-ring-defect-moving-legs-kdv-cusp-kernel`
6. Draft PR body in `/dev/shm/pr_body_565_$$.md` strictly following `apros` (Raz's voice, British spelling, zero em/en dashes, zero internal IDs like `LPI-`/`ASTRA-`/`OPUS-`/`SOL-`/`SOP-`/`EXP-Q`, zero model/vendor names, zero `/home/` paths, exact verified numbers from `MANUSCRIPT.md` / `BUNDLE_RECEIPT.json` / `CERTIFICATES.json`, exact reproduction command).
7. Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict /dev/shm/pr_body_565_$$.md` and fix until `0 failure(s), 0 warning(s)`!
8. Open the PR on `Foundation-0/math0` via `gh pr create --repo Foundation-0/math0 --base main --head feat/frobenius-chain-ring-defect-moving-legs-kdv-cusp-kernel --title "<clean apros title>" --body-file /dev/shm/pr_body_565_$$.md`.
9. Fetch the live PR body back (`gh pr view <PR_NUM> --repo Foundation-0/math0 --json body --jq .body > /dev/shm/live_pr_body_565_$$.md`) and run `verify_apros_gate.py --dupes --strict /dev/shm/live_pr_body_565_$$.md` (`0/0`!).
10. Clean up `/dev/shm/ship_math0_565_$$`, `/dev/shm/pr_body_565_$$.md`, and `/dev/shm/live_pr_body_565_$$.md`!
11. Write a concise `<=20`-line shipping receipt at:
    `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/SHIP_MATH0_565_PR_RECEIPT.md`
    containing: PR URL, PR number, branch name, commit SHA, `9` files / `8/8 OK`, live stdout SHA-256, staged+live `apros 0/0`, `PYCACHE=0`, `LEAKS=0`.
