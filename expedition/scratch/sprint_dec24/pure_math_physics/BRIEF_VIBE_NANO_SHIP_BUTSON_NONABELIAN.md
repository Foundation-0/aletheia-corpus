# Ship Public Org PR: `Foundation-0/math0` (`studies/butson_nonabelian_group_cores_bh15_bh17/`)

## Authoritative Inputs
1. Sealed 9-file study bundle (ALREADY audited `P0:0 | P1:0 | P2:12`, polished, resealed, and spot-checked with live stdout SHA `12a984599d50`):
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/butson_nonabelian_group_cores_bh15_bh17/`
2. Fix receipt (for exact numbers in PR body):
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/FIX_BUTSON_NONABELIAN_R1_RECEIPT.md`
3. Mandatory external writing skill (`apros` — READ BEFORE writing the PR title/body!):
   `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`
   Gate: `python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict <file>`

## Mission (Work Cleanly in `/dev/shm` Shallow Clone!)
1. Verify NO duplicate PR or directory already exists in `Foundation-0/math0` (`gh pr list --repo Foundation-0/math0 --state all --limit 10 --json number,title,headRefName`).
2. Create a clean shallow clone in `/dev/shm/ship_math0_butson_nonabelian`:
   `rm -rf /dev/shm/ship_math0_butson_nonabelian && git clone --depth 1 https://github.com/Foundation-0/math0.git /dev/shm/ship_math0_butson_nonabelian`
   Create branch: `git checkout -b feat/butson-nonabelian-group-cores-bh15-bh17`
3. Copy ONLY the exact 9 sealed files into `studies/butson_nonabelian_group_cores_bh15_bh17/` (verify `find studies/butson_nonabelian_group_cores_bh15_bh17 -type f | wc -l` == `9`, `PYCACHE=0`, `sha256sum -c SHA256SUMS.txt` == `8/8 OK`, `apros --dupes --strict` == `0/0` on `README.md` & `MANUSCRIPT.md`, zero `/home/` paths, zero internal IDs or vendor/model names).
4. Commit cleanly (standard concise commit message in clean technical prose — zero internal IDs/model names) and push branch `feat/butson-nonabelian-group-cores-bh15-bh17` to `origin`.
5. Draft PR body to `/dev/shm/pr_body_butson_nonabelian.md` following `apros` strictly (Raz's clear, precise prose; British or clean consistent academic spelling; NO em/en dashes; NO internal IDs like `SOL-40`/`OPUS114`/`LPI-`/`EXP-Q`/`SOP-`; NO model/vendor names; NO `/home/` paths; state exact scope: twelfth-root bordered Butson cores `BH(15,12)` & `BH(17,12)`, exact group census `{6:2, 14:2, 16:14}`, 49-entry witness, twisted control `N=9, K=C4, h=2`, unpinned `N=7` control, 3-mode + RO copy shared stdout SHA `12a984599d50`, `crash_as_kill=0`).
6. Run `apros --dupes --strict` on `/dev/shm/pr_body_butson_nonabelian.md` until `0 failure(s), 0 warning(s)`.
7. Open PR on `Foundation-0/math0` (`gh pr create --repo Foundation-0/math0 --base main --head feat/butson-nonabelian-group-cores-bh15-bh17 --title "..." --body-file /dev/shm/pr_body_butson_nonabelian.md`).
8. Immediately fetch the live PR body (`gh pr view <num> --repo Foundation-0/math0 --json body -q .body > /dev/shm/live_pr_body_butson.md`) and run `apros --dupes --strict /dev/shm/live_pr_body_butson.md` (MUST pass `0/0` live!).
9. Clean up `/dev/shm/ship_math0_butson_nonabelian`, `/dev/shm/pr_body_butson_nonabelian.md`, `/dev/shm/live_pr_body_butson.md`.
10. Write a concise `<=18`-line receipt at:
    `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/SHIP_BUTSON_NONABELIAN_PR_RECEIPT.md`
    recording: PR URL & number, branch name, commit SHA, exact file count (`9`), `8/8 SHA`, `PYCACHE=0`, staged+live `apros 0/0`, and live stdout SHA `12a984599d50`.
