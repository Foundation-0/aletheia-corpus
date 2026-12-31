# Ship Two Audited Study Bundles to `Foundation-0/math0` (Two Separate PRs)

## Mandatory Reading FIRST
Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` before drafting either PR body!
Gate script: `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py`

## Mission
Ship TWO clean, separate Pull Requests to `Foundation-0/math0` (one PR per study, each from a fresh shallow clone in `/dev/shm` — NEVER modify any repo checkout outside `/dev/shm`!):

### PR 1: `studies/zeckendorf_r_family_and_dvr_smith_bounds/`
- Source directory (exact 9 files): `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/zeckendorf_r_family_and_dvr_smith_bounds/`
- Branch: `feat/zeckendorf-r-family-and-dvr-smith-bounds`
- Clone dir: `/dev/shm/ship_math0_zeckendorf_smith`
- Title: `Add exact Zeckendorf r-family periodic-return and DVR Smith excess bounds study`
- Summary facts (read the bundle's `README.md` & `BUNDLE_RECEIPT.json` for exact figures): Exact integer/rational two-engine study establishing Zeckendorf $r$-family periodic-return laws and discrete-valuation-ring Smith excess bounds across rank 2 and rank 3 primitive frames, including non-primitive contrast cases, 34 paired math rejections (`unit_check_kills=0`), 36 certificate rejections, 28 dynamic crash controls (`crash_as_kill=0`), 54 purity-scanner controls, and 3-mode byte-identical stdout SHA `e74289b9a898`.

### PR 2: `studies/quadratic_beta_smith_and_phi_conductor_laws/`
- Source directory (exact 9 files): `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/quadratic_beta_smith_and_phi_conductor_laws/`
- Branch: `feat/quadratic-beta-smith-and-phi-conductor-laws`
- Clone dir: `/dev/shm/ship_math0_quadratic_beta`
- Title: `Add exact quadratic metallic beta-expansion Smith and golden-ratio conductor laws study`
- Summary facts (read the bundle's `README.md` & `BUNDLE_RECEIPT.json` for exact figures): Exact integer/rational two-engine study of metallic quadratic unit $\beta^2 = m\beta + 1$ (norm $-1$) periodic-return Smith laws (explicitly contrasting the norm-$+1$ unit $\beta = \varphi^2$), plus the exact golden-ratio $\varphi$ conductor-penalty law across 1,287 grid rows (including repeated-prime factors $v_p(f) \ge 2$ up to odd $h \le 25$), crediting Schmidt (1980) and Ito & Rao (2005), with 30 paired semantic rejections, 56 purity-scanner controls, dynamic crash controls (`crash_as_kill=0`), and 3-mode byte-identical stdout SHA `172fdd1418a7`.

## Strict Shipping Procedure (Execute for EACH PR!)
1. `rm -rf <clone_dir> && git clone --depth 1 https://github.com/Foundation-0/math0.git <clone_dir>`
2. Check `gh pr list -R Foundation-0/math0 --state all --limit 40` to verify neither study path already exists on `main` or an open PR.
3. Create branch, `mkdir -p <clone_dir>/studies/<slug>`, copy ONLY the 9 files (`cp <src>/* <clone_dir>/studies/<slug>/`), verify `find <clone_dir>/studies/<slug> -type f | wc -l == 9`, `PYCACHE=0`, and `(cd <clone_dir>/studies/<slug> && sha256sum -c SHA256SUMS.txt)` passes `8/8`.
4. Draft PR body in `/dev/shm/pr_body_<slug>.md` in Raz's crisp voice (NO internal IDs like `LPI-`, `SOP-`, `ASTRA-`, `OPUS-`, `SOL-`, `Track S`, `AUDIT-`; NO model/vendor/CLI names; NO `/home/` paths; NO em-dashes `—` or en-dashes `–`!). Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict /dev/shm/pr_body_<slug>.md` -> MUST exit `0` (`0` failures, `0` warnings)!
5. Commit, `git push -u origin <branch>`, open PR with `gh pr create -R Foundation-0/math0 --base main --head <branch> --title "..." --body-file /dev/shm/pr_body_<slug>.md`.
6. Fetch live PR body back with `gh pr view <num> -R Foundation-0/math0 --json body -q .body > /dev/shm/live_pr_<slug>.md` and re-run `verify_apros_gate.py --dupes --strict /dev/shm/live_pr_<slug>.md` -> MUST pass `0/0`!
7. Clean up `/dev/shm/ship_math0_*` and `/dev/shm/pr_body_*` `/dev/shm/live_pr_*`.
8. Write a concise `<= 16`-line receipt with both PR numbers, URLs, commit SHAs, `8/8` SHA checks, and staged+live `apros 0/0` confirmations to:
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/SHIP_MATH0_559_560_PR_RECEIPT.md`
