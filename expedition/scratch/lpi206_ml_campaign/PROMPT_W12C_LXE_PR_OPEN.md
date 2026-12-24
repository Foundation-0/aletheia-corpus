# W12-C · Push & Open Verified PR on `lxe/inference-optimization` (`SOP-23`, PI-Approved)

PI explicitly approved: **"cleared for lxe PR as well"** (`2026-12-20`).

## Verified Local Repo & Draft (DO NOT Rewrite Verified Content!)
- Local repo: `scratch/lpi206_ml_campaign/lxe_inference_opt_repo`
- Verified branch: `feat/hamming-group-ball-and-dyadic-cathedral` @ `c6bb7e4dc8a9d087ae5838449e85b34f4d523a97` (author `Ahraz Arifuddin <ahraz.arifuddin@gmail.com>`)
- Verified PR draft (`apros`-compliant, CC0-explicit, zero internal IDs/host paths/secrets): `scratch/lpi206_ml_campaign/LXE_PR_DRAFT_READY.md`
- Pre-flight receipt: `scratch/lpi206_ml_campaign/RECEIPT_W8E_LXE_READY.md`

## Exact Step-by-Step Execution
1. Read `scratch/lpi206_ml_campaign/LXE_PR_DRAFT_READY.md` and `scratch/lpi206_ml_campaign/RECEIPT_W8E_LXE_READY.md`.
2. Inside `scratch/lpi206_ml_campaign/lxe_inference_opt_repo`:
   - Confirm current branch is `feat/hamming-group-ball-and-dyadic-cathedral`, HEAD is `c6bb7e4dc8a9d087ae5838449e85b34f4d523a97`, working tree is clean (`git status --short` empty).
   - Check if upstream `lxe/inference-optimization` `main` has moved (`git fetch origin main`); if there is any conflict with `main`, rebase cleanly onto `origin/main` (preserving author `Ahraz Arifuddin <ahraz.arifuddin@gmail.com>`) and re-run `node scripts/link-references.mjs`, `npm test`, and `npm run build` to confirm 100% PASS! If NO conflict, keep `c6bb7e4dc8a9` cleanly.
   - Check whether `ahrazzle/inference-optimization` fork already exists (`gh repo view ahrazzle/inference-optimization` standalone); if not, fork `lxe/inference-optimization` under `ahrazzle` (`gh repo fork lxe/inference-optimization --clone=false --remote=false` standalone).
   - Add/verify `fork` remote pointing to `https://github.com/ahrazzle/inference-optimization.git` (or SSH/gh auth remote matching local git config) and push `feat/hamming-group-ball-and-dyadic-cathedral` to `fork` (NO `--force`!).
   - Extract exact PR title & PR body from `LXE_PR_DRAFT_READY.md` into clean temp body file (verify zero `/home/` paths, zero internal IDs `SOP`/`LPI`/`W*-*`, zero secrets!), and open the PR against `lxe/inference-optimization` base `main` with head `ahrazzle:feat/hamming-group-ball-and-dyadic-cathedral` using standalone `gh pr create --repo lxe/inference-optimization --base main --head ahrazzle:feat/hamming-group-ball-and-dyadic-cathedral --title ... --body-file ...`.
   - Verify the live PR via `gh pr view <num> --repo lxe/inference-optimization --json url,number,state,mergeable,headRefOid`.
3. Update `cartography/UPSTREAM_PR_QUEUE.md` changing the `lxe/inference-optimization` row from `READY_FOR_PI_SIGNOFF` to `OPEN` with the live PR URL and number!
4. Write `scratch/lpi206_ml_campaign/RECEIPT_W12C_LXE_PR_LIVE.md` (<=15 lines: live PR URL, PR number, state, mergeable, head SHA, rebased yes/no, tests/build PASS, `UPSTREAM_PR_QUEUE.md` updated).
