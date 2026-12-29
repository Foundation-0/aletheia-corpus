# Ship Four Audited MIT PRs + One Unlicensed Repo Issue to `enuminous`

All four MIT patches passed independent cross-family blinded audit (`# VERDICT: PASS`) in:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_enuminous/BLINDED_AUDIT_ENUMINOUS_PRS.md` (SHA `f5977f215bd4`).
`enuminous/MMP` has no LICENSE file and is strictly `OPEN_ISSUE_ONLY_NO_LICENSE`.

## Exact Audited SHA-256 Pins (MUST VERIFY BEFORE TOUCHING GITHUB)
Verify these exact SHA-256 hashes on disk before applying or posting anything; abort immediately on any mismatch:
- `Tortoise`: `patch.diff` `fe20082b0f57fe097af6c3f70cef72420e5bb28f13091a6b8bb72db7e33f8c3a`, `pr_body.md` `057997a080f12c8d934b87eb1abccef33fe6f7b001986c6d527f662eaa5995d1`
- `EFMW-FULL`: `patch.diff` `80aece4bd466005f0ffbcc4488a91333123c3988e2475a69ac0f519acb598766`, `pr_body.md` `2d7f6d685b19977ea2919979f75acca22f8590f7c6be3d3c356b39e8e1017c88`
- `RSI`: `patch.diff` `9220530f4c51c3b27fd5f3c59bbe9d70a898737013c3e2714e07918daa623e03`, `pr_body.md` `5cdc5b89493236318bc4b531e0ed6603dab768f2c465dfd6967533318204e480`
- `Rotation`: `patch.diff` `a58279ec762bedf063200c8f1baff93104c0d054a96f77f4ef7fcd189d35c5f2`, `pr_body.md` `4ed662f37a7415dbb4781beead0193444004ab8ad159eae184e9ea55a0c94a4b`

Base dir: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_enuminous`

## Step 1: Ship the 4 MIT PRs (One Clean Fork + Branch + Commit + PR Each)
Use task-local workspace `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_enuminous/ship_work/` (NEVER `/tmp`).
Confirm `gh auth status` is active as `ahrazzle`.

For each `(repo, branch, title, commit_msg)`:
1. `Tortoise` | `fix/reject-target-leakage` | `Reject target column leakage in feature_columns` | `Reject target column leakage in TortoiseExperiment.run`
2. `EFMW-FULL` | `fix/case-sensitive-package-path` | `Fix case-sensitive src/efmw package directory path` | `Rename src/EFMW to src/efmw for case-sensitive filesystems`
3. `RSI` | `fix/frozen-demo-cli-hash` | `Sync stale rsi/cli.py hash in frozen_demo manifest` | `Update stale rsi/cli.py SHA-256 in frozen_demo manifest and SHA256SUMS`
4. `Rotation` | `fix/expansion-rate-underflow` | `Prevent underflow ZeroDivisionError in expansion_rate_squared` | `Avoid scale^2 underflow and overflow in expansion_rate_squared`

For each of the 4 MIT repos:
- Re-check `gh pr list --repo enuminous/<repo> --state open` is still empty.
- Ensure fork `ahrazzle/<repo>` exists (`gh repo fork enuminous/<repo> --clone=false` if needed).
- Clone `https://github.com/enuminous/<repo>.git` cleanly into `ship_work/<repo>` (full enough to push branch cleanly to `ahrazzle/<repo>`).
- `git checkout -b <branch>` from upstream default branch (`main`).
- Apply `pr_prep/<repo>/patch.diff` with `git apply`. Inspect `git status` and `git diff --stat` to confirm exact match.
- Stage all patch changes (`git add -A`) — confirm ZERO untracked junk/pycache.
- Commit with EXACT author identity and ZERO `Co-Authored-By`:
  `git -c user.name="shahid arifuddin" -c user.email="shahid@askaconsult.com" commit --author="shahid arifuddin <shahid@askaconsult.com>" -m "<commit_msg>"`
- Push branch to `https://github.com/ahrazzle/<repo>.git` (`git push -u fork <branch>`).
- Create PR against `enuminous/<repo>` default branch using `gh pr create --repo enuminous/<repo> --head ahrazzle:<branch> --base main --title "<title>" --body-file pr_prep/<repo>/pr_body.md`.
- Verify live PR:
  - Fetch live body via `gh pr view <url> --json body --jq .body > ship_work/<repo>_live_body.md` and run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py --dupes --strict ship_work/<repo>_live_body.md` (require `0` failures, `0` warnings).
  - Verify commit author/message (`git log -1 --format="%an <%ae> | %s | %b"`) has zero `Co-Authored-By`, zero host paths, zero internal IDs.

## Step 2: Open Clean GitHub Issue on `enuminous/MMP` (DO NOT FORK OR PUSH CODE)
Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` AND `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_enuminous/pr_prep/MMP/pr_body.md` first.
- Write a crisp, respectful GitHub issue body at `pr_prep/MMP/issue_body.md` (matching Raz's concise technical voice, British spelling where natural, ZERO em dashes, ZERO host paths, ZERO internal IDs, ZERO AI/model self-references):
  - Report the unbound identifier `f` in `MMP001A.lean` (`refinement_preserves_sufficiency` around line 147, missing `(f : X → Z)` binder before `(hf : FiberConstant p f)`).
  - Show the exact one-line fix (`(f : X → Z)`) and note that with Lean `4.19.0` (matching `lean-toolchain`) `MMP001A.lean` checks cleanly (`exit 0`, zero axioms on `refinement_preserves_sufficiency`, `PASS_BOUNDED_FINITE_CHECKS` on 11148 finite cases).
  - Note politely that `enuminous/MMP` currently has no `LICENSE` file on `main`, so we opened an issue rather than a pull request, and are happy to send a PR once a license is in place.
- Gate `pr_prep/MMP/issue_body.md` with `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py --dupes --strict pr_prep/MMP/issue_body.md` -> MUST pass `0` failures, `0` warnings!
- Confirm `gh issue list --repo enuminous/MMP --state open` is empty.
- Open issue: `gh issue create --repo enuminous/MMP --title "Missing (f : X -> Z) binder in MMP001A.lean:147 (plus license note)" --body-file pr_prep/MMP/issue_body.md`.
- Fetch live issue body and verify `verify_apros_gate.py --dupes --strict` returns `0/0`.

## Step 3: Cleanup, Ledger Update & Receipt
- Delete `ship_work/` completely (`rm -rf [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_enuminous/ship_work`) and confirm absent.
- Append the 4 live PR URLs and 1 live issue URL cleanly to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/UPSTREAM_PR_QUEUE.md` (read the tail of the file first to preserve exact table/section formatting).
- Write a concise receipt (`<= 35` lines) to:
  `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_enuminous/SHIP_ENUMINOUS_PRS_RECEIPT.md`
  containing: `# STATUS: SHIPPED`, table of all 5 live URLs, commit SHAs, verified live `apros 0/0` status, and `ship_work/` deleted confirmation.
