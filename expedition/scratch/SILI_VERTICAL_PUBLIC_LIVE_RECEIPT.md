# `Moissanite-Labs/sili-vertical` — Live Public Release Receipt (`2026-12-05`)

- **Live Public URL:** `https://github.com/Moissanite-Labs/sili-vertical` (`HTTP 200`, `isPrivate: false`, `defaultBranchRef: main`)
- **Directive:** `ship-siliv-public` (`#6736`) following R2 clearance `verification/reports/AUDIT_SILI_VERTICAL_PUB_R2_DEC05.md` (`sha256:506d327d8b315a96c9d69f002b7a7fd6ae3c1e0b4aa2c9856362a4f174a33e95`, `CLEAR_FOR_PUBLIC_FLIP`, `P0: 0 | P1: 0 | P2: 6`)
- **Timestamp (UTC):** `2026-12-05 15:59Z`
- **Spend:** `$0.00` (standalone `git`/`gh` release operations only)

---

## 1. Pre-Flip Backup & Local Checkout Integrity

| Check | Target | Verified Result |
| :--- | :--- | :--- |
| **Backup Bundle Verify** | `$HOME/Projects/expedition/scratch/sili_vertical_prepub_backup.bundle` | `git bundle verify` **OK** (`sha256:ccffaa875838cba53a863b6aebf441da58ff2c4165d9d85e9b74e07a136d9b76`, `6` refs, complete `sha1` history) |
| **Orphan Release Commit** | `$HOME/Projects/expedition/repos/sili-vertical` `release/public-clean` | `6cc10d20c31c01435cbdaf9f3b5b7b8b2393561d` (`1` commit, `0` parents, `24` tracked files) |
| **Local `main` Sync** | `$HOME/Projects/expedition/repos/sili-vertical` `main` | `6cc10d20c31c01435cbdaf9f3b5b7b8b2393561d` checked out, tracking `origin/main` (`status -sb`: `## main...origin/main`) |
| **Source Metadata Spec** | `$HOME/Projects/expedition/scratch/SILI_VERTICAL_PUBLIC_ISSUE1.md` | `sha256:2811e3a264baca9b3e3a805e9870cd3cad52b78c0c9353d6bbaf4fef6cf192c1`, `aletheia audit-check --safety-scan --include-host-hygiene PASS` |

---

## 2. Pre-Flip Sanitization Sequence Executed

1. **Force-Pushed Clean 1-Commit `main`:** `git -C $HOME/Projects/expedition/repos/sili-vertical push --force origin release/public-clean:refs/heads/main` (`d092a47...6cc10d2`).
2. **Deleted Remote Internal Branch:** `git -C $HOME/Projects/expedition/repos/sili-vertical push origin --delete feat/track2b-v5-adapters` (`- [deleted] feat/track2b-v5-adapters`), followed by `git fetch --prune origin`.
3. **Updated Repository Description:** Set `Moissanite-Labs/sili-vertical` description from `SILI_VERTICAL_PUBLIC_ISSUE1.md` Section 1 (`Vertical C11/AVX2 + zero-spill CUDA sm_86 quantised MoE runtime, .slqw v4/v5 multi-family adapters & packer, and Pure-Init Lean 4.36.0 (17/17 [] axioms) causal controller for 8 GiB GPUs.`).
4. **Sanitized Issue `#1` & Permanently Deleted Prior Internal Comment:**
   - Executed `DELETE` on `repos/Moissanite-Labs/sili-vertical/issues/comments/7434902897` (prior private comment carrying `R2`/`R3`/`R5` and panel model names).
   - Updated Issue `#1` (`gh issue edit 1`) to clean `SILI_VERTICAL_PUBLIC_ISSUE1.md` Sections 2–3 title/body (`Verification Baseline & Open Hardening Notes (C11/CUDA sm_86, .slqw v4/v5, Lean 4.36.0)`).
   - Posted clean verification receipt comment (`https://github.com/Moissanite-Labs/sili-vertical/issues/1#issuecomment-7440899688`, node `IC_kwDOWHniy88AAAABu4MeaA`) from `SILI_VERTICAL_PUBLIC_ISSUE1.md` Section 4.
   - *Transparency note:* Because GitHub provides no API to delete historical issue-body revisions (`UserContentEdit`) while preserving issue number `#1`, updating Issue `#1` in place retains GitHub's standard `RenamedTitleEvent` (`38325630070`) and prior private-push `[PRE-AUDIT / TEAM-OPEN]` body revision (`userContentEdits.totalCount: 2`), which contains zero `#6463`/`EXP-*`/`Track *`/host-path/secret tokens; comment `7434902897` was deleted completely (`0` comment edit history).
5. **Flipped Visibility Public:** Executed standalone `gh repo edit Moissanite-Labs/sili-vertical --visibility public --accept-visibility-change-consequences`.

---

## 3. Live Public Post-Flip Verification

| Live Check | Endpoint / Command | Verified State |
| :--- | :--- | :--- |
| **Visibility & URL** | `gh repo view Moissanite-Labs/sili-vertical --json url,isPrivate,description,defaultBranchRef` | `url: https://github.com/Moissanite-Labs/sili-vertical`, **`isPrivate: false`**, `defaultBranchRef: main`, clean `SILI_VERTICAL_PUBLIC_ISSUE1.md` description |
| **HTTP Public Reachability** | `curl -sS -o /dev/null -w "%{http_code}\n"` on repo & `issues/1` | Repo `200`, Issue `#1` `200` |
| **Anonymous Git Remote** | `GIT_TERMINAL_PROMPT=0 GIT_ASKPASS=/bin/true git ls-remote https://github.com/Moissanite-Labs/sili-vertical.git` | `6cc10d20c31c01435cbdaf9f3b5b7b8b2393561d HEAD` and `refs/heads/main` ONLY |
| **Remote Branches & Refs** | `gh api repos/Moissanite-Labs/sili-vertical/branches` & `.../git/refs` | ONLY `main` (`refs/heads/main`) @ `6cc10d20c31c01435cbdaf9f3b5b7b8b2393561d`; `0` non-`main` branches |
| **Remote Commit Graph** | `gh api repos/Moissanite-Labs/sili-vertical/commits` & `commits/6cc10d20.../files` | `1` commit, `parents: []`, `24` files |
| **Tags / PRs / Releases / Actions / Deployments** | `gh api` across `tags`, `pulls?state=all`, `releases`, `actions/runs`, `deployments` | `tags=[]`, `pulls=[]`, `releases=[]`, `actions/runs=0`, `deployments=[]` |
| **SPDX Licence** | `gh api repos/Moissanite-Labs/sili-vertical/license --jq .license.spdx_id` | `Apache-2.0` |
| **Code Scanning Setup** | `gh api repos/Moissanite-Labs/sili-vertical/code-scanning/default-setup --jq .state` | `not-configured` |
| **Live Issue `#1` & Comments** | `gh issue view 1 -R Moissanite-Labs/sili-vertical` & `.../issues/1/comments` | `OPEN`, clean `apros` title/body + single clean comment `7440899688`; `0` internal IDs (`#6463`, `EXP-*`, `Track *`, or old comment `7434902897`) |
