# W20-OPEN-PR-REVIEW-SWEEP: Fast Audit of All Open PR Reviews & Requested Changes Across Active Repos

You are running a fast, thorough GitHub PR review audit to find EVERY open PR authored by `ahrazzle` (or our active branches) that has received human/bot reviews, `CHANGES_REQUESTED`, inline review comments, or failing CI checks across our active repositories.

## 1. Repositories to Scan (Use `gh` CLI)
1. ALL open PRs in **`Moissanite-Labs/diffusion`**, **`Moissanite-Labs/interp`**, **`Moissanite-Labs/quant`**, **`Moissanite-Labs/train`**, **`Moissanite-Labs/kernels`**, **`Moissanite-Labs/hone`**, **`Moissanite-Labs/stack`**, plus any other `Moissanite-Labs/*` repo with open PRs (discover via `gh search prs --owner Moissanite-Labs --state open --limit 100 --json repository,number,title,url,author,updatedAt`).
2. ALL open PRs authored by `ahrazzle` across ALL repos (external & orgs):
   `gh search prs --author ahrazzle --state open --limit 100 --json repository,number,title,url,updatedAt`
   Make sure this covers `Moissanite-Labs/*`, `Foundation-0/*`, `1337isnot1337/*`, `lxe/inference-optimization`, `facebookresearch/atlas-lean`, `google-deepmind/formal-conjectures`, and any other repo where `ahrazzle` has open PRs!

## 2. For Every Open PR Found (Especially Recent / Active Repos & Any PR With Reviews!)
Inspect via `gh pr view <num> --repo <owner/repo> --json number,title,url,reviewDecision,reviews,comments,statusCheckRollup,mergeable,headRefName,updatedAt` and also fetch inline review threads (`gh api repos/<owner>/<repo>/pulls/<num>/comments --jq 'length'`) for PRs that have reviews or recent activity!
Focus highest detail on:
- **`Moissanite-Labs/diffusion`** (`#2`, `#3`, etc.)
- **`Moissanite-Labs/interp`** (`#37`, etc.)
- **`Moissanite-Labs/quant`** (`#207`, `#208`, etc.)
- **`Moissanite-Labs/*`** (any PR with reviews, `CHANGES_REQUESTED`, or comments)
- **`1337isnot1337/*`** (`bsd-further`, `solved-conjectures`, `cops`)
- **`lxe/inference-optimization`**
- **`facebookresearch/atlas-lean`**
- **`google-deepmind/formal-conjectures`**
- **`Foundation-0/math0`** (check if any PRs still have `CHANGES_REQUESTED` or unaddressed review comments!)

## 3. Deliverables
1. Write full actionable breakdown to:
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/REPORT_W20_OPEN_PR_REVIEWS.md`
   For EVERY PR that has unaddressed review feedback, `CHANGES_REQUESTED`, inline comments, merge conflicts, or failing CI:
   - Repo, PR #, URL, branch, `reviewDecision`, `mergeable`, failing checks
   - Exact reviewer login, timestamp, and **verbatim summary of every unaddressed review comment / requested change** (with file & line numbers!) so a fixer worker can fix it immediately without re-excavating!
2. Write a crisp `<=20 lines` receipt to:
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/RECEIPT_W20_OPEN_PR_REVIEWS.md`
   listing:
   - Total open PRs scanned across all repos
   - Exact list of EVERY PR needing review fixes (`owner/repo#num`, reviewer, `CHANGES_REQUESTED` / comment count, 1-line issue summary)
   - Any PRs that are `APPROVED` or clean & ready to merge!
