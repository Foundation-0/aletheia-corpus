# Collaborator & Org-PR Pulse (Iteration 3 — Fast Read-Only Check)

SINGLE agent; 0 workflow tools. Read-only GitHub status sweep using `gh` CLI (do NOT edit any repo, do NOT push, do NOT open or comment on any PR!).

## Required Checks
1. **Open Peer PRs & Maintainer Comments:**
   - Check state, mergeable status, and any reviews/comments on:
     - `1337isnot1337/alpoge-lean-deobfuscated` PRs `#410` and `#415` (plus list count of ALL open PRs authored by `ahrazzle` on `1337isnot1337/alpoge-lean-deobfuscated`, and current `main` HEAD SHA + latest 3 commits on `main`).
     - `mgpai22/math` PR `#1` (state, reviews/comments, and current `main` HEAD SHA).
2. **Collaborator Fresh Solves Check (`SOP-10`):**
   - Check latest 3 commits on `1337isnot1337/solved-conjectures` (note if HEAD changed vs `main` from earlier today) and list any brand-new public repos updated in the last 48h under `1337isnot1337` and `mgpai22` (`isPrivate==false`).
3. **Today's 9 Shipped Pure-`Init` Lean PRs CI Status:**
   - Check state + CI check rollup (`PASS`/`FAIL`/`PENDING`) for:
     - `aska-physical/optifab` `#39`, `#40`, `#41`
     - `Foundation-0/math0` `#127`
     - `Foundation-0/aletheia` `#161`, `#162`
     - `Foundation-0/continuum` `#78`, `#79`
     - `Moissanite-Labs/siliquant` `#192`
4. **Write Receipt:**
   Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/collab_pulse3_receipt.txt` (`<= 25` lines) with exact key=value lines:
   ```
   ALPOGE_MAIN_SHA=<sha>
   ALPOGE_OPEN_BY_US=<count>
   ALPOGE_PR410=<state + review summary>
   ALPOGE_PR415=<state + review summary>
   MGPAI_PR1=<state + review summary>
   MGPAI_MAIN_SHA=<sha>
   SOLVED_CONJ_HEAD=<sha + latest commit subject>
   NEW_COLLAB_REPOS=<none or list>
   OUR_9_PRS_CI=<count green/total + any failures>
   NEXT_ACTION=<concise recommendation>
   ```
