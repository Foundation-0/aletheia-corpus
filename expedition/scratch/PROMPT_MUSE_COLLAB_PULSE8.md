SINGLE agent; 0 workflow tools.

Task: Run Collaboration & CI Monitor Pulse 8 using ONLY the authenticated `gh` CLI (NEVER use curl or python urllib).
Write a concise structured receipt (<=65 lines) to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/collab_pulse8_receipt.txt` covering:

1. `dcherrera` PRs (state, mergeable, reviewDecision, comments count, latest comment author/snippet if any, check-runs summary):
   - `dcherrera/tensorswarm` PR #28
   - `dcherrera/Foundry` PR #81
   - `dcherrera/Pantheon` PR #1
2. `1337isnot1337/alpoge-lean-deobfuscated`:
   - Open PRs by `ahrazzle` (check specifically PR #549 and PR #574: state, mergedAt, reviewDecision, comments count, checks). State `ALPOGE_SLOT_OPEN=YES` if fewer than 2 open PRs by `ahrazzle` remain, else `ALPOGE_SLOT_OPEN=NO`.
3. `1337isnot1337/solved-conjectures`:
   - Latest commit SHA & date on default branch (`gh api repos/1337isnot1337/solved-conjectures/commits?per_page=3 --jq '.[] | "\(.sha[0:8]) \(.commit.committer.date) \(.commit.message | split("\n")[0])"'`). Note whether unchanged from `dadaaae8`.
4. `mgpai22/math`:
   - PR #2 (state, reviewDecision, comments count, latest comment snippet if any, checks) + latest 2 commits on default branch.
5. `lflowers01/oeis-a278847`:
   - Latest 2 commits on default branch + open issues/PRs count.
6. Our recent org PRs CI & state (use `gh pr view <num> -R <repo> --json state,mergeStateStatus,statusCheckRollup`):
   - `Foundation-0/math0` #129, #130
   - `Foundation-0/gfq-codes` #28
   - `Foundation-0/bi0` #8
   - `Foundation-0/aletheia` #163
   - `Foundation-0/ground0` #55
   - `Moissanite-Labs/siliquant` #192
   - `Foundation-0/incentre-lattices` #127, #128, #129, #130

Rules:
- Use fast shell loop with `gh` commands (timeout-safe, `2>/dev/null || true`).
- Do NOT clone any repo, do NOT modify any git state, do NOT post any GitHub comment.
- End receipt with `PULSE8_VERDICT=PASS` and print `DONE`.
