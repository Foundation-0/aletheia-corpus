ALETHEIA-SCOPE: systems

You are handling a valuable new peer contribution in `Foundation-0/math0` PR `#147`. The contributor has also asked where to place their study/report in the repository, and the PI asked us to leave a clear, helpful comment telling them where to put it.

STRICT GUARDRAILS:
1. Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` and `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/source-examples.md` FIRST! The public GitHub comment MUST be in Ahraz Arifuddin's crisp, warm, natural `apros` voice — ZERO stock intros, ZERO internal IDs (`LPI-*`, `SOP-*`, `EXP-*`, `Track S*`, `KG-*`, `CS-*`, `K-15`, `AUDIT-*`), ZERO host paths (`[REDACTED_SECRET:unix_home_path]`), ZERO AI/model/vendor names.
2. DO NOT merge PR `#147`, DO NOT push to the contributor's branch, and DO NOT open any PRs on third-party repos (`THIRD_PARTY_PRS=0`, `LAKE_BUILDS=0`).
3. Work cleanly without cloning unless needed (if cloning, use `$HOME/.cache/aletheia-work/math0_pr147` and remove afterward).

STEP 1 — INSPECT `Foundation-0/math0` PR `#147` & REPO LAYOUT
- Fetch full PR `#147` metadata, body, file list, diff summary, comments, and reviews:
  `gh pr view 147 -R Foundation-0/math0 --json number,title,author,body,files,comments,reviews,headRefName,baseRefName,url,state`
- Inspect `Foundation-0/math0` `main` top-level directory structure, `README.md`, `CONTRIBUTING.md` (if any), and recent merged/open PRs (`gh api repos/Foundation-0/math0/contents --jq '.[].name'`) so your recommendation for where to put their study/report matches `Foundation-0/math0`'s EXACT canonical conventions (e.g., inside their theorem/topic package directory as `REPORT.md` / `STUDY.md` / `docs/`, or `studies/` / `reports/` — check what `math0` actually uses!).
- Read their PR diff/files carefully enough to understand the exact mathematical contribution and verify whether anything needs minor hygiene guidance (without nitpicking!).

STEP 2 — POST HELPFUL `apros` COMMENT ON `Foundation-0/math0#147`
- Post a concise, appreciative, technically engaged `apros` comment on `Foundation-0/math0#147` using `gh pr comment 147 -R Foundation-0/math0 --body-file - <<'EOF'`:
  - Thank them warmly for the contribution and note specifically what is valuable about their PR.
  - Answer their question directly and unambiguously: give the exact recommended path(s) and file layout for their study/report inside `Foundation-0/math0` (matching existing repo conventions, plus a brief mention of keeping reproduction scripts/checksums alongside it if applicable, in plain friendly terms — zero bureaucratic jargon!).
  - Invite them to push the study/report to the same PR branch (or a companion PR if they prefer) and let us know if anything is unclear.

STEP 3 — SOP-9 / SOP-10 AUTHOR-GRAPH & PORTAL EXCAVATION
- Inspect the contributor's GitHub author profile and public repos (`isPrivate == false`): check for adjacent math/research repos, non-`main` branches, and open PRs.
- Append a concise portal entry for `Foundation-0/math0#147` (and any high-signal sibling public repos from the author) to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/frontier_portals.md`.

STEP 4 — WRITE CONCISE RECEIPT (`<= 22` LINES)
Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/math0_pr147_peer_receipt.txt` containing:
- `PR_URL=https://github.com/Foundation-0/math0/pull/147`, `AUTHOR`, `TITLE`
- `CONTRIBUTION_SUMMARY` (2–3 concise lines on the exact math/content of PR `#147` and what the contributor asked)
- `RECOMMENDED_PATH` (exact path/structure recommended in our comment)
- `COMMENT_URL` (exact GitHub comment URL posted)
- `AUTHOR_PUBLIC_REPOS` (top relevant public repos / sibling portals, if any)
- `FOLLOWUP_CONVERGENCE` (1–2 lines on any math convergence with our corpus worth exploring next)
- `INTERNAL_IDS=0 PATH_LEAKS=0 THIRD_PARTY_PRS=0 LAKE_BUILDS=0 CLEANUP_OK`
