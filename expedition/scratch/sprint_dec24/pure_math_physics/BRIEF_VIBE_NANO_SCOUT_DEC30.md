# Bounded Frontier Scout (Dec 30 — Pure-Math Targets + Peer Ping-Pong)

Read-only fast scout (`mistral-5-0-nano`). Write a compact report (`<= 120` lines) to:
`$HOME/Projects/expedition/scratch/sprint_dec24/pure_math_physics/SCOUT_DEC30_FRONTIER.md`

Tasks (use `gh api` / `gh pr list` / `gh issue list`, read-only, ZERO repo edits or posts):
1. **Peer Ping-Pong Check (`orda-aska` & recent org PRs/issues):**
   - Check latest commits/comments (since `2026-12-30T18:00Z`) on `Foundation-0/continuum` open PRs (`#101`, `#102`, `#104`, `#106`, and any newer PRs), `Foundation-0/math0` open PRs/issues (`#378`, `#54`), `Foundation-0/physics0`, `Moissanite-Labs/kernels` (`#103`, `#104`), `Moissanite-Labs/weft` (`#565`), `Moissanite-Labs/holosphere` (`#36`). List ONLY new external peer commits/comments (author != `ahrazzle`).
2. **Hagihara Conjecture 3.3 (`1337isnot1337/solved-conjectures#3904` & `Foundation-0/math0`):**
   - Fetch the exact current state (open/closed, latest 3 comments) of `1337isnot1337/solved-conjectures#3904` and check which PRs in `Foundation-0/math0` already cover Hagihara Conjecture 3.3 (title, PR #, state, head branch).
3. **Top 5 Open Frontier Pure-Math Targets (`H4`-clean, zero ML/RL/LLM):**
   - Query open issues in `1337isnot1337/solved-conjectures` (`gh issue list -R 1337isnot1337/solved-conjectures --state open --limit 30 --json number,title,labels,comments,updatedAt`) and recent PRs/issues in `google-deepmind/formal-conjectures` (`--limit 15`).
   - Filter out problems we already solved/audited (`#3519` Huang-Rao, `#599` Kneser-Poulsen, `#3904` Hagihara, `#4011`, `#1563`, `#1490`, `#3415`, `#3523`, `#3229`, `#3084`).
   - Pick the **top 5** high-value open conjectures with crisp finite/exact-algebraic/combinatorial/number-theoretic/spectral structure suitable for a pure-math zero-float solver + Lean/exact-rational verification. For each, give: issue URL, exact statement summary (2-3 lines), comment count, and why it is tractable & high impact.

Do NOT leak `/home/<user>` paths in the report (use `$HOME/...`). Finish cleanly in <= 120s.
