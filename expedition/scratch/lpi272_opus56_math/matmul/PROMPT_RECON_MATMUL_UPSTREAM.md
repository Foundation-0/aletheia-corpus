You are performing upstream reconnaissance and drafting `apros`-gated contributions for TWO public matrix-multiplication repositories (we already shipped `Foundation-0/math0#302` containing zero-import `MatmulRankBounds.lean` + `verify_matmul_schemes.py`, `6/6` CI green!):
1. `1337isnot1337/matrix-mult-bounds`
2. `thomasahle/matrix-multiplication`

Do NOT open any GitHub issues, PRs, or comments yet — inspect both repos thoroughly, verify non-duplication and exact technical fit, check licenses/CONTRIBUTING, and prepare ready-to-post drafts!

### Exact Tasks
1. Inspect `1337isnot1337/matrix-mult-bounds` via `gh api` / `gh repo view` / `gh issue list` / `gh pr list`:
   - Check `LICENSE` (confirm if absent), `README.md`, repo tree, recent commits, open/closed PRs & issues, and whether `ahrazzle` previously contributed there.
   - Compare against our shipped `Foundation-0/math0#302` (`studies/matmul-rank-sparsity-zero-import/MatmulRankBounds.lean` + `verify_matmul_schemes.py` — source also at `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi272_opus56_math/matmul/`).
   - Determine the cleanest, highest-value contribution (e.g., an issue sharing our zero-import Lean 4 kernel-verified `MatmulRankBounds.lean` + `verify_matmul_schemes.py` linking `Foundation-0/math0#302` and politely flagging the missing `LICENSE` before opening a code PR; OR a PR if they already added a license).
2. Inspect `thomasahle/matrix-multiplication` via `gh api` / `gh repo view` / `gh issue list` / `gh pr list`:
   - Check `LICENSE`, `CONTRIBUTING.md`, `README.md`, top-level directory tree, recent commits, open PRs & issues, and whether `ahrazzle` previously contributed there (`gh search prs --repo thomasahle/matrix-multiplication --author ahrazzle` and same for `1337isnot1337/matrix-mult-bounds` and `CrocSwap/integer-mult-bounds`).
   - Check how `thomasahle/matrix-multiplication` stores schemes, flip-graph reductions, sparsity/rank bounds, and verifiers (e.g. `schemes/`, `flip_graph`, etc.).
   - Check whether our `MatmulRankBounds.lean` + `verify_matmul_schemes.py` (or a thin adapter verifying their exact scheme format in zero-import Lean 4 + exact integer/rational Python!) adds genuinely new value (e.g., kernel-verified Strassen/Winograd/Laderman/flip-graph sparsity preservation certificates without Mathlib) without duplicating what's already there!
3. Strictly follow `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` (ZERO em/en dashes, ZERO internal IDs `LPI-*`/`SOP-*`/`Track S*`/`CS-*`, ZERO host paths, ZERO model names, honest scope — zero overclaiming!) and write:
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi272_opus56_math/matmul/DRAFT_1337_ISSUE.md` (ready-to-post issue for `1337isnot1337/matrix-mult-bounds`, including a polite note on the missing `LICENSE`).
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi272_opus56_math/matmul/DRAFT_THOMASAHLE_PLAN_AND_BODY.md` (either ready-to-post issue OR exact PR spec + PR body for `thomasahle/matrix-multiplication`, depending on whether a standalone PR or issue fits their repo structure best).
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py --dupes` on BOTH drafts and verify `0 failure(s), 0 warning(s)`.
4. Write a concise `<=25`-line summary `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi272_opus56_math/matmul/UPSTREAM_MATMUL_RECON.md` with exact repo facts (license, prior `ahrazzle` PRs/issues, non-duplication findings, recommended action per repo, and `apros` gate result).
