You are opening a clean **Draft PR** (`gh pr create --draft`) on `Foundation-0/math0` containing our four audited blog writeups + `INDEX.md` so the site rebuild team can pull them directly into the new blog pages.

### Hard Boundaries
1. Repository: `[REDACTED_SECRET:unix_home_path]/Projects/math0`. Do NOT modify the current branch `palomar/all-r-fcq` and do NOT touch `site/`!
2. Use a sparse git worktree off `origin/main` (note `/tmp` tmpfs may be tight on full checkouts, so use a sparse worktree or put the worktree under `[REDACTED_SECRET:unix_home_path]/Projects/.worktrees/math0_blog_draft` and delete it cleanly after pushing!):
   ```bash
   cd [REDACTED_SECRET:unix_home_path]/Projects/math0
   git fetch origin
   git worktree add --no-checkout [REDACTED_SECRET:unix_home_path]/Projects/.worktrees/math0_blog_draft -b content/blog-writeups-batch-1 origin/main
   cd [REDACTED_SECRET:unix_home_path]/Projects/.worktrees/math0_blog_draft
   git sparse-checkout init --cone
   git sparse-checkout set README.md
   git checkout
   ```
   (Check `git ls-tree --name-only origin/main` first to see if `writeups/` or `blog/` or `content/` already exists on `main`; if none exists, place the files cleanly under `content/blog/` as `content/blog/INDEX.md` and `content/blog/01-...md` through `04-...md`.)
3. Copy all 5 verified files from `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/math0_blog_writeups/`:
   - `INDEX.md`
   - `01-odd-girth-bipartite-deletion-k3-k4-k5.md`
   - `02-sharp-extremal-bounds-union-closed-and-square-energy.md`
   - `03-stripping-aco-and-bees-for-exact-proof-search.md`
   - `04-multi-family-math-routing-and-blinded-verification.md`
4. **Update ONLY the single outdated PR reference (do NOT rewrite the audited prose!):**
   - Since PR #311 (`https://github.com/Foundation-0/math0/pull/311`, commit `456ee7ba9ab3411edb572b4bbbc64ac3e8d3fdec`) is now open on `Foundation-0/math0` containing `studies/erdos23-odd-girth-11-k5`, `studies/union-closed-frontier-27-55`, and `studies/efgw-square-energy-cones-joins` (all stripped of internal headers and verified 3-mode R4 + Lean), update the short note in `INDEX.md` (and any line in `01-odd-girth-bipartite-deletion-k3-k4-k5.md` that says the `k = 5` files aren't in a public PR yet) to point cleanly to **PR #311** (`https://github.com/Foundation-0/math0/pull/311`).
   - Also check `01-odd-girth-bipartite-deletion-k3-k4-k5.md`'s frontmatter `status:` field: keep it valid YAML (optionally add `verification_note:` if you normalize `status: draft` so all 4 posts share `status: draft` for the site rebuild team!).
5. **Mandatory Checks before Commit & Push:**
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/math0_blog_writeups/audit_hygiene.py` on all 5 staged files — MUST exit `0` (`home=[] id=[] priv=[] dash=0`).
   - Verify all 4 posts have valid YAML frontmatter (`yaml.safe_load`) with identical keys.
   - Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` & `references/clean-writing.md` before writing the Draft PR description (`0` em/en dashes, British English, crisp technical voice).
6. **Commit, Push & Open DRAFT PR:**
   - Commit cleanly on `content/blog-writeups-batch-1`, push to `origin`, and open a **Draft PR** via `gh pr create --draft --base main` clearly marked for the site rebuild team (listing the 4 posts, frontmatter schema, word counts, and linked code PRs `#309`, `#310`, `#311`, `Foundation-0/verge#34`, and `ahrazzle/ant-router`).
   - Clean up the temporary worktree (`git worktree remove [REDACTED_SECRET:unix_home_path]/Projects/.worktrees/math0_blog_draft`) after pushing!
7. **Write Receipt (<=15 lines):**
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/math0_blog_writeups/RECEIPT_MATH0_BLOG_DRAFT_PR.md` with Draft PR URL, branch, commit SHA, file paths + SHA-256s, YAML check, and hygiene `0/0/0/0`.
