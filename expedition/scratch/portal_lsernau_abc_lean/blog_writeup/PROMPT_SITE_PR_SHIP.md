# Task (Fast Ship): Validate Claude Opus's `site/curvature-rigidity/`, Add `site/index.html` Link Card, and Open `Foundation-0/math0` PR

All three subpage files are ALREADY built in `/tmp/math0_site_ucr_wt/site/curvature-rigidity/`:
- `index.html` (49 KB)
- `article.css` (21 KB)
- `interactive.js` (30 KB)

Do NOT rewrite them! Just run these 4 fast steps cleanly (aim for <90 seconds total):

1. **Validate `site/curvature-rigidity/`:**
   - Check `tail -n 15 /tmp/math0_site_ucr_wt/site/curvature-rigidity/index.html` and `article.css` and `interactive.js` to confirm none are truncated (fix any truncated closing tag/brace only if found!).
   - Run `node --check /tmp/math0_site_ucr_wt/site/curvature-rigidity/interactive.js` (fix any syntax error if found).
   - Verify balanced `$$` / `$` KaTeX delimiters in `index.html` and verify every DOM `id` queried by `interactive.js` exists in `index.html` (quick Python check).
   - Check zero leaks across `site/curvature-rigidity/`: 0 matches for `/home/|LPI-|SOP-|EXP-|AUDIT-|CS-|KG-|Strike |Astra|Mistral|Claude|Aletheia|scratch/|expedition/` (remove any stray hit cleanly if found).
2. **Add clean featured writeup link/card on `/tmp/math0_site_ucr_wt/site/index.html`:**
   - Read `/tmp/math0_site_ucr_wt/site/index.html` (it's small!) and add ONE clean, tasteful featured writeup banner/link card pointing to `./curvature-rigidity/` matching `site/index.html`'s existing dark obsidian styling (title: *"The Universal Curvature-Rigidity Law"*, 1-sentence subtitle highlighting the master $\mathrm{CAT}(0)$ distance identity, erasure boundary, unconditional `K = 70` `abc`/FLT, and 177 verified Lean 4 theorems, with link to `./curvature-rigidity/`). Do NOT break any existing `site/index.html` markup or JS!
3. **Commit, Push & Open `Foundation-0/math0` PR (`apros` voice):**
   - Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` briefly.
   - Commit on branch `feat/site-curvature-rigidity-writeup` in `/tmp/math0_site_ucr_wt`, push to `origin`:
     `git -C /tmp/math0_site_ucr_wt push -u origin feat/site-curvature-rigidity-writeup`
   - Open PR against `Foundation-0/math0:main`:
     `gh pr create -R Foundation-0/math0 --base main --head feat/site-curvature-rigidity-writeup ...`
     referencing `#191` and `#54`, describing the interactive writeup subpage (`site/curvature-rigidity/`) and featured card on `site/index.html`.
   - Remove the temporary worktree cleanly:
     `git -C [REDACTED_SECRET:unix_home_path]/Projects/math0 worktree remove /tmp/math0_site_ucr_wt`
4. **Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/blog_writeup/SUMMARY_SITE_PR.md` (`<=25 lines`):**
   - PR URL & number, commit SHA, target live URL (`https://foundation-0.github.io/math0/curvature-rigidity/`), file sizes, `node --check` + KaTeX + DOM-ID + zero-leak receipts.
