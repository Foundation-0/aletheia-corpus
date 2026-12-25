# Brief: Finish Lossless `math0` EIM-1 Blog Post — Part 2B (Gates, Site Build, PR Body & Local Commit)

You are continuing in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/math0_eim1_blog_wt` on branch `content/blog-eim1-lossless-math-upgrade`.
Your previous pass already created all 20 hero visual JS files (`site/js/heroes/*.js`), wired `site/js/heroes.js`, and wrote the complete 1,531-line lossless prose in `content/blog/05-eim1-braille-rasters-pisano-clocks-and-waiting-duality.md` (which ALREADY passes `verify_apros_gate.py --dupes` with 0 failures, 0 warnings!).

Do NOT rewrite what already works. Finish ONLY the remaining wrap-up steps cleanly:

1. **Inspect & Close the 43 Unmatched Claims in `lossless_coverage_gate.py`:**
   - Run:
     `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/lossless_coverage_gate.py check --ledger [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/retro_eim1/EIM1_T0_CLAIMS_LEDGER.jsonl --downstream [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/math0_eim1_blog_wt/content/blog/05-eim1-braille-rasters-pisano-clocks-and-waiting-duality.md --require-t0-provenance`
   - Read the exact schema expected by `--accounting` inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/lossless_coverage_gate.py`.
   - For any **pure-math / EIM-1 / Daughter-math** claim among the unmatched rows that is missing or phrased slightly differently from the ledger token, fold its exact formula/figure cleanly into `content/blog/05-eim1-braille-rasters-pisano-clocks-and-waiting-duality.md` (preserving Raz's `apros` voice, zero em dashes, zero internal IDs, zero model/CLI names, zero `/home/` paths).
   - For genuinely **non-math / out-of-scope** ledger rows (e.g., web-asset files like `mt/translator.js`/`translation.js`/`mt/assets.js`, markdown table headers `#`/`Drop-In Component`, or ML drafter engineering rows like `Qwen3-4B ManifoldTreeDrafter`/`A1..A11` drafter ablations that belong in the separate ML repo rather than `math0`), write explicit accounting entries into `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/retro_eim1/EIM1_BLOG_ACCOUNTING.json` with exact claim IDs, clear rationale, and destination pointers.
   - Re-run `lossless_coverage_gate.py check --ledger [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/retro_eim1/EIM1_T0_CLAIMS_LEDGER.jsonl --downstream [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/math0_eim1_blog_wt/content/blog/05-eim1-braille-rasters-pisano-clocks-and-waiting-duality.md --accounting [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/retro_eim1/EIM1_BLOG_ACCOUNTING.json --require-t0-provenance` until **`SILENTLY_DROPPED=0`** and **`exit 0`**!

2. **Re-Verify `apros`, Hygiene, and Site Build:**
   - Re-run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py --dupes [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/math0_eim1_blog_wt/content/blog/05-eim1-braille-rasters-pisano-clocks-and-waiting-duality.md` -> MUST exit `0` (`0 failures, 0 warnings`).
   - Verify every inline hero slug referenced in the post matches an existing file in `site/js/heroes/*.js` and is registered in `site/js/heroes.js` (and passes `node --check` on every `.js` file).
   - Run the `math0` site/blog build script (`scripts/build_blog.py` / `scripts/build_site.py` — check how the repo builds and ensure `git status` leaves no stray untracked build artifacts unless `site/` HTML is tracked by `math0`; check `git log -n 3 --stat` on `main` to match `math0`'s exact PR convention!).
   - Scan the full staged diff for zero `/home/` paths, zero internal IDs (`LPI-`, `EXP-Q`, `Track S`, `SOP-`, `CS-`, `KG-`, `AUDIT-`), zero model/CLI/vendor names, and zero secrets.

3. **Draft Verified PR Body & Commit Locally (ZERO `git push` / ZERO `gh pr create`):**
   - Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` if needed, then write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/retro_eim1/MATH0_EIM1_BLOG_PR_BODY.md` in Raz's voice (`apros`, British spelling, zero em dashes, zero internal IDs, zero model/CLI names, zero `/home/` paths, ending with `> Automated posting by agentic team with human oversight.`).
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py --dupes [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/retro_eim1/MATH0_EIM1_BLOG_PR_BODY.md` -> MUST exit `0`.
   - Stage and commit all intended changes cleanly on branch `content/blog-eim1-lossless-math-upgrade` with a clear commit message (zero internal IDs/model names). Do NOT push or open a PR (coordinator handles standalone push + PR).
   - Clean up `/tmp/eim1draft` after committing.

4. **Write Receipt (`<=30 lines`):**
   Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/retro_eim1/BLOG_UPGRADE_RECEIPT.md` with commit SHA, branch name, file list, exact `lossless_coverage_gate.py` counts (`PUBLISHED_MATCHED`, `EXPLICITLY_ACCOUNTED`, `SILENTLY_DROPPED=0`), exact `verify_apros_gate.py` results for both post and PR body, `node --check` & build result, and hygiene scan verdict.
