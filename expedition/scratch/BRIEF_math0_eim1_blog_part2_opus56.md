# Part 2 — Finish Lossless `math0` EIM-1 Blog Prose, Gates & Local Commit (`LPI-344` + `LPI-346`)

**Worktree:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/math0_eim1_blog_wt` (already on fresh branch `content/blog-eim1-lossless-math-upgrade` off `origin/main`!).
**Part 1 ALREADY BUILT ALL 20 INLINE INTERACTIVE MATH FIGURES** in `site/js/heroes/` (`batch-waves.js`, `block-cost.js`, `context-phase.js`, `cost-tree.js`, `darwin-grid.js`, `dial-states.js`, `gini-curve.js`, `glass-stage.js`, `lag-map.js`, `late-return.js`, `lear-cube.js`, `letter-lens.js`, `name-arcs.js`, `queue-fiber.js`, `queue-price.js`, `relay-map.js`, `return-grid.js`, `theme-flow.js`, `vow-decoder.js`, `who-waited.js`) and wired `site/js/heroes.js`!

**DO NOT rebuild or re-screenshot those 20 figures unless a build check reveals an error.** Go straight to finishing the prose, both mandatory gates, site build, and local commit:

1. **Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`** and the two lossless `T^0` specs:
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/retro_eim1/EIM1_RETRO_GAP_AUDIT.md` (all 78 audited items — 39 missing, 19 partial!)
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/retro_eim1/ASTRA_STAGE1B_BEYOND_CORPUS.md` (all 9 solved questions `Q1–Q9` + 30 new Stage 1B mathematical results + inline placement plan!)
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/retro_eim1/STAGE1B_ASTRA_RECEIPT.md` & `STAGE1A_RECEIPT.md`
2. **Rewrite/Upgrade `content/blog/05-eim1-braille-rasters-pisano-clocks-and-waiting-duality.md`** so that:
   - ALL 78 Stage 1A findings + ALL 9 solved questions (`Q1–Q9`) + ALL headline Stage 1B breakthroughs are presented cleanly, losslessly, with exact verbatim formulae and clear first-principles explanations alongside the mathematical depth!
   - ALL 20 inline interactive visuals in `site/js/heroes/` are embedded directly beside the exact theorems/equations they illuminate (never bunched at the top!), matching how `01-`..`06-` embed inline heroes.
   - Strict `apros` prose (`SOP-24`): Raz's voice (dense conceptual links, plain movement of thought, honest uncertainty, British spelling where natural, ZERO em dashes `—`, ZERO stock AI intros), ZERO internal IDs (`LPI-*`, `SOP-*`, `Track S*`, `EXP-Q*`, `KG-*`, `CS-*`, `AUDIT-*`, `Stage 1A/1B`), ZERO model/CLI/vendor names, ZERO `/home/<user>` paths.
3. **Run BOTH Mandatory Gates (MUST PASS BOTH WITH EXIT 0!):**
   - **Lossless Conservation Gate (`LPI-346`):**
     - Harvest EIM-1 `T^0` sources (`[REDACTED_SECRET:unix_home_path]/Projects/math0-sparse-event-coding-bounds/` `.lean` files + `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/retro_eim1/retro_checks.py` + `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/DAUGHTER_SITE_FORENSICS.md`) via `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/lossless_coverage_gate.py harvest` -> `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/retro_eim1/EIM1_T0_CLAIMS_LEDGER.jsonl`.
     - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/lossless_coverage_gate.py check` against `content/blog/05-eim1-braille-rasters-pisano-clocks-and-waiting-duality.md` (with an explicit accounting JSON `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/retro_eim1/EIM1_BLOG_ACCOUNTING.json` ONLY for low-level Lean helper lemmas genuinely linked to the Lean repo rather than verbatim in blog text — ZERO silent drops!). MUST exit `0` with `SILENTLY_DROPPED == 0`!
   - **`apros` Gate (`SOP-24`):**
     - `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py --dupes [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/math0_eim1_blog_wt/content/blog/05-eim1-braille-rasters-pisano-clocks-and-waiting-duality.md` -> MUST exit `0` (`0` fail, `0` warn)!
4. **Site Build / Syntax Check:**
   - Run the repo's build/check script (e.g. `python3 scripts/build.py` or `npm run build` / node `--check` on all 20 `site/js/heroes/*.js` + `site/js/heroes.js`) and confirm ZERO build errors and ZERO broken hero tags!
5. **Commit Locally (DO NOT push or open PR!):**
   - `git add` `content/blog/05-eim1-braille-rasters-pisano-clocks-and-waiting-duality.md`, `site/js/heroes.js`, `site/js/heroes/*.js` (and any rebuilt site files ONLY if `main` tracks them — check `git ls-files` first!) and commit cleanly on `content/blog-eim1-lossless-math-upgrade`.
   - Write an `apros`-verified PR body (including closing footnote `> Automated posting by agentic team with human oversight.`) to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/retro_eim1/MATH0_EIM1_BLOG_PR_BODY.md` and run `verify_apros_gate.py --dupes` on it (`exit 0`).
   - Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/retro_eim1/BLOG_UPGRADE_RECEIPT.md` (`<=30` lines) with commit SHA, hero count, `lossless_coverage_gate.py` exact counts (`SILENTLY_DROPPED=0`), `verify_apros_gate.py` PASS on both blog + PR body, and build status!
