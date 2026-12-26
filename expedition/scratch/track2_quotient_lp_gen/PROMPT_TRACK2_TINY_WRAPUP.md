# Track 2 Tiny Wrap-Up — Confirm/Open `quotient-lp-bounds` PR, Remove Worktree & Write `SUMMARY_TRACK2_QLP.md`

**Working directory:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/track2_quotient_lp_gen/`
**Already completed on disk (DO NOT re-prove or re-edit!):**
- `SOP27_WHY_PEEL_QUOTIENT_LP_EXCURSION.md` (`5.1K` — read it!)
- `EXTERNAL_SUBMISSION_ASSESSMENT.md` (`5.5K` — read it!)
- `/tmp/wt_qlp_excursion` on branch `feat/l-excursion-deficit-composition`, ALREADY pushed (`2b4f82c`, `origin/feat/l-excursion-deficit-composition`)!

## Exact Steps (~2 minutes!)
1. Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` briefly, plus `/tmp/wt_qlp_excursion/studies/excursion_deficit_composition/README.md` (and verify no `.lake` files are tracked in git commit `2b4f82c`).
2. Check if a PR already exists for `feat/l-excursion-deficit-composition` on `Foundation-0/quotient-lp-bounds` (`gh pr list --repo Foundation-0/quotient-lp-bounds --head feat/l-excursion-deficit-composition`).
   - If NOT open yet, open it cleanly via `gh pr create --repo Foundation-0/quotient-lp-bounds --head feat/l-excursion-deficit-composition --base main` using clean `apros` dual-layer prose (zero internal IDs, zero `/home/<user>` paths, exact Lean + R4 receipts from the repo commit!).
   - Also check if `Foundation-0/quotient-lp-bounds` has an open Breakthrough Tracker issue (`gh issue list --repo Foundation-0/quotient-lp-bounds`) and post a concise update if one exists.
3. Once PR URL is confirmed, remove `/tmp/wt_qlp_excursion` cleanly (`git -C [REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/quotient-lp-bounds-exact-farkas-delsarte worktree remove /tmp/wt_qlp_excursion --force` or `rm -rf` + `worktree prune`).
4. Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/track2_quotient_lp_gen/SUMMARY_TRACK2_QLP.md` (**STRICTLY <= 28 lines!**) containing:
   - Exact Lean theorem names + `leanchecker --fresh` / `VerifyAxioms` status (from the commit/log!)
   - Exact-$\mathbb{Q}$ R4 `KG-MLC-1` numbers (32-state/$|V_Q|=6$ 2-step $-\delta$ dip + 3-cycle refutation)
   - `Foundation-0/quotient-lp-bounds` PR URL
   - Core SOP-27 Why-Peel bedrock (from `SOP27_WHY_PEEL_QUOTIENT_LP_EXCURSION.md`)
   - Honest Law-4 tag (`N0`/`N1`/`N2`) + crisp External Math-Repo Submission verdict (from `EXTERNAL_SUBMISSION_ASSESSMENT.md`: GO/HOLD + exact target repos!).
