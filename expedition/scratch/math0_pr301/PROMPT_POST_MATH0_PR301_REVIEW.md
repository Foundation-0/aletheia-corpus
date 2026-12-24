# Post Public apros-Gated Technical Review Comment on Foundation-0/math0 PR #301

## Strict Rules (Public Repo + SOP-24 apros)
1. **STRICTLY PUBLIC:** NEVER mention any private repository, private issue, or internal tracking codes (`LPI-*`, `SOP-*`, `EXP-Q*`, `Track S*`, `CS-*`, `AUDIT-*`). Only reference public `Foundation-0/math0` PR `#301` and our independent public audit in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/math0_pr301/`.
2. **MANDATORY `apros` SKILL (`SOP-24`):**
   - Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` and `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/references/source-examples.md` BEFORE drafting the comment.
   - Write in crisp, direct, collaborative technical prose matching Raz's voice: concise, collegial, concrete, zero fluff/stock intros, zero em dashes (U+2014), zero en dashes (U+2013), paragraphs under 420 chars (passes A8 cleanly!).
3. **MANDATORY GATE (`0F/0W`):**
   - Save draft to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/math0_pr301/DRAFT_PR301_REVIEW_COMMENT.md`.
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py --dupes [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/math0_pr301/DRAFT_PR301_REVIEW_COMMENT.md`.
   - Iterate until it passes with **EXACTLY `0` failures and `0` warnings (`0F/0W`)** AND `em=0 en=0`. NEVER post if it fails!
4. **Content to Include (Grounded in `REPORT_MATH0_PR301.md` & `SOP27_WHY_PEEL_MATH0_PR301.md`):**
   - Thank `@orda-aska` for PR `#301` (`abc-improved v2`, cutting `e(0)` from `89` down to `75`).
   - Share our independent zero-shared-code exact verification (`83` exact `int`/`Fraction` checks passing in all 3 Python R4 modes, zero bare asserts):
     - Confirmed `e(0) = 75` is globally sharp within the stated `Tuned.lean` certificate inequalities (`19 * 1031 * 211815584 * 4000 * 2304 * 513 = 19,616,883,228,635,332,608,000`).
     - Point out the sharp margin: that exact product is `74832470812360125 / 72057594037927936 * 2^74`, exceeding `2^74` by only **3.85%** (so shaving ~4% from any single factor in the certificate would immediately drop `e(0)` to `74`!).
     - Independently derived the necessary leading lower slope **`235 / 21`** (~`11.1905`) from `D > (t+2)j`, `63j >= 5640d + 189`, and `D = 16d(l+3)` (`l >= (235/42)t`, two factors linear in `2^l`).
   - Offer 3 clean, constructive review items to help land PR `#301`:
     1. Re-enable or run the Lean package CI workflow on this exact head (`7f6d4fa2`) so the sharp build, `leanchecker` replay, and `#print axioms` output run in CI alongside CodeQL.
     2. Note explicitly in the README/comments that the global optimality floor is within the stated certificate inequality system, and pair the script with a short note on the residue-class room reduction and outside-box monotone cutoff for easier independent review.
     3. Add a small non-vacuity example for the endpoint and clarify the distinction between the verified asymptotic upper slope (`23/2`) and the necessary lower slope (`235/21`).
5. **Post & Emit Receipt:**
   - First check `gh pr view 301 --repo Foundation-0/math0 --json comments` to confirm we are not duplicating an existing comment.
   - Post via `gh pr comment 301 --repo Foundation-0/math0 --body-file [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/math0_pr301/DRAFT_PR301_REVIEW_COMMENT.md`.
   - Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/math0_pr301/RECEIPT_PR301_COMMENT_POSTED.md` (`<=18` lines): exact comment URL, `verify_apros_gate.py --dupes` verdict (`0F/0W`), draft SHA-256, `em=0 en=0`.
