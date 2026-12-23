# LPI-301A Finish: Execute Already-Staged PR Push, Verify Live Links, Clean Temp Files & Write Receipt

Working directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi301_1337_pr/`

Your previous pass already completed ALL Lean builds, `leanchecker --fresh` replay, `Axioms.lean` check, `audit.py`, `preflight.sh`, `postmath.sh`, and `postlean.sh`!

## Steps (Complete in <= 150 seconds!)
1. Inspect `preflight.sh`, `postmath.sh`, `postlean.sh`, `mbody.md`, and any staged upstream PR body file in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi301_1337_pr/` to confirm:
   - ZERO internal IDs (`LPI-*`, `SOP-*`, `CS-*`, `Track S*`, `EXP-*`, `KG-*`, `AUDIT-*`, `#45xx`),
   - ZERO host paths (`[REDACTED_SECRET:unix_home_path]`), ZERO secrets, ZERO private repo mentions,
   - Plain-language `apros` prose, ending with `> Automated posting by agentic team with human oversight.` (once, last line),
   - Upstream `1337isnot1337/solved-conjectures` PR body includes the grounded cross-link to our live `Foundation-0/math0` PR/repo inviting her agents to inspect our complementary work and run a convergence check for new doors.
2. Push & open the `Foundation-0/math0` companion PR FIRST (if not already open; check `gh pr list --repo Foundation-0/math0 --state open --limit 10`), capture its live PR URL, then ensure the upstream `1337isnot1337/solved-conjectures` PR body links that live URL and push/open the upstream PR cleanly (checking `gh pr list --repo 1337isnot1337/solved-conjectures --state open --limit 20` first to avoid duplicates).
3. Remove ALL temporary worktrees (`wt_math0`, `wt_1337`, etc.) and large temp downloads (`pandoc.tar.gz`, `pandoc-3.1.3/`, `docenv/`) once both PRs are verified live.
4. Write **`RECEIPT_LPI301A_PRS.md`** (strictly <= 25 lines) with:
   - Exact live URLs & commit SHAs of BOTH PRs (`Foundation-0/math0` and `1337isnot1337/solved-conjectures`),
   - Exact `lake build` + `leanchecker --fresh` + `#print axioms` proof receipts,
   - Exact details of any bonus bug/rounding fix discovered (e.g., Saxton-Yu rounding check mentioned at end of pass 1),
   - Zero-leak audit result (`0` internal IDs, `0` host paths, `0` secrets, `0` private refs),
   - Status of any other `1337isnot1337` repos checked (e.g. `matrix-mult-bounds` license status).
