# LPI-170 Strike S5 Continuation: Complete Prellberg C_98a & Rouche-C_21c x DAZE Braid

Your prior run already generated the replay logs and scripts in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi170_post_abc_frontier/`:
- `prellberg_independent_check.py` & `prellberg_prime_tail_replay.log`
- `tsp_c21c_ast_audit.py` & `tsp_c21c_replay.log`

## Strict Scope & Budget (<= 240s wall time)
1. Inspect those 4 files (and any temp files if used; clean up `/tmp` before exiting).
2. Finish running `prellberg_independent_check.py` and `tsp_c21c_ast_audit.py` (3x R4 modes `-I -B`, `-I -O -B`, `-I -B -W error`, 0 bare asserts) if not already completed, verifying:
   - Exact Prellberg `C_98a >= 1.568320049862615` claim vs our `Foundation-0/math0/teorth_c98a` (note honest `N0/N1/N2` delta).
   - Exact `theslyprofessor` Rouché `C_21c` AST/replay audit and structural seam with our `DazeCounting.lean` monotone-phase winding theorem.
3. If time permits (<=90s), verify a small self-contained Lean 4 (`v4.36.0`) or exact-`fractions.Fraction` bridge theorem formalizing the monotone-phase winding / Rouché stability seam between `C_21c` and `DazeCounting.lean` (zero `sorry`, standard axioms only, or report exact obstruction if distinct).
4. Write:
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi170_post_abc_frontier/S5_PORTAL_BRAID_REPORT.md`
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi170_post_abc_frontier/S5_SUMMARY.md` (`<=25` lines: exact replay verdicts, AST/R4 status, C_21c x DAZE seam verdict, actionable next steps).
5. Do NOT push or post anything to GitHub (`thomasprellberg`, `theslyprofessor`, or `teorth`).
