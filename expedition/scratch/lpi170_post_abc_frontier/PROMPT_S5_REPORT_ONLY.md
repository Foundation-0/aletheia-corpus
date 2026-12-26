# LPI-170 Strike S5 Finalize (<= 90s): Write S5 Reports From Existing Replays

DO NOT re-run Prellberg's 4m30s heavy verifier — the full replay logs ALREADY EXIST in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi170_post_abc_frontier/`:
- `prellberg_prime_tail_replay.log` (already `PASS. Applying the original certificate outside the new region gives C98 > 1.568320049862615`, 97983 triangles, 73780 leaves, max_D 4096)
- `tsp_c21c_replay.log` (already `ALL CHECKS PASSED: CERTIFIED RECORD LOWER BOUND FOR C_21c`, 7/7 negative controls rejected, 7.519s)
- `prellberg_independent_check.py` (run with `timeout 20` in 3x R4 modes `-I -B`, `-I -O -B`, `-I -B -W error` if fast)
- `tsp_c21c_ast_audit.py` (run with `timeout 20` in 3x R4 modes)

## Strict 2-Step Execution (<= 90s total)
1. Run `timeout 20 python3 -I -B` (plus `-I -O -B` and `-I -B -W error`) on `tsp_c21c_ast_audit.py` and `prellberg_independent_check.py`, read the first/last lines of `prellberg_prime_tail_replay.log` & `tsp_c21c_replay.log`, and grep theorem names from `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi163_daze_full_paper/DazeCounting.lean`.
2. Immediately write BOTH:
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi170_post_abc_frontier/S5_PORTAL_BRAID_REPORT.md` (exact Prellberg `C_98a` replay numbers & citation of `Foundation-0/math0/teorth_c98a`, exact `tsp_c21c` AST & R4 audit verdict, and the exact mathematical/operator seam — Rouché boundary dominance vs `DazeCounting.lean` monotone-phase winding — plus Law-4 `N0/N1/N2` tags).
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi170_post_abc_frontier/S5_SUMMARY.md` (`<=25` lines).
3. Do NOT touch git repos or push to GitHub.
