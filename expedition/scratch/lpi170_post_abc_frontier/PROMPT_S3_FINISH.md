# Finish & Verify LPI-170 Strike S3 (`s3_exact_oracle.py` + `S3_HeadlineAttack.lean`)

The prior turn already wrote `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi170_post_abc_frontier/s3_exact_oracle.py` (15 KB) and `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi170_post_abc_frontier/S3_HeadlineAttack.lean` (8.5 KB) before hitting turn limit.

Batch shell commands cleanly so you finish well inside the turn limit:
1. Run `s3_exact_oracle.py` under `3× R4` (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) and confirm 0 bare `assert`s. Fix any minor bug if needed.
2. Compile `S3_HeadlineAttack.lean` with Lean `v4.36.0` + pinned Mathlib `fc4f59e`, verify with `leanchecker -v`, and run `#print axioms` on every public theorem (confirm 0 `sorry`/`admit`/`axiom`/`native_decide`/`unsafe`, ONLY `[propext, Classical.choice, Quot.sound]`). Fix any Lean compile errors if present. Clean up `/tmp/lpi170_s3_olean`.
   ```bash
   BASE="$HOME/Projects/expedition/scratch/portal_lsernau_abc_lean/repo"
   PKG_PATHS=$(printf "%s:" "$BASE"/.lake/packages/*/.lake/build/lib/lean)
   export LEAN_SYSROOT="$HOME/.elan/toolchains/leanprover--lean4---v4.36.0"
   OUT="/tmp/lpi170_s3_olean"; rm -rf "$OUT" && mkdir -p "$OUT"
   export LEAN_PATH="$OUT:$BASE/.lake/build/lib/lean:${PKG_PATHS%:}:$LEAN_SYSROOT/lib/lean"
   ```
3. Write BOTH deliverables:
   - Full report: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi170_post_abc_frontier/S3_HEADLINE_REPORT.md`
   - Compact summary (`<= 25 lines`!): `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi170_post_abc_frontier/S3_SUMMARY.md`
Do NOT modify any git repo or push to GitHub.
