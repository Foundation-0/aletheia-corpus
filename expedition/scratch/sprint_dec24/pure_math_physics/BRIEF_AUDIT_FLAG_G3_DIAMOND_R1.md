# Blinded Independent Mathematical & Verification Audit

Inspect ONLY the read-only snapshot directory:
`[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/flag_g3_diamond_audit_r1`

Do NOT modify any files (the snapshot is read-only) and do NOT consult any files outside this snapshot directory. Read every file in the snapshot in full.

## Audit Scope
1. **Flag-Algebra & Extremal Combinatorics Proofs (`MANUSCRIPT.md`, `README.md`):**
   - Independently check the 7-vertex tournament / $G_3$ flag-algebra setup, canonical mask count (`456` canonical 7-vertex tournaments covering all $2^{21} = 2,097,152$ labelled tournaments via $7! = 5,040$ relabelings), diamond 4-subset counting ($c_M$) and the $\binom{7}{4} = 35$ uniform 4-subset averaging identity.
   - Independently check the exact PSD certification logic for all 16 flag matrices, the slack computation $s_M$, the pointwise ratio $\min_{c_M > 0} 35 s_M / c_M = 66534694309 / 829440000000 > 2/25$, the sole minimizing canonical mask `34961` (with 4 diamonds), the first-block vertex outdegree contrast term $\frac{144}{1000 n}\sum_v (p_v - 1/2)^4$, and the combined upper bound $7/64 + O(1/n)$.
   - Check that scope claims remain honest (pointwise slack optimality for the fixed PSD matrices, no false global optimality or finite-$n$ uniqueness claims).
2. **Independent Exactness & Verification Rigor (all `.py`, `.json`, and `SHA256SUMS.txt`):**
   - Verify zero-shared-code independence between `verify_flag_diamond.py` and `independent_oracle.py`, confirming distinct exact PSD certification methods, zero floats, zero hidden approximations, and zero tautological self-checks.
   - Verify that all 32 paired source-logic mutants genuinely die via live mathematical checks (NOT stored-digest/probe diffs!), that the 13 certificate tamper variants are cleanly separated, that the 12 crash controls across 6 exception classes genuinely inject into active guarded code (`crash_as_kill == 0`), and that the AST exactness scanner catches inexact arithmetic and dynamic-eval bypasses.
   - Check symlinked `--root` (and parent component) rejection via `os.lstat` before `.resolve()` across all entrypoints, CRLF manifest checks, `TMPDIR`-inside-root guards, `0444/0555` RO compatibility, Python version / POSIX checks, and clean public prose (zero internal tags or host paths).

## Output Format
Begin line 1 with:
`VERDICT: PASS | P0:0 | P1:0 | P2:0` (or `PASS_WITH_FIXES` / `FAIL` with exact integer counts).
Then provide:
- **Method and execution limits** (exact files read, checks re-derived by hand).
- **Findings** grouped by `P0`, `P1`, `P2` with exact filenames and line numbers.
- **Confirmed strengths** (specific verified theorems and controls).
