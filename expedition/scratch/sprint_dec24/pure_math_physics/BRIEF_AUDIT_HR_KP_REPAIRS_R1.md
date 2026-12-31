# Blinded Independent Mathematical & Verification Audit

Inspect ONLY the read-only snapshot directory:
`[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/hr_kp_repairs_audit_r1`

Do NOT modify any files (the snapshot is read-only) and do NOT consult any files outside this snapshot directory. Read every file in the snapshot in full.

## Audit Scope
1. **Mathematical Proofs & Counterexamples (`MANUSCRIPT.md`, `README.md`):**
   - **Part I (3-Uniform Intersecting-Family Threshold Without Saturation):** Independently re-derive the tetrahedron ($\binom{[4]}{3}$) counterexample to the faulty Lemma 1 inference, the repaired covering-number case split ($\tau = 1$, $\tau = 2$ with cross-intersecting residual pairs $A, B$, and $\tau \ge 3$), the sharp threshold at $n \ge 8$ without assuming saturation/maximality, and every small-$n$ boundary case.
   - **Part II (Kneser–Poulsen Counterexamples & Algebraic Ownership Identity):** Independently re-derive all 10 exact squared pairwise distances in the 5-centre $d = 3$ `C1`-converse counterexample and check why it requires 3 residual dimensions; independently verify the Lemma 3.4 wall radial pushforward (centers $\pm e_1$, $r^2 = 2$ in $d = 3, D = 7$ lift having point mass at zero rather than a continuous density); independently verify the exact ownership polynomial cyclic-sum identity and the collinear barycentric nondegeneracy guard.
   - Check every definition, edge case, prior-art citation, and scope statement for rigor and honesty.
2. **Independent Exactness & Verification Rigor (all `.py`, `.json`, and `SHA256SUMS.txt`):**
   - Verify zero-shared-code independence between `verify_repairs.py` and `independent_oracle.py`, and confirm zero floats, hidden approximations, or tautological self-checks.
   - Check that all 32 paired source-logic mutants genuinely die via live mathematical rejection in pure-math mode (NOT stored-digest/probe shortcuts!), that the 16 certificate tamper cases are cleanly separated, that the 12 crash controls across 6 exception classes genuinely inject into active guarded code (`crash_as_kill == 0`), and that the AST exactness scanner catches inexact arithmetic, aliased `math.*`, and dynamic-eval bypasses.
   - Check symlinked `--root` (and parent path component) rejection via `os.lstat` before `.resolve()` across all entrypoints, CRLF manifest checks, `TMPDIR`-inside-root guards, `0444/0555` RO compatibility, Python version / POSIX checks, and clean public prose (zero internal tags or host paths).

## Output Format
Begin line 1 with:
`VERDICT: PASS | P0:0 | P1:0 | P2:0` (or `PASS_WITH_FIXES` / `FAIL` with exact integer counts).
Then provide:
- **Method and execution limits** (exact files read, checks re-derived by hand).
- **Findings** grouped by `P0`, `P1`, `P2` with exact filenames and line numbers.
- **Confirmed strengths** (specific verified theorems and controls).
