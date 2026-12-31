# Blinded Independent Mathematical & Verification Audit

Inspect ONLY the read-only snapshot directory:
`[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/quotient_lp_spherical_audit_r1`

Do NOT modify any files (the snapshot is read-only) and do NOT consult any files outside this snapshot directory. Read every file in the snapshot in full.

## Audit Scope
1. **Mathematical Proofs & Spherical-Code Bounds (`MANUSCRIPT.md`, `README.md`):**
   - Independently re-derive the Delsarte / Gegenbauer linear-programming dual setup on $S^{d-1}$, the exact normalization of $P_k^{(d)}(x)$, the finite-degree evaluation $1 + \sum_i w_i P_k^{(d)}(x_i)$ for $k < 64$, and the uniform exact rational tail inequality bounding $\sum_i |w_i| |P_k^{(d)}(x_i)|$ for ALL $k \ge 64$.
   - Verify whether strict separation ($m > 0$) genuinely holds for ALL 11 spherical-code cases over $\mathbb{R}$ (every degree $k \ge 0$), and check the repeated-pair vs. diagonal-triple 3-point polynomial kernel decomposition carefully.
   - Independently re-derive the dimension-5 local cap proof at $s = 12/25$ proving at most 15 neighbors have radial square at least $3/16$ on the positive side (check every sign, Gram/PSD or linear-programming inequality, and boundary condition!).
   - Check prior-art citations (Boyvalenkov–Kazakov, Cohn–de Laat–Leijenhorst, BDHS) and scope claims for precision and honesty.
2. **Independent Exactness & Verification Rigor (all `.py`, `.json`, and `SHA256SUMS.txt`):**
   - Verify zero-shared-code independence between primary verifier and independent oracle, and confirm zero floats, hidden approximations, or tautological self-checks.
   - Check that all 13 paired source-logic mutations (`26` total kills) genuinely die via live algebraic/mathematical rejection (NOT stored-digest/probe diffs!), that the 12 certificate tamper cases are cleanly separated, that the 12 crash controls (`OSError` + 5 exception classes) truly inject into active guarded code (`crash_as_kill == 0`), and that the AST exactness scanner catches inexact arithmetic and dynamic-eval bypasses.
   - Check symlinked `--root` (and parent path component) rejection via `os.lstat` before `.resolve()` across all entrypoints, CRLF manifest checks, `TMPDIR`-inside-root guards, `0444/0555` RO compatibility, Python version / POSIX checks, and clean public prose (zero internal tags or host paths).

## Output Format
Begin line 1 with:
`VERDICT: PASS | P0:0 | P1:0 | P2:0` (or `PASS_WITH_FIXES` / `FAIL` with exact integer counts).
Then provide:
- **Method and execution limits** (exact files read, checks re-derived by hand).
- **Findings** grouped by `P0`, `P1`, `P2` with exact filenames and line numbers.
- **Confirmed strengths** (specific verified theorems and controls).
