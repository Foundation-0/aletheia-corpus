# Blinded Independent Mathematical Physics & Verification Audit

Inspect ONLY the read-only snapshot directory:
`[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/bell_di_sos_audit_r1`

Do NOT modify any files (the snapshot is read-only) and do NOT consult any files outside this snapshot directory. Read every file in the snapshot in full.

## Audit Scope
1. **Noncommutative Operator Algebra & Quantum-Foundations Proofs (`MANUSCRIPT.md`, `README.md`):**
   - Independently re-derive the free-product involutive algebra ($\langle a, b \mid a^2=b^2=I\rangle \otimes \langle c, d \mid c^2=d^2=I\rangle \otimes \langle g \mid g^2=I\rangle$), the exact definitions of $R, X, Y, Z, u$, and the symbolic operator identity:
     $$(1 + u)^2 - R^2 = X^2(1 - u)^2 + (1 - X^2)(Y - u)^2, \qquad [X, Y] = 0, \qquad 1 - X^2 = Z^\dagger Z.$$
   - Verify rigorously that the positivity of $X^2(1-u)^2$ and $(1-X^2)(Y-u)^2$ (using $[X,Y]=0$ and Hermiticity of $X, Y, u$!) genuinely yields the claimed closed-form upper bound on the device-independent guessing probability across the entire curve (checking every factor of $1/2$, sign, expectation-value step, and Cauchy–Schwarz / Jensen / convexity move!).
   - Independently re-derive the two-qubit equality-saturation family ($|\psi_\theta\rangle = \cos\theta|00\rangle + \sin\theta|11\rangle$, $a=Z, b=X, c,d=(Z\pm zX)/h, g=I$) and spot-check the exact rational witnesses and Hardy zero-projector annihilation checks.
   - Check prior-art citations and scope claims for honesty and precision.
2. **Independent Exactness & Verification Rigor (all `.py`, `.json`, and `SHA256SUMS.txt`):**
   - Verify zero-shared-code independence between `verify_bell_sos.py` and `independent_oracle.py`, and confirm zero floats, hidden approximations, or tautological self-checks.
   - Check that all 34 paired source-logic mutants genuinely die via live mathematical rejection in pure-math mode (NOT stored-digest/probe shortcuts!), that the 14 certificate tamper edits are cleanly separated, that the 12 crash controls across 6 exception classes genuinely inject into active guarded code (`crash_as_kill == 0`), and that the AST exactness scanner catches inexact arithmetic, aliased `math.*`, and dynamic-eval bypasses.
   - Check symlinked `--root` (and parent path component) rejection via `os.lstat` before `.resolve()` across all entrypoints, CRLF manifest checks, `TMPDIR`-inside-root guards, `0444/0555` RO compatibility, Python version / POSIX checks, and clean public prose (zero internal tags or host paths).

## Output Format
Begin line 1 with:
`VERDICT: PASS | P0:0 | P1:0 | P2:0` (or `PASS_WITH_FIXES` / `FAIL` with exact integer counts).
Then provide:
- **Method and execution limits** (exact files read, checks re-derived by hand).
- **Findings** grouped by `P0`, `P1`, `P2` with exact filenames and line numbers.
- **Confirmed strengths** (specific verified theorems and controls).
