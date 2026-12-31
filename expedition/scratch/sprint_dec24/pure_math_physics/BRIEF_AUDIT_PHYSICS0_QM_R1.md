# Blinded Independent Mathematical Physics & Verification Audit

Inspect ONLY the read-only snapshot directory:
`[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/physics0_qm_audit_r1`

Do NOT modify any files (the snapshot is read-only) and do NOT consult any files outside this snapshot directory. Read every file in the snapshot in full.

## Audit Scope
1. **Physics & Mathematical Proofs (`MANUSCRIPT.md`, `README.md`):**
   - **Part I (Shastry–Sutherland):** Independently re-derive the exact affine tile-witness energy $E(g) = ag + b$, the crossing of the dimer-product energy $-3/8$ at $g_* = 11223529618243007 / 15706160136742410$, strict dominance for every $g > g_*$, and the nonsingular diagonal-dominance certificate.
   - **Part II (3D Frustrated Quantum Magnets):** Independently re-derive the one-parameter dimer product-state family $x = 2t/(1+t^2)$, $U(x) = -(1+2x)/8 + A(1-x^2)/4$, optimal point $x_* = -1/(2A)$, rational optimal energy $U(x_*) = (4A^2 - 2A + 1)/(16A)$, realizability $0 < x_* \le 1$, exact finite-cluster/Pauli variational justification, and all 10 strictly lowered rational upper endpoints.
   - **Part III (Kagome–Kitaev):** Independently check the conditional vortex-free pure-point integral/series representation, both sign conventions, the exact tail bound, and the certified 18-digit rational enclosure $[-196824654693986708, -196824654693986707] / 10^{18}$.
   - Flag any algebra, sign, normalization, tail-bound, boundary-case, or scope-honesty defect.
2. **Independent Exactness & Verification Rigor (all `.py`, `.json`, and `SHA256SUMS.txt`):**
   - Check zero-shared-code independence between primary verifier and independent oracle, and whether every exact-arithmetic claim is verified without hidden floats or tautological self-checks.
   - Check whether all 35 paired source-logic mutants genuinely die from live mathematical rejection (NOT stored-digest/probe shortcuts!), whether the 13 certificate tamper mutants are cleanly separated, whether the 12 crash controls (`OSError` + 5 exception classes) truly inject into active guarded code with `crash_as_kill == 0`, and whether the AST exactness scanner rejects float/inexact operations.
   - Check symlinked `--root` rejection (`os.lstat` before `.resolve()` across all entrypoints), CRLF manifest checks, `TMPDIR`-inside-root guards, `0444/0555` RO compatibility, and clean public prose (zero internal tags or stray host paths).

## Output Format
Begin line 1 with:
`VERDICT: PASS | P0:0 | P1:0 | P2:0` (or `PASS_WITH_FIXES` / `FAIL` with exact integer counts).
Then provide:
- **Method and execution limits** (exact files read, checks re-derived by hand).
- **Findings** grouped by `P0`, `P1`, `P2` with exact filenames and line numbers.
- **Confirmed strengths** (specific verified theorems and controls).
