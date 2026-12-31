# Blinded Independent Mathematical & Verification Audit

Inspect ONLY the read-only snapshot directory:
`[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/robust_ame_audit_r1`

Do NOT modify any files (the snapshot is read-only) and do NOT consult any files outside this snapshot directory. Read every file in the snapshot in full.

## Audit Scope
1. **Mathematical Proofs & Quantum Information Bounds (`MANUSCRIPT.md`, `README.md`):**
   - Independently re-derive the Rains shadow / swap-polynomial identity relating pure-state reduced-density purities (and marginal excess impurities $r_j$) to the signed polynomial coefficients $c_j$ and slack $s < 0$, and verify the resulting quantitative lower bound:
     $$\max_{1 \le j < n} r_j \ge \frac{-s}{D^{\lfloor n/2 \rfloor} \sum_{j=1}^{n-1} \max(c_j, 0)}.$$
   - Independently spot-check exact $(n, D, t)$ triples including `(12, 3, 12)` (`s = -480`, positive interior mass `2046`, bound `80/248589`), boundary cases, and extremal bounds (`1461/5671021969408` to `9/14752`).
   - Independently re-derive the rank-3 signed projector control (`12` terms of `-1/27` among `216` ordered pairs giving `-1/486`) and verify why true pure-state shadow inequalities avoid negative signed-moment pitfalls.
   - Check every definition, index, sign, normalization, prior-art citation, and scope claim for gaps or overclaims.
2. **Independent Exactness & Verification Rigor (all `.py`, `.json`, and `SHA256SUMS.txt`):**
   - Verify zero-shared-code independence between `verify_robust_ame.py` and `independent_oracle.py`, and confirm neither relies on floats, hidden approximations, or tautological self-checks.
   - Verify that all 32 paired source-logic mutants genuinely die via live mathematical rejection (NOT stored-digest/probe shortcuts!), that the 16 certificate tamper mutants are cleanly separated, that the 12 crash controls across 6 exception classes genuinely inject into active guarded code (`crash_as_kill == 0`), and that the AST exactness scanner catches inexact arithmetic (including `eval`/`getattr` bypasses if relevant).
   - Check symlinked `--root` (and parent component) rejection via `os.lstat` before `.resolve()` across all entrypoints, CRLF manifest checks, `TMPDIR`-inside-root guards, `0444/0555` RO compatibility, Python version / POSIX checks, and clean public prose (zero internal tags or host paths).

## Output Format
Begin line 1 with:
`VERDICT: PASS | P0:0 | P1:0 | P2:0` (or `PASS_WITH_FIXES` / `FAIL` with exact integer counts).
Then provide:
- **Method and execution limits** (exact files read, checks re-derived by hand).
- **Findings** grouped by `P0`, `P1`, `P2` with exact filenames and line numbers.
- **Confirmed strengths** (specific verified theorems and controls).
