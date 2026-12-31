# Independent Blinded Read-Only Audit: `j3o_g9_supremum` (`sup ||G_9||^2` on `J_3(O)`)

## Mission & Blinded Read-Only Protocol
You are performing an independent adversarial mathematical and computational audit of the locked read-only package in your current working directory (`[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/j3o_g9_supremum_audit`).
- **STRICTLY READ-ONLY ON SNAPSHOT:** Do NOT modify, add, or create any file inside the snapshot directory (it is `chmod -R a-w`; keep zero `__pycache__`, always run Python with `CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 python3 -I -B`). Use `/tmp/audit_j3o_g9_work` for any independent zero-shared-code scripts, then delete `/tmp/audit_j3o_g9_work` before finishing.
- Write your complete audit verdict ONLY to:
  `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/j3o_g9_supremum_audit_verdict.md`
- Line 1 MUST be one of:
  `VERDICT: PASS` | `VERDICT: PASS_WITH_FIXES` | `VERDICT: FAIL`
- Line 2 MUST be:
  `P0: <int> | P1: <int> | P2: <int>`

## Audit Checklist (Every Item Mandatory)
1. **Integrity & Reproducibility Replays from Scratch:**
   - Run `sha256sum -c SHA256SUMS.txt` (verify `6/6 OK` at start AND end).
   - Run `python3 -I -B verify_j3o_g9_supremum.py`, `python3 -I -B mutate_j3o_g9_supremum.py`, and `python3 -I -B run_r4.py --check` (note: if `run_r4.py` references the original report filename instead of `REPORT.md`, check that explicitly and distinguish snapshot-rename from code defect!).
   - Run 3-mode R4 parity (`-I -B`, `-I -O -B`, `-I -B -W error`) on `verify_j3o_g9_supremum.py` and verify byte-identical stdout, empty stderr, and AST purity (0 bare `assert`, 0 `float`/`complex` literals or casts, 0 true division `/` in exact routines).
   - Test invalid CLI flags on all scripts (must reject with nonzero exit cleanly).
   - Inspect `mutate_j3o_g9_supremum.py` for strict subprocess/exception judging (no false kills via syntax/import error or unexpected exception).
2. **Independent Zero-Shared-Code Mathematical Audit (in `/tmp/audit_j3o_g9_work`):**
   - Independently build raw octonions $\mathbb{O}$ (Fano plane) and $J_3(\mathbb{O})$ from scratch with ZERO shared code from the package.
   - Verify the exact normalization of $G_9$ (`H_9(x,y,z) - H_9(y,x,z)` with `{x,y} = xy + yx`, `U_{x,z} y = xyz + zyx`) and $G_8$ (`G8x64` vs `nabla_C Q_8` — clarify exact factor of 2 between `{x,y} = xy + yx` and `x o y = (xy+yx)/2`!).
   - Independently verify the claimed supremum $v = (50053 + 95489\sqrt{2329})/6718464$ IS ACTUALLY ATTAINED by an explicit spin-1 triple $(A, B, C)$ on your independent $J_3(\mathbb{O})$ evaluator!
   - Search numerically/adversarially (e.g. random + gradient-ascent / Nelder-Mead / L-BFGS on `J_3(O)` triples in `/tmp`) for ANY spin-1 triple (or general traceless normalized triple!) with $\|G_9\|^2 > v$! Report the highest value found for (a) spin-1 $C$ and (b) general non-spin-1 $C$!
   - Line-by-line proof audit of `MANUSCRIPT.md` (read in `<= 450L` slices):
     - Theorem 1 ($F_4 \times SL_2(\mathbb{R})$ reduction to 4 vectors in $\mathbb{C}^4$ + $y$, zero-diagonal bound $E \le v w^3$ via exact $\mathbb{Q}(\sqrt{2329})$ square certificate, nonzero-diagonal `3/10 + 2/5 + 3/10` deficit split + Bernstein certificate, boundary/degenerate continuity limits!).
     - Theorem 2 (exactly two $F_4$-orbits of maximizers, trivial stabilizer, dimension 52).
     - Theorem 3 (Hessian inertia `(0, 23, 52)` and `(0, 22, 28)`, strict local max modulo $F_4$; verify that the polynomial roots are honestly marked as 150-digit identifications, not proved!).
     - Theorem 4 (general traceless $C$ upper bound $\|G_9\|^2 \le 3v$).
     - Check for any unstated boundary assumption, division-by-zero gap, or hidden floating-point step!
   - Inject at least `5` fresh novel semantic mutations into a `/tmp` copy of `verify_j3o_g9_supremum.py` to test whether the verifier catches subtle bugs.
3. **Final Report & Cleanup:**
   - Delete `/tmp/audit_j3o_g9_work`, re-verify `sha256sum -c SHA256SUMS.txt` (`6/6 OK`, zero `__pycache__` in snapshot), and write the concise, evidence-backed audit report to `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/j3o_g9_supremum_audit_verdict.md` with exact `P0`/`P1`/`P2` findings and line citations.
