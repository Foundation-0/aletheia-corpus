Conduct an exact-$\mathbb{Z}/\mathbb{Q}$ tomography of **`upper-spectrum`** (`T = m + 9(n+2)`, finite cover `144 <= n <= 511` + top-range realizations) and **`missing-119`** ($n \equiv 23 \pmod{24}$ polycube spectrum gap at $n = 119$, excess $16$) in `$HOME/.cache/aletheia-work/mgpai22_math_portal/math-sprint/results/{upper-spectrum,missing-119}` to close/certify the unformalized finite cover & arithmetic-geometric gaps and identify the sharpest Pure-`Init` Lean 4 (`v4.36.0`) / upstream PR contribution!

Working directory: `$HOME/Projects/expedition/scratch/mgpai22_upper_missing119` (create if missing).
Read-only portal sources (DO NOT modify `mgpai22_math_portal/`!):
1. `$HOME/.cache/aletheia-work/mgpai22_math_portal/math-sprint/results/upper-spectrum/` (`REVIEW.md`, Lean files, TeX/paper & any scripts).
2. `$HOME/.cache/aletheia-work/mgpai22_math_portal/math-sprint/results/missing-119/` (`REVIEW.md`, `MissingVolume.lean`, TeX/paper & any scripts).

Tasks (ZERO floats in mathematical checks — exact `int` / `fractions.Fraction` ONLY!):
1. **`upper-spectrum` Finite Cover (`144 <= n <= 511`) & `top_interval`/`fixed_interval` Exact Verification:**
   - Extract the exact integer constructions, interval bounds, and finite-cover claim for `144 <= n <= 511` (and `n >= 512` asymptotic transition!) from `upper-spectrum`.
   - Independently verify in exact integer arithmetic (zero shared code!) EVERY integer $n \in [144, 511]$ (and the boundary transition at $n = 512$, plus small boundary cases $n < 144$ to locate exact sharpness/failures!):
     - Does the claimed finite cover hold with `0` gaps across ALL `144 <= n <= 511`?
     - Are the geometric realization invariants (volume/box/connectedness/convex-hull upper bound) exact integers that can be kernel-checked in Pure-`Init` Lean `v4.36.0` (closing the `REVIEW.md` "finite cover 144 <= n <= 511 outside Lean" gap!)?
     - Check for ANY gap, slack, off-by-one boundary, or sharper threshold (e.g., does it already start below `144`, or fail at `143`?)!
2. **`missing-119` Exceptional Class ($n \equiv 23 \pmod{24}$) & Exact Excess-16 Obstruction:**
   - Extract the exact arithmetic-geometric reduction in `missing-119` (`MissingVolume.lean` + paper).
   - Independently verify in exact integer arithmetic:
     - Why `n = 119` (`119 = 5*24 - 1`, excess `16`) is a genuine polycube spectrum gap,
     - Test neighboring $n \equiv 23 \pmod{24}$ values (`23, 47, 71, 95, 119, 143, 167, 191, ...`) to determine the exact obstruction boundary (which values are achievable vs blocked, and what exact box/layer-partition inequalities separate `119` from `143`!).
3. **Standalone Certified Verifier & Audit:**
   - Write `$HOME/Projects/expedition/scratch/mgpai22_upper_missing119/verify_upper_missing119.py` (ZERO bare `assert`s, ZERO floats, deterministic sorted-key JSON cert `UPPER_MISSING119_CERT.json` with SHA-256).
   - Run `3× -I` parity (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) -> byte-identical & `FAILURES=0`.
   - Run `$HOME/.local/bin/aletheia audit-check "$HOME/Projects/expedition/scratch/mgpai22_upper_missing119"` -> MUST `PASS`.
4. **Write Receipt:**
   Write concise `<=15` line receipt to `$HOME/Projects/expedition/scratch/mgpai22_upper_missing119_receipt.txt`:
   - `CHECKS=...`, `FAILURES=0`, `CERT_SHA256=...`, `PY_3X_PARITY=PASS`, `AUDIT_CHECK=PASS`,
   - `UPPER_COVER_VERDICT=...` (exact `144..511` status + exact onset boundary!),
   - `MISSING119_VERDICT=...` (exact `n ≡ 23 mod 24` classification & `119` vs `143` separation!),
   - `LEAN_TARGET=...` (exact Pure-`Init` Lean `v4.36.0` gap-closure scope!),
   - `UPSTREAM_PR_VALUE=...` (concrete contribution to `mgpai22/math`),
   - `VERDICT=N0|N1|N2_CANDIDATE`.
