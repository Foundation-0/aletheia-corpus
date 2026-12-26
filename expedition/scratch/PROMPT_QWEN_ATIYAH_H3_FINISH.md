Finish, debug, and verify the exact Stage-1 mathematical suite for Euclidean and Hyperbolic H^3 Atiyah-Sutcliffe determinants (n = 2, 3, 4) in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/atiyah_sutcliffe_h3/`.

An initial draft `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/atiyah_sutcliffe_h3/verify_atiyah_sutcliffe_h3.py` (609 lines) already exists on disk, and previously failed at line 293 (`lorentz`) with `TypeError: unsupported operand type(s) for +: 'dict' and 'dict'` where algebraic-field elements were added using `+` instead of the script's exact field-addition helper.

Your task (strictly exact arithmetic via Python `int`, `fractions.Fraction`, `math.isqrt`, exact quadratic/cyclotomic field rings — ZERO floating-point approximations in any proof/certification check, ZERO bare `assert`s so `python3 -I -O -B` checks every single assertion identically):
1. Read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/PROMPT_VIBE_ATIYAH_H3_EXACT_STAGE1.md` and `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/atiyah_sutcliffe_h3/verify_atiyah_sutcliffe_h3.py`.
2. Fix ALL algebraic-field arithmetic bugs and any mathematical/edge-case defects in `verify_atiyah_sutcliffe_h3.py` so every pillar in `PROMPT_VIBE_ATIYAH_H3_EXACT_STAGE1.md` is verified with 100% exact arithmetic (and clean, independent zero-shared-code cross-checks where appropriate):
   - Pillar 1: Euclidean n=3 Atiyah-Sutcliffe determinant exact Schur factorization `D_Eucl(a,b,c) = 1 + (a+b-c)(a+c-b)(b+c-a)/(8abc)`, exact universal positivity identity `abc - (a+b-c)(a+c-b)(b+c-a) = (a-b)^2(a+b-c) + c(a-c)(b-c) >= 0` proving `1 <= D_Eucl <= 9/8` with exact equality characterization (collinear -> 1, equilateral -> 9/8), plus n=2 and Euclidean n=4 exact rational configurations (regular tetrahedron, square, collinear, etc.).
   - Pillar 2: Hyperbolic H^3 n=2, 3, 4 Atiyah-Sutcliffe determinant via exact Klein/Poincare/Lorentz/SL(2,C) spinor formulation (`PSL(2,C)` invariance verified across non-trivial exact `SL(2,C)` Mobius transforms, exact curvature/scale limit recovering Euclidean `D_Eucl`, explicit exact hyperbolic `n=3` and `n=4` witnesses with exact `D_hyp >= 1` and comparison vs Euclidean C1/C2/C3 conjectures).
   - Pillar 3: Cross-check / seam analysis connecting the Atiyah-Sutcliffe spinor Gram/determinant operator to Schur complement / Cauchy-Binet / triangle-inequality boundary locus (`D = 1` on collinear/geodesic boundary), with matched negative controls / falsifiers (e.g. non-metric / sign-flipped inputs violating `D >= 1`, demonstrating sharpness).
3. Ensure `verify_atiyah_sutcliffe_h3.py` writes deterministic `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/atiyah_sutcliffe_h3/ATIYAH_SUTCLIFFE_H3_CERT.json` (sorted keys, exact rational strings/integers, zero timestamps/randomness) and prints a clear summary including total checks and `failures=0`.
4. Run full R4 parity `3x -I` from `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/atiyah_sutcliffe_h3/`:
   - `python3 -I -B verify_atiyah_sutcliffe_h3.py`
   - `python3 -I -O -B verify_atiyah_sutcliffe_h3.py`
   - `python3 -I -B -W error verify_atiyah_sutcliffe_h3.py`
   Verify all 3 runs exit 0 with `failures=0`, identical check counts, and identical `ATIYAH_SUTCLIFFE_H3_CERT.json` SHA-256.
5. Run `$HOME/.local/bin/aletheia audit-check [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/atiyah_sutcliffe_h3` (must PASS, 0 leaks, 0 bare asserts).
6. Write concise receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/atiyah_sutcliffe_h3_receipt.txt` with:
   - Total exact checks passed (`N/N`, `failures=0`) across all 3 `-I` modes
   - `ATIYAH_SUTCLIFFE_H3_CERT.json` SHA-256
   - `audit-check` verdict
   - Concise summary of exact closed-form identities, witnesses, `PSL(2,C)` invariance verification, Euclidean limit, and sharp boundary/falsifier results (explicitly listing exact Lean-ready Pure-Init theorem targets for `Foundation-0/point-charges`).
