Formalize the verified 2x2 matrix trace algebra, Level-32/Level-11 elliptic curve rational twist witnesses, and finite-field Frobenius sign-flip results from `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/elliptic_twist_trace_2d/` in Pure-`Init` Lean `v4.36.0` (`[]` axioms) and open a clean PR on `Foundation-0/math0` (`feat/elliptic-twist-trace-2d`).

IMPORTANT WORKFLOW RULES:
- Clone `Foundation-0/math0` directly into `/tmp/math0_elliptic_twist_trace` (`git clone --depth 1 https://github.com/Foundation-0/math0.git /tmp/math0_elliptic_twist_trace`), create branch `feat/elliptic-twist-trace-2d`, and work in `projects/elliptic-twist-trace-2d/`.
- Serialize EVERY `lake build` and `leanchecker` call with `flock /tmp/lean_build.lock`.
- Pure `Init` Lean `v4.36.0` ONLY (`leanprover/lean4:v4.36.0`, NO Mathlib, NO `sorry`, NO `native_decide`, NO `axiom`). EVERY `theorem` in `EllipticTwistTrace2D.lean` MUST report `does not depend on any axioms` (`[]` — ZERO `propext`, `Quot.sound`, `Classical.choice`, `Lean.ofReduceBool`).

Source oracle already verified (`63,120/63,120` checks PASS, `3x -I` SHA-256 `cfa84f969b0791c9086970b1974e6db1e1929d98b96acfb9da0016690687f7f0`, `audit-check PASS` `0` leaks):
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/elliptic_twist_trace_2d/verify_elliptic_twist_trace.py`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/elliptic_twist_trace_2d/ELLIPTIC_TWIST_TRACE_CERT.json`

Required Pure-`Init` Lean `v4.36.0` (`[]`-axiom) theorems in `projects/elliptic-twist-trace-2d/lean/EllipticTwistTrace2D.lean`:
1. **Pillar 1 — Universal 2x2 Matrix Trace, Adjugate, Chebyshev/Frobenius & Fricke-Vogt Algebra (ALL `g h : Mat2 Int`, ALL `n : Nat`):**
   - Define `Mat2` over `Int` with `mul`, `add`, `sub`, `smul`, `id`, `zero`, `pow`, `tr`, `det`, `adj`.
   - Prove UNIVERSALLY (for ALL `g h : Mat2 Int`):
     * `mul_assoc`, `det_mul` (`det (g * h) = det g * det h`), `tr_mul_comm` (`tr (g * h) = tr (h * g)`), `det_adj` (`det (adj h) = det h`), `tr_adj` (`tr (adj h) = tr h`)
     * `add_adj` (`h + adj h = smul (tr h) id`), `mul_adj` (`h * adj h = smul (det h) id`), `adj_mul` (`adj h * h = smul (det h) id`)
     * **Universal Cayley-Hamilton:** `h * h - smul (tr h) h + smul (det h) id = zero` (or `h * h + smul (det h) id = smul (tr h) h`)
     * **Universal Common-Determinant 2D Trace Identity:** `tr g * tr h = tr (g * h) + tr (g * adj h)` (and its rational inverse corollary when `h * hInv = smul d id` -> `d * (tr g * tr h) = d * tr (g * h) + det h * ...`, plus exact `det = 1` specialization `tr g * tr h = tr (g * h) + tr (g * adj h)`)
     * **Universal Chebyshev / Frobenius Power Trace Recurrence (ALL `g : Mat2 Int`, ALL `n : Nat`):**
       `tr (pow g (n + 2)) = tr g * tr (pow g (n + 1)) - det g * tr (pow g n)`
       (and corollary for `n = 0`: `tr (pow g 2) = tr g * tr g - 2 * det g`, matching Frobenius `#E(F_{p^2}) = p^2 + 1 - (a_p^2 - 2p)`!)
     * **Universal General-Determinant Fricke-Vogt Commutator Trace Identity (ALL `g h : Mat2 Int`):**
       `tr (g * h * adj g * adj h) = det h * (tr g)^2 + det g * (tr h)^2 + (tr (g * h))^2 - tr g * tr h * tr (g * h) - 2 * det g * det h`
       and the classical `SL_2` (`det g = 1 /\ det h = 1`) Markoff-Fricke corollary!
     * **Negative-control wrong-sign witness:** explicit `g, h` where `tr g * tr h != tr (g * h) - tr (g * adj h)`.

2. **Pillar 2 — Exact Level-32 & Level-11 Rational Weierstrass Points, Doubling, Addition & Nagell-Lutz Non-Torsion Certificates:**
   - Define exact integer-fraction / homogeneous projective Weierstrass curve predicate `onCurve A B x y z : Prop := y^2 * z = x^3 + A * x * z^2 + B * z^3` (or exact `Rat` pair `(num, den)` with `den > 0` and denominator-cleared curve/doubling/addition predicates!).
   - **Level-32 Congruent-Number Curve `E_5 : y^2 = x^3 - 25*x`:**
     * Prove `P = (25/4, 75/8)` lies on `E_5`, `2P = (1681/144, -62279/1728)` is the exact tangent-doubling of `P` and lies on `E_5`, and `3P = (127351225/2439844, 1430549626725/3811036328)` is the exact chord sum `2P + P` and lies on `E_5`!
     * Prove `disc(E_5) = 1000000 != 0` and `gcd(25, 4) = 1` with `4 != 1` (non-integral x-coordinate certifying Nagell-Lutz non-torsion).
     * Prove the exact rational right triangle `(3/2, 20/3, 41/6)` satisfies Pythagoras `a^2 + b^2 = c^2` and area `(1/2)*a*b = 5` (cleared integer forms!).
   - **Level-11 Twist Curve `E_{11, 13} : y^2 = x^3 - 73008*x + 18032976`:**
     * Prove `Q = (537/4, -26109/8)` lies on `E_{11, 13}`, `2Q = (-3891186615/14961424, 255081532234437/57870788032)` is the exact tangent-doubling of `Q` and lies on `E_{11, 13}`!
     * Prove `disc(E_{11, 13}) = -115576038274904064 = -(2^12 * 3^12 * 11 * 13^6) != 0` and `gcd(537, 4) = 1` with `4 != 1` (non-integral x-coordinate certifying Nagell-Lutz non-torsion).

3. **Pillar 3 — Exact Finite-Field Point Counting, Hasse Bound & Quadratic-Twist Sign-Flip Law (Kernel-Checked `[]` Axioms):**
   - Implement exact finite-field point counter `countE (A B p : Nat)` and Frobenius trace `traceE (A B p : Nat) : Int := (p + 1 : Int) - (countE A B p : Int)` and Legendre symbol `legendre (d p : Nat) : Int`.
   - Prove by kernel-checked `decide` (`[]` axioms):
     * **Level-32 `E_1` vs `E_5` (`d = 5`) across all 13 odd good primes `p in [3, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47]`:**
       - Exact quadratic-twist sign flip `traceE E_5 p = legendre 5 p * traceE E_1 p` for all 13/13 primes;
       - Exact Hasse bound `(traceE E_1 p)^2 <= 4 * p` and `(traceE E_5 p)^2 <= 4 * p` for all 13/13 primes;
       - Exact CM supersingularity `traceE E_1 p = 0 /\ traceE E_5 p = 0` for all `p % 4 = 3` (`3, 7, 11, 19, 23, 31, 43, 47`).
     * **Level-11 `E_{11}` vs `E_{11, 13}` (`d = 13`) across all 11 good primes `p in [5, 7, 17, 19, 23, 29, 31, 37, 41, 43, 47]`:**
       - Exact quadratic-twist sign flip `traceE E_{11,13} p = legendre 13 p * traceE E_{11} p` for all 11/11 primes;
       - Exact Hasse bound `(traceE E_{11} p)^2 <= 4 * p` and `(traceE E_{11,13} p)^2 <= 4 * p` for all 11/11 primes.
     * **Bridge Theorem (Pillar 1 + Pillar 3):** For any `a p : Int`, the companion Frobenius matrix `F = [[a, -p], [1, 0]]` has `tr F = a`, `det F = p`, and `tr (pow F 2) = a^2 - 2 * p` universally!

Packaging, Verification & PR Ship:
1. Copy `verify_elliptic_twist_trace.py` and `ELLIPTIC_TWIST_TRACE_CERT.json` into `projects/elliptic-twist-trace-2d/` and re-run `3x -I` (`python3 -I -B`, `-I -O -B`, `-I -B -W error`) confirming `63,120/63,120` checks (`failures=0`) and identical cert SHA-256 across all 3 runs; remove `__pycache__`.
2. Build and verify Lean under `flock /tmp/lean_build.lock`:
   - `flock /tmp/lean_build.lock lake build` (0 warnings/errors)
   - `flock /tmp/lean_build.lock lake env "$HOME/.local/bin/leanchecker" --fresh EllipticTwistTrace2D` (`RC=0`)
   - Verify EVERY `theorem` in `EllipticTwistTrace2D.lean` prints `does not depend on any axioms` (`N/N []`) via temp file `/tmp/check_ett_axioms.lean` (then delete it!).
3. Ensure `lean/.gitignore` excludes `.lake` and `*.olean`, write `README.md` (author: Ahraz Arifuddin — crisp, direct technical prose, no stock AI intros, no internal IDs like `EXP-`/`SOP-`/`LPI-`/`P648`/`Rank`, no model/CLI/vendor names, no `[REDACTED_SECRET:unix_home_path]` paths), and generate `SHA256SUMS` (`sha256sum -c SHA256SUMS` PASS).
4. Run `$HOME/.local/bin/aletheia audit-check /tmp/math0_elliptic_twist_trace/projects/elliptic-twist-trace-2d --safety-scan` confirming `PASS`, `leak_count=0`, `bare_assert_count=0`, `unseeded_rng_warning_count=0`. Confirm `grep -rnE "/home/|codex|claude|gemini|mistral|qwen|EXP-|SOP-|LPI-|P648|TRACK" projects/elliptic-twist-trace-2d` returns 0 matches.
5. Commit cleanly on `feat/elliptic-twist-trace-2d` (no `.lake`, no `.olean`, no `__pycache__`), `git push -q -u origin feat/elliptic-twist-trace-2d`, open PR on `Foundation-0/math0` (`gh pr create` with clean technical prose), and write receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/elliptic_twist_math0_lean_pr_receipt.txt` (PR URL, branch, commit SHA, Lean theorem count `N/N []`, `leanchecker --fresh RC=0`, Python `3x -I` checks + cert SHA-256, `SHA256SUMS PASS`, `audit-check PASS`, committed file list).
