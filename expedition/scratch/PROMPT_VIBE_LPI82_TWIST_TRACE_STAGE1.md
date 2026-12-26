Build an independent, zero-shared-code exact-Z/Q Python verification suite in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/elliptic_twist_trace_2d/` for three pure-algebra / arithmetic-geometry pillars targeting `Foundation-0/math0` (NO bare `assert`s — use explicit `if not cond: failures.append(...)`; deterministic `0` RNG or seeded only; pure stdlib `fractions.Fraction`, `math`, `json`, `hashlib`, `pathlib`; NO internal IDs or `[REDACTED_SECRET:unix_home_path]` paths inside generated scripts/certs).

Create `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/elliptic_twist_trace_2d/verify_elliptic_twist_trace.py` writing `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/elliptic_twist_trace_2d/ELLIPTIC_TWIST_TRACE_CERT.json` and checking ALL THREE exact pillars:

1. **Pillar 1 — Universal 2x2 Matrix Trace, Adjugate, Chebyshev/Frobenius & General-Determinant Fricke-Vogt Algebra:**
   - For 2x2 integer matrices `g = [[a, b], [c, d]]`, `h = [[e, f], [p, q]]`, define `T(M) = M_00 + M_11`, `det(M) = M_00*M_11 - M_01*M_10`, and adjugate `adj(M) = [[M_11, -M_01], [-M_10, M_00]]`.
   - Verify over a rich deterministic grid of 2x2 integer matrices (both invertible and singular, positive and negative determinants, primes `det = p`):
     (a) **Cayley-Hamilton & Adjugate identities:** `h^2 - T(h)*h + det(h)*I == 0`, `h + adj(h) == T(h)*I`, `h * adj(h) == det(h)*I`.
     (b) **Common-determinant 2D trace identity (denominator-free & rational):**
         `T(g) * T(h) == T(g*h) + T(g*adj(h))` identically; and whenever `det(h) != 0`, `T(g)*T(h) == T(g*h) + det(h)*T(g*h^{-1})` in exact `Fraction`.
     (c) **Universal Chebyshev / Frobenius prime-power trace recurrence:**
         `T(g^{n+2}) == T(g) * T(g^{n+1}) - det(g) * T(g^n)` for all `n in 0..10` and exact closed-form prime-power Frobenius trace `a_{p^k} = T(Frob_p^k)` when `T(g) = a_p, det(g) = p`!
     (d) **General-determinant Fricke-Vogt commutator trace identity:**
         `T(g * h * adj(g) * adj(h)) == det(h)*T(g)^2 + det(g)*T(h)^2 + T(g*h)^2 - T(g)*T(h)*T(g*h) - 2*det(g)*det(h)` identically (and note special case `det(g) = det(h) = 1` gives the classical Markoff-Fricke identity `T([g, h]) = T(g)^2 + T(h)^2 + T(gh)^2 - T(g)T(h)T(gh) - 2`!).
     (e) **Negative-control wrong-sign witness:** Verify `T(g)*T(h) != T(g*h) - T(g*adj(h))` on an explicit pair (`g = [[1, 1], [0, 1]], h = [[1, 0], [1, 1]]`).

2. **Pillar 2 — Exact Rational Weierstrass Points, Doubling & Nagell-Lutz Non-Torsion Witnesses (Level-32 & Level-11 Twists):**
   - **(a) Level-32 Congruent-Number Curve `E_5 : y^2 = x^3 - 25*x` (twist of `E_1 : y^2 = x^3 - x` by `d = 5`):**
     * Verify `P = (25/4, 75/8)` lies exactly on `E_5` in `Fraction` AND in denominator-cleared integer form (`2^6 * y^2 = x^3 - 25*x*4^2`, i.e., `75^2 = 25^3 - 25*25*16 = 5625`).
     * Compute exact Weierstrass tangent doubling `2P = (x2, y2)` in `Fraction` and verify `2P == (1681/144, -62279/1728)`, lies on `E_5`, AND verify exact denominator-cleared integer equation `62279^2 == 1681^3 - 25 * 1681 * 144^2`!
     * Compute exact `3P = 2P + P` on `E_5` in `Fraction`, verify `3P` lies on `E_5` and `x(3P) != x(P)`, `3P != O`.
     * Verify Nagell-Lutz non-torsion criterion (`denom(x(P)) = 4 > 1`, `4 * 1681 / 144` non-integral, `disc(E_5) = -16 * (4*(-25)^3) = 1000000 != 0`): since `x(P) not in Z`, `P` cannot be a torsion point -> `rank E_5(Q) >= 1`!
     * Verify the exact rational right triangle `(3/2, 20/3, 41/6)` has legs `(a, b, c)` with `a^2 + b^2 = c^2` and area `(1/2)*a*b = 5` (corresponding to `P` / `2P`!).
   - **(b) Level-11 Twist Curve `E_{11, 13} : y^2 = x^3 - 432*13^2*x + 8208*13^3` (`A = -73008, B = 18032976`):**
     * Verify `Q = (537/4, -26109/8)` lies exactly on `E_{11, 13}` in `Fraction` AND denominator-cleared integer form!
     * Verify `disc(E_{11, 13}) = -16 * (4*A^3 + 27*B^2) != 0` (exact integer value, report prime factorization!).
     * Compute exact Weierstrass doubling `2Q` in `Fraction`, verify `2Q` lies on `E_{11, 13}` and report exact numerator/denominator of `2Q`!
     * Verify `denom(x(Q)) = 4 > 1` -> by Nagell-Lutz, `Q` has infinite order (`rank E_{11, 13}(Q) >= 1`)!

3. **Pillar 3 — Exact Finite-Field Point Counting, Hasse Bound & Quadratic-Twist Sign-Flip Law (`F_p` Exact Oracles):**
   - For `E_1 : y^2 = x^3 - x` and its `d = 5` twist `E_5 : y^2 = x^3 - 25*x` across all odd good primes `p in {3, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47}` (`p != 2, 5`):
     * Compute exact `#E_1(F_p)` and `#E_5(F_p)` by brute-force enumeration over `F_p`, Frobenius traces `a_p(E_1) = p + 1 - #E_1(F_p)` and `a_p(E_5) = p + 1 - #E_5(F_p)`.
     * Verify exact **quadratic-twist trace sign-flip identity**: `a_p(E_5) == legendre(5, p) * a_p(E_1)` for EVERY prime `p` (`100%` match!), plus exact **Hasse bound** `a_p^2 <= 4*p`, plus **CM supersingularity at `p == 3 (mod 4)`**: `a_p(E_1) == a_p(E_5) == 0` for EVERY `p == 3 (mod 4)`!
   - For base Level-11 curve `E_{11} : y^2 = x^3 - 432*x + 8208` and its `d = 13` twist `E_{11, 13} : y^2 = x^3 - 432*13^2*x + 8208*13^3` across good primes `p in {5, 7, 17, 19, 23, 29, 31, 37, 41, 43, 47}` (`p not in {2, 3, 11, 13}`):
     * Compute exact `#E_{11}(F_p)`, `#E_{11, 13}(F_p)`, `a_p(E_{11})`, `a_p(E_{11, 13})`.
     * Verify exact **quadratic-twist sign-flip identity** `a_p(E_{11, 13}) == legendre(13, p) * a_p(E_{11})` AND exact **Hasse bound** `a_p^2 <= 4*p` for EVERY prime `p`!
   - Link Pillar 1 & Pillar 3: construct exact integer Frobenius matrices `F_p` with `T(F_p) = a_p`, `det(F_p) = p` and verify `#E(F_{p^2}) = p^2 + 1 - T(F_p^2) = p^2 + 1 - (a_p^2 - 2p)` matches exact quadratic-extension Frobenius trace!

Execution & Verification gates:
- Run `verify_elliptic_twist_trace.py` under all 3 isolated Python modes (`python3 -I -B`, `-I -O -B`, `-I -B -W error`), confirming `failures=0`, `all_checks_passed=true`, and identical `sha256sum` of `ELLIPTIC_TWIST_TRACE_CERT.json` across all 3 runs; remove `__pycache__`.
- Run `$HOME/.local/bin/aletheia audit-check [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/elliptic_twist_trace_2d --safety-scan` confirming `PASS`, `leak_count=0`, `bare_assert_count=0`, `unseeded_rng_warning_count=0`.
- Write concise receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/elliptic_twist_trace_receipt.txt` (checks, failures, exact 3x-I cert SHA-256, `2Q` & `3P` exact coordinates, `disc(E_{11,13})`, Frobenius sign-flip summary, `audit-check PASS`).
