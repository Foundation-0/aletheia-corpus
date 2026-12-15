Build a clean, self-contained, 100% deterministic exact-Z/Q mathematical certification suite in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/quartic_sos_persistent_gap/` investigating Minimal-Dimension Persistent Failure of Quartic SOS Exactness (Hilbert minimal dimension `n = 4` quaternary quartics + degree-4 Lasserre spherical cubic relaxation gap vs Palomar P662's `n = 14` construction; target repo: `Foundation-0/verge`).

Strict requirements:
- Pure Python stdlib ONLY (`int`, `fractions.Fraction`, `math`, `json`, `hashlib`, `pathlib`). ZERO third-party imports, ZERO floating-point arithmetic anywhere, ZERO bare `assert`s (use explicit `check(cond, label)` counting `total` and `failures` so `-I -B`, `-I -O -B`, and `-I -B -W error` execute identically!).
- Write deterministic `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/quartic_sos_persistent_gap/QUARTIC_SOS_GAP_CERT.json` (sorted keys, exact rational strings/integers, zero timestamps).
- DO NOT add any AI/vendor/CLI trailers or mentions in any file or receipt.

Verify all 4 pillars with exact zero-shared-code cross-checks:

### Pillar 1 — Minimal-Dimension (`n = 4`) Strictly Positive Non-SOS Quaternary Quartic (Persistent Quartic SOS Failure!)
- Consider the Choi-Lam quaternary quartic `Q_CL(w,x,y,z) = w^4 + x^2*y^2 + y^2*z^2 + z^2*x^2 - 4*w*x*y*z` and its strictly positive perturbation `Q_eps(w,x,y,z) = Q_CL(w,x,y,z) + eps * (w^2 + x^2 + y^2 + z^2)^2`.
- Prove exact algebraic non-negativity of `Q_CL` (exact algebraic identity or AM-GM verification: e.g. check `(w^2 + x^2 + y^2 + z^2) * Q_CL` — does multiplying by `S_2 = w^2+x^2+y^2+z^2` turn `Q_CL` into an EXPLICIT exact rational Sum of Squares in degree 6? Verify explicitly! Also check exact non-negativity of `Q_CL` via `Q_CL = (w^2 - xy)^2 + ...`? No, check the exact rational identity `(x^2 + y^2 + z^2) * Q_CL` or `S_2 * Q_CL`, e.g. `z^2 * Q_CL` or `w^2 * Q_CL`! Look: `Q_CL = (w^2 - yz)^2?` No: `2*(w^4 + x^2y^2 + y^2z^2 + z^2x^2 - 4wxyz) = (w^2 - xy)^2 + ...`? Test explicitly: `(w^2)^2 + (xy)^2 + (yz)^2 + (zx)^2 - 4wxyz = (w^2 - xy)^2 + (yz - zx)^2 + 2xy(w^2 - z^2)`? Wait — `w^4 + x^2y^2 + y^2z^2 + z^2x^2 - 4wxyz`: multiply by `S_2 = w^2+x^2+y^2+z^2` or use `2(a^2+b^2+c^2+d^2) - 4sqrt(abcd) >= 0` exact AM-GM `(u^2 - v^2)^2 >= 0`: `w^4 + x^2y^2 + y^2z^2 + z^2x^2 - 4wxyz = (w^2 - xy)^2 + (yz - zx)^2 + 2(w^2*xy + yz*zx - 2wxyz) = (w^2 - xy)^2 + (yz - zx)^2 + 2xy(w - z)^2`!!
  WAIT A SECOND — CHECK THAT IDENTITY!
  `(w^2 - xy)^2 + (yz - zx)^2 + 2*x*y*(w - z)^2`! Wait: `2*x*y` can be negative if `xy < 0`, so split cases by sign of `wxyz`: when `wxyz <= 0`, `-4wxyz >= 0` trivially; when `wxyz > 0`, pair `(w^2, yz)` or take `(w^2 - |xy|)^2 + (|yz| - |zx|)^2 + 2(|w||x||y||z| ...)` -> `a^4 + b^4 + c^4 + d^4 - 4abcd = (a^2 - b^2)^2 + (c^2 - d^2)^2 + 2(ab - cd)^2`!!
  YES!! Set `a = w, b = sqrt(|xy|)` -> EVEN BETTER, multiply `Q_CL` by `x^2` or `w^2 + x^2 + y^2 + z^2` to get an EXACT rational polynomial SOS identity without square roots, AND prove `Q_CL(w,x,y,z) >= 0` for ALL `(w,x,y,z) in Q^4` via exact `(a^2-b^2)^2` / case-split identity:
  `(w^4 + x^2y^2) - 2 w^2 |xy| >= 0`, `(y^2z^2 + z^2x^2) - 2 z^2 |xy| >= 0`, and `2|xy|(w^2 + z^2 - 2|wz|) = 2|xy|(|w| - |z|)^2 >= 0`!!
  CHECK THAT SUM: `(w^2 - |xy|)^2 + z^2(|y| - |x|)^2 + 2|xy|(|w| - |z|)^2 = w^4 - 2w^2|xy| + x^2y^2 + z^2y^2 - 2z^2|xy| + z^2x^2 + 2w^2|xy| - 4|wxyz| + 2z^2|xy| = w^4 + x^2y^2 + y^2z^2 + z^2x^2 - 4|wxyz| <= Q_CL(w,x,y,z)`!!
  **EXACT IDENTITY WITH ZERO SQUARE ROOTS (JUST `|w|, |x|, |y|, |z|`)!!** Verify it identically!).
- Construct explicit exact rational **strictly positive-definite** `10x10` moment matrix `M_2(L) > 0` on the 10 degree-2 monomials `[w^2, x^2, y^2, z^2, wx, wy, wz, xy, xz, yz]` parameterized by `(a, b, c, d, e)`:
  - Verify exact Bareiss / Cholesky LDL^T factorization proving EVERY leading principal minor `Delta_1 .. Delta_10 > 0` strictly!
  - Find a sharp exact rational tuple `(a, b, c, d, e)` maximizing the certified gap ratio `-L(Q_CL) / L((w^2+x^2+y^2+z^2)^2)` (e.g., `a=1, d=1, c=4, b=47, e=19/10` already gives `eps_max > 1/50`; optimize further over rationals!).
  - Certify for explicit rational `eps` (e.g. `eps = 1/50` or sharper!) that:
    1. `Q_eps(w,x,y,z) >= eps * (w^2+x^2+y^2+z^2)^2 > 0` for ALL nonzero `(w,x,y,z)` (strictly positive on `S^3`!),
    2. `L(Q_eps) < 0` with `M_2(L) > 0` strictly PD, proving `Q_eps` is **STRICTLY OUTSIDE THE QUARTIC SOS CONE** (persistent quartic SOS failure in Hilbert's minimal dimension `n = 4`!).

### Pillar 2 — Exact Reznick Degree-6 Multiplier Recovery (`S_2 * Q_CL` in `Sigma_{4,6}`) & Hilbert `n = 3` Contrast
- Verify explicitly whether `(w^2 + x^2 + y^2 + z^2) * Q_CL(w,x,y,z)` admits an exact rational Sum of Squares decomposition in degree 6 (`Sigma_{4,6}`) — construct the explicit exact rational polynomial squares (if it does!) OR prove the exact degree-6 SOS obstruction if higher degree is needed!
- Contrast cleanly with Hilbert's `n = 3` theorem (every PSD ternary quartic is SOS: test explicit ternary quartic slices of `Q_CL`, e.g. `z = 0 -> w^4 + x^2 y^2` and `w = x -> x^4 + x^2 y^2 + y^2 z^2 + z^2 x^2 - 4 x^2 y z = (x^2 - yz)^2 + x^2(y - z)^2` which IS an explicit 2-square SOS!!).

### Pillar 3 — Exact Exact-Q Lasserre Degree-4 Moment Obstruction on Spherical Homogeneous Quartics & Cubics (`S^(n-1)`)
- On the unit sphere `S^3 = {w^2+x^2+y^2+z^2 = 1}`, `Q_CL` satisfies `min_{S^3} Q_CL = 0` (attained at `(1/2, 1/2, 1/2, 1/2)` and sign-even permutations — verify exact zero locus!).
- Yet any degree-4 spherical SOS certificate `Q_CL - gamma = sigma_0 + (1 - S_2) * q_2` evaluated under our exact spherical-normalized positive moment functional `L_sph = L / L(S_2^2)` (where `L_sph(S_2 * m_2) = L_sph(m_2)` — verify exact quotient moment matrix `M_2(L_sph) >= 0` with `L_sph(1) = 1` and `L_sph((1 - S_2) * q_2) = 0` for EVERY quadratic `q_2`!!) forces `gamma <= L_sph(Q_CL) < 0 = min_{S^3} Q_CL`!!
  **WAIT — CHECK THAT!** A homogeneous degree-4 moment functional `L` with `L(S_2^2) = 1` automatically induces a VALID **degree-4 spherical moment functional** `L_sph` on `S^3` (defining degree-2 moments by `L_sph(m_2) := L(S_2 * m_2)` and degree-0 moment `L_sph(1) := L(S_2^2) = 1`!!)!
  Verify that exact homogenization-to-sphere lifting theorem:
  - `L_sph((1 - S_2) * m_2) = L(S_2 * m_2) - L(S_2 * m_2) = 0` IDENTICALLY for every degree-2 monomial `m_2` AND `L_sph(1 - S_2) = L(S_2^2) - L(S_2^2) = 0`!
  - The augmented `11x11` spherical moment matrix on `[1, w^2, x^2, y^2, z^2, wx, wy, wz, xy, xz, yz]` has rank 10 (`[1] = [w^2]+[x^2]+[y^2]+[z^2]` null vector) and is STRICTLY PSD with exact Bareiss/LDL^T certificate!
  - Therefore the **degree-4 Lasserre relaxation lower bound** for `min_{S^3} Q_CL` is STRICTLY NEGATIVE (`<= L_sph(Q_CL) < 0`) while the true minimum is `0`, proving a strict, exact rational Lasserre degree-4 gap on `S^3`!
- Also verify by exact `Fraction` linear algebra whether a **homogeneous cubic** `C(z)` on `S^2` or `S^3` (e.g. `xyz` on `S^2`: `min = -1/(3*sqrt(3))`) has a tight or gapped degree-4 spherical Lasserre relaxation, honestly comparing dimension `n=3, 4` quartic/cubic behavior with `P662`'s `n=14` cubic persistent failure!

### Pillar 4 — Negative Controls & Tamper Rejection
- Verify that perturbing the `10x10` moment matrix outside the PSD boundary (`e > sqrt(c*d)` or `3*c^2 >= a*(b+2d)`) strictly triggers a negative Bareiss minor (100% invalid-witness rejection!).
- Verify that setting `eps > -L(Q_CL) / L(S_2^2)` makes `L(Q_eps) > 0` (the witness honestly stops certifying non-SOS past its exact rational threshold!).

Execute and verify:
1. Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/quartic_sos_persistent_gap/verify_quartic_sos_gap.py`.
2. Run all 3 R4 parity modes (`-I -B`, `-I -O -B`, `-I -B -W error`), confirming identical check counts, `failures=0`, and identical `QUARTIC_SOS_GAP_CERT.json` SHA-256.
3. Run `$HOME/.local/bin/aletheia audit-check [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/quartic_sos_persistent_gap` (PASS, 0 leaks, 0 bare asserts).
4. Write concise receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/quartic_sos_gap_receipt.txt` with exact totals, cert SHA-256, `audit-check` verdict, optimal exact rational `(a,b,c,d,e)` and `eps` gap, `S^3` spherical Lasserre gap, Reznick degree-6 findings, and Pure-Init Lean v4.36.0 `[]`-axiom theorem blueprint for `Foundation-0/verge`.
