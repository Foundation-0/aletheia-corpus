You are executing `LPI-272G`, a verifier-locked frontier mathematics proof strike using `claude-opus-5-6` (`--effort max`) targeting exact rational Delsarte linear-programming & Cohn-Kumar universal-optimality certificates in standalone pure-`Init` Lean 4 (ZERO Mathlib imports, ZERO `sorry`, targeting literally ZERO axioms `[]` verified by `#guard_msgs in #print axioms`).

Working directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi272_opus56_math/delsarte`

## Core Mathematical Objective (Zero-Axiom Exact `Q` Delsarte LP Certificates for Kissing Numbers & Sharp Spherical Designs)

Prove and machine-certify from first principles (exact integer / rational arithmetic only, ZERO floating-point numbers, ZERO Mathlib imports):

1. **Exact Gegenbauer / Ultraspherical Polynomial Engine (`Q[t]`):**
   - Implement exact rational polynomial arithmetic over `Z`/`Q` (or cleared-denominator `Int` polynomials with exact scaling factors so proofs run fast and axiom-free in pure-`Init` Lean 4) for the normalized Gegenbauer polynomials $P_k^{(d)}(t)$ with $P_k^{(d)}(1) = 1$, defined by the exact three-term recurrence:
     - $P_0^{(d)}(t) = 1$, $P_1^{(d)}(t) = t$,
     - $(k + d - 2) P_{k+1}^{(d)}(t) = (2k + d - 2) t P_k^{(d)}(t) - k P_{k-1}^{(d)}(t)$ (verify exact normalization against standard $C_k^{((d-2)/2)}(t) / C_k^{((d-2)/2)}(1)$!).
   - Prove the exact positive-definite kernel / Delsarte bound master lemma in Lean 4:
     - Given any finite configuration $X$ of $M$ unit vectors and a polynomial $f(t) = \sum_{k=0}^m c_k P_k^{(d)}(t)$ satisfying (i) $c_0 > 0$ and $c_k \ge 0$ for all $k \ge 1$, (ii) $f(t) \le 0$ for all $t \in [-1, 1/2]$, and (iii) the Gegenbauer Gram-matrix positive-semidefiniteness axiom/hypothesis $\sum_{x, y \in X} P_k^{(d)}(\langle x, y \rangle) \ge 0$ for every $k \ge 1$, deduce the exact rational bound:
       $$M \le \frac{f(1)}{c_0}.$$
   - Bonus (if clean and fast): ALSO prove the elementary positive-semidefiniteness of $P_k^{(d)}(\langle x, y \rangle)$ for low degrees $k = 0, 1, 2$ directly from Cauchy-Schwarz / trace-of-square over $\mathbb{Q}^d$ (ZERO axioms!).

2. **Exact-`Q` Machine-Certified Delsarte Magic Polynomials (Odlyzko-Sloane / Levenshtein):**
   - Construct and verify exact integer/rational Delsarte dual polynomials for:
     - **$d = 8$ ($E_8$ kissing number $K(8) \le 240$):** degree-6 polynomial $f_8(t) = (t + 1)(t + 1/2)^2 t^2 (t - 1/2)$! Verify exact expansion $f_8(t) = \sum_{k=0}^6 c_k P_k^{(8)}(t)$ with EVERY $c_k > 0$ (or $\ge 0$) exact rational, $f_8(1)/c_0 = 240$ EXACTLY, and algebraic factorization $f_8(t) \le 0$ on ALL $t \in [-1, 1/2]$ (since $(t+1) \ge 0$, $(t+1/2)^2 \ge 0$, $t^2 \ge 0$, and $(t - 1/2) \le 0$ — ONE-LINE EXACT ALGEBRAIC SIGN PROOF for ALL rational/real $t \in [-1, 1/2]$!).
     - **$d = 24$ (Leech lattice kissing number $K(24) \le 196560$):** degree-10 polynomial $f_{24}(t) = (t+1)(t+1/2)^2 (t+1/4)^2 t^2 (t-1/4)^2 (t-1/2)$! Verify exact expansion $f_{24}(t) = \sum_{k=0}^{10} c_k P_k^{(24)}(t)$ with EVERY $c_k \ge 0$ exact rational, $f_{24}(1)/c_0 = 196560$ EXACTLY, and exact algebraic sign proof $f_{24}(t) \le 0$ for ALL $t \in [-1, 1/2]$!
     - **$d = 2$ (hexagon $K(2) \le 6$):** degree-2 or degree-4 Chebyshev polynomial giving $K(2) \le 6$ exact!
     - **$d = 3$ (Newton/Schutte-van der Waerden LP bound $K(3) \le 13$):** exact rational Odlyzko-Sloane / Delsarte LP dual polynomial giving $f_3(1)/c_0 < 14$ (so integer $M \le 13$) with an explicit exact rational SOS non-positivity certificate on $[-1, 1/2]$!
     - **$d = 4$ (Musin / Odlyzko-Sloane LP bound $K(4) \le 25$, plus exact `24`-cell root system inner products $\{-1, -1/2, 0, 1/2, 1\}$):** exact rational Delsarte LP polynomial giving $f_4(1)/c_0 < 26$ (so $M \le 25$) with explicit exact rational SOS certificate on $[-1, 1/2]$!
   - **Tightness / Sharpness Witnesses ($E_8$ & Regular Simplex & Cross-Polytope & `24`-Cell):**
     - Construct the explicit `240` minimal vectors of $E_8$ in exact `Int` coordinates (scaled by `2`, norm squared `8`: `112` type $(\pm 2, \pm 2, 0^6)$ + `128` type $(\pm 1)^8$ with even number of minuses) and verify in exact Python (and for the `24`-cell / cross-polytope / simplex directly inside Lean 4 `decide +kernel`!) that all pairwise inner products lie in $\{-1, -1/2, 0, 1/2\}$ — i.e., **the exact roots of $f_8(t)$**, proving $K(8) = 240$ SHARP!
     - Bonus (exact Python + Lean 4): verify the **Cohn-Kumar universal optimality / sharp-design quadrature** property on the `24`-cell (spherical 5-design) and $E_8$ `240`-root shell (spherical 7-design): $\sum_{x, y \in E_8} P_k^{(8)}(\langle x, y \rangle) = 0$ for ALL $k \in \{1, 2, 3, 4, 5, 6, 7\}$!

3. **Independent Verification Requirements (STRICT — NO EXCEPTIONS):**
   - Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi272_opus56_math/delsarte/DelsarteKissingBounds.lean`:
     - ZERO imports (pure `Init` only), ZERO `sorry`, ZERO `axiom`.
     - Compile cleanly with `~/.elan/bin/lean [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi272_opus56_math/delsarte/DelsarteKissingBounds.lean` (exit code 0, zero warnings).
     - Include `#guard_msgs in #print axioms <thm>` for EVERY headline theorem proving **`'thm' does not depend on any axioms`** (target `100%` zero axioms `[]`!).
     - Use cleared-denominator exact integer arithmetic (`Int`) / exact rational arithmetic (`Rat` defined cleanly in `Init` if needed) so EVERY algebraic identity (`f_8 = sum c_k P_k^{(8)}`, `f_24 = sum c_k P_k^{(24)}`, `f_8(1)/c_0 = 240`, `f_24(1)/c_0 = 196560`, sign bounds on `[-1, 1/2]`, and the Delsarte master bound) is kernel-checked with ZERO axioms!
   - Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi272_opus56_math/delsarte/verify_delsarte_bounds.py`:
     - Exact `fractions.Fraction` & `int` ONLY (ZERO floats, ZERO bare `assert` — raise `AssertionError` explicitly!).
     - Independently derives all Gegenbauer expansions, checks `f_d(t) <= 0` at `[-1, 1/2]` algebraically AND via Sturm/SOS certificates, builds all `240` $E_8$ roots + `24`-cell + `D_4` + simplex/cross-polytope, verifies exact inner products & spherical `t`-design zero sums ($k=1..7$ for $E_8$, $k=1..5$ for `24`-cell), and checks exact rational Delsarte LP duals for $d \in \{2, 3, 4, 8, 24\}$.
     - Run and verify byte-identical output across ALL THREE R4 modes: `python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error` (empty stderr!).
   - Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi272_opus56_math/delsarte/REPORT_LPI272G_DELSARTE.md`:
     - Concise, rigorous report with exact rational coefficients tables, exact theorem list + axiom status, SHA-256 hashes, Law-4 honesty tags (`PROVED` vs `VERIFIED-EXACT-PYTHON`), and ZERO em dashes (`U+2014`) or en dashes (`U+2013`)!
