# SOP-27 Why-Peel & Exact Fixed-m Algebraic Curve Factorization: KrawtchoukZero (MO 515696 / #12691)

Read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/opus56_krawtchouk_zero/OPUS56_KRAWTCHOUK_ZERO_REPORT.md` and inspect the astonishing empirical pattern it discovered:
- `m = 3`: `(A, 3A+1, 2A-1)` for every even `A`
- `m = 4`: `(14, 84, 47)`, `(84, 492, 286)` (`A_{n+1} = B_n`!)
- `m = 5`: `(23, 44, 31)`, `(44, 421, 230)` AND `(61, 116, 86)`, `(116, 1103, 607)` (`A_{n+1} = B_n`!)
- `m = 6`: `(34, 480, 254)`, `(62, 870, 463)`
- `m = 8`: `(19, 113, 62)`, `(113, 661, 383)` AND `(31, 183, 103)`, `(183, 1069, 622)` (`A_{n+1} = B_n`!)
- `m = 1, 2, 7`: ZERO solutions found!
- `A = 8, m = 9..50000`: ZERO solutions found!

## Exact Mathematical Investigation (Use `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B` or `python3 -I -B` with exact `int`/`Fraction`/SymPy, `PYTHONDONTWRITEBYTECODE=1`)
1. **Exact Fixed-$m$ Polynomial Reduction & Factorization ($m = 0, 1, \dots, 20$):**
   Notice that with $m = A + B - 2k$ fixed and $k = (A + B - m)/2$:
   $$\text{coeff}(A, B, k) = [x^k](1-x)^A(1+x)^B = 0 \iff \text{polynomial } P_m(A, B) = 0$$
   (using exact Cauchy/contour or binomial-sum reduction: e.g. $R_{A,m}(k) = \sum_i (-1)^i \binom{k}{i} \binom{m}{A-2i}$ or writing $(1-x)^A(1+x)^B = (1-x^2)^A (1+x)^{B-A}$ or $(1-x^2)^k (1-x)^{A-k}(1+x)^{B-k}$ — wait: better yet, note $B + A = 2k + m$, so set $d = B - A$ or $A, B$ directly and compute the EXACT bivariate polynomial $P_m(A, B)$ after clearing positive binomial factors!).
   WAIT — check why `A_{n+1} = B_n` happens!
   Remember the symmetry: $\text{coeff}(A, B, k) = (-1)^k \text{coeff}(B, A, k)$? No, $x \mapsto -x$ gives $\text{coeff}(B, A, k) = (-1)^k \text{coeff}(A, B, k)$! Wait: $A+B$ is invariant under $A \leftrightarrow B$, so $m = A+B-2k$ IS SYMMETRIC IN $(A, B)$!!
   Let $P_m(A, B)$ be the symmetric bivariate polynomial (after dividing out trivial factors)!
   - Compute the EXACT irreducible factorization of $P_m(A, B)$ over $\mathbb{Q}[A, B]$ for EVERY $m = 0, 1, 2, \dots, 20$!
   - Check the degree, genus, and Pell/Vieta structure of EVERY irreducible factor!
   - **CRITICAL CHECK #1 (m = 1, 2, 7):** Prove algebraically WHY `m = 1`, `m = 2`, and `m = 7` have ZERO solutions with $A \ge 9$ (or classify all integer points on $P_1, P_2, P_7$)!
   - **CRITICAL CHECK #2 (m = 4, 5, 6, 8):** Derive the EXACT Pell / Vieta-jumping / conic equation explaining `(14,84)->(84,492)`, `(23,44)->(44,421)`, `(19,113)->(113,661)`, `(31,183)->(183,1069)`, and check `m = 6` (`(34, 480)` and `(62, 870)` -> what are their next Pell/Vieta iterates?)!
   - **CRITICAL CHECK #3 (m = 9..20 COUNTEREXAMPLE HUNT!!):** Does ANY $m \in \{9, 10, \dots, 20\}$ have a linear, quadratic (conic/Pell!), or genus-1 (elliptic) irreducible factor in $P_m(A, B)$?! If YES, immediately search its Pell/elliptic rational/integer points for a **COUNTEREXAMPLE TO MO 515696 (`#12691`)** (and verify any candidate with exact direct `coeff(A, B, k)` sum!!)!
   - **CRITICAL CHECK #4 (A = 8 SHARP THRESHOLD):** Factorize $R_{8, m}(k) = 0$ as a curve in $(m, k)$ (or $(u, v)$) — is $A = 8, m \ge 9$ ACTUALLY impossible (meaning MO 515696's `9` on the $A$-side could be sharpened to `8`), or is there a large solution at $A = 8, m > 50{,}000$?

2. **Write Concise Report (`<= 80` lines):**
   Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/opus56_krawtchouk_zero/SOP27_WHY_PEEL_KRAWTCHOUK_CURVES.md` with:
   - Exact formula & irreducible factorization table of $P_m(A, B)$ for $m = 0..16$ (and up to $m = 20$ if fast).
   - Exact Pell/Vieta recurrence for $m = 3, 4, 5, 6, 8$ (explicit closed-form infinite families!).
   - Exact algebraic proof of why $m = 1, 2, 7$ (or whichever) vanish nowhere in the region.
   - Counterexample verdict on $m = 9..20$ and $A = 8$ curve analysis.
   - T1–T4 false-bedrock sieve on `OPUS56_KRAWTCHOUK_ZERO_REPORT.md` + concrete plan for what theorems to add to `KrawtchoukZero` before shipping to `Foundation-0/math0`!
   - Clean up any temporary scripts outside `work/` (keep scripts neatly in `work/curve_factor.py` with zero `__pycache__/`).
