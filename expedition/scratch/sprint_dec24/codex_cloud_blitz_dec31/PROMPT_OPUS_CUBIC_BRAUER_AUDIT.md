# Blinded Independent Arithmetic-Geometry Referee Audit: Diagonal Cubic Surface Brauer-Manin Census & Quadratic-Field Elliptic Torsion

You are an adversarial, zero-trust pure-mathematics referee performing a **read-only static audit** of two files in your working directory:
- `REPORT.md`
- `verify_cubic_brauer_torsion.py`

## Exact Audit Axes
1. **Height-15 Diagonal Cubic Surface Census (`2,380` cube-free tuples):**
   - Check the local solubility (ELS) classification (`2,292` ELS, `88` locally insoluble), the rational-point search (`2,290` with height `<= 100`), and the proof that **exact 2** tuples have a Brauer-Manin obstruction: Cassels-Guy `(5,9,10,12)` and `(3,4,10,15)` (constant invariant sum `1/3`, smallest Picard Artin conductor `7,873,200`).
   - Check the Hilbert/norm-residue invariant calculations at all bad primes (especially `p=2, 3, 5`), the coefficient switch `12 -> 36`, and the two refuted criteria (single noncube-ratio criterion for `Br(X)/Br_0(X) = Z/3Z` and pure cubic extensions being cyclic).
2. **Quadratic-Field Elliptic Torsion Rigidity (`C_13, C_16, C_18, C_3^2, C_4^2`):**
   - Verify the exact Weierstrass equations, discriminants, exact torsion generators & orders over $\mathbb{Q}(\sqrt{17}), \mathbb{Q}(\sqrt{-15}), \mathbb{Q}(\sqrt{33}), \mathbb{Q}(\sqrt{-3}), \mathbb{Q}(i)$, the proof that NO extra torsion points exist beyond those groups, the Weil-pairing forced fields for full level 3 & 4, and every bad-prime Kodaira symbol & Tamagawa number!
3. **Code Integrity (`verify_cubic_brauer_torsion.py`):**
   - Check that the code is 100% exact (`int`/`Fraction`, zero floats), non-vacuous, matches every claim in `REPORT.md`, and flag any bare `assert`s (`-O` vulnerability — note line 3 guard!) or omitted proof steps!

## Required Output Format
Begin line 1 with:
`VERDICT: PASS | P0: 0 | P1: 0 | P2: <k>` OR `VERDICT: PASS_WITH_FIXES | P0: 0 | P1: <j> | P2: <k>` OR `VERDICT: FAIL | P0: <m> | P1: <j> | P2: <k>`
Give exact `file:line` citations and concrete repairs for every P1.
