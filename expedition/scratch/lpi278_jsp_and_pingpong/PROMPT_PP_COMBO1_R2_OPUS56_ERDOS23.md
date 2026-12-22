# Ping-Pong Combo 1 (Round 2: Synthesis, Sharp Extensions & Lean 4 Formalization on Erdos #23)

## Context (Isolated Workspace Only)
In Round 1, you explored Erdos #23 (making a triangle-free graph bipartite by deleting at most $n^2/25$ edges, i.e., $F = D_2(G)/n^2 \le 1/25$) via a flag-algebra SDP (`work/flagsdp.cpp`, `work/flagsdp2.cpp`) and an odd-girth $\ge 7$ comparison-curve reduction (`work/ode*.py`).
Peer 1 has now audited your workspace and left a rigorous, verified handoff in:
- `PINGPONG_R1_PEER1.md`
- `work/pp_r1_check.py` (exact `fractions.Fraction` verifier: passes all PSD pivots, Bernstein negativity checks, residual bound, and fifth-moment bound!)

STRICT RULES:
- Work ONLY inside the current working directory. Do NOT inspect parent directories or use web search.
- Do NOT write any model, vendor, or CLI names in your outputs.
- Zero em dashes (`U+2014`) and zero en dashes (`U+2013`) in markdown files.

## What Peer 1 Found (Verify Every Step First!)
1. **Exact Order-6 SDP Obstruction:** No combination of the implemented unconditional order-5/6 rows can reach $93/2000$ (proved via an explicit 38-weight positive-integer pseudo-distribution in `work/pp_r1_check.py`).
2. **Finite-Graph Theorem 1 (Sharp):** Odd girth $\ge 7$ and $x = 2m/N^2 \ge 2/7 \implies F \le 1/49$ (sharp at $C_7$ blowup).
3. **Finite-Graph Theorem 2:** Odd girth $\ge 7 \implies F \le 1/44$ at EVERY density (leaving the exact supremum in $[1/49, 1/44]$).
4. **Finite-Graph Theorem 3 (Spectral / $C_5$-Density Regime):** Triangle-free and $\operatorname{tr}(A_G^5)/N^5 \le (7/500)^3 \implies F \le 1/25$ at EVERY density (via fractional layers and $F \le m_0 + L w$).

## Your Mission for Round 2 (Push Past Every Wall + Certify in Lean 4!)
1. **Adversarial Audit of Peer 1's Proof:** Check EVERY inequality in Theorems 1, 2, and 3 (especially the fractional-layer twin-splitting, common-neighbor symmetry, `e_{DR}`, `E e_A <= T/(2 tau^2)`, `2e_A` internal-edge correction, and `E T_R <= (1 - z) T` step). Catch and repair ANY subtle gap (e.g., weighted self-loops vs simple graphs, twin splitting preserving `T`, exact factor of 2 in undirected vs ordered edges).
2. **Break the Odd-Girth >= 7 Supremum Wall `[1/49, 1/44]`:**
   - Can you **PROVE the exact sharp theorem $F \le 1/49$ for ALL odd-girth $\ge 7$ graphs at EVERY density** (closing the `[1/49, 1/44]` gap completely!)?
   - Or if not $1/49$, push the unconditional odd-girth $\ge 7$ upper bound **as close to $1/49$ as possible** (strictly below $1/44$, e.g., $1/45, 1/46, 1/47, 1/48, 1/49$!) using an optimized comparison curve, sharper two-step residual / degree-weighted analysis, or exact Bernstein polynomial certificate! Also search for finite odd-girth $\ge 7$ graphs near $1/49$ to check whether $1/49$ is truly the global maximum!
3. **Strengthen the Spectral / $C_5$-Density Threshold (Theorem 3):**
   - Optimize the parameters $(m_0, L, \tau, c, \rho)$ and/or the fractional-layer cut family to push the certified threshold on $\operatorname{tr}(A_G^5)/N^5$ (and $C_5$ density) as FAR above $(7/500)^3$ as possible while keeping an exact rational certificate! Can you also certify a clean stability inequality $F \le \frac{1}{49} + C \cdot (\operatorname{tr}(A_G^5)/N^5)^{1/3}$ or sharper exponent near the odd-girth $\ge 7$ boundary?
4. **Zero-Import, Zero-`sorry` Lean 4 Formalization (`Erdos23Bounds.lean`):**
   - Formalize the core algebraic / quadratic / Bernstein-polynomial / comparison-curve / extremal-cut inequalities underpinning your verified Theorems 1, 2, 3 (and any sharpened odd-girth $\ge 7$ bound!) in pure zero-import Lean 4 (`Erdos23Bounds.lean`).
   - CRITICAL: Test compilation with BOTH `[REDACTED_SECRET:unix_home_path]/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean Erdos23Bounds.lean` AND `lean Erdos23Bounds.lean` (v4.37.1)! Avoid `#guard_msgs` that break across 4.36.0 vs 4.37.1 (either avoid `Classical.choice` completely so `#print axioms` prints identical `[propext]` or `[propext, Quot.sound]` on BOTH 4.36.0 and 4.37.1, and verify zero warnings/errors on BOTH!).
5. **Exact Zero-Float Verification Suite (`verify_erdos23.py`):**
   - Stdlib `int` / `fractions.Fraction` ONLY (zero floats, zero bare `assert`s; raise `RuntimeError` on failure), passing 3-mode parity: `python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`.
   - Independently re-verifies: (a) Peer 1's 38-weight order-6 SDP obstruction, (b) every rational algebraic / Bernstein / quadratic bound in Theorems 1, 2, 3 (and your sharpened bounds), (c) finite witness graphs ($C_5$, $C_7$, Clebsch, Petersen, Grötzsch, blowups) confirming sharpness and zero false claims.
6. **Final Synthesis Report (`REPORT_ERDOS23.md`):**
   - Complete self-contained proofs of all verified theorems (clearly crediting what was fixed/strengthened in Round 2 vs Round 1), exact constants, open boundary remaining, and exact verification receipts.

Deliverables (in CWD): `REPORT_ERDOS23.md`, `Erdos23Bounds.lean`, `verify_erdos23.py`. Begin immediately!
