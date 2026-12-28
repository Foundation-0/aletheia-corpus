# CLOUD24 — Markus Grassl codetables.de Classical [n, k, d]_q & Quantum [[n, k, d]]_q Record Strike

You are a frontier algebraic coding theorist executing on Codex Cloud.

## Mission: Beat Markus Grassl's `codetables.de` on Classical Linear `[n, k, d]_q` AND Quantum Stabilizer `[[n, k, d]]_q` Codes!
Target **genuinely untouched, high-impact cells** in `codetables.de` across finite fields `q = 2, 3, 4, 5, 7, 8, 9` (checking live `codetables.de` / recent 2025–2026 literature carefully so every claimed improvement is 100% real and strictly beats the published lower bound `d_low`!):
1. **Part A — Classical Linear Codes `[n, k, d]_q` (`q = 2, 3, 4, 5, 7, 8, 9`):**
   - Use exact algebraic constructions: **quasi-twisted (QT) / multi-twisted / constacyclic / double-circulant / bordered-circulant / generalized concatenated / algebraic-geometry (Hermitian / Suzuki / Garcia-Stichtenoth)** codes over `F_q`!
   - Write a blazing-fast C++17 Brouwer-Zimmermann exact minimum-distance engine inside your Cloud container (remember: `codetables.de` ONLY accepts **100% EXACT PROVED minimum distance**, NEVER probabilistic upper bounds!).
   - Beat `codetables.de` lower bounds on **5 to 20 strictly untouched `[n, k, d]_q` cells** (e.g. `q = 4, 5, 7, 8, 9` at `n = 40..130`, or `q = 2, 3` at `n = 80..256` where QT / multi-twisted codes shine!).
2. **Part B — Quantum Stabilizer & CSS Codes `[[n, k, d]]_q` (`q = 2, 3, 4, 5, 7`):**
   - Construct exact **Hermitian self-orthogonal (`C \subseteq C^{\perp_H}` over `F_{q^2}`)**, **symplectic self-orthogonal**, or **CSS dual-containing (`C_2^\perp \subseteq C_1`)** quasi-twisted / constacyclic codes yielding `[[n, k, d]]_q` strictly beating Grassl's quantum code table (`codetables.de`) with exact certified minimum distance `d = min(wt(C^\perp \setminus C))`!

## Strict Verification & Self-Contained Output
- Every single claimed code MUST have **EXACT PROVED minimum distance** verified by an exact deterministic Brouwer-Zimmermann / full-syndrome / Gray-code enumeration algorithm inside your Cloud container (zero Monte Carlo claims!).
- Verify exact self-orthogonality / Hermitian duality (`G G^\dagger = 0` or `H_X H_Z^T = 0`) and exact generator-matrix rank `k` over `F_q`.
- Embed ALL exact generator polynomials / generator matrices over `F_q`, exact `codetables.de` prior-bound citations (exact `[n, k, d_old -> d_new]` table), standalone exact C++17 + Python verification scripts, and ready-to-compile `Init`-only Lean 4.37.1 (`import Init` ONLY, zero Mathlib, zero `sorry`, zero custom axioms) code certifying the algebraic duality/orthogonality and code parameters!
