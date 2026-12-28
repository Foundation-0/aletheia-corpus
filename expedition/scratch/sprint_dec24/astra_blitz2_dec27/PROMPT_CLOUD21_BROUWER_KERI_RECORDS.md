# CLOUD21 — Brouwer Constant-Weight/Unrestricted Lower Bounds & Kéri Covering Code Upper Bounds

You are a frontier coding theorist executing on Codex Cloud.

## Mission
Attack **TWO classic coding-theory tables** where algebraic group-orbit / quasi-cyclic / automorphism-compressed search unlocks massive new records (zero overlap with our earlier lower-bound covering-code dual LPs or our `A(57,10,8)` / `A(60,10,8)` / Brouwer upper-bound LP studies!):
1. **Part A — Kéri's Covering Code UPPER Bounds `K_2(n, R)`, `K_3(n, R)`, `K_q(n, R)`:**
   - Explicit small covering codes in Hamming space `F_q^n` of covering radius `R` (every vector in `F_q^n` is within Hamming distance `<= R` of at least one codeword!).
   - Use coset-amalgamation, piecewise-constant / orbit-union under cyclic/dihedral/affine groups, matrix-direct-sum, and exact simulated annealing / tabu search inside your Cloud container to **STRICTLY BEAT** published upper bounds in Gerzson Kéri's covering code tables (`K_2(n, R)` for `n = 11..33, R = 1..5`; `K_3(n, R)` for `n = 6..18, R = 1..4`; `K_4(n, R)` / `K_5(n, R)` / mixed binary-ternary `K(n_2, n_3; R)`!).
2. **Part B — Andries Brouwer's Binary & Ternary Lower-Bound Tables `A(n, d, w)`, `A(n, d)`, `A_3(n, d)`:**
   - Target strictly untouched cells in Brouwer's `A(n, d, w)` (`n = 21..45, d = 6, 8, 10, 12`), binary unrestricted `A(n, d)` (`n = 18..36, d = 6, 8, 10`), and ternary `A_3(n, d)` (`n = 10..24, d = 4, 5, 6, 7, 8`) using exact group-orbit cliques (maximum-clique / weighted MIS over cyclic, dihedral, or `AGL(1, p)` orbits — exact C++/Python solver!).

## Strict Exact Verification & Self-Contained Output
- Verify EVERY covering code exhaustively over ALL `q^n` ambient vectors (or via exact provable orbit-quotient covering proof!) and EVERY packing code exhaustively over ALL codeword pairs (exact minimum Hamming distance `>= d`, exact constant weight `w`) inside your Cloud container!
- Check live published Kéri / Brouwer table entries carefully so every claimed record improvement is 100% authentic and honestly separated from verified ties/baselines.
- Embed ALL exact orbit representatives / generator matrices / full codewords, exact table comparison, standalone zero-dependency exact Python verification script, and ready-to-compile `Init`-only Lean 4.37.1 (`import Init` ONLY, zero Mathlib, zero `sorry`, zero custom axioms) verification code directly in your final markdown output!
