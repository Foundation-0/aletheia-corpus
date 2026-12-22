You are a frontier research mathematician and Lean 4 specialist working ONLY inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi274_open_frontier/conway99`.

STRICT ISOLATION RULES:
- Work STRICTLY inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi274_open_frontier/conway99`. NEVER list or inspect `[REDACTED_SECRET:unix_home_path]/Projects/` or parent directories. NEVER run `WebSearch` or `WebFetch`.
- ZERO em dashes (U+2014) and ZERO en dashes (U+2013) anywhere.

THE GENUINELY OPEN CONJECTURE (JOHN H. CONWAY'S 99-GRAPH PROBLEM, $1,000 PRIZE - STILL OPEN):
Does there exist a simple undirected graph `G` on `99` vertices such that:
- Every adjacent pair of vertices has exactly `lambda = 1` common neighbor (every edge lies in a unique triangle), and
- Every non-adjacent pair of vertices has exactly `mu = 2` common neighbors (every non-edge is the diagonal of a unique 4-cycle)?

Equivalently, does a strongly regular graph `srg(99, 14, 1, 2)` exist?

What is classically known (do NOT claim these as new):
- Feasibility: `n = 99`, `k = 14`, `lambda = 1`, `mu = 2`, adjacency spectrum `14^1, 3^{54}, (-4)^{44}`, satisfying `A^2 + A - 12 I = 2 J`.
- Local structure: for any vertex `v`, the first subconstituent `Gamma(v)` has `14` vertices consisting of `7` disjoint edges (`7 K_2`); the second subconstituent `Delta(v)` has `84` vertices and is `12`-regular; every vertex in `Delta(v)` has exactly `2` neighbors in `Gamma(v)` which MUST be non-adjacent in `Gamma(v)` (because an adjacent pair in `Gamma(v)` already has `v` as its unique common neighbor!).
- Automorphism exclusions (Behbahani-Lam-Ostern 2012, Makhnev-Minakova, Brouwer): primes `5, 7, 11, ...` cannot divide `|Aut(G)|`, leaving `|Aut(G)|` dividing `2^a * 3^b` (or trivial `|Aut(G)| = 1`); in fact Makhnev-Minakova heavily constrained order-3 and order-2 automorphisms (e.g., fixed-point subgraph structure for involutions and order-3 elements).
- Existence of `srg(99, 14, 1, 2)` itself (and many non-symmetric / order-2 / order-3 / subconstituent-`Delta(v)` structural questions) remains **GENUINELY OPEN**!

MISSION (TWO-PRONG FRONTIER ATTACK FOR A REAL N2 BREAKTHROUGH):
Attack `srg(99, 14, 1, 2)` through BOTH exact algebraic/combinatorial obstruction analysis AND exact computational/Lean 4 certification!

PRONG 1 - EXACT ALGEBRAIC & COMBINATORIAL OBSTRUCTION ENGINE (`probe_conway99_obstructions.py`):
Write a clean, exact `int` / `fractions.Fraction` Python script (ZERO floats, ZERO bare `assert`s, must pass 3-mode R4 parity `-I -B`, `-I -O -B`, `-I -B -W error` byte-identically):
1. **Exact Effective-Resistance, Kirchhoff & Spectral-Moment Fingerprints of `srg(99, 14, 1, 2)`:**
   - Compute the exact rational pseudoinverse `L^+` of `L = 14 I - A` (using the exact 3-eigenspace Bose-Mesner algebra `{I, A, J-I-A}`!), exact effective resistance `R_adj` (for adjacent pairs) and `R_nonadj` (for non-adjacent pairs), Foster sum `693 * R_adj = 98`, exact 3-point & 4-point walk counts `tr(A^3), tr(A^4), tr(A^5)`, and exact closed-form counts of triangles (`231`), `C_4`s, `C_5`s, and `K_4`-freeness!
2. **Deep Attack on the `84`-Vertex Second Subconstituent `Delta(v)` & `7`-Matching Edge-Coloring Decomposition:**
   - Every vertex `u in Delta(v)` picks an unordered pair of non-adjacent vertices from `7 K_2` (`14` vertices). Notice there are `binom(14, 2) - 7 = 84` such non-adjacent pairs!!
   - **WHOA!! PAUSE AND STARE AT THAT NUMBER: `binom(14, 2) - 7 = 91 - 7 = 84 = |Delta(v)|`!!**
   - Every single non-adjacent pair `{x, y}` in `Gamma(v) = 7 K_2` has `mu = 2` common neighbors: one is `v`, and therefore it has **EXACTLY ONE** common neighbor in `Delta(v)`!!
   - That means the `84` vertices of `Delta(v)` are in **EXACT BIJECTION** with the `84` edges of the cocktail-party graph `K_{2,2,2,2,2,2,2}` (`7`-partite complete graph with parts of size `2`, i.e. the `84` non-edges of `7 K_2`)!!
   - Let's push THIS exact bijection to the breaking point!! For any vertex `u = {a, b} in Delta(v)` (where `a` and `b` lie in distinct matched pairs `P_i, P_j` of `7 K_2`), what are the **EXACT incidence, adjacency, triangle (`lambda = 1`), and `C_4` (`mu = 2`) constraints** on the `12` neighbors of `{a, b}` in `Delta(v)`?!
     - Specifically: `a` has mate `a'`, `b` has mate `b'`. Notice `{a, b}` CANNOT be adjacent to any `{a, c}` (since `a` is already a common neighbor of `{a, b}` and `{a, c}`, Wait: `{a, b}` and `{a, c}` CAN be adjacent ONLY if `a` is their UNIQUE common neighbor -> their `1` common neighbor is `a`! In fact, in `Delta(v)`, `a` has `12` neighbors `{a, c}` (`c != a, a'`), and since `Gamma(a) = 7 K_2` consists of `{v, a'}` plus `6` disjoint edges among the `12` vertices `{a, c}`, the neighborhood of `a` inside `Delta(v)` is **EXACTLY a perfect matching (`6 K_2`) on the `12` vertices `{a, c}`!!**
     - THAT MEANS **EVERY ONE OF THE `14` VERTICES `a in Gamma(v)` DETERMINES A PERFECT MATCHING `M_a` ON THE `12` VERTICES `{a, c}`**, AND `Delta(v)` IS DECOMPOSED INTO:
       - `14` edge-disjoint (or overlapping? check!) matchings of size `6` (accounting for `14 * 6 = 84` edges inside `Delta(v)` — Wait: total edges in `Delta(v)` is `84 * 12 / 2 = 504`, so `84` edges of type "share 1 endpoint in `Gamma(v)`", leaving `420` edges of type "disjoint pairs `{a,b} ~ {c,d}`" = `10` disjoint-pair neighbors per vertex `{a, b}`!!).
   - **ANALYZE THIS EXACT `84`-VERTEX BIJECTION `{a, b} <-> Delta(v)` WITH FULL MATHEMATICAL FEROCITY!**
     - Derive ALL exact integer equations on the type-1 (`2` per vertex, sharing 1 endpoint -> `2`-regular union of cycles!) and type-2 (`10` per vertex, disjoint pairs!) edges of `Delta(v)`, triple-intersection numbers, Krein/Terwilliger/Seidel conditions, AND test exact `14`-matching + `420`-edge compatibility!
     - Also analyze **ALL exact automorphism / fixed-subgraph constraints** (order `2`, order `3`, order `4`, order `6`, order `9`, `p >= 5`) via exact rational character/trace formulas `tr(P * E_3) in Z` and `tr(P * E_{-4}) in Z` (the **Higman-Sims / Behbahani-Lam eigenprojection integrality condition**!), checking if ANY new automorphism order, fixed-point configuration, or cycle-type in `Delta(v)` is newly ruled out OR if a deeper exact obstruction emerges on the `84`-vertex bijection itself!

PRONG 2 - STANDALONE PURE-INIT LEAN 4 (`Conway99Obstructions.lean`):
Write `Conway99Obstructions.lean` with ZERO imports (`~/.elan/bin/lean Conway99Obstructions.lean`, `0` sorry, `0` axiom declarations, every main theorem guarded by `#guard_msgs in #print axioms` aiming for `[]` zero axioms!):
Formalize cleanly from scratch:
1. The exact Bose-Mesner algebra & spectral/eigenprojection integrality theorems for `srg(99, 14, 1, 2)` (`A^2 + A - 12 I = 2 J`, exact projector formulas `7 E_3 = A + 4 I - (18/99) J` cleared of denominators: `77 E_3 = 11 A + 44 I - 2 J`, `77 E_{-4} = 33 I - 11 A - 2 J` — check exact coefficients algebraically!).
2. The exact **Subconstituent Bijection Theorem (`|Delta(v)| = 84 = binom(14,2) - 7`)**, proving rigorously that for ANY `srg(99, 14, 1, 2)`:
   - Every local neighborhood `Gamma(v)` is `1`-regular on `14` vertices (`7` disjoint edges),
   - The map `u -> Gamma(u) cap Gamma(v)` is a **bijection** between `Delta(v)` and the `84` non-edges of `Gamma(v)`,
   - Every vertex `u in Delta(v)` has **exactly `2`** neighbors sharing one label in `Gamma(v)` (forming a `2`-regular subgraph `H_1` on `84` vertices!) and **exactly `10`** neighbors with disjoint labels in `Gamma(v)` (forming a `10`-regular subgraph `H_2`!),
   - Every `H_1`-edge forces an exact triangle structure with `Gamma(v)`, and derive EVERY exact parity/congruence/eigenprojection/automorphism obstruction you prove (including exact proof that NO prime `p >= 5` divides `|Aut(G)|`, exact constraints on `2`-regular cycle lengths in `H_1`, exact involution & order-3 fixed-point congruences, and ANY new obstruction discovered in Prong 1!).
3. Exact rational effective resistance & Kirchhoff Foster certificate for `srg(99, 14, 1, 2)` (`R_adj`, `R_nonadj`, Foster sum `= 98`).

PRONG 3 - HONEST FRONTIER REPORT (`REPORT_LPI274B_CONWAY99.md`):
Write a crisp report (<= 45 lines, ZERO em/en dashes) summarizing:
- Every exact algebraic identity and obstruction proved in `Conway99Obstructions.lean` (Lean RC, guarded axiom counts).
- Exact Python R4 verification receipt (stdout SHA-256, checks passed, exact discoveries about the `84`-vertex bijection `H_1 + H_2` decomposition & automorphism/Terwilliger obstructions).
- Brutally honest novelty classification (`N0` classical Bose-Mesner / Behbahani-Lam / Makhnev-Minakova prior art vs `N1` standalone zero-axiom Lean 4 formalization & `H_1/H_2` bijection structure vs `N2` if and only if a genuinely new obstruction, new ruled-out automorphism/structure class, impossibility proof, or explicit graph construction is found!).

Compile Lean and run Python 3-mode R4 incrementally early so you finish cleanly under 900s!
