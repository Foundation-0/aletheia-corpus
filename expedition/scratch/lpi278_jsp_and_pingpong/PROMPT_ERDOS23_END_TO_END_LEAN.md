# End-to-End Zero-Import Lean 4 Formalization of Erdos Odd-Girth >= 7 Bipartization (`D_2(G) <= N^2/49`) & Referee Tightening

## Context
An independent mathematical referee audited `REPORT_ERDOS23.md`, `Erdos23Bounds.lean`, and `verify_erdos23.py` and returned `PASS_WITH_SCOPE_TIGHTENING` (`P0 = None`):
- Confirmed mathematically sound for **every finite `N`** with zero `O(1/N)` error (`D_2(G(t)) = t^2 D_2(G)`, `#C_5(G(t)) = t^5 #C_5(G)`, and direct independent sampling with replacement!).
- Confirmed all `3^10` colourings, 127/279 orbits, 6 PSD blocks (Thm A), 9 PSD blocks (Thm B), and 38-weight order-6 obstruction (`3728561333/80150983996 > 93/2000`).
- Identified the single biggest upgrade that turns this from "algebraic certificate in Lean + prose graph bridge" into an **ironclad end-to-end machine-checked theorem**:
  > *"Outside Lean: completeness of the colouring enumeration, correctness of the flag encoding as a graph model, sampling and expectation arguments, graph inequalities A/B, blow-up sharpness, B's certificate, and the order-six obstruction."*
- Plus 3 crisp P1/P2 scope-tightening items for `REPORT_ERDOS23.md`:
  - **P1 (Obstruction scope):** In Section 6, add standalone self-contained definitions of the admissible recolouring rows, flip-budget constraints, and half-integrality justification (and explicitly note that the computation verifies the implemented family).
  - **P2 (Independence claim):** In Section 5, qualify Theorem 3's certificate-independence claim for `w = 0` (which invokes Theorem A), or give a short direct `w = 0` argument.
  - **P2 (Formal scope):** In Section 8, keep exact scope distinctions crystal clear (including whether Bernstein coefficient correspondence to the curve expressions is inside or outside Lean).

## Your Mission (Pure Zero-Import Lean 4, BOTH Lean 4.36.0 AND Lean 4.37.1!)
1. **Build `Erdos23EndToEnd.lean`** (zero external imports, zero `sorry`, zero `axiom`, zero `native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` ONLY, compiles cleanly with 0 errors and 0 warnings on BOTH `$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean` AND `$HOME/.elan/toolchains/leanprover--lean4---v4.37.1/bin/lean`, using `TMPDIR=[REDACTED_SECRET:unix_home_path]/.cache/aletheia-tmp`):
   - **Primary Target — End-to-End Theorem A (`erdos_odd_girth_7_bipartization`):**
     For EVERY `N : Nat` and EVERY simple graph `adj : Fin N -> Fin N -> Bool` with:
     - `hirrefl : ∀ u, adj u u = false`
     - `hsym : ∀ u v, adj u v = adj v u`
     - `hno3 : ∀ a b c, ¬(adj a b = true ∧ adj b c = true ∧ adj c a = true)`
     - `hno5 : ∀ a b c d e, ¬(adj a b = true ∧ adj b c = true ∧ adj c d = true ∧ adj d e = true ∧ adj e a = true)`
     PROVE DIRECTLY IN LEAN 4 (no prose bridge!):
     ```lean
     ∃ S : Fin N → Bool,
       49 * monoEdges N adj S ≤ N * N
     ```
     where `2 * monoEdges N adj S = orderedMonoPairs N adj S` (or equivalently `98 * orderedMonoPairs` / exact unordered edge count: `49 * monoEdges <= N * N`, where `monoEdges` counts unordered pairs `{u, v}` with `u.val < v.val`, `adj u v = true`, and `S u = S v`, i.e., `98 * (unordered mono edges) <= 2 * N * N` and `49 * (ordered mono pairs) <= 2 * N * N` — double check the exact factor of 2! On `C_7` with `N = 7`, `D_2(C_7) = 1` unordered edge = `2` ordered pairs, so `49 * (unordered mono edges) = 49 <= 49 = N^2`, i.e., `49 * (ordered mono pairs) <= 2 * N^2`!).
   - **Exact Strategy (Keep kernel checking fast, <60s!):**
     - Define the symmetric 3-colouring `col : Fin N -> Fin N -> Fin 3` directly from `adj` (handling isolated vertices cleanly — either directly or by restricting to non-isolated vertices first!).
     - Prove in Lean that `col` forbids `{1,1,1}`, `{0,1,1}`, and `{1,2,2}` for ALL triples `u v w : Fin N` (including repeated vertices!).
     - Prove completeness of the admissible 5-tuple colouring bound: `∀ (c : Fin 10 -> Fin 3), admissible c -> combinedRow c ≤ 0`, using a pruned recursive branch-and-bound checker over `c 0 .. c 9 ∈ {0,1,2}` (pruning immediately on forbidden triangles!) mapping into the 127 canonical orbits (whose `combinedRow ≤ 0` is already proved via the 6 exact PSD Gram identities!) — **NO `native_decide`**, pure kernel reduction!
     - Prove the exact finite-sum flag-algebra expansion over `Fin 5 -> Fin N`:
       - Each PSD block `Q_t` sums to `∑_{anchor} v(anchor)^T Q_t v(anchor) ≥ 0` over all anchors in `(Fin N)^a`!
       - Each of the 7 explicit cuts evaluates an actual cut `S : Fin N -> Bool` parameterized by anchor vertices, so the weighted average of `monoEdges(S)` over the 7 explicit cuts (with explicit rational/integer weights!) satisfies `49 * avg_monoEdges ≤ N^2`!
       - By finite pigeonhole (`min ≤ avg` on a nonempty weighted sum with nonnegative weights summing to `> 0`), extract the concrete witness `∃ S : Fin N → Bool, 49 * monoEdges N adj S ≤ N * N`!
   - **Secondary Target — End-to-End Sharpness (`c7_blowup_sharp`):**
     For every `m : Nat`, define the balanced `C_7` blow-up graph on `N = 7 * m` vertices, prove it satisfies `hirrefl`, `hsym`, `hno3`, `hno5`, AND prove `∀ S : Fin (7 * m) → Bool, m * m ≤ monoEdges (7 * m) (c7Blowup m) S`!
   - **Stretch Target (if cleanly feasible within budget):** Also formalize End-to-End Theorem B (`erdos23_low_c5_bipartization`: triangle-free + `60000 * #C_5(adj) ≤ N^5` -> `∃ S : Fin N → Bool, 25 * monoEdges N adj S ≤ N * N`) in the same file or a companion file `Erdos23ThmBEndToEnd.lean`! Prioritize 100% rock-solid, fast-compiling End-to-End Theorem A + Sharpness FIRST!
2. **Apply the referee's P1 & P2 tightening edits to `REPORT_ERDOS23.md`** (and update Section 8 to accurately reflect the exact new end-to-end Lean 4 scope!). Keep plain ASCII punctuation (zero em/en dashes, zero model/vendor/CLI names).
3. **Verify EVERYTHING before finishing:**
   - Run BOTH Lean 4.36.0 and Lean 4.37.1 on `Erdos23EndToEnd.lean` (and `Erdos23Bounds.lean`), printing `#print axioms` for every main theorem (must be ONLY `[propext, Classical.choice, Quot.sound]`, zero `sorry`, zero `Lean.ofReduceBool` / `native_decide`!).
   - Re-run `verify_erdos23.py` in all 3 modes (`-I -B`, `-I -O -B`, `-I -B -W error`).
   - Keep `Erdos23Bounds.lean` intact (or imported/subsumed cleanly — remember standalone single-file zero-import `.lean` compiles cleanly via `lean Erdos23EndToEnd.lean`!).

Go for clean, fast-compiling, 100% self-contained Lean 4 perfection!
