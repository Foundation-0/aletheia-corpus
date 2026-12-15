Pure-mathematics & Pure-`Init` Lean 4 (`v4.36.0`, ZERO Mathlib, ZERO axioms `[]`) formal-verification build strike: **`U-E6-PHYS` — `KarpBellmanFordDual.lean` (Exact Tropical Spectral Radius / Karp Minimum-Cycle-Mean Strong Duality + Bellman–Ford Potential Certificate + `E2` 4-Cycle Phase-Interference Separation Witness)**.

### Strict Scope, Speed & Hygiene Rules
- Pure mathematics / pure-`Init` Lean 4 formal verification ONLY (zero ML/RL/quant/kernel code; `K-12` orthogonal Physics/Control/FV pillar).
- **SPEED DISCIPLINE:** Start writing `KarpBellmanFordDual.lean` immediately after inspecting `E6_TROPICAL_CROSSING_PEEL.md` (Section `T5`) and `track1a_tate_twist_w4/{lean-toolchain,lakefile.toml}`!
- **ZERO `sorry`, ZERO `admit`, ZERO custom `axiom`, ZERO `native_decide`, ZERO `unsafe`, ZERO `partial`, ZERO axioms in `#print axioms` (`[]` ONLY — axiom-free pure `Init`!).**
- **ZERO internal tracking IDs** (`Track S*`, `EXP-*`, `LPI-*`, `SOP-*`, `CS-*`, `U-E6-*`), **ZERO `/home/` host paths**, and **ZERO AI/model/CLI names** in any `.lean`, `lakefile.toml`, or `FINDINGS.md` file!
- Wrap `lake build` and `$HOME/.local/bin/leanchecker --fresh` under `flock /tmp/lean_build.lock` (do NOT pass `-j 1` on Lean `v4.36.0`).

### Primary Reference to Read Briefly (`T^0`)
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/math_to_math_convergence_weave/E6_TROPICAL_CROSSING_PEEL.md` (Section `T5`: 4-node directed ring+chords graph, 7 elementary cycles, exact min cycle mean `3/2` on `0 -> 2 -> 0`, dual potential `u = [-1, 0, -1/2, 0]`, right tropical eigenvector `v = [0, -1, -1/2, 1/2]`, and contrast with `E2` Kuramoto 4-cycle signed/phase interference!).
2. Copy exact pure-`Init` Lean `v4.36.0` `lean-toolchain` and adapt `lakefile.toml` from `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/track1a_tate_twist_w4/`.

### Deliverables in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/u_e6_phys_karp_lean/`
1. Clean pure-`Init` Lean `v4.36.0` package (`lean-toolchain`, `lakefile.toml`, `KarpBellmanFordDual.lean`) with `#print axioms` strictly `[]` proving:
   - **Section 1 — Integer-Scaled Potential & Cycle-Mean Weak Duality (Arbitrary Directed Graph):**
     - Represent edge weights scaled by a positive integer denominator `D > 0` (avoiding `Rat` imports!) or exact integer weights `w : Nat → Nat → Int` on `Fin n` / `Nat`.
     - Define a Bellman–Ford potential certificate `(u, lamNum, lamDen)` (`lamDen > 0`): for every directed edge `(i, j)` in edge list `E`, `lamDen * (u i - u j) ≤ lamDen * w i j - lamNum` (i.e., `u i - u j ≤ w i j - λ`).
     - **Theorem `weak_duality_cycle` (General Telescoping Bound):** For ANY directed closed walk `C` of length `L ≥ 1` whose edges lie in `E`, `L * lamNum ≤ lamDen * cycleWeight C`! (Proved cleanly by induction on the walk telescoping `∑ (u i - u j) = 0`!)
   - **Section 2 — Strong Duality via Critical-Cycle Slack Witness (Complementary Slackness):**
     - **Theorem `strong_duality_from_zero_slack_cycle`:** If a Bellman–Ford potential `(u, lamNum, lamDen)` holds on ALL edges AND there exists a closed cycle `C*` of length `L* ≥ 1` where EVERY edge has zero slack (`lamDen * (u i - u j) = lamDen * w i j - lamNum`), then `L* * lamNum = lamDen * cycleWeight C*`, so `lamNum / lamDen` is the EXACT global minimum cycle mean (`Karp's Theorem` certificate)!
   - **Section 3 — Exact Tropical Eigenvector Theorem:**
     - Define right min-plus eigenvector condition for `v` and eigenvalue `λ = lamNum / lamDen`: for every node `i`, `lamDen * (w i j + v j) ≥ lamNum + lamDen * v i` for all outgoing edges `(i, j)` AND equality holds for at least one outgoing edge `(i, j*)`!
     - **Theorem `tropical_eigenvector_implies_potential`:** Any right tropical eigenvector yields a valid Bellman–Ford potential certificate (`u = -v`) bounding ALL cycle means from below by `λ`!
   - **Section 4 — Exact `T5` 4-Node Ring+Chords Concrete Instantiation (Cleared at `[]` Axioms!):**
     - Instantiate the exact 4-node graph from `T5` (scaled by `2` so `λ = 3/2 → lamNum = 3, lamDen = 2`, `2*u = [-2, 0, -1, 0]`, `2*v = [0, -2, -1, 1]`), prove:
       (a) ALL edges satisfy Bellman–Ford feasibility for `3/2`,
       (b) Critical cycle `0 → 2 → 0` has exact length `2`, weight `3`, and `0` slack on both edges,
       (c) ALL 7 elementary cycles have `2 * weight ≥ 3 * length`,
       (d) `v` satisfies the exact min-plus eigenvector equation on all 4 nodes!
   - **Section 5 — Exact Law-5 Separation Witness (`E6` Tropical Min-Plus vs `E2` Signed Kuramoto Phase Interference):**
     - Formalize the concrete minimal algebraic witness separating monotone min-plus cycle optimality (idempotent `min`, zero destructive cancellation) from signed/oscillatory Kuramoto-type interference (where two equal-magnitude positive/negative terms cancel: `a + (-a) = 0`, whereas `min a a = a ≠ ∞`), cleanly demonstrating why tropical LP duality gives exact bounds on monotone transport/scheduling while signed dynamical stability (`E2`) requires ordered-cone / Hermitian inertia!
   - **Section 6 — `#print axioms` Check (`[]` ONLY on ALL main theorems!).**
2. Compile and verify:
   - `cd [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/u_e6_phys_karp_lean && flock /tmp/lean_build.lock lake build`
   - `cd [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/u_e6_phys_karp_lean && flock /tmp/lean_build.lock "$HOME/.local/bin/leanchecker" --fresh KarpBellmanFordDual`
   - Save full build + `leanchecker --fresh` + `#print axioms` output to `lean_verify.log`.
   - Run `$HOME/.local/bin/aletheia audit-check --safety-scan` on `KarpBellmanFordDual.lean` and `FINDINGS.md`.
3. Write concise `FINDINGS.md` (`<=30` lines, zero internal IDs/host paths/AI names) and compact `<=10`-line receipt `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/u_e6_phys_karp_receipt.txt` with Theorem count, `lake build` RC, `leanchecker --fresh` RC, `#print axioms` status (`[]`), file SHA-256s, and `audit-check` status.
