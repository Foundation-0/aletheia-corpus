# Upgrade `OreStrong` to Universal `∀ a b c d` / `∀ θ ≥ 4` Infinite Non-Complete Extremal Family + Covering-Pullback Closure (`Init`-Only Lean 4.37.1)

## Goal
Extend the already-verified `Init`-only Lean 4.37.1 library at:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/opus56_n2_frontier/deliverable/`
(`149` constants, `102` theorems, `[propext, Quot.sound]` only, `leanchecker --fresh OreStrong` RC=0)
from concrete instances `θ = 4..10` to the **UNIVERSAL ALL-PARAMETER THEOREMS** for Conjecture 1.1 of `arXiv:2612.15484` (`formal-conjectures#12716`):

1. **Universal `L(a,b,c,d)` Exact Strong Chromatic Index (`∀ a b c d : Nat` with `a,b,c,d ≥ 1`):**
   - Define `L(a,b,c,d)` (the $C_8$ blow-up with repeating class sizes `(a, b, c, d, a, b, c, d)`, `2(a+b+c+d)` vertices, `2(a+c)(b+d)` edges) parametrically for arbitrary positive `Nat`s `a, b, c, d`.
   - **Prove exact Ore-degree:** Every edge `{u, v}` of `L(a,b,c,d)` has `deg(u) + deg(v) = a + b + c + d`, hence `θ(L(a,b,c,d)) = a + b + c + d`.
   - **Prove exact upper bound:** Explicit `(a+c)*(b+d)`-strong edge-coloring (giving opposite classes `i` and `i + 4 mod 8` the same color palette) proving `χ'_s(L(a,b,c,d)) ≤ (a+c)*(b+d)`.
   - **Prove exact lower bound:** Every color class in `L(a,b,c,d)` contains at most `2` edges (since classes at cyclic distance `≤ 2` conflict via an edge or shared endpoint), and `|E(L(a,b,c,d))| = 2*(a+c)*(b+d)`, hence `∀ k, χ'_s(L(a,b,c,d)) ≤ k → (a+c)*(b+d) ≤ k` (using the general pigeonhole machinery in `Pigeon.lean`).
   - **Prove non-completeness:** For all `a, b, c, d ≥ 1`, `L(a,b,c,d)` is bipartite, connected, and **NOT** complete bipartite (e.g., vertices in class `0` and class `3` lie on opposite sides of the bipartition yet are non-adjacent).
   - **Prove universal `∀ θ ≥ 4` corollary (`noncomplete_extremal_all_theta`):** For EVERY `θ ≥ 4`, choosing `a = 1`, `c = θ/2 - 1`, `b = 1`, `d = (θ + 1)/2 - 1` (so `a+c = ⌊θ/2⌋`, `b+d = ⌈θ/2⌉`, all `≥ 1`), `L(a,b,c,d)` is a connected, non-complete bipartite graph with exact Ore-degree `θ` and exact strong chromatic index `⌊θ²/4⌋` (`∀ k, χ'_s ≤ k ↔ (θ*θ)/4 ≤ k`)!
2. **Universal Graph-Covering Pullback Theorem (`strong_coloring_pullback`):**
   - Formalize the general notion of a **local-bijection graph covering map** `f : V(G) → V(H)` (a graph homomorphism that is bijective on each vertex's neighborhood `N_G(v) ≃ N_H(f v)`).
   - Prove:
     (a) **Ore-degree preservation:** `deg_G(v) = deg_H(f v)`, so `θ(G) ≤ θ(H)` (and `=` when `f` is edge-surjective).
     (b) **Strong edge-coloring pullback:** If `H` admits a valid strong `k`-edge-coloring `c`, then the pullback `c'(u, v) = c(f u, f v)` is a valid strong `k`-edge-coloring of `G`! (Proof: if two distinct edges `e₁, e₂` of `G` share a vertex or are joined by an edge `w`, local bijectivity forces `f(e₁) ≠ f(e₂)` and preserves incidence/connecting-edge relation in `H`, so `c(f(e₁)) ≠ c(f(e₂))`!)
     (c) **Corollary:** Any covering lift of a graph satisfying `χ'_s ≤ ⌊θ²/4⌋` also satisfies `χ'_s ≤ ⌊θ²/4⌋`!
3. **Keep all existing concrete results (`complete_exact`, `K34_extremal`, `lift4..lift10_extremal`) intact** and bundle the new universal theorems cleanly in `Summary.lean` and `AxiomAudit.lean`!

## Hard Constraints & Verification Gates
1. **100% `Init`-Only Lean 4.37.1 (`"packages": []`):**
   - ZERO Mathlib, ZERO `Classical.choice`, ZERO `sorry`, ZERO `admit`, ZERO `native_decide`, ZERO `Lean.ofReduceBool`, ZERO `Lean.trustCompiler`, ZERO custom axioms.
   - Allowed axioms ONLY `{propext, Quot.sound}`.
2. **Host Guard (`K-06`):** Wrap EVERY `lake build`, `lake env lean`, and `leanchecker` command in:
   `python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py" --exec --pool lean --wait-seconds 600 -- <cmd>`
3. **Full Clean-Room Verification:**
   - Guarded `lake build --wfail` RC=0.
   - Guarded `lake env lean AxiomAudit.lean` RC=0 auditing ALL new universal theorems (`L_exact`, `L_ore_degree`, `L_not_complete_bipartite`, `noncomplete_extremal_all_theta`, `strong_coloring_pullback`, plus all prior theorems).
   - Guarded `lake env "$HOME/.local/bin/leanchecker" --fresh OreStrong` RC=0.
   - Isolated clean-copy verification in `work/isolated_check/` (copying ONLY non-`.lake` files) -> `lake build --wfail`, `AxiomAudit.lean`, `leanchecker --fresh OreStrong` all RC=0 -> then delete `work/isolated_check/` and `deliverable/.lake/`!
   - Update `deliverable/README.md` cleanly in Raz's voice per `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` (`verify_apros_gate.py --dupes --strict deliverable/README.md` -> `0/0`, zero em dashes, zero internal IDs, zero `[REDACTED_SECRET:unix_home_path]` paths, clearly distinguishing what IS proved universally in Lean vs what remains open for Conjecture 1.1!).
   - Regenerate `deliverable/SHA256SUMS` covering EVERY file in `deliverable/` (excluding `SHA256SUMS` itself) and confirm `sha256sum -c SHA256SUMS` 100% OK.
   - Do NOT push to GitHub or post any comments (a separate blinded cross-family audit will run before shipping!).
4. **Report:** Write concise summary (<= 45 lines) to:
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/opus56_n2_frontier/ORESTRONG_UNIVERSAL_REPORT.md`
   with `STATUS: COMPLETE`, exact theorem signatures, constant/theorem counts, axioms (`[propext, Quot.sound]`), `leanchecker --fresh` RC=0 logs, `SHA256SUMS` count & SHA-256, and `apros 0/0` receipt.
