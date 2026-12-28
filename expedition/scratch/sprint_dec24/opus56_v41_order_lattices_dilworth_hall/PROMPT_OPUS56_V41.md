You are working in a pure-mathematics Lean 4.37.1 formalization and exact-certificate workspace.

MISSION (`OPUS56_V41` — Exact Order Theory, Finite Lattices, Birkhoff Representation, Dilworth/Mirsky, LYM/Sperner, Hall/König, and Minimal Obstructions):
Build a self-contained, `Init`-only Lean 4.37.1 + zero-dependency stdlib Python study in:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_v41_order_lattices_dilworth_hall/deliverable/`
designed to ship cleanly into `[REDACTED_SECRET:private_org_ref]` under `studies/order-lattices-dilworth-hall/`.

STRICT ENGINEERING & VERIFICATION REQUIREMENTS:
1. Toolchain & Axioms:
   - Lean toolchain strictly `leanprover/lean4:v4.37.1` (`Init`-only, ZERO Mathlib, ZERO external Lean dependencies).
   - ZERO `sorry`, ZERO `admit`, ZERO `axiom`, ZERO `native_decide`, ZERO `Lean.ofReduceBool`, ZERO `Lean.trustCompiler`, ZERO `unsafe`, ZERO `implemented_by`, ZERO `extern`.
   - Use ONLY standard axioms (`propext`, `Classical.choice`, `Quot.sound` at most; keep constructive/decidable proofs axiom-free wherever natural).
   - Must pass BOTH `lake build --wfail` (0 warnings!) AND `lake env "$HOME/.local/bin/leanchecker" --fresh -v OrderLatticeCombinatorics` (exit code 0).
   - Include a Lean audit script/file or theorem-export command that verifies exact public theorem count, axiom audit across every public declaration, and `0` forbidden axioms.
   - IMPORTANT: DELETE `.lake/` completely before generating `SHA256SUMS`, so the deliverable contains ZERO `.lake/` artifacts while `lake build --wfail` reproduces cleanly from source.

2. Mathematical Scope — Five Unified Pure-Math Pillars (General Theorems, Not Merely Small Instances, PLUS Sharp Minimal Obstructions!):
   - **Pillar 1 — Posets, Galois Connections, Closure Operators & Knaster–Tarski:**
     * Formalize general `Poset` (reflexive, antisymmetric, transitive) and `CompleteLattice` (arbitrary `sup`/`inf` over `α → Prop` or index families).
     * Prove the **Antitone & Monotone Galois Connection** adjunction laws (`f a ≤ b ↔ a ≤ g b`), exact closure (`g ∘ f`) and kernel (`f ∘ g`) idempotence (`f ∘ g ∘ f = f`, `g ∘ f ∘ g = g`), and preservation of all joins by left adjoints and all meets by right adjoints.
     * Prove the full **Knaster–Tarski Fixed-Point Theorem**: for ANY monotone map `F : L → L` on ANY complete lattice `L`, the set of fixed points `Fix(F)` is non-empty, has a least fixed point `lfp F = inf {x | F x ≤ x}` and greatest fixed point `gfp F = sup {x | x ≤ F x}`, AND `Fix(F)` itself forms a complete lattice (explicit induced `sup`/`inf` inside `Fix(F)`!).
     * Prove Kleene/finite-chain iterative convergence for monotone maps on finite posets (with exact step bound `≤ n`) AND construct an explicit non-monotone map on a 2-element lattice with ZERO fixed points (sharpness obstruction!).
   - **Pillar 2 — Finite Lattices, Modularity, Distributivity, Birkhoff Representation & $M_3 / N_5$ Obstructions:**
     * Formalize `Lattice`, `BoundedLattice`, `ModularLattice`, `DistributiveLattice`, join-irreducible elements `J(L)`, and downsets (order ideals) `O(P)` of a finite poset `P`.
     * Prove: every distributive lattice is modular; every downset lattice `O(P)` is distributive; exact finite **Birkhoff Representation Theorem** — for every finite distributive lattice `L`, the map `x ↦ {j ∈ J(L) | j ≤ x}` is a lattice isomorphism `L ≃ O(J(L))` with explicit inverse `I ↦ ⋁ I`!
     * Prove Dedekind's modularity and Birkhoff's distributivity **exact minimal obstructions** on explicit finite lattices:
       - `M_3` (the 5-element diamond): proved modular AND NOT distributive (explicit witness of failure of distributivity, AND `|M_3| = 5` cannot match any `|O(P)|` / fails Birkhoff map injectivity or surjectivity!).
       - `N_5` (the 5-element pentagon): proved NOT modular (and hence NOT distributive) with explicit failure witness.
       - Every lattice of size `≤ 4` is distributive (or prove exact minimal-size obstruction `|L| = 5` for non-distributivity and non-modularity — check carefully and prove exact truth!).
   - **Pillar 3 — Chains, Antichains, Mirsky's Theorem, Dilworth's Theorem, LYM Inequality & Sperner's Theorem:**
     * Prove **Mirsky's Theorem** for ALL finite posets: minimum number of antichains covering `P` equals the maximum chain length `height(P)` (constructive via height-rank partition + pigeonhole lower bound!).
     * Prove **Dilworth's Theorem** for ALL finite posets (by induction on `|P|`, e.g., Galvin's clean proof or Perles' proof — NO size cap!): minimum number of chains covering `P` equals the maximum antichain size `width(P)`!
     * Prove the **Erdős–Szekeres Theorem** (`rs + 1` sequence has monotone subsequence of length `r + 1` or `s + 1`) as a direct corollary of Dilworth/Mirsky on the 2D dominance poset!
     * Prove the **LYM Inequality** on the Boolean lattice `B_n` (`∑_{A ∈ F} 1 / C(n, |A|) ≤ 1` in exact integer/rational cross-multiplied form `∑_{A ∈ F} |A|! (n - |A|)! ≤ n!`, zero floats!) for ALL `n` via maximal-chain double counting, AND derive **Sperner's Theorem**: every antichain `F ⊆ P(Fin n)` satisfies `|F| ≤ C(n, n/2)`, with exact sharpness achieved by the middle layer!
   - **Pillar 4 — Hall's Marriage Theorem, König's Min-Max Theorem, Birkhoff–von Neumann Doubly Stochastic / Regular Bipartite Decomposition & Odd-Cycle Obstructions:**
     * Prove **Hall's Marriage Theorem** for ALL finite bipartite graphs / set families (constructive induction / augmenting-path or Halmos–Vaughan proof, NO size cap!): a matching saturating `L` exists iff `|N(S)| ≥ |S|` for every `S ⊆ L`, PLUS the explicit deficiency form `ν(G) = |L| - max_{S ⊆ L} (|S| - |N(S)|)`!
     * Prove **König's Theorem** for ALL finite bipartite graphs: maximum matching size equals minimum vertex cover size (`ν(G) = τ(G)`), PLUS prove the **minimal non-bipartite obstruction**: on odd cycles `C_{2k+1}` (`k ≥ 1`, starting at `C_3` and `C_5`), `ν(C_{2k+1}) = k < k + 1 = τ(C_{2k+1})`, proving bipartiteness is strictly necessary!
     * Prove the **k-Regular Bipartite 1-Factorization Corollary** (every `k`-regular finite bipartite graph with `k ≥ 1` decomposes into `k` disjoint perfect matchings, i.e., integer doubly-stochastic Birkhoff–von Neumann decomposition!).
     * Prove **Gallai's Identity** (`α(G) + τ(G) = |V|`) and link Dilworth's theorem cleanly via the split bipartite graph reduction (or vice versa) so the five pillars genuinely interlock!
   - **Pillar 5 — Exact Certificate Kernel + `>= 800` Lean Kernel == Python Fault-Code Parity:**
     * Build a verified Lean certificate checker `check : CertPkg → CheckResult` with an explicit typed `FaultCode` enum (covering all 5 pillars: Galois adjunction/fixed-point certificates, Birkhoff lattice-isomorphism & `M_3`/`N_5` obstruction certificates, Mirsky/Dilworth chain/antichain dual witnesses, LYM/Sperner antichain certificates, Hall/König matching + cover / Hall-violating set `S` certificates, and odd-cycle `C_{2k+1}` obstruction certificates) with a proved soundness theorem `check_sound` (`check pkg = .ok → Valid pkg`)!
     * Build a standalone stdlib-only Python implementation `src/verify.py` (ZERO third-party packages, ZERO bare `assert`s — use `if not cond: raise ValueError(...)`, ZERO shadowed nested loop variables for CodeQL cleanliness) that:
       1. Independently verifies all stored exact certificates + checks Lean kernel == Python parity INCLUDING exact fault code on **at least `800` test cases** (stored valid/invalid witnesses + deterministic seeded random mutants hitting EVERY `FaultCode` variant!).
       2. Runs byte-identical across ALL 3 Python invocation modes (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`).
       3. Includes a negative-control Lean test suite (at least 6 false claims checked to fail cleanly) and Python tampered-package negative tests (at least 6 tampered certificates rejected with expected fault codes).
     * If you discover ANY subtlety or inaccuracy in any prompt claim above, DO NOT fudge or weaken silently — catch it, prove the exact mathematical truth, and document the correction clearly in the report!

3. External Writing Gate (`apros` MANDATORY):
   - BEFORE writing `deliverable/README.md` or `deliverable/RESULTS.md`, read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`.
   - Write crisp, clear, direct technical prose in Raz's voice: ZERO em dashes (`—`), ZERO stock intros, ZERO internal IDs (`OPUS56_V41`, `EXP-Q*`, `SOP-*`, `LPI-*`, `CS-*`, `Track S*`), ZERO host paths (`[REDACTED_SECRET:unix_home_path]`), ZERO model/agent names, ZERO `.log` files in `SHA256SUMS` (use `.txt`/`.json`).
   - Run `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py <file> --dupes --strict` on BOTH `deliverable/README.md` and `deliverable/RESULTS.md` and achieve `0` errors / `0` warnings!

4. Deliverable Manifest & Final Report:
   - Delete `.lake/` before computing `SHA256SUMS` inside `deliverable/` (`sha256sum` relative paths, sorted, verified via `sha256sum -c SHA256SUMS`).
   - Write a concise, exact summary report to:
     `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_v41_order_lattices_dilworth_hall/OPUS56_V41_REPORT.md`
     covering: total public Lean theorems, axiom-free count, forbidden axiom count (`0`), `lake build --wfail` & `leanchecker --fresh` timings/exit codes, exact theorems proved across Pillars 1–5, any brief corrections caught, Lean==Python mutant parity count & fault-code coverage, 3-mode Python SHA-256 parity, `SHA256SUMS` count, and `apros` gate results.
