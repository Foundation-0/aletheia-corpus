Formalize Blocker 3 ONLY (`VPVNP/HamiltonianProjection.lean` — genuine bidirectional CNF → Directed Hamiltonian Cycle reduction) in:
`$HOME/Projects/expedition/scratch/pr_stage/pr_math0_vpvnp_3cnf_hc_projection/repo/results/vpvnp-3cnf-hc-projection-bss-wall`

WORK INCREMENTALLY! Do NOT spend 10 minutes thinking before writing code. Within your first 60–90 seconds, write the gadget construction into `VPVNP/HamiltonianProjection.lean` and run `lake build VPVNP.HamiltonianProjection --wfail`, then add & compile Completeness, then add & compile Soundness!

Keep ALL existing definitions and theorems in `VPVNP/HamiltonianProjection.lean` untouched so `Char2Preservation.lean` compiles cleanly without modification.

### Exact Clean Construction (CLRS / Sipser Spine + Interior-Buffer Corridor Gadget)
For a CNF formula `Φ : CNF (Fin n)` (or `n : Nat`, `Φ : CNF Nat` with `n ≥ 1` and variables `< n`; `m := Φ.length`):
- **Row length:** `L := 3 * m + 2`, so each variable `i < n` has `3 * m + 3` corridor nodes `0, 1, ..., 3 * m + 2`.
- **Vertex set** (clean inductive type or flat `Nat` encoding mapped into `DGraph` with `numVerts = n + n * (3 * m + 3) + m`):
  1. `n` **spine vertices** `spine i` (`i < n`).
  2. `n * (3 * m + 3)` **corridor vertices** `corr i k` (`i < n`, `k ≤ 3 * m + 2`).
  3. `m` **clause vertices** `clauseV j` (`j < m`).
- **Directed edges:**
  1. **Spine ↔ corridor endpoints:**
     - `spine i → corr i 0` and `spine i → corr i L`
     - `corr i 0 → spine ((i + 1) % n)` and `corr i L → spine ((i + 1) % n)`
  2. **Bidirectional corridor rails:**
     - `corr i k → corr i (k + 1)` and `corr i (k + 1) → corr i k` for all `k < L`
  3. **Clause detours** (for each clause `C_j = Φ[j]`, attached at pair `(3 * j + 2, 3 * j + 3)`):
     - If positive literal `Lit.pos i ∈ C_j`: add `corr i (3 * j + 2) → clauseV j` and `clauseV j → corr i (3 * j + 3)`.
     - If negative literal `Lit.neg i ∈ C_j`: add `corr i (3 * j + 3) → clauseV j` and `clauseV j → corr i (3 * j + 2)`.
- **Why Soundness is ultra-clean:**
  - Every buffer node `corr i (3 * j + 1)` and `corr i (3 * j + 4)` (and `corr i 1` when `m = 0`) is strictly interior (`1 ≤ k < L`) and NEVER touches any clause vertex or spine vertex, so its ONLY incident edges in the entire graph are to `corr i (k - 1)` and `corr i (k + 1)`!
  - In ANY directed Hamiltonian cycle `γ`, every degree-2-neighborhood buffer vertex `u` forces `{pred γ u, succ γ u} = {k - 1, k + 1}`.
  - Therefore:
    1. If `pred γ (clauseV j) = corr i (3 * j + 2)` (so `Lit.pos i ∈ C_j`), buffer `corr i (3 * j + 1)` forces `pred γ (corr i (3 * j + 2)) = corr i (3 * j + 1)`, which leaves `corr i (3 * j + 3)` unable to use `corr i (3 * j + 2)` while buffer `corr i (3 * j + 4)` must use `corr i (3 * j + 3)` — forcing `succ γ (clauseV j) = corr i (3 * j + 3)` and `succ γ (corr i (3 * j + 3)) = corr i (3 * j + 4)` (same row `i`, forward direction!). Symmetric for `Lit.neg i ∈ C_j` (backward direction!).
    2. By induction along corridor `i`, `γ` traverses all of corridor `i` monotonically left-to-right (defining `extractAssign γ i = true`) or right-to-left (`extractAssign γ i = false`), with optional single-step detours into `clauseV j` strictly in the matching direction!
    3. Since `γ` visits every `clauseV j`, each clause `C_j` has a true literal under `extractAssign γ`, so `cnfEval (extractAssign γ) Φ = true`!

### Required Deliverables
1. Define `cnfToDGraph (n : Nat) (Φ : CNF Nat) : DGraph` (for `n ≥ 1`, variables `< n`) in `VPVNP/HamiltonianProjection.lean` using the existing `DGraph` and `isHamCycle` definitions!
2. Prove **Completeness (`cnfToDGraph_complete`):** `(hn : 1 ≤ n) → (hvars : ∀ C ∈ Φ, ∀ l ∈ C, l.var < n) → (∃ a, cnfEval a Φ = true) → ∃ γ, isHamCycle (cnfToDGraph n Φ) γ = true`.
3. Prove **Soundness (`cnfToDGraph_sound`):** `(hn : 1 ≤ n) → (hvars : ∀ C ∈ Φ, ∀ l ∈ C, l.var < n) → (∃ γ, isHamCycle (cnfToDGraph n Φ) γ = true) → ∃ a, cnfEval a Φ = true`.
4. Package **Equivalence (`cnfToDGraph_sat_iff`):** `(hn : 1 ≤ n) → (hvars : ...) → ((∃ a, cnfEval a Φ = true) ↔ ∃ γ, isHamCycle (cnfToDGraph n Φ) γ = true)`.
5. Add **concrete non-vacuous SAT and UNSAT witnesses** (e.g., 1-var 1-clause SAT and 1-var 2-clause UNSAT `x₀ ∧ ¬x₀`, proving `∃ γ, isHamCycle ... = true` and `¬ ∃ γ, isHamCycle ... = true`).
6. Update the docstring of `VPVNP/HamiltonianProjection.lean` cleanly. Do NOT touch `verify_vpvnp_bss.py` or `README.md` in this pass.
7. Verify `lake build --wfail` (RC=0, 0 warnings), `lake env leanchecker VPVNP.HamiltonianProjection` (RC=0), `lake env leanchecker VPVNP` (RC=0), and `#print axioms` on `cnfToDGraph_sat_iff` (subset of `{propext, Classical.choice, Quot.sound}`). Zero `sorry`/`admit`/`axiom`/`native_decide`.
8. Write a concise receipt (`<=20` lines) to:
   `$HOME/Projects/expedition/scratch/lpi193_deepseek_ceiling/RECEIPT_RUNG1_BLOCKER3.md`.
