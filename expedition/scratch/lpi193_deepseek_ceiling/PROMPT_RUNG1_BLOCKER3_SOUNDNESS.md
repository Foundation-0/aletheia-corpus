Complete the remaining half of Blocker 3 (`cnfToDGraph_sound`, `cnfToDGraph_sat_iff`, and concrete SAT/UNSAT witnesses) in:
`$HOME/Projects/expedition/scratch/pr_stage/pr_math0_vpvnp_3cnf_hc_projection/repo/results/vpvnp-3cnf-hc-projection-bss-wall/VPVNP/HamiltonianProjection.lean`

`cnfToDGraph` and `cnfToDGraph_complete` are ALREADY proved, verified, and committed (`lake build --wfail` RC=0).
WORK INCREMENTALLY! Add helper lemmas and run `lake build VPVNP.HamiltonianProjection --wfail` every ~100 lines.

Complete these exact items cleanly (zero `sorry`/`admit`/`axiom`/`native_decide`):

1. **Hamiltonian-cycle successor/predecessor structure on `isHamCycle G γ = true`:**
   - Given `h : isHamCycle (cnfToDGraph n Φ) γ = true`, establish the cyclic successor/predecessor API: every vertex `v ∈ (cnfToDGraph n Φ).verts` appears once in `γ`, has a unique successor `succ v` with `(v, succ v)` a directed edge in `cnfToDGraph n Φ` and a unique predecessor `pred v` with `(pred v, v)` a directed edge, with `pred (succ v) = v` and `succ (pred v) = v` (no self-loops since `γ.length ≥ 3` for `n ≥ 1`).

2. **Buffer-node neighbor-forcing lemma (`corr i (3 * j + 1)` and `corr i (3 * j + 4)`):**
   - Prove that for any interior buffer node `b = corr i k` (where `1 ≤ k < 3 * m + 2` and `k % 3 = 1`), its ONLY in-neighbors and ONLY out-neighbors in `cnfToDGraph n Φ` are `corr i (k - 1)` and `corr i (k + 1)`.
   - Since `pred b ≠ succ b` (cycle length ≥ 3, Nodup), deduce `{pred b, succ b} = {corr i (k - 1), corr i (k + 1)}` (i.e., either `pred b = corr i (k - 1) ∧ succ b = corr i (k + 1)` OR `pred b = corr i (k + 1) ∧ succ b = corr i (k - 1)`).

3. **Corridor direction invariance & clause detour soundness:**
   - For each variable `i < n` and each `j < m`, examine the 4-node block `bL = corr i (3 * j + 1)`, `u = corr i (3 * j + 2)`, `w = corr i (3 * j + 3)`, `bR = corr i (3 * j + 4)`:
     - Because `bL` forces `{pred bL, succ bL} = {3j, u}` and `bR` forces `{pred bR, succ bR} = {w, 3j+5}`:
       - If `succ bL = u` (left-to-right into the block), then `pred u = bL`, so `succ u ∈ {w, clauseV j}`.
         - If `succ u = w`, then `pred w = u`, so `succ w = bR` (no jump!).
         - If `succ u = clauseV j`, then `Lit.pos i ∈ clauseAt Φ j`, and `w` cannot have `pred w = u` or `succ w = u`; since `bR` must have `w ∈ {pred bR, succ bR}`, the other cycle neighbor of `w` MUST be `clauseV j` (its only other neighbor in the graph!), forcing `succ (clauseV j) = w` and `succ w = bR`!
       - Symmetrically, if `pred bL = u` (right-to-left out of the block), then `succ u = bL`, forcing `pred bR = w`, and if `pred u = clauseV j` then `Lit.neg i ∈ clauseAt Φ j` and `pred (clauseV j) = w`!
     - Also across `corr i (3 * j + 4) → corr i (3 * j + 5)` (wait: notice `3 * (j + 1) + 1 = 3 * j + 4`!! The right buffer of clause `j` IS literally the left buffer of clause `j + 1`!!):
       - By trivial induction on `j < m`, the direction (`succ (corr i (3 * j + 1)) = corr i (3 * j + 2)`) is **IDENTICAL for all `j < m`**!
   - Define `extractAssign (γ : List HCVert) (i : Nat) : Bool` as deciding whether `succ (corr i 1) = corr i 2` (or `pred (corr i 1) = corr i 0`, matching `m = 0` as well!).
   - For any `j < m`, since `clauseV j` is visited by `γ`, look at `pred (clauseV j)`: it must be either `corr i (3 * j + 2)` (with `Lit.pos i ∈ clauseAt Φ j` and `succ (corr i (3 * j + 1)) = corr i (3 * j + 2)`, hence `extractAssign γ i = true`) OR `corr i (3 * j + 3)` (with `Lit.neg i ∈ clauseAt Φ j` and `pred (corr i (3 * j + 1)) = corr i (3 * j + 2)`, hence `extractAssign γ i = false`).
   - Either way, `clauseEval (extractAssign γ) (clauseAt Φ j) = true` for all `j < m`, hence `cnfEval (extractAssign γ) Φ = true`!

4. **Package Final Theorems & Witnesses:**
   - `theorem cnfToDGraph_sound {n : Nat} {Φ : CNF Nat} (hn : 1 ≤ n) (hvars : ∀ C ∈ Φ, ∀ l ∈ C, l.var < n) : (∃ γ, isHamCycle (cnfToDGraph n Φ) γ = true) → ∃ a, cnfEval a Φ = true`
   - `theorem cnfToDGraph_sat_iff {n : Nat} {Φ : CNF Nat} (hn : 1 ≤ n) (hvars : ∀ C ∈ Φ, ∀ l ∈ C, l.var < n) : (∃ a, cnfEval a Φ = true) ↔ ∃ γ, isHamCycle (cnfToDGraph n Φ) γ = true`
   - Concrete SAT witness (`[[Lit.pos 0]]`, `n = 1`) and concrete UNSAT witness (`[[Lit.pos 0], [Lit.neg 0]]`, `n = 1`), proving existence / non-existence of directed Hamiltonian cycle directly via `cnfToDGraph_sat_iff` (and explicit witness cycle for SAT).
   - Update module docstring of `VPVNP/HamiltonianProjection.lean` to accurately describe the verified bidirectional CNF → Directed Hamiltonian Cycle reduction!

5. **Verify:**
   - `lake build --wfail` (RC=0, 0 warnings)
   - `lake env leanchecker VPVNP.HamiltonianProjection` (RC=0) and `lake env leanchecker VPVNP` (RC=0)
   - `#print axioms VPVNP.cnfToDGraph_sat_iff` (strictly subset of `{propext, Classical.choice, Quot.sound}`).
   - Write a concise receipt (`<=20` lines) to:
     `$HOME/Projects/expedition/scratch/lpi193_deepseek_ceiling/RECEIPT_RUNG1_BLOCKER3.md`.
