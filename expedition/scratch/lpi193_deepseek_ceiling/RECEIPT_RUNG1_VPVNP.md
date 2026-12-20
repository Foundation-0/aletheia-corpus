# Rung 1 Receipt — vpvnp-3cnf-hc-projection-bss-wall (Lean 4.36.0)

- Commit: `62ce65fe272d593a897e6450704153ac26def2e4`
- Branch: `feat/vpvnp-3cnf-hc-p-projection-and-bss-wall`
- Modules: 5 + root umbrella; 120 theorems (Bounded3CNF 63, HamiltonianProjection 14, Char2Preservation 16, BSSTransferWall 12, BSSExponentWall 15)
- `lake build --wfail`: RC=0 (14 jobs, 0 warnings)
- `leanchecker --fresh`: RC=0 on all six modules (flag accepts one module per invocation, so run per module)
- `#print axioms` (120/120): 0 `sorryAx`, 0 custom axioms; 43 no axioms, 31 `[propext]`, 20 `[propext, Quot.sound]`, 26 `[propext, Classical.choice, Quot.sound]`
- Main axiom lists: `splitCNF_eval_lift` `[propext,Quot.sound]`; `hcPolyOn_K3/K4` `[propext]`; `weightedPoly_map/hcPolyOn_map` `[propext]`; F2 char-2 facts `[]`; `pathCost_le_four_mul_length` `[propext,Quot.sound]`; `frontier_preservation/four_thirds_preservation/no_local_transport_above_four_thirds` `[propext,Classical.choice,Quot.sound]`
- 3× R4 oracle (`-I -B`; `-I -O -B`; `-I -B -W error`): RC=0 each; stdout SHA-256 `1842afa90a386b6480be7def37203c705529e56624a0987dc08d7850554367c0` (identical across all 3); 176 checks, `ALL_CHECKS_PASSED`; stderr empty
- Hygiene: `RG_EXIT=1` (no LPI-/SOP-/EXP-/CS-/Track S/AUDIT-, `/home/`, model/CLI names, Co-Authored-By); `.lake/` + `__pycache__/` ignored & untracked; `git diff --check origin/main...HEAD` RC=0; tree clean
- Proved: `splitCNF_eval_lift` — `cnfEval (liftAssign a) (splitCNF Φ) = cnfEval a Φ` (satisfaction-preserving occurrence splitting)
- `splitBodyAux_bound` — split-copy occurrence indices lie in `[cnt v, cnt v + occurrenceCount v Φ)` and variable indices stay in `formulaVars Φ`
- `hcPolyOn_K3/K4` — exact symbolic directed-HC cycle polynomials for K3/K4; `isHamCycle_complete` — any nodup spanning list of length ≥2 is a Hamiltonian cycle
- `weightedPoly_map` / `hcPolyOn_map` — ring homomorphisms preserve weighted-CNF and HC polynomials; `F2`: `x+x=0`, `one≠zero`, no half
- `pathCost_le_four_mul_length` — `pathCost ops ≤ 4 * ops.length`; `four_thirds_preservation` — `a>0 ⇒ ∃N, ∀n≥N, c*n^3+d < (a/2)*n^4`
- `no_local_transport_above_four_thirds` — `4Q<3P ⇒ ∃n, polyLoss < (a/2)*n^{4Q} < b*n^{3P}`
- **Scope honesty:** this formalizes constructive reduction gadgets, characteristic-2 preservation, and the BSS 4/3 exponent-transport wall. It is NOT a proof of `VP ≠ VNP`, `P ≠ NP`, or any unconditional lower bound / complexity separation.
