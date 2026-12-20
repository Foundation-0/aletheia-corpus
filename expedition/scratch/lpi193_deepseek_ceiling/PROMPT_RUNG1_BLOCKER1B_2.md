Focused Lean 4.36.0 upgrade (Blockers 1b & 2 ONLY) in:
`$HOME/Projects/expedition/scratch/pr_stage/pr_math0_vpvnp_3cnf_hc_projection/repo/results/vpvnp-3cnf-hc-projection-bss-wall`

`VPVNP/Bounded3CNF.lean` already proves `cycleClausesFor_copyConstant` and `splitCNF_sat_iff` cleanly!
Complete ONLY these two surgical items (do NOT touch `HamiltonianProjection.lean` or `verify_vpvnp_bss.py` yet — another focused pass handles those):

1. **`VPVNP/Bounded3CNF.lean` (Blocker 1b — `weightedPoly` preservation under `splitCNF`):**
   - Update the module docstring at lines 18-20 and comments around line 982 to accurately reflect that BOTH `splitCNF_sat_iff` AND `weightedPoly` preservation are now proved!
   - Prove the exact theorem connecting `weightedPoly` of `splitCNF Φ` (summed over all Boolean assignments on the split copy variables `splitVars Φ`, assigning weight `w v` to copy `(v, 0)` and weight `1` to copies `(v, k)` with `k ≥ 1`, or the exact copy-monomial weighting matching `weightedPoly`) to `weightedPoly` of `Φ` (using `splitCNF_sat_iff` so every non-copy-constant assignment contributes `0` and every copy-constant assignment lifts uniquely!).
   - Keep it clean, Pure `Init`, zero `sorry`/`admit`/`axiom`/`native_decide`.

2. **`VPVNP/Char2Preservation.lean` (Blocker 2 — Exact Cycle-Cover Decomposition Linking `perm`/`det` to `hcPolyOn` + General-`n` Char-2 `perm = det`):**
   - Connect `perm3` and `det3` directly to `hcPolyOn` on `K3` (`hcPolyK3` / `hcPolyOn K3 ...`):
     - Prove exact cycle-cover expansion of `perm3 A`:
       `perm3 A = A 0 0 * A 1 1 * A 2 2 + A 0 0 * A 1 2 * A 2 1 + A 1 1 * A 0 2 * A 2 0 + A 2 2 * A 0 1 * A 1 0 + hcPolyOn K3 ... A` (using the exact existing `K3` and `hcPolyOn` definitions from `HamiltonianProjection.lean`!).
     - Prove the zero-diagonal specialization: if `A 0 0 = 0 ∧ A 1 1 = 0 ∧ A 2 2 = 0`, then `perm3 A = hcPolyOn K3 ... A`, AND over any `Char2` `CRing`, `det3 A = hcPolyOn K3 ... A`!
   - Prove the `n = 4` zero-diagonal decomposition (`perm4` / `det4`): for zero-diagonal `4 × 4` matrices, `perm4 A` equals `hcPolyOn K4 ... A` plus the 3 disjoint-2-cycle cover products (`a₀₁a₁₀a₂₃a₃₂ + a₀₂a₂₀a₁₃a₃₁ + a₀₃a₃₀a₁₂a₂₁`), AND in `Char2`, `det4 A = perm4 A`!
   - Prove the **general-`n` characteristic-2 permanent = determinant theorem** for arbitrary `n : Nat` over any `Char2` `CRing` (define `permList` / `detList` over any list of permutations with signs `Int` or `Bool` parity and prove `detList = permList` whenever `1 + 1 = 0`, plus show the concrete permutation list for `Fin n` or `List (Fin n → Fin n)`!).

3. **Verify & Leave Clean:**
   - Remove any temporary scratch files.
   - Run `lake build --wfail` (RC=0, 0 warnings) and `lake env leanchecker` on `VPVNP.Bounded3CNF`, `VPVNP.Char2Preservation`, `VPVNP` (all RC=0).
   - Check `#print axioms` on all newly added theorems (strictly subset of `{propext, Classical.choice, Quot.sound}`).
   - Write a concise receipt (`<=25` lines) to:
     `$HOME/Projects/expedition/scratch/lpi193_deepseek_ceiling/RECEIPT_RUNG1_BLOCKER1B_2.md`.
