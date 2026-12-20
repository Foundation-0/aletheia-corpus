Finish integrating your already-drafted `VPVNP/Bounded3CNF_new.lean` (`weightedPoly_splitCNF`) and complete Blocker 2 (`VPVNP/Char2Preservation.lean`) in:
`$HOME/Projects/expedition/scratch/pr_stage/pr_math0_vpvnp_3cnf_hc_projection/repo/results/vpvnp-3cnf-hc-projection-bss-wall`

Steps:
1. **Integrate `VPVNP/Bounded3CNF_new.lean` into `VPVNP/Bounded3CNF.lean`** (and DELETE `VPVNP/Bounded3CNF_new.lean` afterwards!):
   - Finish compiling `weightedPoly_splitCNF` cleanly with zero warnings, zero `sorry`/`admit`/`axiom`/`native_decide`.
   - Update `Bounded3CNF.lean` docstrings (around lines 18-20 and 982) so they accurately state that BOTH `splitCNF_sat_iff` and `weightedPoly_splitCNF` are proved in Lean.
   - Verify `lake build VPVNP.Bounded3CNF --wfail` and `lake env leanchecker VPVNP.Bounded3CNF`.

2. **Upgrade `VPVNP/Char2Preservation.lean` (Blocker 2):**
   - Prove the exact `n = 3` cycle-cover decomposition connecting `perm3` and `det3` directly to `hcPolyOn` on `K3` (and for zero-diagonal matrices, `perm3 A = hcPolyOn K3 ... A` AND in `Char2`, `det3 A = hcPolyOn K3 ... A`).
   - Prove the `n = 4` zero-diagonal decomposition connecting `perm4` / `det4` to `hcPolyOn` on `K4` plus the 3 disjoint-2-cycle covers (`a₀₁a₁₀a₂₃a₃₂ + a₀₂a₂₀a₁₃a₃₁ + a₀₃a₃₀a₁₂a₂₁`), AND `det4 A = perm4 A` in `Char2`.
   - Prove the general-`n` characteristic-2 theorem (`detList = permList` over any `Char2` `CRing` for arbitrary `n` and any list of signed permutations).
   - Verify `lake build --wfail` (RC=0, 0 warnings) and `lake env leanchecker` on `VPVNP.Bounded3CNF`, `VPVNP.Char2Preservation`, `VPVNP`.

3. Remove any temporary files (`Bounded3CNF_new.lean`, etc.). Do NOT touch `HamiltonianProjection.lean` or `verify_vpvnp_bss.py`.
4. Write a concise receipt (`<=20` lines) to:
   `$HOME/Projects/expedition/scratch/lpi193_deepseek_ceiling/RECEIPT_RUNG1_BLOCKER1B_2.md`.
