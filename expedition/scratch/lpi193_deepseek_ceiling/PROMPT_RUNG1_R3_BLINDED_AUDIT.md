You are conducting a strict, independent, blinded Round-3 mathematical and formal-verification audit of the upgraded Pure-Init Lean 4.36.0 + Python package at:
`scratch/pr_stage/pr_math0_vpvnp_3cnf_hc_projection/repo/results/vpvnp-3cnf-hc-projection-bss-wall`

Read ALL modified/key sections across `VPVNP/Bounded3CNF.lean`, `VPVNP/HamiltonianProjection.lean`, `VPVNP/Char2Preservation.lean`, `scripts/verify_vpvnp_bss.py`, and `README.md` in full (read large files in `<=450`-line slices so nothing is truncated). You are in read-only mode; do not edit files.

Audit specifically whether ALL FOUR former completeness gaps are now genuinely, non-vacuously closed:
1. **`VPVNP/Bounded3CNF.lean`**: Verify `cycleClausesFor_copyConstant`, `splitCNF_sat_iff`, and `weightedPoly_splitCNF` are non-vacuous, mathematically sound, and actually prove the bidirectional splitting converse & weighted-polynomial preservation over arbitrary `CRing`.
2. **`VPVNP/HamiltonianProjection.lean`**: Verify `cnfToDGraph`, `cnfToDGraph_complete`, `cnfToDGraph_sound`, `cnfToDGraph_sat_iff`, and concrete SAT/UNSAT witnesses formalize a genuine, non-vacuous bidirectional CNF → directed Hamiltonian cycle reduction (check especially that `cnfToDGraph_sound` handles ARBITRARY directed Hamiltonian cycles via buffer-node neighbor forcing without circularity or hidden side conditions!).
3. **`VPVNP/Char2Preservation.lean`**: Verify `detList_eq_permList_of_char2` (general `n`), `S3_full`, `S4_full`, `perm3_cycle_cover`, `det3_cycle_cover`, `perm3_eq_hcPolyOn_K3`, `det3_eq_hcPolyOn_K3_of_char2`, `perm4_eq_hcPolyOn_K4_add`, and `det4_eq_neg_hcPolyOn_K4_add` genuinely link `perm`/`det` to `hcPolyOn` cycle covers.
4. **`scripts/verify_vpvnp_bss.py` & `README.md`**: Confirm the circular CNF→HC check is gone, the Python `cnfToDGraph` matches Lean's `hcVerts`/`hcEdge` with an independent brute-force DFS HC enumerator, zero bare `assert`s, zero `sorry`/`admit`/custom `axiom`/`opaque`/`native_decide`, and `README.md` accurately matches the formalized scope without overclaiming.

End with an explicit machine-readable line:
`VERDICT=PASS` OR `VERDICT=FAIL — blockers: <file:line details>`.
