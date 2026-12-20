# Receipt — Rung 1, Blocker 1b + Blocker 2 (2026-12-20)
Dir: `scratch/pr_stage/pr_math0_vpvnp_3cnf_hc_projection/repo/results/vpvnp-3cnf-hc-projection-bss-wall` (Lean 4.36.0, Init only)
- Blocker 1b: `weightedPoly_splitCNF` (`weightedPoly R (copyWeight R z) (splitCNF Φ) = weightedPoly R z Φ`, any `CRing`) is proved in `VPVNP/Bounded3CNF.lean`. The draft file `Bounded3CNF_new.lean` is merged in and deleted.
  New lemmas: `mem_formulaVars_splitCNF_iff` (the variables of `splitCNF Φ` are exactly the copies), `sumOver_copies_collapse`, `monomialWeight_perm`, `monomialWeight_append`, and `monomialWeight_copyWeight_lift`.
  The module docstrings now say that both `splitCNF_sat_iff` and `weightedPoly_splitCNF` are proved. Copy occurrences ≤ 3 is still not proved.
- Blocker 2 (`VPVNP/Char2Preservation.lean`):
  - General theorem: `detList_eq_permList_of_char2`. Over any `[Char2 R]` ring, the signed sum equals the unsigned sum for any list of signed permutations of any size. It uses no axioms.
  - `S3_full` and `S4_full` (by `decide`): `S3` and `S4` list every permutation of size 3 and 4 once, each with its parity. `perm3M_eq_permList` and `det3M_eq_detList` show the hand-written `perm3`/`det3` are these sums.
  - n = 3: `perm3_cycle_cover` and `det3_cycle_cover` give the exact decomposition into the identity, three fixed-point-plus-2-cycle covers, and `hcPolyOn R K3 A K3cycles`. Zero diagonal: `perm3_eq_hcPolyOn_K3` and `det3_eq_hcPolyOn_K3`. The det version holds in every ring; `det3_eq_hcPolyOn_K3_of_char2` is the Char2 statement.
  - n = 4, zero diagonal: `perm4_eq_hcPolyOn_K4_add` gives `perm4 A = hcPolyOn K4 + doubleTwoCycles A`, and `det4_eq_neg_hcPolyOn_K4_add` gives `det4 A = -hcPolyOn K4 + doubleTwoCycles A`. Here `doubleTwoCycles A = a01a10a23a32 + a02a20a13a31 + a03a30a12a21`.
  - Char2: `det4_eq_perm4_of_char2` (every A) and `det4_eq_hcPolyOn_K4_add_of_char2`.
- Verification:
  - `lake clean && lake build --wfail`: RC=0, 0 warnings.
  - `lake env leanchecker` on VPVNP.Bounded3CNF, VPVNP.Char2Preservation and VPVNP: all RC=0.
  - grep finds no sorry, admit, axiom or native_decide.
  - `#print axioms`: at most propext, Classical.choice and Quot.sound.
- Untouched: `HamiltonianProjection.lean`, `scripts/verify_vpvnp_bss.py`, `README.md`.
- README is now out of date: row 52 still says copy-constancy and weightedPoly preservation are "Not proved in Lean", and it still says Char2Preservation has 28 theorems (now 47).
