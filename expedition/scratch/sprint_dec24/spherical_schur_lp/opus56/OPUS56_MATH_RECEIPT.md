# OPUS56 math receipt (2026-12-26)
**Proved** (`SPHERICAL_SCHUR_LP_THEOREM.md`; labels N0 classical, N1 new form, N2 not found in a limited search):
- T1 (N0) Woodbury-Schur duality, block chain rule, Fischer, leave-one-out trace, water-filling for a target block.
- T2 (N1) LP slack identity; slack bounds |S-(N/d)I|_F and pinches det(I+lG) between two explicit values.
- T3 (N1/N2 for N>d) coherence lower bound on det(I+lG), with equality characterised; ETF minus one vector is extremal.
- T4 (N2, main) obtuse N=d+k: spec(S) lies between k balanced orthogonal simplices and antipodal pairs; all equality cases.
- T5 (N1/N2) unions of k obtuse blocks: sharp Schur-chain bound, attained by nested antipodal frames.
- T6 (N2) (d,N,s)=(3,5,0): pair LP of every degree gives tr S^2 >= 25/3, true minimum 17/2.
**Oracle**: 7518 exact checks, 0 failures, exit 0 in `-I -B`, `-I -O -B`, `-I -B -W error`; ~5 s per run.
- stdout identical in all 3 modes, SHA-256 `9ce29e1d5bf654de20d0286fe2cd988a0a241a720058cd9cb33715c203725a79`; 0 `assert` nodes.
- 8 of 8 deliberately corrupted copies were rejected. E8 240x240 determinant is checked mod 2 primes, S=30I exactly.
**Lean 4**: 90 theorems, 0 sorry, no errors or warnings; axioms only propext, Classical.choice, Quot.sound.
- Checked with `lean` v4.36.0 directly on prebuilt Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`; no `lake build` run.
- Key: `gram_frame_det`, `block_chain`, `block_fischer`, `resolvent_trace`, `frame_deficit`, `det_upper_eq_iff`, `det_lower_window`,
  `coherence_det_lower`, `lp_master_identity`, `lp_bound`, `lp_det_pinch`, `orthoplex_identity`, `crosspolytope_rigid`,
  `crosspolytope_stable`, `turan_det_upper`, `blocks_det_lower`, `nested_blocks_lower`, `crossPoly_det`, `five_obtuse_in_R3`.
- Not in Lean: full majorization and equality cases of T4, equality in T3, T6 LP solution; degree>=3 zonal positivity is a hypothesis.
**Deviation**: `publish/math0/lean-toolchain` and lakefile do not exist; v4.36.0 comes from saved notes and a local math0 clone.
**SHA-256** (this receipt cannot list its own):
- `f3accae6f70e946df25b9f7bdbc21347bc641f749aedda450a2f05f504851c78`  SPHERICAL_SCHUR_LP_THEOREM.md
- `708149cdcac9140b1d454499ac5095a6cdc94efcd83e5c1ce804f00d56cde790`  verify_theorem_oracle.py
- `7f406155ed00eb609eafd1a63cb735967df71caf94758ffed3ca5d84c8f50666`  SphericalSchurLPTheorem.lean
