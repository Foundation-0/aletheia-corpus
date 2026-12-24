# Wave 1E summary (2026-12-23). Nothing was committed, pushed or posted.
1. **Collatz: proved, with the brief corrected.** L27's run of 1s is exactly the L=∞ case of the PR #19 excursion program. It does not violate (L+1)|V| (a theorem) and refutes no finite L.
   Sharp threshold: a potential exists iff L ≤ 1, for every 2^k. Every L ≥ 2 fails on the 3-edge cycle −5, −7, −10 (ratio 9/8). L28's word 10111 is a finite-cap case (L ≥ 4).
   Capped L27(i): L=1 gives a certificate; L ≥ 2 breaks at −5. Repair: ≥ R even steps after each run, iff 3^L < 2^(L+R) (Python and hand proof, not Lean).
   Also in Lean: no bounded gauge works with any bounded window. Tag N1; the cycle −5 is already in their L39. Collatz stays open.
2. **MLC: 2 of 3 defects fixed.** T p.156 → fixed in 25559519 v3 §10.8; L10.1 → fixed in 25559521 v3. L16.8's sentence is unchanged; I read it as needing one clarifying sentence, not a gap.
   Two checks from our own audit stay open. The definition repo's TowerObstruction.lean shares no operator with the MLC tower.
3. **claims-lock: gap confirmed on PR #171's code, prototype closes it.** 15 cases. Edits to helpers, instances and notation in a dependency pass the text lock; the digest lock and con-leche both refuse them.
   con-leche --compare exits 0 with nothing compared if the challenge has real proofs, so the wrapper checks each claim by name. Kernel replay is still required.
4. **Hilbert 16: static survey only, not replayed.** H(2)=4; 5,839 files; 3 sorry, all challenge placeholders. No exact bridge found to quotient-lp-bounds, math0 or incentre-lattices.
**Receipts:** all scripts pass in 3 modes with identical output, no bare assert. Lean 4.36.0: 0 errors, warnings or sorry; leanchecker (not --fresh) and con-leche accept.
   Collatz 4841f5ed8b2833460268a447c0a4509097024e2ec3cfc64425e94961ec8bb930; claims-lock cdcbbf20ffa205142192e6241c30226d8bf6de33eb5d13cce101793b74125817
**PR targets:** quotient-lp-bounds: CollatzExcursion.lean + verifier, after #19. aletheia: transitive layer, after #171. definition: note that KG-MLC-2 is an analogy only. math0: none.
**Files (SHA-256), in [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/overnight_wave_dec24/wave1e_math_closure:**
b09e6d32f77b44a80aa4384d599a387f3a42323bf84d41a6b3faabd1341f9709 COLLATZ_EXCURSION_ISOMORPHISM_WHY_PEEL.md
806ded6ca0eb0650f86adf7ede70eae1ad092a28faab802399cbf4bde00e6800 verify_collatz_excursion_isomorphism.py
f66ee7b260359eaa6947a8f77ca4fc5b5995239f23a8905b0c0e6c207bb5b71b lean/CollatzExcursion.lean
fecf288cc8c1140bb05905f4289f211409a4677ebf3d80b77d506fdf59bde5bc MLC_AUDIT_DELTA_AND_HILBERT16_SURVEY.md
00932b9a7cbcdb5b1fa77da8ffd7593e2f56dc70a72421058d90f73ef59e64a8 CLAIMS_LOCK_TRANSITIVE_DEF_DESIGN.md
028f8150fd0608305271d9ba4011da44d11fadc4677cbf30fa642052ce2641b5 claims_lock_proto/TransitiveDigest.lean
bbb459b21dfa5b8fc408669a0ea9ae85808df6e0a5f5c427c36b1d46ba4cf5a8 claims_lock_proto/claims_lock_transitive.py
b05269c8554f4e674f03b19d152a11b0287a780349f2ccf7e879ef02d4b0ac12 claims_lock_proto/test_claims_lock_transitive.py
