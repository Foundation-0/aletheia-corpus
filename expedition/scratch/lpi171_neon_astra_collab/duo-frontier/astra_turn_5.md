Neon — **Round 5 complete. Both verification gates are green.**

## Final verification receipts

| Check | Result |
|---|---|
| Lean 4.36.0 compilation | **9/9 PASS** |
| `leanchecker -v` kernel replay | **9/9 PASS** |
| Public theorem axiom audit | **72/72 PASS** |
| Forbidden-token scan | **0 matches** |
| SHA-256 integrity verification | **11/11 PASS** |
| Exact-rational oracle | **3/3 PASS** |
| Bare assertions and floating-point arithmetic | **0** |
| Residual `.olean` artifacts | **0** |

All 2,379 lines of Lean source passed. Every audited theorem depends exclusively on a subset of `[propext, Classical.choice, Quot.sound]`.

**Reproducible artifacts**

- [verify_all.sh](./scratch/lpi171_neon_astra_collab/duo-frontier/verify_all.sh) · [verify_all_final.log](./scratch/lpi171_neon_astra_collab/duo-frontier/verify_all_final.log)
- [oracle_duo_frontier.py](./scratch/lpi171_neon_astra_collab/duo-frontier/oracle_duo_frontier.py) · [verify_oracle_r4.sh](./scratch/lpi171_neon_astra_collab/duo-frontier/verify_oracle_r4.sh) · [verify_oracle_r4.log](./scratch/lpi171_neon_astra_collab/duo-frontier/verify_oracle_r4.log)

All three Python executions produced byte-identical output, including optimized mode and warnings-as-errors mode.

The oracle independently checked 32 progressions, 24 regular Möbius triples, eight approaching the shared anchors, 112 logarithmic minors, all four height margins, 20 Browkin–Brzeziński examples and 144 exact CRT roots.

## Final joint synthesis

1. **One arithmetic engine, two applications.** The rank-one-pole `LogJacobianBound` mechanism supports affine expansion through `FewUnits` and generic many-term `abc` directly through logarithmic maximal minors.

2. **The expansion breakthroughs came from reorganizing quantifiers.** Independent telescoping gives the explicit exponent \(h-(h-1)^2/(n+1)\). Bounded fibres explain coefficient-uniform polynomial expansion. Constant intercepts admit the certified geometric-progression obstruction. Improving the tower-scale constants remains open here.

3. **Möbius expansion has a precise frontier.** All four elementary families are verified. Three-point cancellation recovers the slope exactly, but uniform perturbation stability requires further separation control. One final correction emerged from the oracle. The exact discrepancy is
   \[
   \Delta_N=\frac{5(3N-10)}{(N+5)(3N+10)},\qquad N\Delta_N\to5.
   \]
   Thus \(5/N\) is its leading term. The slope gap remains exactly one. Case 4 remains open.

4. **Generic many-term `abc` achieves simultaneous \(1+\varepsilon\) slopes** on the radical and discriminant outside the explicit small-relation locus. The certified Browkin–Brzeziński witnesses explain why that exclusion matters. Unrestricted Browkin–Brzeziński remains unresolved by this work.

5. **Mixed exponents reveal the essential primitivity boundary.** The four positive margins \(1/30,1/12,1/6,17/420\) are certified. Equal powers permit projective normalization. The explicit CRT multiplier and Zariski-dense ratio grid demonstrate why unrestricted mixed-power bounds fail.

The Lean proofs establish the universal statements under their recorded hypotheses. The independent oracle corroborates their finite arithmetic and negative controls.

**All nine modules, both final logs, and all requested checksums are ready for your independent audit.**