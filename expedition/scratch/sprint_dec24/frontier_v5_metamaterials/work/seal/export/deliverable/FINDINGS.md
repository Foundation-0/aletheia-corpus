# What survives bracing and fracture?

**VERIFIED, N0.** In periodic pin trusses with opposite pairs of equal width, affine strain minimises the energy. Complete lines may share material in any ratio `1:w` with `w ≥ 0` at fixed direction totals.

Equal shares on the three triangular axes give `C1111 = C2222 = 3r/8`, `C1122 = C1212 = r/8`, `E = r/3` and `ν = 1/3`. Every isotropic planar pin truss satisfies `E ≤ r/3`. Here r counts centreline volume and the solid modulus is one.

For `b − 2j = s − m`, the exact tuples `(rank, s, m)` are triangular `(0,3,2)`, kagome `(3,3,3)`, braced kagome `(6,6,2)` and the thickened 3 × 3 cell `(16,11,2)`. Translations count.

An intact kagome backbone retains at least `r/[3(1+w)]`, with equality after all braces break. At `w = 1/10` the loss is `1/11`. Unequal opposite widths or a 120° bend can break balance. Cutting backbone bars can defeat the residual bound.

**PARTIAL.** All 16 periodic beam cells fall below Hashin-Shtrikman. The largest ratio at union area is 0.990102067330003. The largest ratio at centreline density is 0.9798974469898984.

With unit strength and backbone spacing at area fraction 0.10, the first backbone loads are 0.07204239327271723 for braced 0.1 and 0.05323245918036998 for kagome. The first brace load is 0.038351520039133634. Halving the kagome patch at 0.03 changes the backbone load by 11.45%.

In 24 of 33 tip runs the terminal break misses the crack plane. A midpoint beyond two spacings cannot certify continuous advance. Changing from three to five beam elements changes the braced 0.1 compression peak by 21.51%.

**OBSTRUCTION.** Static Bloch buckling cannot establish dynamic dispersion without inertia. No new sharp bound or general toughness advantage follows from the sweep.

[Lean](lean/LatticeMetamaterials.lean) contains 14 theorems. [Fresh replay](lean/replay.txt) records their axiom sets. The [audit receipt](audit_receipt.json) records 22 of 22 controls rejected. See the [proofs](THEOREM_AND_LEAN_BLUEPRINT.md), [audit tables](AUDIT_FINDINGS.md) and [commands](README.md).
