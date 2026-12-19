# S1 executive summary

The saved audit covers 840 files in 17 New directories plus 65 Theorems files. The full report includes all 287 wrappers (Check.lean:15–1692) and five extra probes (:1698–1714).
The literal statements receive 69 PURE_MATHLIB_STRONG, 140 CUSTOM_DEF_FAITHFUL and 78 CUSTOM_DEF_RESTRICTED_OR_WEAK ratings. These are semantic judgments. The synthesis did not rerun the full build.
Witt vanishing feeds Vojta (`src/New/Vojta/Abc/WittVanishingOnLine.lean:1–2`). Zeta feeds Period (`src/New/Period/SplitPrimes/FrobeniusDensity.lean:10`).
Period imports early Shimura (`src/New/Period/AlgebraicPoint/Coordinates.lean:1–3`). Later Shimura imports Period (`src/New/Shimura/ZilberPink/Main.lean:3`).
`Theorems.riemannHypothesis`, `Theorems.generalizedRiemannHypothesis` and `Theorems.torsion_conjecture` use standard objects (Statements.lean:600,606,2581).
`Theorems.mordell_lang` requires finite generation (:2387). `Theorems.artin_holomorphy_riemannHypothesis` concerns L-functions (:667). Neither supplies the respective geometric torsion or primitive-root transfer.

## Five ranked targets

1. **Prove `finite_power_values` first.** Apply `Theorems.abc_many_terms` (Statements.lean:200–204) to primitive nondegenerate sums with moving exceptional primes. First prove a uniform gap below the reciprocal cutoff.
2. **Six rational distances.** `Uniform.exists_hypersurface_of_dominatesGeneralType` (`src/New/GeneralType/UniformBounds/Points.lean:71–81`) accepts bounded coordinate span. The double cover still needs a general-type certificate at every divisorial valuation.
3. **Sparse overlap.** `Theorems.erdos_szemeredi_three_sets` (Statements.lean:468) bounds the intersection by L times N^(1/(n+1)). The prior Lean pilot `sparse_overlap` passed with three standard axioms (s1_extracted_notes.txt:493).
4. **Affine polynomial hitting.** Reduce simultaneous equations to one recurrence via sums of squares and pullback. `Theorems.skolem_decidable` (Statements.lean:971) needs a computable list transformation.
5. **Split Thue–Mahler.** Apply `Theorems.abc_int` (Statements.lean:90–93) to determinant-scaled forms. Prove common gcd control before normalization. `Theorems.abc_numberField_explicit` (:136) offers a quantitative route.

Only the overlap pilot has a recorded Lean check among these five. The treatise gives proof sketches, failure tests and eight existing lemmas to export.
