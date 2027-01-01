# Four Lean proof candidates and the noncellular range

All Lean sources have status `uncompiled_source`. Static checks do not establish elaboration or kernel acceptance. No Lean process was used.

The modular edition and its original receipt remain unchanged. This extended edition adds single-file alternatives, a separate globular argument and two more verification programs. The extended receipt and this page describe the new scope.

## Which sources to use

| Source | Upstream declaration | Complete import list in the single-file edition |
|---|---|---|
| [Formula](SingleFile/FormulaHittingProof.lean#L3246) | FormulaHitting.lean 57-62 | Original two lines plus `import Mathlib` |
| [Projection](SingleFile/ProjectionVolumeProof.lean#L2936) | ProjectionVolume.lean 45-55 | Exact |
| [Ramsey](SingleFile/EuclideanRamseySphericalProof.lean#L179) | EuclideanRamseySpherical.lean 19-22 | Exact |
| [Globular](SingleFile/GrothendieckElementaryExpansionProof.lean#L12752) | GrothendieckElementaryExpansion.lean 465-472 | Exact |

All four single-file headers have the original theorem names, binders and conclusions. The first two imports of Formula are `Mathlib.Data.Matrix.Basic` and `Mathlib.Data.Rat.Defs`. They do not provide the formal power series, polynomial Wronskian and multiplicity machinery in this proof. Complete import equality for Formula is unresolved. The single-file sources contain the supporting declarations from `openai/math` in dependency order and preserve each original namespace boundary. See the [independent comparison](LEAN4_WAVE2_SINGLE_FILE_AUDIT.md).

The root project is the modular edition. The [formalization report](LEAN4_WAVE2_FORMALIZATION_REPORT.md) gives its proof arguments and exact imports. `SingleFile/` has its own project configuration for the four alternatives. Never load two editions or the challenge and its proof into one environment since they declare identical names. `lakefile-range.toml` is the additional project configuration for `Range.lean`. Each configuration pins the same toolchain and Mathlib revision. Build and fresh kernel verification are reserved for the serialized follow-up.

## What the additional globular argument proves

The actual public statement assumes a cellular input and asks for every homotopy degree. Its proof body remains unchanged. For arbitrary input models the modular and single-file roots supply split injectivity in every degree. The separate [range result](Range/Quotients.lean#L57) gives bijectivity **through n inclusive**. In particular it covers components when n is zero.

1. [Path.lean](Range/Path.lean#L54) uses the cylinder with cutoff n+1. Its endpoint maps coincide and are bijective below n. At n their joint image consists precisely of joined pairs. This follows from the stationary and critical cylinder nodes in `OAI/CategoryTheory/Globular/CylinderObjects.lean:70-77,198-205,278-284`.
2. [Transport.lean](Range/Transport.lean#L29) lifts a whole table of height at most n. Every attachment seam has lower dimension, so matching after the first endpoint forces equality of the lifted seams. Applying an operation gives joined output cells. [Shape.lean](Range/Shape.lean#L33) handles the geometric faces and the coverage of a table by its two parts.
3. [Closure.lean](Range/Closure.lean#L15) restricts the theory to operations preserving the predicate on tuples. A lift through the projection uses the cellular presentation of the **theory**, supplied by the coherator assumption. [Submodel.lean](Range/Submodel.lean#L13) forms the model of tuples satisfying this predicate. Factoring the two legs of the pushout through it shows that every tuple satisfies the predicate.
4. [Expansion.lean](Range/Expansion.lean#L39) applies this reasoning to two maps agreeing on the old model. The images of the attached cell have the same source. Reversing one edge and composing with the other joins their targets. Apply this to the cutoff unit and its composite with the retraction and inclusion. The cutoff unit is bijective in degrees n and n+1, so the join lifts to the original model.
5. [Quotients.lean](Range/Quotients.lean#L16) turns this into a based statement and characterizes the obstruction in any higher degree. A loop class must agree with the class of its image under the retraction followed by inclusion. The quotient index k denotes degree k+1, in accordance with the comparator at lines 413-459.

**Remaining gap.** The paper in `GROTHENDIECK_HODGE_MOTIVES_RAZOR.md:60-110` also claims degree n+1 for arbitrary input models. [Comparison.lean](Range/Comparison.lean#L17) states sufficient comparison data and proves the final pushout and loop argument assuming those data. A construction of that comparison model with its diagonal, joint lift and loop property is missing. The endpoint description in Path.lean at dimension n alone does not give a commuting square for every edge. The public cellular theorem uses none of the conditional results.

## Checks and limits

Run the checks from the extended archive root.

```sh
sha256sum -c SHA256SUMS_EXTENDED.txt
python3 -I -B verify_lean4_wave2_static.py
python3 -I -B verify_lean4_wave2_independent.py
python3 -I -B SingleFile/verify_single_file.py
python3 -I -B verify_lean4_range.py
```

The single-file checker reconstructs the four sources in memory from the frozen package. The range checker compares two scans, checks the acyclic import list and pins all nine added modules. It exercises 576 face dimension pairs, 2366 attachment seam cases, 624 finite split quotients, 16 higher loop controls and 14399 cyclic commuting squares with mutations. These are finite tests of implications. They do not construct the missing model. The [original sieve](RECURSIVE_WHY_PEEL_LEAN4_WAVE2.md) applies to the modular proof roots. For the additional argument the crucial false inference is that objectwise joining forces compatibility with every arrow. In a one-object group of order two, the identity and the map killing the nonidentity arrow agree on the sole object but the diagonal comparison fails on that arrow.

The original 119-file manifest covers the modular edition. The extended manifest covers it, the original manifest itself and every additional source, configuration, verifier and report in the extended archive. Attribution and license for the supporting formalizations are unchanged.
