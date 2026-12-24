/- Reading edition
Extracts an explicit witness bounded by an iterate of the ninety-nine fold composition
operator from a bounded existential block, and applies it to three finiteness branch
statements.
-/

import P.SpecialPoints.H.HeightBlocksVersusExplicitBounds
import P.PureShimura.N.NumericalDomainAndReductionBounds
import P.SpecialPoints.U.UniformPeriodAndAuxiliaryPrimeBounds

set_option autoImplicit false
namespace PureShimuraBounds2.WeightedTensor
variable {F : ℕ → ℕ} (g : MonotoneWithAckermannLowerBound F)
theorem exists_le_iterate_of_block {h i n R : ℕ} {P : ℕ → Prop} (x : @ExponentVector (degree_scaleCols_le g) _ ((Condition n).conj2 .top) (affineLineGrading h) Condition P) (l : n ≤ R) (e : 7 * h ≤ i) :
    ∃ c ≤ hxPolar^[i] F R, P c := (@ExponentVector.outputMatrix (degree_scaleCols_le g) _ _ R _ _ _ x ⟨l, trivial⟩).imp fun _ a => ⟨le_trans a.1 (iterate_le_ninety_nine_iter g e R), a.2⟩
theorem localCharts_of_scaled_bounds (h : @PureShimura2.SubdataAndModularForms.LocalChartExistence (degree_scaleCols_le g)) : X.RankStatement (hxPolar^[784] F) := fun n _ _ l => exists_le_iterate_of_block g (h n) l (by decide)
theorem numerical_bounds_of_domain_bounds (h : @PureShimura2.SubdataAndModularForms.NumericalDomainBounds (degree_scaleCols_le g)) : X.NumericalBounds (hxPolar^[784] F) := fun n _ _ l => exists_le_iterate_of_block g (h n) l (by decide)
theorem coordinateTail (h : @PureShimura2.SubdataAndModularForms.SeparatedKernelSumBound (degree_scaleCols_le g)) : X.uniformAuxiliaryChartBounds (hxPolar^[784] F) := fun n _ _ l => exists_le_iterate_of_block g (h n) l (by decide)
end PureShimuraBounds2.WeightedTensor
