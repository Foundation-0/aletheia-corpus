/- Reading edition
Transfers Galois theta ratio and selection statements between namespace variants, and
combines torsion values, ground relation and zero weight witnesses to obtain the block
statement family.
-/

import P.SpecialPoints.B.BoundedAlgebraicArithmeticAndLargePrimes
import P.SpecialPoints.A.AuxiliaryRectangleAndGradedStatements
import P.SpecialPoints.U.UniformPeriodAndAuxiliaryPrimeBounds
import P.SpecialPoints.T.TorsionValueReductionStatements
import P.PureShimura.R.RationalIsogenyCongruenceLemmas
import P.SpecialPoints.I.IteratedScalesAndCoordinateBounds

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.M
open PureShimura2 PureShimura2.MatrixGroup PureShimura2.Lattice3 Matrix
variable {F : ℕ → ℕ} {S : Scheme2}
theorem galois_theta_ratio_of_variant (h : X.GaloisEquivThetaRatios F S) : GaloisEquivThetaRatios F S := by
  rintro D _ R rfl s k f σ x x' x'' u u'' α β fx
  obtain ⟨ζ, z, -, h⟩ := h D R k s f
  exact h σ x x' x'' u u'' α β (fx ζ (mem_boundedField z))
theorem variant_selection_of_base (g : MonotoneWithAckermannLowerBound F) (h : EffectiveConductorInertiaBound F S) : X.EffectiveConductorInertiaBound F S := fun D R s hSpec =>
  let ⟨c, l, h⟩ := h D R s hSpec; ⟨c, l, D.n, s.2.1.1.trans (g.le_apply_self R), h⟩
theorem block_statements_of_torsion_inputs (hProd5 : ThetaCoordinateBounds.BoundedContractingStabilizers (A 20)) (g : MonotoneWithAckermannLowerBound F) (isFormula_set_eq : BoundedSpecialPointAndAdmissibleData F) (hk : DomainModelTransitionAndLift F S) : BoundedDomainModelCondition (hxPolar F) S := fun D C M T o m R z => by
  have := g.selectCoordinateBlock z.sd.1
  obtain ⟨c, cm⟩ := (isFormula_set_eq D R z.sd).1
  obtain ⟨α, q, -, a, -, f, n⟩ := hProd5 D _ c (isBoundedDatum_mono2 z.sd) cm
  obtain ⟨γ, rfl⟩ := (o.inj.2 α).2 (isBoundedMeasurable2.exists_denomIso_of_equivariant a.1)
  obtain ⟨h1, h2⟩ := hk (F (F (F (F R)))) T D D o 1 M m z.inner_frame_apply_eq_matrix_sum.up
  obtain ⟨x, e, xs⟩ := h2 c cm.1 (coords_bounded_mono cm.2)
  rw [isBoundedMeasurable2.rational_action_one] at e
  subst e
  exact ⟨(isBoundedDatum_mono2 z.sd).2.1.1, z.hasBoundedModelData.up, x, γ, ⟨f, n⟩, xs.up, (h1 D 1 M m γ _ z.inner_frame_apply_eq_matrix_sum.up (matrix_bounded_mono q (K.aLeM g (n := 3) (by decide) _)) (by rw [Matrix.mul_one, Matrix.one_mul])).up⟩

end PureShimuraBounds2.M
