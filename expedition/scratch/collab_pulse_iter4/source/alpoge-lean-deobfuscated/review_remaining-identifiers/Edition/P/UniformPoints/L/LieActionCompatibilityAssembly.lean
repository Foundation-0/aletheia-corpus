/- Reading edition
Combines Lie slice and action compatibility with a base supplement, power estimates and
auxiliary uniform bounds to derive the required consequence.
-/

import P.UniformPoints.L.LieDomainReductionStatements
import P.UniformPoints.U.UniformTransferOfGrowth
import P.UniformPoints.C.ControlledRatioGenerators

set_option autoImplicit false
set_option linter.all false
namespace UniformPoints2.UniformTransfer.V
open IntermediateField Set Filter UniformBounds2 UniformBounds2.TowerTransitivityReduction DerivationHeights.Frame2.J EmbeddingTransfer2.FieldEmbeddingTransfer2
open DerivationHeights.ModPReduction (boundedStrip ValuationFamily IntegralChangeOfBasis)
open DerivationHeights.ModPReduction.Preliminaries12
open Coordinates4 (Qbar)

theorem of_lie_slices_and_uniform_bounds (hDualDerivations : UniformBounds2.DualDerivationsAndJacobianChange) (pow : UniformBounds2.GenericCompositumExists) (componentBoundsAssembly_holds : UniformBounds2.UltralimitVanishing) (derivation_space_properties_proof : UniformBounds2.DerivationSpaceProperties) (lie_slices_of_reduction_inputs : UniformPoints2.V.ReductionModPSections) : UniformPoints2.V.lieDomainOverQBar := by
  intro va Ω R τ κ _ _ _ _ _ _ _ _ _ _ t y D hDerivSpace tb hD hDerivProp gt
  have : Algebra.IsAlgebraic ℚ Qbar := AlgebraicClosure.isAlgebraic ℚ
  obtain ⟨W, hW⟩ := DerivationHeights.ModPReduction.definingMatrixHeightBound_holds (k := Qbar)
  have := charZero_of_algebra Qbar Ω
  have top := va (Fintype.card κ) Ω R (y ∘ (Fintype.equivFin κ).symm) (D ∘ (Fintype.equivFin κ).symm) hD.fg hDerivProp
    (hD.tb.comp_equiv _) (Matrix.ext fun a b => (hD.dual _ _).trans
      ((if_congr (Fintype.equivFin κ).symm.apply_eq_iff_eq rfl rfl).trans Matrix.one_apply.symm)) gt _ le_rfl
  have nm := sq_mul_two_pow_two_pow_le (Fintype.card κ)
  have hPowPos : 0 < 2 ^ 2 ^ (Fintype.card κ + 12) := Nat.two_pow_pos _
  generalize 2 ^ 2 ^ (Fintype.card κ + 12) = l at top nm hPowPos
  obtain ⟨g, z, hRegular, hz, hTendsto, hEvalPoly⟩ := controlledRatioField hD.fg hD.tb (inWidth D l) (eq_top_iff.2 (top.ge.trans (adjoin.mono _ _ _ (by
    rintro _ ⟨a, b, ha, hb, rfl⟩
    exact ⟨a, reg2 _ ha, b, reg2 _ hb, rfl⟩)))) fun sj => mem_weightedDerivationSpace_iff.2 fun O o => (not_forall_mem_of_surjective o.1 sj o.2).elim
  obtain ⟨s, s1, F, ⟨hF, hM⟩, hh⟩ := lie_slices_of_reduction_inputs Ω R τ κ t y D hDerivSpace tb hD hDerivProp gt W hW z l hPowPos g hRegular (isTranscendenceBasis_sum_elim tb hTendsto) hz
  obtain ⟨r, ψ, h, li, hψ, h0, h1, H⟩ := exists_linearIndependent_family_of_reduction_spans hDualDerivations pow componentBoundsAssembly_holds hDerivSpace tb hD hDerivProp hW (derivation_space_properties_proof Ω R hD.fg κ y D hD _).1 s1 hF hh hM
  refine ⟨_, Nat.succ_pos _, nm, r, ψ, form_homogeneous_quotient li hEvalPoly h0 (mul_one h ▸ h1 1 (Or.inl rfl)) fun i => h1 _ (Or.inr ⟨i, rfl⟩), hψ, ?_⟩
  rw [zero_add]
  exact H

end UniformPoints2.UniformTransfer.V
