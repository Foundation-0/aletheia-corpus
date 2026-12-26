/- Reading edition
Shows a vector of a nondegenerate subspace orthogonal to it under the invariant form
vanishes, and proves that positive power values commute with cell projections for every
scheme.
-/

import P.PureShimura.Z.ZilberPinkReductionStatementsPart2
import P.PureShimura.K.KillingOrthogonalComplementsAndProjections
import P.PureShimura.I.InverseGaloisMatchingProperties
import P.PureShimura.K.KillingProjectionsAndAnalyticLines

set_option autoImplicit false
noncomputable section
namespace PureShimura2.H.CellCommutation
open Matrix PureShimura2.L

theorem eq_zero_of_form_orthogonal {D : Datum2} {U : RationalSubspace D.n} {y : Vec2 D.n ℝ} (h : D.TorsionMatrixCompatibility U y) :
    ∀ w ∈ U, (∀ x ∈ U, w ⬝ᵥ killingMatrix2 D.L ℚ *ᵥ x = 0) → w = 0 := fun _ a k => funext fun j => Rat.cast_eq_zero.1
  (congrFun (killing_nondegenerate_on_real_span h _ (cast_mem_realSpan a) (killing_orthogonal_extends_to_real_span k)) j)

theorem isActiveSlot : CellCommutationForAllSchemes := by
  intro _ powAct hAux S D σ y u U N v m a p
  obtain ⟨u', w, -⟩ := (LinearGroup.inverse_matching_holds D (LinearGroup.correspondenceOfDatum (S.C D)) σ y y u m).1
  have M := admissible_minimal_subspace a.1.1
  have l : D.partner y ≤ U := sInf_le ⟨a.1.2.1, a.1.2.2⟩
  have e : U = D.partner y ⊔ U ⊓ D.lieCenter (D.partner y) := le_antisymm (fun z h => by
    obtain ⟨b, hbMem, hbEq⟩ := exists_killing_orthogonal_projection _ (eq_zero_of_form_orthogonal (compatible_of_admissible M)) z
    have c := sub_mem h (l hbMem)
    exact Submodule.mem_sup.2 ⟨b, hbMem, z - b, ⟨c, mem_centralizer_iff2.2 fun x k => eq_zero_of_form_orthogonal (compatible_of_admissible M) _ (a.2 x (l k) _ c) fun t r => by
      rw [killing_ad_mulVec_left, hbEq _ (M.2.1 x k t r), neg_zero]⟩, add_sub_cancel _ _⟩) (sup_le l inf_le_left)
  obtain ⟨v', p', r⟩ := ((LinearGroup.k D u u' w U U ((congrArg₂ (IsModularlyIntertwined u) e e).mpr ((LinearGroup.k D u u' w _ _
    (powAct S D σ y y u m).2.1).2.1 (U ⊓ D.lieCenter (D.partner y)) (U ⊓ D.lieCenter (D.partner y)) fun N q a h => ⟨a, h, fun i => hAux D _ σ y u m a
      (mem_realSpan_centralizer_iff.1 (cast_mem_realSpan h.2) y M.2.2) N i q⟩).2)).2.2.2.2 le_rfl).2 N v N p ⟨p.1, fun a => ⟨_, p.2 a⟩⟩
  rwa [show v' = v from ext_iff_mulVec.2 fun z => LinearGroup.intCastVec_injective (sub_eq_zero.1 (eq_zero_of_form_orthogonal (compatible_of_admissible a.1) _
    (sub_mem (p'.2 z).1 (p.2 z).1) fun x k => by
      rw [← sub_sub_sub_cancel_left _ _ ((N : ℚ) • matrixCentralizer z), sub_dotProduct, (p.2 z).2 x k, (p'.2 z).2 x k, sub_zero]))] at r

end PureShimura2.H.CellCommutation
