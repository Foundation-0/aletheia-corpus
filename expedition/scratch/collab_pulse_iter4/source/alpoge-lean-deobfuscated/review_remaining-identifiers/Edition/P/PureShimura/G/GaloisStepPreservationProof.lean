/- Reading edition
Combines several structural input hypotheses to prove that Galois-compatible pairs of
points induce maps preserving the integral step structure of the admissible subspaces.
-/

import P.PureShimura.A.ArithmeticSourceHypotheses
import P.PureShimura.K.KillingOrthogonalComplementsAndProjections
import P.PureShimura.I.InverseGaloisMatchingProperties
import P.PureShimura.K.KillingProjectionsAndAnalyticLines

set_option autoImplicit false
noncomputable section
namespace PureShimura2.SourceHypotheses
open Matrix PureShimura2.L

theorem restrictedStabilizer (energyBounds : F.SubvarietyBasicProperties) (hMinimalLie : F.MinimalLieDomainProperties) (hAuxGen : LinearGroup.SelfCorrespondencePreservesLeafSpace) (hStabFixes : StabilizerFixesCentralizerModLevel) (S : Scheme2) : GaloisPreservesIntegerSteps S := by
  intro D σ y u U m a
  obtain ⟨u', w, -⟩ := (LinearGroup.inverse_matching_holds D (LinearGroup.correspondenceOfDatum (S.C D)) σ y y u m).1
  have o := compatible_of_admissible a
  obtain ⟨V, l, t, e⟩ := (hMinimalLie D U y).1 o
  have q : project2 V ⊓ D.pp y = project2 U ⊓ D.pp y := Submodule.eq_of_le_of_finrank_le (inf_le_inf_right _ (realSpan_le_realSpan_iff.2 l)) (by
    rw [finrank_inf_pp_eq_two_mul o, finrank_inf_pp_eq_two_mul t.1]; exact Nat.mul_le_mul_left 2 ((energyBounds D U y o).2.1 V t.1 e.ge).1)
  obtain ⟨H, h⟩ : ∃ H : RationalSubspace D.n, ∀ z, z ∈ H ↔ ad D.L ℝ y *ᵥ countable_algebraicClosure_rat z = 0 :=
    ⟨LinearMap.ker ((ad D.L ℝ y).mulVecLin.restrictScalars ℚ ∘ₗ (Algebra.linearMap ℚ ℝ).compLeft _), fun _ => Iff.rfl⟩
  have s : U = V ⊔ U ⊓ H := le_antisymm (fun z k => by
    obtain ⟨b, hbCond, hbSpec⟩ := exists_killing_orthogonal_projection V (fun _ a k => funext fun j => Rat.cast_eq_zero.1
      (congrFun (killing_nondegenerate_on_real_span t.1 _ (cast_mem_realSpan a) (killing_orthogonal_extends_to_real_span k)) j)) z
    have c := sub_mem k (l hbCond)
    exact Submodule.mem_sup.2 ⟨b, hbCond, z - b, ⟨c, (h _).2 (killing_nondegenerate_on_real_span t.1 _ (q.ge ⟨o.2.2 _ c, _, rfl⟩).1 fun x r => by
      rw [killing_ad_mulVec_left, killing_orthogonal_extends_to_real_span hbSpec _ (ad_mulVec_mem_of_generators t.1.2.2 x r), neg_zero])⟩, add_sub_cancel _ _⟩) (sup_le l inf_le_left)
  exact (congrArg₂ (IsModularlyIntertwined u) s s).mpr ((LinearGroup.k D u u' w _ _ (hAuxGen D _ σ y u V m t)).2.1 (U ⊓ H) (U ⊓ H)
    fun N p a k => ⟨a, k, fun i => hStabFixes D _ σ y u m a ((h _).1 k.2) N i p⟩).2

end PureShimura2.SourceHypotheses
