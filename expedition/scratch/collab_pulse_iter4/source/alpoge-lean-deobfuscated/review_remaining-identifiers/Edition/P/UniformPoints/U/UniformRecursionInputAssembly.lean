/- Reading edition
Iterates the bounds starting at one, multiplying the current bound by the factor for each successive level.
Base change of the graded spaces and derivations lets the uniform estimate use the resulting recursion.
-/

import P.UniformPoints.U.UniformFieldBoundStatements
import P.UniformPoints.G.GeneralTypeLogConditionTransfer
import P.UniformPoints.C.ComputableBoundInputCombination
import P.UniformPoints.A.AckermannBoundsForMultiplicativeRecursion
set_option autoImplicit false

noncomputable section
namespace UniformPoints2.AckermannRecursionBounds.W
open IntermediateField GT Set UniformBounds2 UniformBounds2.BoundedRepresentationTransfer
open Coordinates4 (Qbar)

theorem top (hDualDerivations : UniformBounds2.DualDerivationsAndJacobianChange) (sub : UniformBounds2.GeneralTypeStableUnderBaseChange) (down2 : UniformBounds2.GeneralTypeDescends) (hBaseChange : UniformBounds2.BaseChangeProperties2) (hDerivationBaseChange : UniformBounds2.DerivationSpaceBaseChange) (derivation_space_properties_proof : UniformBounds2.DerivationSpaceProperties) (form_homogeneous_quotient : UniformBounds2.CubicResidualsSpan) : UniformPoints2.W.uniformFromCore := by
  rintro ⟨f, fb, hf⟩
  obtain ⟨M, M0, hMSucc⟩ : ∃ M : ℕ → ℕ, M 0 = 1 ∧ ∀ n, M (n + 1) = f n (M n) * M n :=
    ⟨fun n => Nat.rec 1 (fun n p => f n p * p) n, rfl, fun _ => rfl⟩
  have up : ∀ d m j, 0 < j → UniformPoints2.GeneralTypeLogT d m → UniformPoints2.GeneralTypeLogT d (j * m) := fun d m j hJPos h k K _ _ _ _ _ fg interp t gt => by
    have l := h k K fg interp t gt
    obtain ⟨σ, _, _, z, D, hChart, -⟩ := id l
    exact ((derivation_space_properties_proof k K hChart.fg σ z D hChart m).2.2.2.2.1 l).1 j hJPos
  have hM : ∀ n, 0 < M n ∧ ∀ d < n, UniformPoints2.GeneralTypeLogT d (M n) := fun n => by
    induction n with
    | zero => exact ⟨M0 ▸ one_pos, fun d o => absurd o d.not_lt_zero⟩
    | succ n ih =>
      obtain ⟨hStep, h⟩ := hf n _ ih.1 ih.2
      rw [hMSucc]
      refine ⟨Nat.mul_pos hStep ih.1, fun d o => ?_⟩
      rcases (Nat.lt_succ_iff.1 o).lt_or_eq with o | rfl
      · exact up d _ _ hStep (ih.2 d o)
      · rw [mul_comm]
        exact up d _ _ ih.1 h
  intro n m hm k K _ _ _ _ z D interp gt tb du
  have t : Algebra.trdeg k K = n := tb.cardinalMk_eq_trdeg.symm.trans (Cardinal.mk_fin n)
  have lv : HasNonzeroTaggedElement k K (M (n + 1)) := by
    obtain ⟨F, _, _, ⟨_⟩⟩ : ∃ (F : Type) (_ : Field F) (_ : Algebra k F), Nonempty (Algebra Qbar F) := by
      have : Algebra.IsAlgebraic ℚ Qbar := AlgebraicClosure.isAlgebraic ℚ
      exact ⟨AlgebraicClosure k, inferInstance, inferInstance,
        ⟨(IsAlgClosed.lift : Qbar →ₐ[ℚ] AlgebraicClosure k).toRingHom.toAlgebra⟩⟩
    have := charZero_of_algebra k F
    obtain ⟨L, _, _, _, _, j, fr⟩ := hBaseChange.2 k K gt.1 F
    exact UniformPoints2.BoundedFieldRepresentations.log_condition_descent hDualDerivations hDerivationBaseChange derivation_space_properties_proof j gt.1 interp fr (UniformPoints2.UniformBoundReduction.log_condition_of_dimension_bound hDualDerivations down2 hDerivationBaseChange derivation_space_properties_proof ((hM (n + 1)).2 n n.lt_succ_self) (hBaseChange.1 k F L K j gt.1 interp fr).1
      (fr.2.trans t) (sub k F L K j gt (CommonExtensionBounds.fg_top_of_generating_embedding j fr.1 gt.1) (CommonExtensionBounds.isAlgebraic_of_eq_top2 _ fr.1)))
  have g := UniformPoints2.BoundedFieldRepresentations.bounded_field_representations hDualDerivations hBaseChange hDerivationBaseChange derivation_space_properties_proof form_homogeneous_quotient k K gt.1 (Fin n) z D ⟨gt.1, tb, fun a b => (congrFun (congrFun du a) b).trans Matrix.one_apply⟩ interp
    (M (n + 1)) (hM (n + 1)).1 lv m (by rw [Fintype.card_fin]; exact (rowSchedule fb M0 hMSucc n).trans hm)
  refine top_unique ((Eq.ge g).trans (adjoin.mono _ _ _ ?_))
  rintro _ ⟨x, p, y, q, rfl⟩
  exact ⟨x, y, UniformPoints2.BoundedFieldRepresentations.regular_of_tagged_index_one (UniformBounds2.mem_weightedDerivationSpace_iff.1 p), UniformPoints2.BoundedFieldRepresentations.regular_of_tagged_index_one (UniformBounds2.mem_weightedDerivationSpace_iff.1 q), rfl⟩
end UniformPoints2.AckermannRecursionBounds.W
