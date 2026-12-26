/- Reading edition
Shows that when the leading coordinates of a lifted point are algebraically dependent over
ℚ, the specialised coordinates are exceptional with size controlled by the tenth iterate
of a growth function.
-/

module
public import P.Arithmetic.F.FieldForwardStepCriteria

@[expose] public section

noncomputable section
namespace ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.Field.ForwardStep
open MvPolynomial ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.V.Vojta.Field
open Fintype (card)

namespace AlgebraicDependenceStep

theorem iterate_growth_mono2 {G : ℕ → ℕ} (hG : Good G) {i j : ℕ} (hij : i ≤ j) (b : ℕ) :
    G^[i] b ≤ G^[j] b := by
  have hIdLe : id ≤ G := fun b =>
    calc b ≤ b + 2 := Nat.le_add_right b 2
      _ ≤ (b + 2) ^ (b + 2) := Nat.le_self_pow (by omega) _
      _ ≤ G b := hG.2 b
  exact Function.monotone_iterate_of_id_le hIdLe hij b

theorem bounded_mono123 {σ : Type} {e e' : ℕ} {P : MvPolynomial σ ℤ} (h : e ≤ e') (hP : Bounded2 e P) :
    Bounded2 e' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

end AlgebraicDependenceStep

open AlgebraicDependenceStep in
theorem exceptional_of_algebraic_dependence : ExceptionalOfDependentLift := by
  intro G hG hAddLaws g σ ν F _ _ _ _ _ S X c' x' c x hS hSCond hDepthPos
  let E : IndependentParameterField := ⟨X.K, S.U ⊕ S.T, S.restrictedCoordinates c' (x' ∘ .inl), hS.indep⟩
  have hGraded : E.StructuralData (G g) (x' ∘ .inl) := by
    refine ⟨?_, ?_, fun l => hS.size.2.1 (.inl l)⟩
    · have := hS.card_le
      change card (S.U ⊕ S.T) ≤ G g
      omega
    · have h1 : card σ ≤ card (σ ⊕ ν) := by rw [Fintype.card_sum]; omega
      have := hS.card_le
      omega
  obtain ⟨H, hHNonneg, hErrorBound, hEstimate⟩ := hAddLaws.2.2.1 E (G g) σ (x' ∘ .inl) hGraded hDepthPos
  refine ⟨H, hHNonneg, bounded_mono123 (iterate_growth_mono2 hG (by norm_num : 2 ≤ 10) g) hErrorBound, ?_⟩
  have h' : aeval (Sum.elim c' x') (rename (Sum.inr ∘ Sum.inl : σ → S.γ ⊕ (σ ⊕ ν)) H) = 0 := by
    rw [aeval_rename]
    exact hEstimate
  have := hSCond _ h'
  rw [aeval_rename] at this
  exact this

end ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.Field.ForwardStep
