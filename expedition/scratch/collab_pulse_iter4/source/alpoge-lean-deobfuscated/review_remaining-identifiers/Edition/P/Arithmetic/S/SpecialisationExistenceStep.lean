/- Reading edition
Proves that a lifted point together with a finite set of field elements admits a
specialisation whose valuation ring contains them and maps constants and coordinates to
the given values.
-/

module
public import P.Arithmetic.F.FieldForwardStepCriteria

@[expose] public section

noncomputable section
namespace ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.Field.ForwardStep
open MvPolynomial ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.V.Vojta.Field

namespace SpecialisationExistence

theorem self_le_growth {G : ℕ → ℕ} (hG : Good G) (b : ℕ) : b ≤ G b := by
  have h : b + 2 ≤ (b + 2) ^ (b + 2) := Nat.le_self_pow (by omega) _
  have := hG.2 b
  omega

theorem iterate_growth_mono4 {G : ℕ → ℕ} (hG : Good G) {i j : ℕ} (hij : i ≤ j) (b : ℕ) : G^[i] b ≤ G^[j] b := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [add_comm, Function.iterate_add_apply]
  exact Function.id_le_iterate_of_id_le (fun a => self_le_growth hG a) k _

theorem bounded_mono125 {a b : ℕ} (hab : a ≤ b) {ι : Type} {P : MvPolynomial ι ℤ} (h : Bounded2 a P) : Bounded2 b P :=
  ⟨h.1.trans hab, h.2.trans (Nat.pow_le_pow_right (by norm_num) hab)⟩

theorem exceptional_mono {a b : ℕ} (hab : a ≤ b) {ι R : Type} [CommRing R] {t : ι → R} (h : Exceptional2 a t) :
    Exceptional2 b t := by
  obtain ⟨H, hH, hb, he⟩ := h
  exact ⟨H, hH, bounded_mono125 hab hb, he⟩

end SpecialisationExistence

open SpecialisationExistence in
theorem exists_specialisation_of_finset : ExceptionalOrSpecializationPoint := by
  intro G hG hEstimates hAuxPolynomial2 g σ ν _ _ _ _ S X c' x' 𝒢 hS hFewOpt F _ c x hspec
  let E : IndependentParameterField := { K := X.K, τ := S.U ⊕ S.T, y := S.restrictedCoordinates c' (x' ∘ .inl), indep := hS.indep }
  have hGLeIter : G g ≤ G^[30] g := iterate_growth_mono4 hG (i := 1) (by norm_num) g
  have hcard := hS.card_le
  have hGraded : E.StructuralData (G^[30] g) (Sum.elim c' x') := by
    refine ⟨?_, ?_, ?_⟩
    · change Fintype.card (S.U ⊕ S.T) ≤ _
      omega
    · rw [Fintype.card_sum]
      omega
    · rintro (j | l)
      · exact exceptional_mono hGLeIter (hS.size.1 j)
      · exact exceptional_mono hGLeIter (hS.size.2.1 l)
  obtain ⟨h, hb, hPairingNe, hExtend⟩ := hAuxPolynomial2 E (G^[30] g) _ (Sum.elim c' x') 𝒢 hGraded hS.top hFewOpt
  by_cases hz : aeval (Sum.elim c x) h = 0
  · left
    let T : S.U ⊕ S.T → S.γ ⊕ (σ ⊕ ν) := Sum.elim (fun j => .inl j.1) fun i => .inr (.inl i.1)
    have hT : Sum.elim c' x' ∘ T = E.y := by
      funext k
      rcases k with j | i <;> rfl
    have halg : ∀ l, AlgOfSize2 (G (G^[30] g)) E.y (Sum.elim c' x' l) := fun l =>
      exceptional_mono (self_le_growth hG _) (hGraded.2.2 l)
    obtain ⟨H, hHNonneg, hErrorBound, hHSpec14⟩ :=
      hEstimates.2.2.2.2.2.2.2.2.1 E (G (G^[30] g)) _ (Sum.elim c' x') T h hT halg hb hPairingNe
    have h32 : G (G (G^[30] g)) ≤ G^[60] g := by
      have e : G (G (G^[30] g)) = G^[2 + 30] g := by rw [Function.iterate_add_apply]; rfl
      rw [e]
      exact iterate_growth_mono4 hG (by norm_num) g
    refine ⟨H, hHNonneg, bounded_mono125 h32 hErrorBound, ?_⟩
    have hSpecApp := hHSpec14 F (Sum.elim c x) hspec hz
    convert hSpecApp using 3
    funext k
    rcases k with j | i <;> rfl
  · right
    obtain ⟨z, hzMem, hzw⟩ := hExtend F (Sum.elim c x) hspec hz
    exact ⟨z, hzMem, fun j => hzw (.inl j), fun l => hzw (.inr l)⟩

end ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.Field.ForwardStep
