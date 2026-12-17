/- Reading edition
Shows finite unions of cut-out sets stay cut out with summed degree, and that irreducible
subvarieties with bounded relations are cut out by explicitly bounded theta equations.
-/

import P.SpecialSubvarieties.S.SubvarietyDegreeBoundStatement
import P.SpecialSubvarieties.E.EquationHeightBound
import P.AdditionalResults.S.SiegelActionSpecialSetCounting
import P.AdditionalResults.G.GroupSaturationOfClosedSystems

set_option autoImplicit false
noncomputable section
namespace GrowthBounds.X
open Siegel2 MvPolynomial Polynomial5
variable {g M : ℕ}

theorem biUnion2 {ι : Type} {δ : ℕ} (Z : ι → Set (CoordinateFamily g)) (h : ∀ i, IsCutOutByThetaEquations Set.univ M δ (Z i)) (s : Finset ι) :
    IsCutOutByThetaEquations Set.univ M (s.card * δ) (⋃ i ∈ s, Z i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨{1}, by rintro _ rfl; exact ⟨⟨0, zero_le, isHomogeneous_one _ _⟩, fun _ => trivial⟩, by simp⟩
  | insert a s ha ih =>
    obtain ⟨𝒢, a1, a2⟩ := ih
    obtain ⟨𝒢', hSubfamily, hFamilyEq⟩ := h a
    rw [Finset.set_biUnion_insert, Finset.card_insert_of_notMem ha, a2, hFamilyEq]
    refine ⟨{R | ∃ P ∈ 𝒢, ∃ Q ∈ 𝒢', R = P * Q}, ?_, Set.ext fun τ => ⟨?_, fun c => ?_⟩⟩
    · rintro _ ⟨P, hP, Q, hQ, rfl⟩
      obtain ⟨m, m1, hPowerP⟩ := (a1 P hP).1
      obtain ⟨n, n1, hPowerQ⟩ := (hSubfamily Q hQ).1
      exact ⟨⟨m + n, by rw [add_mul, one_mul]; exact add_le_add m1 n1, hPowerP.mul hPowerQ⟩, fun _ => trivial⟩
    · rintro (c | c) <;> refine ⟨c.1, ?_⟩ <;> rintro _ ⟨P, hP, Q, hQ, rfl⟩ <;> rw [map_mul]
      exacts [mul_eq_zero_of_right _ (c.2 Q hQ), mul_eq_zero_of_left (c.2 P hP) _]
    · refine or_iff_not_imp_left.2 fun d => ⟨c.1, fun P hP => by_contra fun e => d ⟨c.1, fun Q hQ => ?_⟩⟩
      exact (mul_eq_zero.1 ((map_mul _ P Q).symm.trans (c.2 _ ⟨P, hP, Q, hQ, rfl⟩))).resolve_left e

theorem cut_out_bound_of_bounded_relations (f : IsTrivialOn) {𝒯} (hl : GradingRep g M 𝒯) {Γ : Subgroup (SubFamily g)} (hΓ : ∀ γ : SubFamily g, CongruentMod M γ.1 1 → γ ∈ Γ) {ω R : ℕ}
    (hR : ScaleAtLeast65536 R) (hM : M ^ (2 * g) ≤ R) (hM' : M ≤ R) (hω : ω ≤ R) {W : Set (CoordinateFamily g)} (hW : Subvariety2 (forms2 Γ) W)
    (hd : HasBoundedThetaRelations Set.univ M (dim (forms2 Γ) W) ω W) : IsCutOutByThetaEquations Set.univ M (slotDegree 12 R) W := by
  classical
  have hno := (f.hFieldInput _ _ _ _ _ (f.bounded8 g M 𝒯 hl)).1
  obtain ⟨-, -, hidx, -, hTransform, hinv, -, -⟩ := f.hSecondAux2 g M 𝒯 hl
  have ia : FixedField.isActionOn (fun (γ : SubFamily g) τ => act2 γ.1 τ) Γ (siegelProof g) := fun τ hτ =>
    ⟨arithmetic_action_one3 f.hLTwo τ, fun γ _ => ⟨arithmeticAction_mem_of_terms f.hLTwo γ hτ, fun δ _ => arithmetic_action_mul3 f.hLTwo δ γ hτ⟩⟩
  have hActionProperty : FixedField.FiniteOrbitClosed2 (fun (γ : SubFamily g) τ => act2 γ.1 τ) Γ (siegelProof g) (F.coordForm (thetaConstantAtLevel M)) := fun W hW =>
    ⟨translates_finite f.hLTwo hidx hinv Γ hW, fun γ _ => hTransform γ W hW⟩
  obtain ⟨Y, hY, rfl⟩ := FixedField.exists_preimage_optimal (f.dimEq2 g M 𝒯 hl Γ hΓ) f.hNSucc hno ia hActionProperty hW
  have hs := FixedField.subset_of_closed3 hY.1
  have e : dim (forms2 Γ) _ = U.complexDimension2 M Y := FixedField.dim_saturation (f.dimEq2 g M 𝒯 hl Γ hΓ) f.hNSucc hno ia hActionProperty hY
  rw [e] at hd
  have c := U.EquationHeightBound.cut_out_of_bounded_relations f.hAdjointPairs f.hAnticommutators f.hFieldInput f.bounded8 hl hR hM hω hY fun c => by
    obtain ⟨n, P, p1, p2, hStep16, hAll9⟩ := hd c
    exact ⟨n, P, p1, p2, hStep16, fun τ h => hAll9 τ (FixedField.subset_saturation ia hs h)⟩
  have := Fintype.ofFinite (SubFamily g ⧸ diagonal_equalizer_stable g M)
  have st : ∀ s ∈ diagonal_equalizer_stable g M, ∀ τ ∈ Y, act2 s.1 τ ∈ Y := fun s h τ h' => (hinv Y hY.1).le ⟨s, h, τ, h', rfl⟩
  obtain ⟨𝒢, a1, a2⟩ := biUnion2 (fun q : SubFamily g ⧸ diagonal_equalizer_stable g M => act2 q.out.1 '' Y) (fun q => thetaCutOut_image f.hSecondAux2 f.hLTwo hl _ c)
    (Finset.univ.filter fun q => ∃ γ ∈ Γ, q = γ)
  refine ⟨𝒢, fun P h => ?_, Eq.trans (Set.ext fun τ => ?_) a2⟩
  · obtain ⟨⟨n, a, b⟩, d⟩ := a1 P h
    refine ⟨⟨n, a.trans (Le.mul (j := 11) (Le.of_le2 ((Finset.card_le_univ _).trans
      (Nat.card_eq_fintype_card.symm.trans_le (subgroup_index_le f.hSecondAux2 f.hLTwo hl))) ?_) (fun _ => le_rfl) hR), b⟩, d⟩
    exact Le.pow (j := 9) (Le.mul (j := 8) (.pairSub hM) (Le.mul (j := 7) .discriminant_estimates_le_bound (Le.pow (j := 5) (.pairSub hM') .discriminant_estimates_le_bound)))
      (.pairSub hM)
  · simp only [Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨γ, h, τ', h', rfl⟩
      obtain ⟨s, k⟩ := QuotientGroup.mk_out_eq_mul (diagonal_equalizer_stable g M) γ
      refine ⟨γ, ⟨γ, h, rfl⟩, _, st _ (inv_mem s.2) τ' h', ?_⟩
      rw [← arithmetic_action_mul3 f.hLTwo _ _ (hs h'), k, mul_inv_cancel_right]
    · rintro ⟨_, ⟨γ, h, rfl⟩, τ', h', rfl⟩
      obtain ⟨s, k⟩ := QuotientGroup.mk_out_eq_mul (diagonal_equalizer_stable g M) γ
      exact ⟨γ, h, _, st _ s.2 τ' h', by rw [k, arithmetic_action_mul3 f.hLTwo _ _ (hs h')]⟩

theorem subvariety_bound_from_combined (f : IsTrivialOn) (hg : unipotentGrowth) (h : CombinedExplicitBoundsForm) : SubvarietyDegreeBound :=
  fun g M h0 h1 Γ hΓ V hV δ D K hK hc W hW =>
  cut_out_bound_of_bounded_relations f (hg g M h0 h1).grading_rep hΓ (ω := SampleDomain g M δ 1 * D) (Nat.le_add_left _ _)
    (((Nat.le_add_left _ _).trans (Nat.le_add_right _ _)).trans (Nat.le_add_right _ _))
    ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _))
    (((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)).trans (Nat.le_add_right _ _)) hW.1
    fun c => by
      obtain ⟨n, P, p1, p2, hStep16, hAll9⟩ := (((h g M h0 h1 Γ hΓ V hV).2 δ D 1 K one_pos hK hc).2.2 W hW).1 c
      exact ⟨n, P, by rwa [Nat.cast_one, div_one, Real.rpow_one, ← Nat.cast_mul] at p1, p2, ⟨hStep16.1, fun _ => trivial⟩, hAll9⟩

end GrowthBounds.X
