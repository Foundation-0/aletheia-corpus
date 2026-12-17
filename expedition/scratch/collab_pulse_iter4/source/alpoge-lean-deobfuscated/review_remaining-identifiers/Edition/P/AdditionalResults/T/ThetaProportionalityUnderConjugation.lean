/- Reading edition
Derives proportionality of transformed distinguished functions on a subgroup from
compatible exponential pairings, lattice congruences, and proportionality of periodic
auxiliary functions.
-/

import P.AdditionalResults.T.ThetaCharacterProjection
import P.AdditionalResults.L.LiftSixAlgebraicCoordinatePairs
import P.AdditionalResults.C.ComputableFunctionAndPredicateRules
import P.AdditionalResults.A.AbelianVarietyPointsAndFinitePlaces

namespace Torsion5.ThetaConjugation

open Complex ComplexConjugate NumberField AbelianVarietyArithmetic Hypotheses Transcendence Transcendence.K
variable {σ σ' : RingAut ℂ} {τ τ' : ℂ} {κ N M M₀ L : ℕ} {F G W : ℂ → ℂ} {e : AlgNumbers →+* ℂ}

open PiIExponential ThetaProjection Matrix in
theorem exists_scalar_map_thetaChar_eq {n : Type} [Fintype n] [DecidableEq n] {Ω Ω' : Matrix n n ℂ} {m : ℕ} [NeZero m]
    {F F' : V n → ℂ} (h : CellAssignment Ω) (h' : CellAssignment Ω') (hm : Even m) (hF : IsHolomorphicAtIdentity Ω 1 F) (hF' : IsHolomorphicAtIdentity Ω' 1 F')
    (hn : F ≠ 0) (hl : ∀ l, translateWitt 1 ((m : ℝ) • localShiftPoint l) F = F) (hl' : ∀ l, translateWitt 1 ((m : ℝ) • localShiftPoint l) F' = F')
    (T : V n →ₗ[ℝ] V n) (Λ : AddSubgroup (V n)) {c : ℂ}
    (h₁ : ∀ l, ∃ l', T (localShiftPoint l) = localShiftPoint (l + (2 : ℤ) • l'))
    (h₂ : ∀ l l', T (localShiftPoint l) = (m : ℝ) • localShiftPoint l' → ∃ l'', localShiftPoint l = (m : ℝ) • localShiftPoint l'')
    (h₃ : ∀ a ∈ Λ, σ (F a) = c * F' (T a))
    (h₄ : ∀ a ∈ Λ, ∀ b ∈ Λ, σ (ex (sym a b)) = ex (sym (T a) (T b)))
    (h₅ : ∀ l, localShiftPoint l ∈ Λ) (h₆ : ∀ b : LayeredIndex n m, point2 b ∈ Λ) :
    ∃ d : ℂ, ∀ a ∈ Λ, σ (thetaChar Ω a) = d * thetaChar Ω' (T a) := by
  have k : (Fintype.card (LayeredIndex n m) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  obtain ⟨b, -, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    ((sum_projections_eq_card_smul (m := m) (F := F)).trans_ne (smul_ne_zero k hn))
  obtain ⟨c₀, hc⟩ := projection_eq_smul_translate_theta h hm hF hl b
  have c0 : c₀ ≠ 0 := by
    rintro rfl
    exact hb (by rw [hc, zero_smul])
  choose U hU using h₁
  obtain ⟨u, hu⟩ := equivariant b
  have hu' : (m : ℝ) • T (point2 b) = localShiftPoint (u + (2 : ℤ) • U u) := by rw [← map_smul, hu, hU]
  obtain ⟨c₁, hc'⟩ := exists_smul_translate_theta h' hm hF' hl' hu'
  choose r hr using fun c : LayeredIndex n m => reduce2 (m := m) (up c + (2 : ℤ) • U (up c))
  choose w hw using fun c => hr c 0
  simp only [show up (0 : LayeredIndex n m) = 0 from rfl, zero_add] at hw
  have inj : Function.Injective r := fun c c' e => by
    obtain ⟨l, hl⟩ := h₂ (up c + (-1 : ℤ) • up c') (w c + (-1 : ℤ) • w c') (by
      rw [latticePoint_add, latticePoint_zsmul, map_add, map_smul, hU, hU, hw, hw, e]
      simp only [latticePoint_add, latticePoint_zsmul]
      push_cast
      module)
    rw [← Int.cast_natCast, ← latticePoint_zsmul] at hl
    exact eq_of_up_eq_add_smul (l := l) (by rw [← lattice_embed_injective hl]; simp)
  have key : ∀ a ∈ Λ, σ c₀ * σ (thetaChar Ω a) = c * c₁ * thetaChar Ω' (T a) := fun a ha => by
    have y := sub_mem ha (h₆ b)
    have e := congrArg σ (congrFun hc (a - point2 b))
    have e' := congrFun hc' (T (a - point2 b))
    rw [ThetaProjection.Q, ← (Finite.injective_iff_bijective.1 inj).sum_comp
      fun c => ex (-2 * sym (T (point2 b)) (localShiftPoint (up c))) • S (up c) F'] at e'
    rw [Finset.sum_congr rfl fun c _ => (ThetaProjection.remaining_condition hm hl' hu' (up (r c)) (w c)).symm] at e'
    simp only [← hw] at e'
    simp only [P, S, translateWitt, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, sub_add_cancel, map_sum,
      map_mul, ← hU, ← map_add, ofReal_one, one_mul] at e e'
    rw [h₄ _ (h₆ b) _ y] at e
    refine mul_left_cancel₀ (ex_ne_zero (sym (T (point2 b)) (T (a - point2 b)))) ?_
    rw [mul_left_comm, ← e, mul_left_comm, mul_assoc, ← e', Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    have a1 := h₄ _ (neg_mem (add_mem (h₆ b) (h₆ b))) _ (h₅ (up l))
    rw [map_neg, map_add, sym_neg_left, sym_neg_left, sym_add_left, sym_add_left, ← two_mul,
      ← two_mul] at a1
    push_cast at a1
    rw [neg_mul, neg_mul, a1, h₄ _ (h₅ _) _ y, h₃ _ (add_mem y (h₅ _)), ex_intCast, map_zpow₀, map_neg,
      map_one, ← ex_intCast, ex_eq_of_sub_even (s := ((up l + (2 : ℤ) • U (up l)).1 ⬝ᵥ
        (up l + (2 : ℤ) • U (up l)).2 : ℤ)) (t := ((up l).1 ⬝ᵥ (up l).2 : ℤ))
        ((up l).1 ⬝ᵥ (U (up l)).2 + (U (up l)).1 ⬝ᵥ (up l).2 + 2 * ((U (up l)).1 ⬝ᵥ (U (up l)).2)) (by
      simp only [Prod.fst_add, Prod.snd_add, add_dotProduct, dotProduct_add, Prod.smul_fst,
        Prod.smul_snd, smul_dotProduct, dotProduct_smul, smul_eq_mul]
      push_cast
      ring)]
    ring
  exact ⟨(σ c₀)⁻¹ * (c * c₁), fun a ha => by
    rw [mul_assoc, ← key a ha, inv_mul_cancel_left₀ ((map_ne_zero σ).2 c0)]⟩

end Torsion5.ThetaConjugation
