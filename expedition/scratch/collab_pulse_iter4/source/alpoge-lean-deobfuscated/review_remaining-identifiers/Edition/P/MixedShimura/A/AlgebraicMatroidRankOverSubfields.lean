/- Reading edition
Develops rank facts for the algebraic-independence matroid of ℂ over a subfield, including
closure as algebraicity, additivity under base extension, monotonicity and the rank of
coordinate ratios.
-/

import P.MixedShimura.T.ThetaUnlikelyIntersectionInputs

set_option autoImplicit false
noncomputable section
namespace MixedShimura2.FieldDegreeStatement
open Set

theorem isAlgebraic_sup_closure_iff_adjoin (K : Subfield ℂ) (S : Set ℂ) (t : ℂ) :
    IsAlgebraic ↥(K ⊔ Subfield.closure S) t ↔ IsAlgebraic (Algebra.adjoin K S) t := by
  have e : K ⊔ Subfield.closure S = (IntermediateField.adjoin K S).toSubfield := by
    rw [IntermediateField.adjoin_toSubfield, Subfield.closure_union,
      show range (algebraMap K ℂ) = K from Subtype.range_coe, Subfield.closure_eq]
  rw [e]
  exact IntermediateField.isAlgebraic_adjoin_iff

abbrev arithmetic_action_mul4 (K : Subfield ℂ) : Matroid ℂ := AlgebraicIndependent.matroid K ℂ

theorem mem_closure_iff_is_algebraic {K : Subfield ℂ} {S : Set ℂ} {t : ℂ} :
    t ∈ (arithmetic_action_mul4 K).closure S ↔ IsAlgebraic ↥(K ⊔ Subfield.closure S) t := by
  rw [isAlgebraic_sup_closure_iff_adjoin, AlgebraicIndependent.matroid_closure_eq]
  rfl

theorem is_algebraic_of_subfield_le2 {K L : Subfield ℂ} (h : K ≤ L) {t : ℂ} (ht : IsAlgebraic K t) : IsAlgebraic L t :=
  ht.ringHom_of_comp_eq (Subfield.inclusion h) (RingHom.id ℂ) (Subfield.inclusion h).injective rfl

theorem eRk_insert_of_mem_closure (M : Matroid ℂ) {T : Set ℂ} {e : ℂ} (h : e ∈ M.closure T) : M.eRk (insert e T) = M.eRk T := by
  rw [← M.eRk_closure_eq, Matroid.closure_insert_eq_of_mem_closure h, M.eRk_closure_eq]

theorem erank_union_eq_add_of_finite (K : Subfield ℂ) (S : Set ℂ) {T : Set ℂ} (hT : T.Finite) :
    (arithmetic_action_mul4 K).eRk (S ∪ T) = (arithmetic_action_mul4 K).eRk S + (arithmetic_action_mul4 (K ⊔ Subfield.closure S)).eRk T := by
  induction T, hT using Set.Finite.induction_on with
  | empty => simp
  | @insert e T _ _ ih =>
    have k : e ∈ (arithmetic_action_mul4 K).closure (S ∪ T) ↔ e ∈ (arithmetic_action_mul4 (K ⊔ Subfield.closure S)).closure T := by
      rw [mem_closure_iff_is_algebraic, mem_closure_iff_is_algebraic, Subfield.closure_union, sup_assoc]
    rw [union_insert]
    by_cases h : e ∈ (arithmetic_action_mul4 K).closure (S ∪ T)
    · rw [eRk_insert_of_mem_closure _ h, eRk_insert_of_mem_closure _ (k.1 h), ih]
    · rw [Matroid.eRk_insert_eq_add_one ⟨mem_univ e, h⟩, Matroid.eRk_insert_eq_add_one ⟨mem_univ e, fun c => h (k.2 c)⟩, ih,
        add_assoc]

theorem eRk_antitone_base {K L : Subfield ℂ} (hL : K ≤ L) {T : Set ℂ} (hT : T.Finite) : (arithmetic_action_mul4 L).eRk T ≤ (arithmetic_action_mul4 K).eRk T := by
  induction T, hT using Set.Finite.induction_on with
  | empty => simp
  | @insert e T _ _ ih =>
    by_cases h : e ∈ (arithmetic_action_mul4 K).closure T
    · rwa [eRk_insert_of_mem_closure _ h, eRk_insert_of_mem_closure _ (mem_closure_iff_is_algebraic.2 (is_algebraic_of_subfield_le2 (sup_le_sup_right hL _) (mem_closure_iff_is_algebraic.1 h)))]
    · rw [Matroid.eRk_insert_eq_add_one ⟨mem_univ e, h⟩]
      exact (Matroid.eRk_insert_le_add_one _ e T).trans (add_le_add ih le_rfl)

theorem rk_zero {K : Subfield ℂ} {T : Set ℂ} : (arithmetic_action_mul4 K).eRk T = 0 ↔ ∀ t ∈ T, IsAlgebraic K t := by
  rw [Matroid.eRk_eq_zero_iff (subset_univ T), ← Matroid.closure_empty]
  refine forall₂_congr fun t _ => ?_
  rw [mem_closure_iff_is_algebraic, Subfield.closure_empty, sup_bot_eq]

theorem le_eRk_range_iff_exists_indep {κ : Type} (K : Subfield ℂ) (z : κ → ℂ) (n : ℕ) :
    (n : ℕ∞) ≤ (arithmetic_action_mul4 K).eRk (range z) ↔ ∃ j : Fin n → κ, AlgebraicIndependent K fun i => z (j i) := by
  rw [Matroid.le_eRk_iff]
  constructor
  · rintro ⟨I, h1, h2, h3⟩
    obtain ⟨m, f, f1, rfl⟩ := (finite_of_encard_eq_coe h3).fin_param
    obtain rfl : m = n := by simpa [f1.encard_range] using h3
    choose j hj using fun i => h1 (mem_range_self i)
    exact ⟨j, by simpa only [hj] using (algebraicIndependent_subtype_range f1).1 h2⟩
  · rintro ⟨j, hj⟩
    exact ⟨_, range_comp_subset_range j z, hj.to_subtype_range, hj.injective.encard_range.trans (by simp)⟩

def coordinateRatios {κ : Type} (x : κ → ℂ) : Set ℂ := {t | ∃ c₀ c, t = x c / x c₀}

variable {κ : Type} [Fintype κ] (K : Subfield ℂ) {x : κ → ℂ}

theorem finite_coordinate_ratios (x : κ → ℂ) : (coordinateRatios x).Finite :=
  (finite_range fun p : κ × κ => x p.2 / x p.1).subset fun _ ⟨a, b, h⟩ => ⟨(a, b), h.symm⟩

omit [Fintype κ] in
theorem erank_ratios_eq_erank_normalized_range {c₀ : κ} (h : x c₀ ≠ 0) : (arithmetic_action_mul4 K).eRk (coordinateRatios x) = (arithmetic_action_mul4 K).eRk (range fun c => x c / x c₀) := by
  refine le_antisymm (((arithmetic_action_mul4 K).eRk_mono ?_).trans_eq ((arithmetic_action_mul4 K).eRk_closure_eq _))
    ((arithmetic_action_mul4 K).eRk_mono fun _ ⟨c, e⟩ => ⟨c₀, c, e.symm⟩)
  rintro _ ⟨a, b, rfl⟩
  have m : ∀ c, x c / x c₀ ∈ K ⊔ Subfield.closure (range fun c => x c / x c₀) :=
    fun c => (le_sup_right : _ ≤ K ⊔ _) (Subfield.subset_closure ⟨c, rfl⟩)
  rw [mem_closure_iff_is_algebraic, ← div_div_div_cancel_right₀ h]
  exact isAlgebraic_algebraMap (⟨_, div_mem (m b) (m a)⟩ : ↥(K ⊔ Subfield.closure (range fun c => x c / x c₀)))

theorem projective_rank_eq_erank_ratios (hx : x ≠ 0) : (growthRate K x : ℕ∞) = (arithmetic_action_mul4 K).eRk (coordinateRatios x) := by
  obtain ⟨c₀, h⟩ := Function.ne_iff.1 hx
  obtain ⟨N, hN⟩ := ENat.ne_top_iff_exists.1 (((arithmetic_action_mul4 K).eRk_le_encard _).trans_lt (finite_coordinate_ratios x).encard_lt_top).ne
  rw [← hN, Nat.cast_inj]
  refine IsGreatest.csSup_eq ⟨⟨c₀, (le_eRk_range_iff_exists_indep K (fun c => x c / x c₀) N).1 (hN.trans (erank_ratios_eq_erank_normalized_range K h)).le⟩, ?_⟩
  rintro n ⟨c, hj⟩
  exact Nat.cast_le.1 ((((le_eRk_range_iff_exists_indep K (fun a => x a / x c) n).2 hj).trans
    ((arithmetic_action_mul4 K).eRk_mono (show _ ⊆ coordinateRatios x from fun _ ⟨a, e⟩ => ⟨c, a, e.symm⟩))).trans_eq hN.symm)

theorem ratio_rank_descent : hLambdaR := by
  intro κ κ' _ _ K x y hx hy
  refine ⟨fun c₀ h n => ?_, Nat.cast_injective (R := ℕ∞) ?_, ?_, fun L hL => ?_⟩
  · rw [← le_eRk_range_iff_exists_indep K fun c => x c / x c₀, ← erank_ratios_eq_erank_normalized_range K h, ← projective_rank_eq_erank_ratios K hx, Nat.cast_le]
  · simp only [Nat.cast_add, projective_rank_eq_erank_ratios _ hx, projective_rank_eq_erank_ratios _ hy]
    exact (erank_union_eq_add_of_finite K _ (finite_coordinate_ratios y)).symm.trans (union_comm _ _ ▸ erank_union_eq_add_of_finite K _ (finite_coordinate_ratios x))
  · rw [← Nat.cast_eq_zero (R := ℕ∞), projective_rank_eq_erank_ratios _ hy, rk_zero]
    exact ⟨fun h _ ⟨a, b, e⟩ => e ▸ h a b, fun h a b => h _ ⟨a, b, rfl⟩⟩
  · have h1 : growthRate L x ≤ growthRate K x := Nat.cast_le.1 ((projective_rank_eq_erank_ratios L hx).trans_le ((eRk_antitone_base hL (finite_coordinate_ratios x)).trans_eq (projective_rank_eq_erank_ratios K hx).symm))
    refine ⟨h1, fun h => le_antisymm h1 (Nat.cast_le.1 ((projective_rank_eq_erank_ratios K hx).trans_le (le_trans ?_ (projective_rank_eq_erank_ratios L hx).ge)))⟩
    have e := erank_union_eq_add_of_finite K L (finite_coordinate_ratios x)
    rw [rk_zero.2 h, zero_add, Subfield.closure_eq, sup_eq_right.2 hL] at e
    exact ((arithmetic_action_mul4 K).eRk_mono subset_union_right).trans_eq e

end MixedShimura2.FieldDegreeStatement
