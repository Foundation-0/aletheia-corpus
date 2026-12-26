/- Reading edition
Constructs a field element close to one at a chosen valuation and close to zero at every
other pairwise incomparable valuation.
-/

module
public import P.Arithmetic.N.NearPlaceCountViaApproximation

@[expose] public section

noncomputable section
namespace ArithmeticCore.HankelDeterminantsAndCurves

namespace IndependentApproximation2

variable {K : Type} [Field K]

theorem exists_valuation_lt_one_gt_one {A B : ValuationSubring K} (hAB : ¬ A ≤ B) (hBA : ¬ B ≤ A) :
    ∃ w : K, A.valuation w < 1 ∧ 1 < B.valuation w := by
  obtain ⟨p, hpA, hpNotB⟩ := Set.not_subset.1 hAB
  obtain ⟨q, hqB, hqNotA⟩ := Set.not_subset.1 hBA
  have hValPLeOneA : A.valuation p ≤ 1 := (A.valuation_le_one_iff p).2 hpA
  have hValPGtOneB : 1 < B.valuation p := lt_of_not_ge fun h => hpNotB ((B.valuation_le_one_iff p).1 h)
  have hValQGtOneA : 1 < A.valuation q := lt_of_not_ge fun h => hqNotA ((A.valuation_le_one_iff q).1 h)
  have hValQLeOneB : B.valuation q ≤ 1 := (B.valuation_le_one_iff q).2 hqB
  have hqNe : q ≠ 0 := by rintro rfl; exact hqNotA A.zero_mem
  refine ⟨p * q⁻¹, ?_, ?_⟩
  · rw [map_mul, map_inv₀]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' hValPLeOneA) (inv_lt_one_of_one_lt₀ hValQGtOneA)
  · rw [map_mul, map_inv₀]
    have hValQNe : B.valuation q ≠ 0 := (Valuation.ne_zero_iff _).2 hqNe
    exact lt_of_lt_of_le hValPGtOneB (le_mul_of_one_le_right' (one_le_inv₀ (zero_lt_iff.2 hValQNe) |>.2 hValQLeOneB))


theorem eq_of_valuation_le_one_powers {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀] {v : Valuation K Γ₀}
    {z w : K} (h : 1 < v z ∨ 1 < v w) {m n : ℕ} (hm : v (z + w ^ m) ≤ 1) (hn : v (z + w ^ n) ≤ 1) : m = n := by
  rcases le_or_gt (v w) 1 with hw | hw
  · have hz : 1 < v z := h.resolve_right (not_lt.2 hw)
    have hlt : v (w ^ m) < v z := by
      rw [map_pow]; exact lt_of_le_of_lt (pow_le_one₀ zero_le hw) hz
    rw [Valuation.map_add_eq_of_lt_left _ hlt] at hm
    exact absurd hm (not_le.2 hz)
  · have key : ∀ {a b : ℕ}, a < b → v (z + w ^ a) ≤ 1 → v (z + w ^ b) ≤ 1 → False := by
      intro a b hab ha hb
      have hlt : v (w ^ a) < v (w ^ b) := by
        rw [map_pow, map_pow]; exact pow_lt_pow_right₀ hw hab
      have h1 : v (w ^ b - w ^ a) = v w ^ b := by
        rw [Valuation.map_sub_eq_of_lt_left _ hlt, map_pow]
      have h2 : v (w ^ b - w ^ a) ≤ 1 := by
        have : w ^ b - w ^ a = (z + w ^ b) - (z + w ^ a) := by ring
        rw [this]; exact le_trans (Valuation.map_sub _ _ _) (max_le hb ha)
      rw [h1] at h2
      exact absurd h2 (not_le.2 (one_lt_pow₀ hw (by omega)))
    rcases lt_trichotomy m n with hmn | hmn | hmn
    · exact (key hmn hm hn).elim
    · exact hmn
    · exact (key hmn hn hm).elim

theorem exists_approx_element {r : ℕ} (O : Fin r → ValuationSubring K)
    (hO : ∀ i j, i ≠ j → ¬ O i ≤ O j) (i : Fin r) (s : Finset (Fin r)) :
    ∃ y : K, (O i).valuation y < 1 ∧ ∀ j ∈ s, j ≠ i → 1 < (O j).valuation y := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp, by simp⟩
  | insert k s hk ih =>
    obtain ⟨z, hzi, hz⟩ := ih
    by_cases hki : k = i
    · refine ⟨z, hzi, fun j hj hji => ?_⟩
      rcases Finset.mem_insert.1 hj with rfl | hj
      · exact absurd hki hji
      · exact hz j hj hji
    obtain ⟨w, hwi, hwk⟩ := exists_valuation_lt_one_gt_one (hO i k (Ne.symm hki)) (hO k i hki)
    have hsum : ∀ m : ℕ, (O i).valuation (z + w ^ (m + 1)) < 1 := fun m =>
      Valuation.map_add_lt _ hzi (by rw [map_pow]; exact pow_lt_one₀ zero_le hwi (by omega))
    by_contra hNonzero
    push Not at hNonzero
    have hExistsJ : ∀ m : Fin (r + 1), ∃ j : Fin r,
        j ∈ insert k s ∧ j ≠ i ∧ (O j).valuation (z + w ^ (m.val + 1)) ≤ 1 := fun m => by
      obtain ⟨j, hj, hji, hle⟩ := hNonzero _ (hsum m.val)
      exact ⟨j, hj, hji, hle⟩
    choose f hf using hExistsJ
    obtain ⟨a, b, hab, hfab⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
    have ha := hf a
    have hb := hf b
    rw [hfab] at ha
    have hValGtOne : 1 < (O (f b)).valuation z ∨ 1 < (O (f b)).valuation w := by
      rcases Finset.mem_insert.1 hb.1 with h | h
      · exact Or.inr (h ▸ hwk)
      · exact Or.inl (hz _ h hb.2.1)
    have := eq_of_valuation_le_one_powers hValGtOne ha.2.2 hb.2.2
    exact hab (Fin.ext (by omega))

end IndependentApproximation2

theorem incomparable_valuation_approximation : IndependentApproximation2 := by
  intro K _ r O hO i
  obtain ⟨y, hyi, hy⟩ := IndependentApproximation2.exists_approx_element O hO i Finset.univ
  have h1 : (O i).valuation (1 + y) = 1 := Valuation.map_one_add_of_lt _ hyi
  have hNonzero : 1 + y ≠ 0 := by
    intro h; rw [h, map_zero] at h1; exact zero_ne_one h1
  refine ⟨(1 + y)⁻¹, ?_, fun j hj => ?_⟩
  · have : (1 + y)⁻¹ - 1 = -y * (1 + y)⁻¹ := by field_simp; ring
    rw [this, map_mul, map_inv₀, h1, inv_one, mul_one, Valuation.map_neg]
    exact hyi
  · have hyJ := hy j (Finset.mem_univ j) hj
    have h2 : (O j).valuation (1 + y) = (O j).valuation y :=
      Valuation.map_add_eq_of_lt_right _ (by rw [map_one]; exact hyJ)
    rw [map_inv₀, h2]
    exact inv_lt_one_of_one_lt₀ hyJ


end ArithmeticCore.HankelDeterminantsAndCurves
