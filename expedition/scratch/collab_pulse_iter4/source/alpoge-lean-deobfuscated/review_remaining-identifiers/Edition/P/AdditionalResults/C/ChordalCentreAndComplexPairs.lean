/- Reading edition
Finds normalizing centres so no chordal ball holds over half a set, and proves any large
finite complex set has a point pair separating r near and r far points.
-/

import P.AdditionalResults.T.TorsionProofIngredientAssembly

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace TwoEmbeddingInterpolation.Resultant3
open Polynomial NumberField Finset Module Height
open Polynomial.Bivariate (swap)
open scoped Classical

private theorem exists_balanced_affine_normalization (dyadic_theta_dependence_of_components : hErrorNonneg2) {K L : Type} [Field K] [Field L] [NumberField L] (s : K →+* L) (w : FinitePlace L)
    (A : Finset K) (hA : 2 ≤ A.card) : ∃ a e : K, e ≠ 0 ∧ ∀ c : L,
      2 * (A.filter fun x => projectiveDistance w ![(s x - s a) / s e, 1] ![c, 1] < 1).card ≤ A.card := by
  let D : K × K → Finset K := fun q => A.filter fun x => w (s x - s q.1) ≤ w (s q.2 - s q.1)
  have exists_valuation_ratio_ge_one : ∀ B ⊆ A, A.card < 2 * B.card → ∀ a ∈ B, ∃ a' ∈ B,
      (a, a') ∈ A.offDiag.filter fun q => A.card < 2 * (D q).card := by
    intro B hB hc a ha
    obtain ⟨a', ha', hmax⟩ := exists_max_image (B.erase a) (fun x => w (s x - s a))
      (card_pos.1 (by rw [card_erase_of_mem ha]; omega))
    refine ⟨a', mem_of_mem_erase ha', mem_filter.2 ⟨mem_offDiag.2 ⟨hB ha, hB (mem_of_mem_erase ha'),
      (ne_of_mem_erase ha').symm⟩, hc.trans_le (Nat.mul_le_mul_left _ (card_le_card fun x hx => ?_))⟩⟩
    refine mem_filter.2 ⟨hB hx, ?_⟩
    by_cases h : x = a
    · simp [h]
    · exact hmax x (mem_erase.2 ⟨h, hx⟩)
  obtain ⟨a₀, ha₀⟩ := card_pos.1 (show 0 < A.card by omega)
  obtain ⟨a₁, -, h₁⟩ := exists_valuation_ratio_ge_one A Subset.rfl (by omega) a₀ ha₀
  obtain ⟨q, hq, hMin2⟩ := exists_min_image _ (fun q : K × K => w (s q.2 - s q.1)) ⟨_, h₁⟩
  obtain ⟨hq₁, hq₂⟩ := mem_filter.1 hq
  have hNonzero : q.2 - q.1 ≠ 0 := sub_ne_zero.2 (mem_offDiag.1 hq₁).2.2.symm
  have wr : 0 < w (s q.2 - s q.1) := FinitePlace.pos_iff.2 (by rw [← map_sub]; exact (_root_.map_ne_zero s).2 hNonzero)
  refine ⟨q.1, q.2 - q.1, hNonzero, fun c => ?_⟩
  by_contra hc
  set B := A.filter fun x => projectiveDistance w ![(s x - s q.1) / s (q.2 - q.1), 1] ![c, 1] < 1 with hB
  obtain ⟨x, hx⟩ : (B ∩ D q).Nonempty := by
    have a := card_union_add_card_inter B (D q)
    have b : (B ∪ D q).card ≤ A.card := card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
    exact card_pos.1 (by omega)
  obtain ⟨hxB, hxD⟩ := mem_inter.1 hx
  obtain ⟨x', hx', h'⟩ := exists_valuation_ratio_ge_one B (filter_subset _ _) (by omega) x hxB
  have k := hMin2 _ h'
  have t := (dyadic_theta_dependence_of_components L w ((s x - s q.1) / s (q.2 - q.1)) c ((s x' - s q.1) / s (q.2 - q.1))).2.2.2.1
  rw [(dyadic_theta_dependence_of_components L w c _ 0).2.2.1] at t
  have t' := t.trans_lt (max_lt (mem_filter.1 hxB).2 (mem_filter.1 hx').2)
  rw [map_sub, (dyadic_theta_dependence_of_components L w _ _ 0).2.2.2.2 (by rw [map_div₀, div_le_one wr]; exact (mem_filter.1 hxD).2), ← sub_div,
    map_div₀, div_lt_one wr, show s x - s q.1 - (s x' - s q.1) = -(s x' - s x) by ring, map_neg_eq_map] at t'
  exact absurd t' (not_lt.2 k)

theorem exists_balanced_subset : hErrorNonneg2 → ExistsBalancedSubset := by
  intro dyadic_theta_dependence_of_components K L _ _ _ _ S
  obtain ⟨A, hA, hc⟩ := exists_subset_card_eq S.hX
  choose a e he h using fun w => exists_balanced_affine_normalization dyadic_theta_dependence_of_components S.s w A (by have := S.P.m_ge_three; omega)
  exact ⟨⟨a, e, he⟩, A, hA, hc, fun w _ c => h w c⟩

theorem exists_balanced_complex_pair : ExistsBalancedComplexPair := by
  intro r T hr hT
  let D : ℂ × ℂ → Finset ℂ := fun q => T.filter fun x => ‖x - q.1‖ ≤ ‖q.2 - q.1‖
  have exists_valuation_ratio_ge_one : ∀ B ⊆ T, r ≤ B.card → ∃ a ∈ B, ∃ a' ∈ B, (a, a') ∈ T.offDiag.filter fun q => r ≤ (D q).card := by
    intro B hB hc
    obtain ⟨a, ha⟩ := card_pos.1 (show 0 < B.card by omega)
    obtain ⟨a', ha', hmax⟩ := exists_max_image (B.erase a) (fun x => ‖x - a‖)
      (card_pos.1 (by rw [card_erase_of_mem ha]; omega))
    refine ⟨a, ha, a', mem_of_mem_erase ha', mem_filter.2 ⟨mem_offDiag.2 ⟨hB ha, hB (mem_of_mem_erase ha'),
      (ne_of_mem_erase ha').symm⟩, hc.trans (card_le_card fun x hx => ?_)⟩⟩
    refine mem_filter.2 ⟨hB hx, ?_⟩
    by_cases h : x = a
    · simp [h]
    · exact hmax x (mem_erase.2 ⟨h, hx⟩)
  obtain ⟨a₀, -, a₁, -, h₁⟩ := exists_valuation_ratio_ge_one T Subset.rfl (by omega)
  obtain ⟨⟨a, a'⟩, hq, hMin2⟩ := exists_min_image _ (fun q : ℂ × ℂ => ‖q.2 - q.1‖) ⟨_, h₁⟩
  obtain ⟨hq₁, hq₂⟩ := mem_filter.1 hq
  obtain ⟨ha, ha', hNonzero⟩ := mem_offDiag.1 hq₁
  refine ⟨a, ha, a', ha', hNonzero, hq₂, ?_⟩
  have hNormPos : 0 < ‖a' - a‖ := norm_pos_iff.2 (sub_ne_zero.2 hNonzero.symm)
  set ρ := ‖a' - a‖ with hρ
  have sp := card_filter_add_card_filter_not (s := T) fun x => 2 * ρ ≤ ‖x - a‖
  have hFloorMem : ∀ t : ℝ, |t| < 2 * ρ → ⌊2 * t / ρ⌋ ∈ Ico (-4 : ℤ) 4 := fun t ht => by
    obtain ⟨h₁, h₂⟩ := abs_lt.1 ht
    refine mem_Ico.2 ⟨Int.le_floor.2 ?_, Int.floor_lt.2 ?_⟩
    · push_cast; rw [le_div_iff₀ hNormPos]; linarith
    · push_cast; rw [div_lt_iff₀ hNormPos]; linarith
  have cls : ∀ t t' : ℝ, ⌊2 * t / ρ⌋ = ⌊2 * t' / ρ⌋ → |t - t'| < ρ / 2 := fun t t' h => by
    have := Int.abs_sub_lt_one_of_floor_eq_floor h
    rw [← sub_div, ← mul_sub, abs_div, abs_mul, abs_of_pos hNormPos, abs_two, div_lt_one hNormPos] at this
    linarith
  have inside := card_le_mul_card_image_of_maps_to (s := T.filter fun x => ¬ 2 * ρ ≤ ‖x - a‖)
    (f := fun x => (⌊2 * (x - a).re / ρ⌋, ⌊2 * (x - a).im / ρ⌋)) (t := Ico (-4 : ℤ) 4 ×ˢ Ico (-4 : ℤ) 4)
    (fun x hx => by
      have := not_le.1 (mem_filter.1 hx).2
      exact mem_product.2 ⟨hFloorMem _ ((Complex.abs_re_le_norm _).trans_lt this),
        hFloorMem _ ((Complex.abs_im_le_norm _).trans_lt this)⟩) r
    (fun b _ => by
      by_contra hc
      obtain ⟨x, hx, x', hx', h'⟩ := exists_valuation_ratio_ge_one _ ((filter_subset _ _).trans (filter_subset _ _)) (not_le.1 hc).le
      have k := hMin2 _ h'
      have e := (mem_filter.1 hx').2.trans (mem_filter.1 hx).2.symm
      have e₁ := cls _ _ (congrArg Prod.fst e)
      have e₂ := cls _ _ (congrArg Prod.snd e)
      rw [← Complex.sub_re, sub_sub_sub_cancel_right] at e₁
      rw [← Complex.sub_im, sub_sub_sub_cancel_right] at e₂
      have := Complex.norm_le_abs_re_add_abs_im (x' - x)
      simp only at k
      linarith)
  have : (Ico (-4 : ℤ) 4 ×ˢ Ico (-4 : ℤ) 4).card = 64 := by simp
  rw [this] at inside
  omega

end TwoEmbeddingInterpolation.Resultant3
