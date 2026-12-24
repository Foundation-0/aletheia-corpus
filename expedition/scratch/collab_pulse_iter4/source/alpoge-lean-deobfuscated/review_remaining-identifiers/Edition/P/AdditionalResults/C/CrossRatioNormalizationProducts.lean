/- Reading edition
Defines cross ratio normalization sending three points to 0, 0 and 1, matching and half
Vandermonde products, proves nonvanishing, and bounds them locally using ultrametric style
absolute values.
-/

import P.AdditionalResults.T.TripleFormLowerBoundUltrametric

set_option autoImplicit false

noncomputable section
namespace TwoEmbeddingInterpolation.SchemeSetting2
open Finset Real

variable {K : Type} [Field K] {r m : ℕ}

def cross_ratio (y : Fin (m + 3) → K) (i : Fin (m + 3)) : K := (y i - y 1) * (y 2 - y 0) / ((y i - y 0) * (y 2 - y 1))

def shiftByThree (k : Fin m) : Fin (m + 3) := k.succ.succ.succ

def matchingProduct (y : Fin (m + 3) → K) (τ : Fin r ⊕ Fin r ≃ Fin (m + 3)) : K := ∏ k, (y (τ (.inl k)) - y (τ (.inr k)))

def halfVandermondeProduct (y : Fin (m + 3) → K) (τ : Fin r ⊕ Fin r ≃ Fin (m + 3)) : K :=
  (∏ i, ∏ j ∈ Ioi i, (y (τ (.inl j)) - y (τ (.inl i)))) * ∏ i, ∏ j ∈ Ioi i, (y (τ (.inr j)) - y (τ (.inr i)))

def scale_transfer_props (y : Fin (m + 3) → K) : K := (y 2 - y 0) * (y 1 - y 0) / (y 2 - y 1)

def normalizedDifferenceProduct (y : Fin (m + 3) → K) : K := scale_transfer_props y ^ (m + 1) / (∏ k : Fin (m + 2), (y k.succ - y 0)) ^ 2

theorem two_ne_zero_fin : (2 : Fin (m + 3)) ≠ 0 := Fin.succ_ne_zero (1 : Fin (m + 2))
theorem one_ne_zero_fin : (1 : Fin (m + 3)) ≠ 0 := Fin.succ_ne_zero (0 : Fin (m + 2))
theorem two_ne_one_fin : (2 : Fin (m + 3)) ≠ 1 := fun h =>
  Fin.succ_ne_zero (0 : Fin (m + 1)) (Fin.succ_injective _ h)
theorem one_lt_shift (k : Fin m) : 1 < shiftByThree k := by
  rw [Fin.lt_def]; simp [shiftByThree]

variable {y : Fin (m + 3) → K} (hy : Function.Injective y)
include hy

theorem sub_ne_zero_of_ne2 {i j : Fin (m + 3)} (h : i ≠ j) : y i - y j ≠ 0 := sub_ne_zero.2 (hy.ne h)

theorem scale_ne_zero2 : scale_transfer_props y ≠ 0 :=
  div_ne_zero (mul_ne_zero (sub_ne_zero_of_ne2 hy two_ne_zero_fin) (sub_ne_zero_of_ne2 hy one_ne_zero_fin)) (sub_ne_zero_of_ne2 hy two_ne_one_fin)

theorem lossWeight_ne_zero : normalizedDifferenceProduct y ≠ 0 :=
  div_ne_zero (pow_ne_zero _ (scale_ne_zero2 hy)) (pow_ne_zero _ (prod_ne_zero_iff.2 fun k _ => sub_ne_zero_of_ne2 hy k.succ_ne_zero))

theorem crossRatio_sub_eq {i j : Fin (m + 3)} (hi : i ≠ 0) (hj : j ≠ 0) :
    cross_ratio y i - cross_ratio y j = scale_transfer_props y * (y i - y j) / ((y i - y 0) * (y j - y 0)) := by
  have h1 := sub_ne_zero_of_ne2 hy hi
  have h2 := sub_ne_zero_of_ne2 hy hj
  have h3 := sub_ne_zero_of_ne2 hy two_ne_one_fin
  rw [cross_ratio, cross_ratio, scale_transfer_props]
  field_simp
  ring

theorem crossRatio_sub_ne_zero {i j : Fin (m + 3)} (hi : i ≠ 0) (hj : j ≠ 0) (h : i ≠ j) : cross_ratio y i - cross_ratio y j ≠ 0 := by
  rw [crossRatio_sub_eq hy hi hj]
  exact div_ne_zero (mul_ne_zero (scale_ne_zero2 hy) (sub_ne_zero_of_ne2 hy h)) (mul_ne_zero (sub_ne_zero_of_ne2 hy hi) (sub_ne_zero_of_ne2 hy hj))

omit hy in
theorem crossRatio_zero : cross_ratio y 0 = 0 := by simp [cross_ratio]

omit hy in
theorem crossRatio_one : cross_ratio y 1 = 0 := by simp [cross_ratio]

theorem crossRatio_two : cross_ratio y 2 = 1 := by
  rw [cross_ratio, mul_comm]
  exact div_self (mul_ne_zero (sub_ne_zero_of_ne2 hy two_ne_zero_fin) (sub_ne_zero_of_ne2 hy two_ne_one_fin))

theorem paired_sub_ne_zero (τ : Fin r ⊕ Fin r ≃ Fin (m + 3)) (k : Fin r) : y (τ (.inl k)) - y (τ (.inr k)) ≠ 0 :=
  sub_ne_zero_of_ne2 hy (τ.injective.ne Sum.inl_ne_inr)

theorem matchingProduct_ne_zero (τ : Fin r ⊕ Fin r ≃ Fin (m + 3)) : matchingProduct y τ ≠ 0 := prod_ne_zero_iff.2 fun k _ => paired_sub_ne_zero hy τ k

theorem sub_ne_zero_of_mem_Ioi (f : Fin r → Fin (m + 3)) (hf : Function.Injective f) (i : Fin r) :
    ∀ j ∈ Ioi i, y (f j) - y (f i) ≠ 0 := fun _ hj => sub_ne_zero_of_ne2 hy (hf.ne (mem_Ioi.1 hj).ne')

theorem halfVandermonde_ne_zero (τ : Fin r ⊕ Fin r ≃ Fin (m + 3)) : halfVandermondeProduct y τ ≠ 0 :=
  mul_ne_zero (prod_ne_zero_iff.2 fun i _ => prod_ne_zero_iff.2 (sub_ne_zero_of_mem_Ioi hy _ (τ.injective.comp Sum.inl_injective) i))
    (prod_ne_zero_iff.2 fun i _ => prod_ne_zero_iff.2 (sub_ne_zero_of_mem_Ioi hy _ (τ.injective.comp Sum.inr_injective) i))

theorem log_abv_vandermonde_eq (v : AbsoluteValue K ℝ) (f : Fin r → Fin (m + 3)) (hf : Function.Injective f) :
    log (v (∏ i, ∏ j ∈ Ioi i, (y (f j) - y (f i)))) = ∑ i, ∑ j ∈ Ioi i, log (v (y (f j) - y (f i))) := by
  rw [map_prod, log_prod fun i _ => v.ne_zero (prod_ne_zero_iff.2 (sub_ne_zero_of_mem_Ioi hy f hf i))]
  refine sum_congr rfl fun i _ => ?_
  rw [map_prod, log_prod fun j hj => v.ne_zero (sub_ne_zero_of_mem_Ioi hy f hf i j hj)]

theorem forms_of_log_distance (v : AbsoluteValue K ℝ) {D : Fin (m + 3) → Fin (m + 3) → ℝ} {μ : Fin (m + 3) → ℝ}
    (hD : ∀ i j, i ≠ j → D i j = log (v (y i - y j)) + (μ i + μ j)) (τ : Fin r ⊕ Fin r ≃ Fin (m + 3)) :
    matchingWeight τ D = log (v (matchingProduct y τ)) + ∑ i, μ i ∧ withinBlockWeight τ D = log (v (halfVandermondeProduct y τ)) + (r - 1) * ∑ i, μ i := by
  have hl := τ.injective.comp Sum.inl_injective
  have hr := τ.injective.comp Sum.inr_injective
  have row : ∀ f : Fin r → Fin (m + 3), Function.Injective f → ∑ i, ∑ j ∈ Ioi i, D (f j) (f i) =
      ∑ i, ∑ j ∈ Ioi i, log (v (y (f j) - y (f i))) + ∑ i, ∑ j ∈ Ioi i, (μ (f j) + μ (f i)) := fun f hf => by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_add_distrib]
    exact sum_congr rfl fun j hj => hD _ _ (hf.ne (mem_Ioi.1 hj).ne')
  constructor
  · rw [← matching_sum_add τ, matchingProduct, map_prod, log_prod fun k _ => v.ne_zero (paired_sub_ne_zero hy τ k), matchingWeight, matchingWeight,
      ← sum_add_distrib]
    exact sum_congr rfl fun k _ => hD _ _ (τ.injective.ne Sum.inl_ne_inr)
  · have h := halfVandermonde_ne_zero hy τ
    rw [halfVandermondeProduct] at h
    rw [← congruence_row_sum_add τ, halfVandermondeProduct, map_mul, log_mul (v.ne_zero (left_ne_zero_of_mul h)) (v.ne_zero (right_ne_zero_of_mul h)),
      log_abv_vandermonde_eq hy v (fun k => τ (.inl k)) hl, log_abv_vandermonde_eq hy v (fun k => τ (.inr k)) hr, withinBlockWeight, withinBlockWeight,
      row (fun k => τ (.inl k)) hl, row (fun k => τ (.inr k)) hr]
    ring

theorem exists_parent_choice_bound (hr : 5 ≤ r) (τ₁ : Fin r ⊕ Fin r ≃ Fin (m + 3)) (v : AbsoluteValue K ℝ) {κ : ℝ} (hκ : 0 ≤ κ)
    (hWitness : ∀ a b, v (a + b) ≤ exp κ * max (v a) (v b)) :
    ∃ (p : Fin m → Fin (m + 3)) (τ₀ : Fin r ⊕ Fin r ≃ Fin (m + 3)), (∀ k, p k ≠ 0 ∧ p k < shiftByThree k) ∧
      ∀ (τ : Fin r ⊕ Fin r ≃ Fin (m + 3)) (c : ℝ),
        (c ≤ 0 ∨ ∃ k, c ≤ |log (v (cross_ratio y (shiftByThree k) - cross_ratio y (p k)))|) →
        (r - 1) * (log (v (matchingProduct y τ)) + ∑ k, log (v (cross_ratio y (shiftByThree k) - cross_ratio y (p k))) + c) ≤
          3 * log (v (halfVandermondeProduct y τ₀)) + (r - 1) * log (v (normalizedDifferenceProduct y)) + 32 * r ^ 4 * κ := by
  classical
  set L : Fin (m + 3) → Fin (m + 3) → ℝ := fun i j => log (v (cross_ratio y i - cross_ratio y j)) with hL
  obtain ⟨Λ₀, hLambdaBound⟩ := Finite.exists_le fun q : Fin (m + 3) × Fin (m + 3) => |L q.1 q.2|
  obtain ⟨Λ, hLambdaPos, hΛ⟩ : ∃ Λ : ℝ, 0 < Λ ∧ ∀ i j, -Λ < L i j ∧ L i j < Λ :=
    ⟨Λ₀ + 1, by linarith [hLambdaBound (0, 0), abs_nonneg (L 0 0)], fun i j => abs_lt.1 (by linarith [hLambdaBound (i, j)])⟩
  obtain ⟨D, hD0, hD1, hDRest⟩ : ∃ D : Fin (m + 3) → Fin (m + 3) → ℝ, (∀ i, D i i = -Λ) ∧
      (∀ i j, i ≠ j → i = 0 ∨ j = 0 → D i j = Λ) ∧ ∀ i j, i ≠ j → i ≠ 0 → j ≠ 0 → D i j = L i j :=
    ⟨fun i j => if i = j then -Λ else if i = 0 ∨ j = 0 then Λ else L i j, fun i => if_pos rfl,
      fun i j h h' => (if_neg h).trans (if_pos h'), fun i j h h1 h2 => (if_neg h).trans (if_neg (by tauto))⟩
  have hb : ∀ i j, -Λ ≤ D i j ∧ D i j ≤ Λ := fun i j => by
    by_cases h : i = j
    · rw [h, hD0]; constructor <;> linarith
    · by_cases h' : i = 0 ∨ j = 0
      · rw [hD1 i j h h']; constructor <;> linarith
      · rw [hDRest i j h (by tauto) (by tauto)]; exact ⟨(hΛ i j).1.le, (hΛ i j).2.le⟩
  set μ : Fin (m + 3) → ℝ := fun i =>
    if i = 0 then Λ - log (v (scale_transfer_props y)) / 2 else log (v (scale_transfer_props y)) / 2 - log (v (y i - y 0)) with hμ
  have hD : ∀ i j, i ≠ j → D i j = log (v (y i - y j)) + (μ i + μ j) := fun i j h => by
    by_cases hi : i = 0
    · rw [hD1 i j h (.inl hi)]
      subst hi
      simp only [hμ, if_neg h.symm, if_true, v.map_sub (y 0)]
      ring
    · by_cases hj : j = 0
      · rw [hD1 i j h (.inr hj)]
        subst hj
        simp only [hμ, if_neg hi, if_true]
        ring
      · have h1 := v.ne_zero (scale_ne_zero2 hy)
        have h2 := v.ne_zero (sub_ne_zero_of_ne2 hy h)
        have h3 := v.ne_zero (sub_ne_zero_of_ne2 hy hi)
        have h4 := v.ne_zero (sub_ne_zero_of_ne2 hy hj)
        rw [hDRest i j h hi hj]
        simp only [hL, hμ, if_neg hi, if_neg hj]
        rw [crossRatio_sub_eq hy hi hj, map_div₀, map_mul, map_mul, log_div (mul_ne_zero h1 h2) (mul_ne_zero h3 h4),
          log_mul h1 h2, log_mul h3 h4]
        ring
  have symm : ∀ i j, D i j = D j i := fun i j => by
    by_cases h : i = j
    · rw [h]
    · rw [hD i j h, hD j i (Ne.symm h), v.map_sub, add_comm (μ i)]
  have latticeUltralimit : ∀ i j k, D i k ≤ max (D i j) (D j k) + κ := fun i j k => by
    have m1 := le_max_left (D i j) (D j k)
    have hMaxRight := le_max_right (D i j) (D j k)
    by_cases hik : i = k
    · rw [show D i k = -Λ by rw [hik, hD0]]; linarith [(hb i j).1]
    by_cases hij : i = j
    · rw [show D i k = D j k by rw [hij]]; linarith
    by_cases hjk : j = k
    · rw [show D i k = D i j by rw [hjk]]; linarith
    by_cases h0 : i = 0 ∨ j = 0
    · linarith [hD1 i j hij h0, (hb i k).2]
    by_cases hk : k = 0
    · linarith [hD1 j k hjk (.inr hk), (hb i k).2]
    obtain ⟨hi, hj⟩ := not_or.1 h0
    have p1 := v.pos (crossRatio_sub_ne_zero hy hi hj hij)
    have p2 := v.pos (crossRatio_sub_ne_zero hy hj hk hjk)
    have h := log_le_log (v.pos (crossRatio_sub_ne_zero hy hi hk hik))
      (sub_add_sub_cancel (cross_ratio y i) (cross_ratio y j) (cross_ratio y k) ▸ hWitness (cross_ratio y i - cross_ratio y j) (cross_ratio y j - cross_ratio y k))
    rw [log_mul (exp_ne_zero _) (lt_max_of_lt_left p1).ne', log_exp] at h
    have e1 := hDRest i j hij hi hj
    have e2 := hDRest j k hjk hj hk
    rw [hDRest i k hik hi hk]
    simp only [hL] at e1 e2 ⊢
    rcases max_choice (v (cross_ratio y i - cross_ratio y j)) (v (cross_ratio y j - cross_ratio y k)) with h' | h' <;> rw [h'] at h <;> linarith
  have : Nonempty (Fin r ⊕ Fin r ≃ Fin (m + 3)) := ⟨τ₁⟩
  obtain ⟨τ₀, hTauMin⟩ := Finite.exists_min fun τ : Fin r ⊕ Fin r ≃ Fin (m + 3) => matchingWeight τ D
  choose q hq hPivotMin using fun k : Fin (m + 2) =>
    exists_min_image (Iio k.succ) (D k.succ) ⟨0, mem_Iio.2 k.succ_pos⟩
  simp only [mem_Iio] at hq hPivotMin
  have hqNe : ∀ k : Fin (m + 2), 1 < k.succ → q k ≠ 0 := fun k hk h => by
    have := hPivotMin k 1 hk
    rw [h, hD1 _ _ k.succ_ne_zero (.inr rfl), hDRest _ _ hk.ne' k.succ_ne_zero one_ne_zero_fin] at this
    linarith [(hΛ k.succ 1).2]
  have hp : ∀ k : Fin m, q k.succ.succ ≠ 0 ∧ q k.succ.succ < shiftByThree k := fun k => ⟨hqNe _ (one_lt_shift k), hq _⟩
  have hDEqL : ∀ k : Fin m, D (shiftByThree k) (q k.succ.succ) = L (shiftByThree k) (q k.succ.succ) := fun k =>
    hDRest _ _ (hp k).2.ne' (Fin.succ_ne_zero _) (hp k).1
  have h21 : D 2 1 = 0 := by
    rw [hDRest _ _ two_ne_one_fin two_ne_zero_fin one_ne_zero_fin]
    simp only [hL, crossRatio_two hy, crossRatio_one, sub_zero, map_one, log_one]
  have hD10 : D 1 0 = Λ := hD1 _ _ one_ne_zero_fin (.inr rfl)
  have hSumD : ∑ k : Fin (m + 2), D k.succ (q k) = Λ + ∑ k, L (shiftByThree k) (q k.succ.succ) := by
    have e0 : q 0 = 0 := by
      have := Fin.lt_def.1 (hq 0)
      exact Fin.ext (by simpa using this)
    have e1 : q (Fin.succ 0) = 1 := by
      have h1 := Fin.lt_def.1 (hq (Fin.succ 0))
      have h2 := Fin.val_ne_of_ne (hqNe (Fin.succ 0) (Fin.lt_def.2 (by
        simp only [Fin.val_succ, Fin.val_zero, Fin.val_one]; omega)))
      refine Fin.ext ?_
      simp only [Fin.val_succ, Fin.val_zero, Fin.val_one] at h1 h2 ⊢
      omega
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, e0, e1, ← sum_congr rfl fun k _ => hDEqL k]
    change D 1 0 + (D 2 1 + ∑ k, D (shiftByThree k) (q k.succ.succ)) = _
    rw [hD10, h21, zero_add]
  have hw : log (v (normalizedDifferenceProduct y)) = 2 * ∑ i, μ i - 2 * Λ := by
    have h1 := v.ne_zero (scale_ne_zero2 hy)
    have h2 : ∀ k ∈ (univ : Finset (Fin (m + 2))), v (y k.succ - y 0) ≠ 0 := fun k _ =>
      v.ne_zero (sub_ne_zero_of_ne2 hy k.succ_ne_zero)
    rw [normalizedDifferenceProduct, map_div₀, map_pow, map_pow, map_prod,
      log_div (pow_ne_zero _ h1) (pow_ne_zero _ (prod_ne_zero_iff.2 h2)), log_pow, log_pow, log_prod h2,
      Fin.sum_univ_succ μ]
    simp only [hμ, if_true, if_neg (Fin.succ_ne_zero _), sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    push_cast
    ring
  refine ⟨fun k => q k.succ.succ, τ₀, hp, fun τ c hc => ?_⟩
  obtain ⟨hi, lo, hlo, hhi, hc⟩ : ∃ hi lo : Fin (m + 3) × Fin (m + 3), lo.1 ≠ lo.2 ∧ (hi.1 ≠ 0 ∧ hi.2 ≠ 0) ∧
      c ≤ D hi.1 hi.2 - D lo.1 lo.2 := by
    rcases hc with hc | ⟨k, hc⟩
    · exact ⟨(2, 1), (2, 1), two_ne_one_fin, ⟨two_ne_zero_fin, one_ne_zero_fin⟩, by rwa [sub_self]⟩
    · rcases le_abs.1 hc with hc | hc
      · exact ⟨(shiftByThree k, q k.succ.succ), (2, 1), two_ne_one_fin, ⟨Fin.succ_ne_zero k.succ.succ, (hp k).1⟩, by
          rwa [h21, hDEqL, sub_zero]⟩
      · exact ⟨(2, 1), (shiftByThree k, q k.succ.succ), (hp k).2.ne', ⟨two_ne_zero_fin, one_ne_zero_fin⟩, by
          rwa [h21, hDEqL, zero_sub]⟩
  have main := triple_form_lower_bound hr τ₀ τ q hi lo D hκ symm (fun i j k => by rw [hD0]; exact (hb j k).1) (fun i j => (hb i j).2)
    (fun j hj => hD1 _ _ (Ne.symm hj) (.inl rfl)) latticeUltralimit hTauMin hPivotMin hlo hhi
  rw [pair_weight_functional_apply, (forms_of_log_distance hy v hD τ).1, (forms_of_log_distance hy v hD τ₀).2, hSumD, hD10] at main
  have h5 : (5 : ℝ) ≤ r := by exact_mod_cast hr
  have := mul_le_mul_of_nonneg_left hc (show (0 : ℝ) ≤ r - 1 by linarith)
  rw [hw]
  simp only [hL] at main
  linarith

end TwoEmbeddingInterpolation.SchemeSetting2
