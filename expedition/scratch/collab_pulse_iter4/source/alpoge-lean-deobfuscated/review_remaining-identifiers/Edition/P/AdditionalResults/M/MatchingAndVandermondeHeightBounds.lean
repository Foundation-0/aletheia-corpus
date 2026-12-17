/- Reading edition
Combines bounds for matching products and Vandermonde products with a polynomial avoidance
argument to control map size when many points have small height.
-/

import P.AdditionalResults.H.HighLowHeightPointSplitting
import P.AdditionalResults.S.SmallPointCountsAndConsequences

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace DynamicalHeightBounds
open TwoEmbeddingInterpolation TwoEmbeddingInterpolation.Resultant3 TwoEmbeddingInterpolation.Resultant3.Interpolation6 Polynomial NumberField Finset Module Height
open scoped Classical

def MatchingVandermondeHeightBound (r t : ℕ) (C : ℝ) (B : ℕ) : Prop :=
  ∃ Θ : MvPolynomial (Fin r ⊕ Fin r) ℤ, Θ ≠ 0 ∧ Θ.totalDegree ≤ t ∧
    ∀ (K : Type) [Field K] [NumberField K] (y : Fin r ⊕ Fin r → K), Function.Injective y →
      MvPolynomial.aeval y Θ ≠ 0 →
        logHeight (pairedDifferenceProduct y) / (finrank ℚ K : ℝ) ≤
          13 / (2 * (r : ℝ)) * (logHeight (blockVandermondeProduct y) / (finrank ℚ K : ℝ)) +
            C * Real.log (2 * (finrank ℚ K : ℝ)) ^ B * (1 + Real.log |((discr K : ℤ) : ℝ)| / (finrank ℚ K : ℝ))

theorem vandermonde_height_le_of_eval_bound (r : ℕ) (K : Type) [Field K] [NumberField K] (g : Fin r → K[X])
    (y : Fin r ⊕ Fin r → K) (J : ℝ) (hg : Submodule.span K (Set.range g) = degreeLT K r)
    (hIndexJ : ∀ j, logHeight (fun a => (g a).eval (y j)) ≤ J) :
    logHeight (blockVandermondeProduct y) ≤ 2 * r * J + 2 * r ^ 2 * finrank ℚ K := by
  have m1 := supporting_conditions_hold.m1
  let cc : Equiv.Perm (Fin r ⊕ Fin r) → Equiv.Perm (Fin r) × Equiv.Perm (Fin r) → Fin r ⊕ Fin r → Fin r :=
    fun σ p j => Sum.elim p.1 p.2 (σ.symm j)
  let A : Equiv.Perm (Fin r ⊕ Fin r) × (Fin r ⊕ Fin r → Fin r) → ℚ := fun t =>
    ∑ p ∈ univ.filter (fun p => cc t.1 p = t.2), ((Equiv.Perm.sign p.1 : ℤ) : ℚ) * ((Equiv.Perm.sign p.2 : ℤ) : ℚ)
  have hLogHeightNonpos : logHeight A ≤ 0 := by
    refine (M.log_height_le_of_coords_in_range_or_zero (![-1, 1] : Fin 2 → ℚ) A fun t => ?_).trans
      (by rw [← logHeight₁_eq_logHeight, logHeight₁_neg, logHeight₁_one])
    by_cases h : ∃ p, cc t.1 p = t.2
    · obtain ⟨p, hp⟩ := h
      have e : univ.filter (fun q => cc t.1 q = t.2) = {p} := by
        refine eq_singleton_iff_unique_mem.2 ⟨mem_filter.2 ⟨mem_univ _, hp⟩, fun q hq => ?_⟩
        have k := (mem_filter.1 hq).2.trans hp.symm
        exact Prod.ext (Equiv.ext fun i => by simpa [cc] using congrFun k (t.1 (.inl i)))
          (Equiv.ext fun i => by simpa [cc] using congrFun k (t.1 (.inr i)))
      right
      simp only [A, e, sum_singleton]
      rcases Int.units_eq_one_or (Equiv.Perm.sign p.1) with h₁ | h₁ <;>
        rcases Int.units_eq_one_or (Equiv.Perm.sign p.2) with h₂ | h₂ <;> rw [h₁, h₂]
      · exact ⟨1, by simp⟩
      · exact ⟨0, by simp⟩
      · exact ⟨0, by simp⟩
      · exact ⟨1, by simp⟩
    · left
      simp only [A]
      rw [filter_eq_empty_iff.2 fun q _ hq => h ⟨q, hq⟩, sum_empty]
  have hcard : Real.log (Nat.card (Fin r ⊕ Fin r → Fin r)) ≤ 2 * r ^ 2 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_sum, Fintype.card_fin, Nat.cast_pow, Real.log_pow]
    push_cast
    nlinarith [Real.log_le_self (Nat.cast_nonneg r), (Nat.cast_nonneg r : (0 : ℝ) ≤ r)]
  have mem : ∀ a, g a ∈ degreeLT K r := fun a => hg ▸ Submodule.subset_span ⟨a, rfl⟩
  let D : Matrix (Fin r) (Fin r) K := Matrix.of fun i a => (g a).coeff i
  have hD : D.det ≠ 0 := by
    have : ∀ k : Fin r, ∃ c : Fin r → K, ∑ a, c a • g a = X ^ (k : ℕ) := fun k =>
      (Submodule.mem_span_range_iff_exists_fun K).1 (by
        rw [hg, mem_degreeLT, degree_X_pow]; exact_mod_cast k.2)
    choose c hc using this
    refine Matrix.det_ne_zero_of_right_inverse (B := Matrix.of fun a k => c k a) (Matrix.ext fun i k => ?_)
    have := congrArg (fun p : K[X] => p.coeff i) (hc k)
    simp only [finsetSum_coeff, coeff_smul, smul_eq_mul, coeff_X_pow, Fin.val_inj] at this
    simp only [Matrix.mul_apply, D, Matrix.of_apply, Matrix.one_apply, ← this, mul_comm]
  have hVandermonde : ∀ v : Fin r → K, (∏ i, ∏ j ∈ Ioi i, (v j - v i)) * D.det =
      ∑ π : Equiv.Perm (Fin r), ((Equiv.Perm.sign π : ℤ) : K) * ∏ i, (g (π i)).eval (v i) := fun v => by
    rw [← Matrix.det_vandermonde, ← Matrix.det_mul, ← Matrix.det_transpose, Matrix.det_apply']
    refine sum_congr rfl fun π _ => congrArg _ (prod_congr rfl fun i _ => ?_)
    rw [eval_eq_sum_degreeLTEquiv (mem _)]
    simp [Matrix.mul_apply, D, degreeLTEquiv, mul_comm]
  let x : (Fin r ⊕ Fin r → Fin r) → K := fun c => ∏ j, (g (c j)).eval (y j)
  have id : (D.det * D.det) • blockVandermondeProduct y = fun σ => ∑ c, algebraMap ℚ K (A (σ, c)) * x c := by
    funext σ
    rw [Pi.smul_apply, smul_eq_mul, blockVandermondeProduct, mul_comm, mul_mul_mul_comm, hVandermonde fun i => y (σ (.inl i)),
      hVandermonde fun i => y (σ (.inr i)), sum_mul_sum, ← Fintype.sum_prod_type', ← sum_fiberwise univ (cc σ)]
    refine sum_congr rfl fun c _ => ?_
    simp only [A, map_sum, sum_mul, map_mul, map_intCast]
    refine sum_congr rfl fun p hp => ?_
    rw [← (mem_filter.1 hp).2, mul_mul_mul_comm]
    simp only [x, cc]
    rw [← Equiv.prod_comp σ, Fintype.prod_sum_type]
    simp
  have hx : logHeight x ≤ 2 * r * J := by
    have s : ∑ j, logHeight (fun a => (g a).eval (y j)) ≤ 2 * r * J :=
      (sum_le_sum fun j _ => hIndexJ j).trans (le_of_eq (by simp [two_mul]))
    refine le_trans ?_ s
    by_cases h : ∀ j, (fun a => (g a).eval (y j)) ≠ 0
    · exact (logHeight_fun_prod_eq (x := fun j a => (g a).eval (y j)) h).le
    · push Not at h
      obtain ⟨j, hj⟩ := h
      rw [show x = 0 from funext fun c => prod_eq_zero (mem_univ j) (congrFun hj _), logHeight_zero]
      exact sum_nonneg fun _ _ => logHeight_nonneg _
  have hA := m1 ℚ K _ (algebraMap ℚ K) A
  rw [finrank_self, Nat.cast_one, one_mul] at hA
  have := logHeight_linearMap_apply_le (fun t => algebraMap ℚ K (A t)) x
  rw [← id, logHeight_smul_eq_logHeight _ (mul_ne_zero hD hD), hA, totalWeight_eq_finrank] at this
  have d0 : (0 : ℝ) ≤ finrank ℚ K := Nat.cast_nonneg _
  linarith [mul_le_mul_of_nonneg_left hcard d0, mul_le_mul_of_nonneg_left hLogHeightNonpos d0]

theorem log_discr_bound (C : ℝ) (B : ℕ) (K : Type) [Field K] [NumberField K] :
    0 ≤ Real.log |(discr K : ℝ)| ∧ C * Real.log (2 * (finrank ℚ K : ℝ)) ^ B *
      (1 + Real.log |(discr K : ℝ)| / finrank ℚ K) ≤ |C| * (2 * B.factorial) * 5 * (1 + Real.log |(discr K : ℝ)|) := by
  have d1 : (1 : ℝ) ≤ finrank ℚ K := by exact_mod_cast finrank_pos
  have hLogDiscrNonneg : 0 ≤ Real.log |(discr K : ℝ)| := Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero K))
  have hLogNonneg : 0 ≤ Real.log (2 * (finrank ℚ K : ℝ)) := Real.log_nonneg (by linarith)
  have a := Real.pow_div_factorial_le_exp _ hLogNonneg B
  rw [Real.exp_log (by linarith), div_le_iff₀ (by positivity)] at a
  have b : (finrank ℚ K : ℝ) ≤ 4 * (1 + Real.log |(discr K : ℝ)|) := by
    by_cases h : 1 < finrank ℚ K
    · have k := abs_discr_ge (K := K) h
      have k' : (2 : ℝ) ^ finrank ℚ K ≤ 2 ^ 2 * |(discr K : ℝ)| := by
        have : (2 : ℝ) ^ finrank ℚ K ≤ (3 * Real.pi / 4) ^ finrank ℚ K :=
          pow_le_pow_left₀ zero_le_two (by linarith [Real.pi_gt_three]) _
        push_cast at k
        linarith [abs_nonneg (discr K : ℝ)]
      have := Real.log_le_log (by positivity) k'
      rw [Real.log_mul (by norm_num) (by exact_mod_cast abs_ne_zero.2 (discr_ne_zero K)), Real.log_pow, Real.log_pow] at this
      push_cast at this
      nlinarith [Real.log_two_gt_d9, Real.log_two_lt_d9]
    · have : (finrank ℚ K : ℝ) ≤ 1 := by exact_mod_cast not_lt.1 h
      linarith
  refine ⟨hLogDiscrNonneg, ?_⟩
  calc _ ≤ |C| * (2 * finrank ℚ K * B.factorial) * (1 + Real.log |(discr K : ℝ)| / finrank ℚ K) := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul (le_abs_self C) a (by positivity) (abs_nonneg C)) (by positivity)
    _ = |C| * (2 * B.factorial) * (finrank ℚ K + Real.log |(discr K : ℝ)|) := by field_simp
    _ ≤ |C| * (2 * B.factorial) * (5 * (1 + Real.log |(discr K : ℝ)|)) := by gcongr; linarith
    _ = _ := by ring

theorem exists_large_matching_avoiding_zero {r t : ℕ} (Θ : MvPolynomial (Fin r ⊕ Fin r) ℤ) (hΘ : Θ ≠ 0) (ht : Θ.totalDegree ≤ t)
    (K : Type) [Field K] [NumberField K] (X : Finset K) (J : ℝ)
    (hH : ∀ a b c : K, a ≠ b → a ≠ c → b ≠ c →
      t + (r + r) ^ 2 < (X.filter fun z => J ≤ logHeight₁ (realPeriodCoords a b c z)).card) :
    ∃ y : Fin r ⊕ Fin r → K, Function.Injective y ∧ MvPolynomial.aeval y Θ ≠ 0 ∧ (∀ a, y a ∈ X) ∧
      (r / 2 : ℕ) * J ≤ logHeight (pairedDifferenceProduct y) := by
  obtain ⟨discProd, e'⟩ : ∃ discProd, discProd = Θ * ∏ p ∈ univ.offDiag, (MvPolynomial.X p.1 - MvPolynomial.X p.2) := ⟨_, rfl⟩
  have hDiscNe : discProd ≠ 0 := e' ▸ mul_ne_zero hΘ (prod_ne_zero_iff.2 fun p hp =>
    sub_ne_zero.2 fun h => (mem_offDiag.1 hp).2.2 (MvPolynomial.X_injective h))
  obtain ⟨ε⟩ : Nonempty ((Fin (r / 2) × Fin 2) ⊕ Fin (r % 2) ≃ Fin r) :=
    ⟨Fintype.equivFinOfCardEq (by simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]; omega)⟩
  have hDegBound : discProd.totalDegree ≤ t + (r + r) ^ 2 := by
    rw [e']
    refine (MvPolynomial.totalDegree_mul _ _).trans
      (Nat.add_le_add ht ((MvPolynomial.totalDegree_finsetProd _ _).trans ?_))
    refine (sum_le_card_nsmul _ _ 1 fun p _ => (MvPolynomial.totalDegree_sub _ _).trans (by simp)).trans ?_
    rw [smul_eq_mul, mul_one, offDiag_card, card_univ, Fintype.card_sum, Fintype.card_fin, sq]
    exact Nat.sub_le _ _
  let P := discProd.map (algebraMap ℤ K)
  have hPDegBound : P.totalDegree ≤ t + (r + r) ^ 2 := le_trans (Finset.sup_mono (MvPolynomial.support_map_subset _ _)) hDegBound
  have good : ∀ y, MvPolynomial.eval y P ≠ 0 → Function.Injective y ∧ MvPolynomial.aeval y Θ ≠ 0 := fun y hy => by
    rw [MvPolynomial.eval_map, ← MvPolynomial.aeval_def, e', map_mul, map_prod] at hy
    refine ⟨fun a b h => ?_, left_ne_zero_of_mul hy⟩
    by_contra hn
    exact prod_ne_zero_iff.1 (right_ne_zero_of_mul hy) (a, b) (mem_offDiag.2 ⟨mem_univ _, mem_univ _, hn⟩) (by simp [h])
  obtain ⟨y₀, h₀⟩ : ∃ y, MvPolynomial.eval y P ≠ 0 := by
    by_contra hn
    push Not at hn
    exact hDiscNe (MvPolynomial.map_injective _ (algebraMap ℤ K).injective_int
      ((MvPolynomial.funext fun y => by rw [map_zero]; exact hn y).trans (map_zero _).symm))
  obtain ⟨y₁, h₁, -, k₁⟩ := move P (fun _ => X) univ (fun _ _ => hPDegBound.trans_lt
    ((hH 0 1 2 (by norm_num) (by norm_num) (by norm_num)).trans_le (card_filter_le _ _))) y₀ h₀
  have inj := (good y₁ h₁).1
  let k : Fin (r / 2) → Fin r ⊕ Fin r := fun j => .inl (ε (.inl (j, 0)))
  have hKInj : Function.Injective k := fun a b h => by simpa [k] using h
  let H : Fin (r / 2) → Finset K := fun j => X.filter fun z => J ≤
    logHeight₁ (realPeriodCoords (y₁ (.inr (ε (.inl (j, 0))))) (y₁ (.inl (ε (.inl (j, 1))))) (y₁ (.inr (ε (.inl (j, 1))))) z)
  obtain ⟨y, h₂, k₂, k₃⟩ := move P (Function.extend k H fun _ => ∅) (univ.image k) (fun a ha => by
    obtain ⟨j, -, rfl⟩ := mem_image.1 ha
    rw [hKInj.extend_apply]
    exact hPDegBound.trans_lt (hH _ _ _ (inj.ne (by simp)) (inj.ne (by simp)) (inj.ne (by simp)))) y₁ h₁
  have k₄ : ∀ j, y (k j) ∈ H j := fun j => by
    have := k₃ _ (mem_image_of_mem k (mem_univ j))
    rwa [hKInj.extend_apply] at this
  refine ⟨y, (good y h₂).1, (good y h₂).2, fun a => ?_, le_trans ?_ (cross_ratio_height_sum_le ε y (good y h₂).1)⟩
  · by_cases h : a ∈ univ.image k
    · obtain ⟨j, -, rfl⟩ := mem_image.1 h
      exact (mem_filter.1 (k₄ j)).1
    · rw [k₂ a h]; exact k₁ a (mem_univ _)
  · refine le_trans (le_of_eq (by simp)) (sum_le_sum (f := fun _ => J) fun j _ => ?_)
    rw [k₂ (.inr _) (by simp [k]), k₂ (.inr _) (by simp [k]), k₂ (.inl (ε (.inl (j, 1)))) (by simp [k])]
    exact (mem_filter.1 (k₄ j)).2

private theorem le_of_height_estimates {e q κ C s d R E m h : ℝ} (he : 4 ≤ e) (hq : e ^ 2 ≤ 4 * q) (hκ : 0 < κ) (hC : 1 ≤ C)
    (hs : 0 ≤ s) (hd : 1 ≤ d) (hELower5 : 832 * κ * C ≤ e) (h₁ : q * (s / (2 * κ)) ≤ m)
    (h₂ : h ≤ 2 * e ^ 2 * (2 * e * (2 * C * s)) + R * d) (h₃ : m / d ≤ 13 / (2 * e ^ 2) * (h / d) + E) :
    s ≤ |R| * d + E * d := by
  have d0 : 0 < d := by linarith
  have a : m ≤ 13 / (2 * e ^ 2) * h + E * d := by
    have := mul_le_mul_of_nonneg_right h₃ d0.le
    rwa [div_mul_cancel₀ _ d0.ne', add_mul, mul_assoc, div_mul_cancel₀ _ d0.ne'] at this
  have b : 13 / (2 * e ^ 2) * h ≤ 52 * e * C * s + |R| * d :=
    calc _ ≤ 13 / (2 * e ^ 2) * (2 * e ^ 2 * (2 * e * (2 * C * s)) + |R| * d) := by
          gcongr; exact h₂.trans (by gcongr; exact le_abs_self R)
      _ = 52 * e * C * s + 13 / (2 * e ^ 2) * (|R| * d) := by field_simp; ring
      _ ≤ _ := add_le_add_right (mul_le_of_le_one_left (by positivity) ((div_le_one (by positivity)).2 (by nlinarith))) _
  have c : 104 * e * C * s ≤ q * (s / (2 * κ)) := by
    rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right hq hs, mul_le_mul_of_nonneg_right hELower5 (by positivity : 0 ≤ e * s)]
  have : s ≤ 52 * e * C * s := le_mul_of_one_le_left hs (by nlinarith)
  linarith

private theorem le_mul_of_or {s A R C d L : ℝ} (hA : 0 ≤ A) (hR : 0 ≤ R) (hC : 0 ≤ C) (hd : 0 ≤ d) (hL : 0 ≤ L)
    (h : s ≤ A * d ∨ s ≤ R * d + C * (1 + L) * d) : s ≤ (A + R + C) * d * (1 + L) := by
  have a := mul_nonneg hA hd
  have b := mul_nonneg hR hd
  have c := mul_nonneg hC hd
  rcases h with h | h <;> nlinarith [mul_nonneg a hL, mul_nonneg b hL, mul_nonneg c hL]

theorem size_bound_of_matching_height_bound {de e i n B : ℕ} {C C₀ : ℝ} (hde : 2 ≤ de) (hC : 1 ≤ C) (sup : SmallHeightBasisAndInterpolation de C) (he : de ^ i = e)
    (hi : 832 * ((2 * de + 2) * (de + 1)) * C + 4 < e) (hT : MatchingVandermondeHeightBound (e ^ 2) n C₀ B) :
    SizeBoundOfManySmallPoints de (2 * de + (n + (e ^ 2 + e ^ 2) ^ 2 + 1) * (de + 1) : ℕ)
      (2 * (1 + (2 * de + 2) ^ 2) + |2 * ((e ^ 2 : ℕ) : ℝ) ^ 2| + |C₀| * (2 * B.factorial) * 5) (1 / (de * e)) := by
  have t := supporting_conditions_hold
  have hBaseEst := auxiliary_normalization_estimate
  have hRatioEst := normalized_ratio_estimate
  have D2 : (2 : ℝ) ≤ de := by exact_mod_cast hde
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = (2 * de + 2) * (de + 1) := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = (2 * de + 2) ^ 2 := ⟨_, rfl⟩
  have hKappaPos : 0 < κ := by rw [hκ]; positivity
  have hANonneg : 0 ≤ A := by rw [hA]; positivity
  rw [← hκ] at hi
  rw [← hA]
  have hConstPos : 0 < 832 * κ * C := by positivity
  have hFourLeE : 4 ≤ e := by exact_mod_cast (by linarith : (4 : ℝ) ≤ e)
  have hOneLeI : 1 ≤ i := Nat.pos_of_ne_zero fun h => by rw [h, pow_zero] at he; omega
  have hSupAt := fun (K : Type) [Field K] [NumberField K] (f : HomogeneousMap2 K de) U h => (sup K f U h).1 i hOneLeI
  rw [he] at hSupAt
  have hSixteenLe : 16 ≤ e ^ 2 := Nat.pow_le_pow_left hFourLeE 2
  have hSqLe : e ^ 2 ≤ 4 * (e ^ 2 / 2) := by omega
  have e0 : (0 : ℝ) < e := by linarith
  have e1 : 832 * κ * C ≤ e := by linarith
  obtain ⟨Θ, hΘ, hd, hT⟩ := hT
  have hR := vandermonde_height_le_of_eval_bound (e ^ 2)
  have hC' := log_discr_bound C₀ B
  have hn := exists_large_matching_avoiding_zero Θ hΘ hd
  have C0 : 0 ≤ |C₀| * (2 * B.factorial) * 5 := by positivity
  generalize 2 * ((e ^ 2 : ℕ) : ℝ) ^ 2 = R at hR ⊢
  generalize |C₀| * (2 * (B.factorial : ℝ)) * 5 = C' at hC' C0 ⊢
  generalize n + (e ^ 2 + e ^ 2) ^ 2 = n at hn ⊢
  intro K _ _ f₀ ⟨T₀, hB, hT₀⟩
  obtain ⟨hs, f, T, e₁, e₂, e₃, e₄⟩ := t.normalized_representative_exists hBaseEst hRatioEst de hde K f₀ T₀
  rw [← e₁] at hs hT₀ ⊢
  rw [← e₃, Nat.cast_lt] at hB
  have d1 : (1 : ℝ) ≤ finrank ℚ K := by exact_mod_cast finrank_pos
  have s0 : 0 ≤ size f := (zero_le_one.trans d1).trans hs
  have s1 : size f ≤ 2 * C * size f := le_mul_of_one_le_left s0 (by linarith only [hC])
  refine le_mul_of_or (by positivity) (abs_nonneg R) C0 (Nat.cast_nonneg _) (hC' K).1 (or_iff_not_imp_left.2 fun hb => ?_)
  have hDivMulCancel : 2 * C * size f / finrank ℚ K * finrank ℚ K = 2 * C * size f := div_mul_cancel₀ _ (by linarith only [d1])
  obtain ⟨g, hg, hgBound⟩ := hSupAt K f (2 * C * size f / finrank ℚ K) (by
    rw [hDivMulCancel]; exact (mul_le_mul_of_nonneg_left e₂ (by linarith only [hC])).trans (le_of_eq (by ring)))
  rw [hDivMulCancel] at hgBound
  have hSmall := small hBaseEst hde f T (a := size f / e) fun x hx => by
    obtain ⟨y, hy, h⟩ := e₄ x hx
    have := hT₀ y hy
    rw [← h, one_div, ← div_eq_inv_mul, le_div_iff₀' (by positivity)] at this
    rw [le_div_iff₀ e0]
    linarith only [this]
  obtain ⟨y, y₁, y₂, y₃, lo⟩ := hn K (T ∪ T.image (evalProjective f)).eraseNone (size f / (2 * κ)) fun a b c hAB ac hBC => by
    have := high hRatioEst hde f hAB ac hBC T (size f / (2 * κ)) (div_nonneg s0 (by linarith only [hKappaPos])) (by
      rw [← hκ, ← hA, ← mul_div_assoc, mul_comm 2 κ, mul_div_mul_left _ _ hKappaPos.ne']
      linarith only [not_le.1 hb])
    exact Nat.lt_of_succ_lt_succ (Nat.lt_of_mul_lt_mul_right (Nat.lt_of_add_lt_add_left (hB.trans_le this)))
  have up := hR K g y _ hg fun a => hgBound _ (((le_div_iff₀' e0).1 (hSmall _ (y₃ a))).trans s1)
  have main := (hT K y y₁ y₂).trans (add_le_add_right (hC' K).2 _)
  rw [Nat.cast_pow] at up main
  exact le_of_height_estimates (by exact_mod_cast hFourLeE) (by exact_mod_cast hSqLe) hKappaPos hC s0 d1 e1 lo up main


end DynamicalHeightBounds
