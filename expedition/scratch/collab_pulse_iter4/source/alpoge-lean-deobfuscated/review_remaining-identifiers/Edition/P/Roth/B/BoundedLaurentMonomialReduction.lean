/- Reading edition
Constructs a polynomial matrix representing Laurent polynomial multiplication under
prescribed relations by recursively reducing exponents to a finite box and bounding
degrees and coefficient heights.
-/

module
public import P.Roth.S.SimpleRecurrencePositivitySpecs
public import P.Roth.S.ScalarHeightArithmeticAndEmbeddings
public import P.Roth.S.ScalarHeightProductAndSumReduction
public import P.Roth.N.NormalizedNumberFieldLogHeights

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2.Subspace2
open Polynomial

private theorem laurent_monomial_add {s : ℕ} {x : Fin s → ℂ} (hx : ∀ j, x j ≠ 0)
    (v w : Fin s → ℤ) : monomialEval x (v + w) = monomialEval x v * monomialEval x w := by
  simp only [monomialEval, Pi.add_apply, zpow_add₀ (hx _), Finset.prod_mul_distrib]

private theorem laurent_monomial_single {s : ℕ} (x : Fin s → ℂ) (j : Fin s) (k : ℤ) :
    monomialEval x (Pi.single j k) = x j ^ k := by
  unfold monomialEval
  rw [Finset.prod_eq_single j]
  · simp
  · intro l _ hl
    simp [Pi.single_eq_of_ne hl]
  · simp

private def coordinateExcess (D : ℕ) (t : ℤ) : ℤ := max 0 (2 * |t| - D)

private def totalExcess {s : ℕ} (D : ℕ) (v : Fin s → ℤ) : ℤ := ∑ j, coordinateExcess D (v j)

private def outsideBoxCount {s : ℕ} (D : ℕ) (v : Fin s → ℤ) : ℤ :=
  ((Finset.univ.filter fun j => ¬(-(D : ℤ) ≤ v j ∧ v j < D)).card : ℤ)

private def reductionMeasure {s : ℕ} (D : ℕ) (v : Fin s → ℤ) : ℤ :=
  totalExcess D v * (s + 1) + outsideBoxCount D v

private theorem coordinate_excess_nonneg (D : ℕ) (t : ℤ) : 0 ≤ coordinateExcess D t := le_max_left _ _

private theorem total_excess_nonneg {s : ℕ} (D : ℕ) (v : Fin s → ℤ) : 0 ≤ totalExcess D v :=
  Finset.sum_nonneg fun j _ => coordinate_excess_nonneg D (v j)

private theorem outside_box_count_le_dim {s : ℕ} (D : ℕ) (v : Fin s → ℤ) : outsideBoxCount D v ≤ s := by
  unfold outsideBoxCount
  have := Finset.card_filter_le (Finset.univ : Finset (Fin s))
    (fun j => ¬(-(D : ℤ) ≤ v j ∧ v j < D))
  simp only [Finset.card_univ, Fintype.card_fin] at this
  exact_mod_cast this

private theorem reduction_measure_nonneg {s : ℕ} (D : ℕ) (v : Fin s → ℤ) :
    0 ≤ reductionMeasure D v := by
  unfold reductionMeasure outsideBoxCount
  have := total_excess_nonneg D v
  positivity

private theorem total_excess_le_of_coord_bounds {s : ℕ} (D : ℕ) (v w : Fin s → ℤ) (j : Fin s) (a b : ℤ)
    (hle : ∀ l, coordinateExcess D (w l) ≤ coordinateExcess D (v l) + b - if l = j then a else 0) :
    totalExcess D w ≤ totalExcess D v + s * b - a := by
  unfold totalExcess
  calc ∑ l, coordinateExcess D (w l) ≤ ∑ l, (coordinateExcess D (v l) + b - if l = j then a else 0) :=
        Finset.sum_le_sum fun l _ => hle l
    _ = _ := by
        rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq']
        simp

private theorem measure_lt_of_total_excess_drop {s : ℕ} (D : ℕ) (v w : Fin s → ℤ)
    (h : totalExcess D w + 1 ≤ totalExcess D v) : reductionMeasure D w < reductionMeasure D v := by
  unfold reductionMeasure
  have h1 := outside_box_count_le_dim D w
  have h2 : 0 ≤ outsideBoxCount D v := by unfold outsideBoxCount; positivity
  have h3 : totalExcess D w * (s + 1) ≤ (totalExcess D v - 1) * (s + 1) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  nlinarith

private theorem excess_sub_twice_side_le (D : ℕ) (t : ℤ) (ht : (D : ℤ) ≤ t) :
    coordinateExcess D (t + -(2 * D : ℤ)) ≤ coordinateExcess D t + 0 - 0 := by
  unfold coordinateExcess
  rcases abs_cases t with h | h <;> rcases abs_cases (t + -(2 * D : ℤ)) with h' | h' <;> omega

private theorem excess_sub_twice_side_drop (D : ℕ) (t : ℤ) (hD : 1 ≤ D) (ht : 2 * (D : ℤ) ≤ t) :
    coordinateExcess D (t + -(2 * D : ℤ)) ≤ coordinateExcess D t + 0 - 1 := by
  unfold coordinateExcess
  rcases abs_cases t with h | h <;> rcases abs_cases (t + -(2 * D : ℤ)) with h' | h' <;> omega

private theorem excess_add_twice_side_le (D : ℕ) (t : ℤ) (ht : t < -(D : ℤ)) :
    coordinateExcess D (t + (2 * D : ℤ)) ≤ coordinateExcess D t + 0 - 0 := by
  unfold coordinateExcess
  rcases abs_cases t with h | h <;> rcases abs_cases (t + (2 * D : ℤ)) with h' | h' <;> omega

private theorem excess_add_twice_side_drop (D : ℕ) (t : ℤ) (hD : 1 ≤ D) (ht : t < -(2 * D : ℤ)) :
    coordinateExcess D (t + (2 * D : ℤ)) ≤ coordinateExcess D t + 0 - 1 := by
  unfold coordinateExcess
  rcases abs_cases t with h | h <;> rcases abs_cases (t + (2 * D : ℤ)) with h' | h' <;> omega

private theorem excess_sub_side_add_shift_le (D D₀ : ℕ) (t f : ℤ) (ht : (D : ℤ) ≤ t) (hf : |f| ≤ D₀) :
    coordinateExcess D (t + -(D : ℤ) + f) ≤ coordinateExcess D t + 2 * D₀ - D := by
  unfold coordinateExcess
  rcases abs_cases f with hf' | hf' <;> rcases abs_cases t with h | h <;>
    rcases abs_cases (t + -(D : ℤ) + f) with h' | h' <;> omega

private theorem excess_add_side_add_shift_le (D D₀ : ℕ) (t f : ℤ) (ht : t < -(D : ℤ)) (hf : |f| ≤ D₀) :
    coordinateExcess D (t + (D : ℤ) + f) ≤ coordinateExcess D t + 2 * D₀ - D := by
  unfold coordinateExcess
  rcases abs_cases f with hf' | hf' <;> rcases abs_cases t with h | h <;>
    rcases abs_cases (t + (D : ℤ) + f) with h' | h' <;> omega

private theorem excess_add_shift_le (D D₀ : ℕ) (t f : ℤ) (hf : |f| ≤ D₀) :
    coordinateExcess D (t + f) ≤ coordinateExcess D t + 2 * D₀ - 0 := by
  unfold coordinateExcess
  rcases abs_cases f with hf' | hf' <;> rcases abs_cases t with h | h <;>
    rcases abs_cases (t + f) with h' | h' <;> omega

private theorem measure_sub_twice_side_lt {s : ℕ} (D : ℕ) (hD : 1 ≤ D) (v : Fin s → ℤ)
    (j : Fin s) (hj : (D : ℤ) ≤ v j) :
    reductionMeasure D (v + Pi.single j (-(2 * D : ℤ))) < reductionMeasure D v := by
  by_cases hLargeVal : 2 * (D : ℤ) ≤ v j
  · apply measure_lt_of_total_excess_drop
    have := total_excess_le_of_coord_bounds D v (v + Pi.single j (-(2 * D : ℤ))) j 1 0 (fun l => by
      by_cases hl : l = j
      · subst hl; simpa using excess_sub_twice_side_drop D (v l) hD hLargeVal
      · simp [hl])
    linarith
  · have hΦ := total_excess_le_of_coord_bounds D v (v + Pi.single j (-(2 * D : ℤ))) j 0 0 (fun l => by
      by_cases hl : l = j
      · subst hl; simpa using excess_sub_twice_side_le D (v l) hj
      · simp [hl])
    have hout : outsideBoxCount D (v + Pi.single j (-(2 * D : ℤ))) < outsideBoxCount D v := by
      unfold outsideBoxCount
      have hss : (Finset.univ.filter fun l =>
          ¬(-(D : ℤ) ≤ (v + Pi.single j (-(2 * D : ℤ)) : Fin s → ℤ) l ∧
          (v + Pi.single j (-(2 * D : ℤ)) : Fin s → ℤ) l < D)) ⊂
          Finset.univ.filter fun l => ¬(-(D : ℤ) ≤ v l ∧ v l < D) := by
        rw [Finset.ssubset_iff_of_subset]
        · exact ⟨j, by simp; omega, by simp; omega⟩
        · intro l hl
          by_cases hlj : l = j
          · subst hlj; simp at hl; omega
          · simpa [Pi.single_eq_of_ne hlj] using hl
      exact_mod_cast Finset.card_lt_card hss
    unfold reductionMeasure
    have : totalExcess D (v + Pi.single j (-(2 * D : ℤ))) * (s + 1) ≤ totalExcess D v * (s + 1) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith

private theorem measure_add_twice_side_lt {s : ℕ} (D : ℕ) (hD : 1 ≤ D) (v : Fin s → ℤ)
    (j : Fin s) (hj : v j < -(D : ℤ)) :
    reductionMeasure D (v + Pi.single j (2 * D : ℤ)) < reductionMeasure D v := by
  by_cases hLargeVal : v j < -(2 * D : ℤ)
  · apply measure_lt_of_total_excess_drop
    have := total_excess_le_of_coord_bounds D v (v + Pi.single j (2 * D : ℤ)) j 1 0 (fun l => by
      by_cases hl : l = j
      · subst hl; simpa using excess_add_twice_side_drop D (v l) hD hLargeVal
      · simp [hl])
    linarith
  · have hΦ := total_excess_le_of_coord_bounds D v (v + Pi.single j (2 * D : ℤ)) j 0 0 (fun l => by
      by_cases hl : l = j
      · subst hl; simpa using excess_add_twice_side_le D (v l) hj
      · simp [hl])
    have hout : outsideBoxCount D (v + Pi.single j (2 * D : ℤ)) < outsideBoxCount D v := by
      unfold outsideBoxCount
      have hss : (Finset.univ.filter fun l =>
          ¬(-(D : ℤ) ≤ (v + Pi.single j (2 * D : ℤ) : Fin s → ℤ) l ∧
          (v + Pi.single j (2 * D : ℤ) : Fin s → ℤ) l < D)) ⊂
          Finset.univ.filter fun l => ¬(-(D : ℤ) ≤ v l ∧ v l < D) := by
        rw [Finset.ssubset_iff_of_subset]
        · exact ⟨j, by simp; omega, by simp; omega⟩
        · intro l hl
          by_cases hlj : l = j
          · subst hlj; simp at hl; omega
          · simpa [Pi.single_eq_of_ne hlj] using hl
      exact_mod_cast Finset.card_lt_card hss
    unfold reductionMeasure
    have : totalExcess D (v + Pi.single j (2 * D : ℤ)) * (s + 1) ≤ totalExcess D v * (s + 1) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith

private theorem measure_sub_side_add_shift_lt {s : ℕ} (D D₀ : ℕ) (hD : (D : ℤ) = 2 * s * D₀ + 1)
    (v f : Fin s → ℤ) (j : Fin s) (hj : (D : ℤ) ≤ v j) (hf : ∀ l, |f l| ≤ D₀) :
    reductionMeasure D (v + Pi.single j (-(D : ℤ)) + f) < reductionMeasure D v := by
  apply measure_lt_of_total_excess_drop
  have := total_excess_le_of_coord_bounds D v (v + Pi.single j (-(D : ℤ)) + f) j D (2 * D₀) (fun l => by
    by_cases hl : l = j
    · subst hl; simpa using excess_sub_side_add_shift_le D D₀ (v l) (f l) hj (hf l)
    · simpa [hl, Pi.single_eq_of_ne hl] using excess_add_shift_le D D₀ (v l) (f l) (hf l))
  linarith

private theorem measure_add_side_add_shift_lt {s : ℕ} (D D₀ : ℕ) (hD : (D : ℤ) = 2 * s * D₀ + 1)
    (v f : Fin s → ℤ) (j : Fin s) (hj : v j < -(D : ℤ)) (hf : ∀ l, |f l| ≤ D₀) :
    reductionMeasure D (v + Pi.single j (D : ℤ) + f) < reductionMeasure D v := by
  apply measure_lt_of_total_excess_drop
  have := total_excess_le_of_coord_bounds D v (v + Pi.single j (D : ℤ) + f) j D (2 * D₀) (fun l => by
    by_cases hl : l = j
    · subst hl; simpa using excess_add_side_add_shift_le D D₀ (v l) (f l) hj (hf l)
    · simpa [hl, Pi.single_eq_of_ne hl] using excess_add_shift_le D D₀ (v l) (f l) (hf l))
  linarith

private theorem shifted_box_measure_lt_total_bound {s : ℕ} (D₀ : ℕ)
    (a : Fin s → Fin (2 * exponentRange s D₀)) (f : Fin s → ℤ) (hf : ∀ l, |f l| ≤ D₀) :
    reductionMeasure (exponentRange s D₀) (centeredIntegerVector (exponentRange s D₀) a + f) <
      (monomialCountBound s D₀ : ℤ) := by
  have hD : ((exponentRange s D₀ : ℕ) : ℤ) = 2 * s * D₀ + 1 := by simp [exponentRange]
  have hCoordBound : ∀ l, coordinateExcess (exponentRange s D₀) ((centeredIntegerVector (exponentRange s D₀) a + f) l) ≤
      (exponentRange s D₀ : ℤ) + 2 * D₀ := by
    intro l
    have h1 := (a l).isLt
    have h2 := hf l
    simp only [Pi.add_apply, centeredIntegerVector, coordinateExcess]
    rcases abs_cases (f l) with h | h <;>
      rcases abs_cases (((a l : ℕ) : ℤ) - (exponentRange s D₀ : ℤ) + f l) with h' | h' <;> omega
  have hΦ : totalExcess (exponentRange s D₀) (centeredIntegerVector (exponentRange s D₀) a + f) ≤
      s * ((exponentRange s D₀ : ℤ) + 2 * D₀) := by
    unfold totalExcess
    calc _ ≤ ∑ _l : Fin s, ((exponentRange s D₀ : ℤ) + 2 * D₀) := Finset.sum_le_sum fun l _ => hCoordBound l
      _ = _ := by simp
  have hout := outside_box_count_le_dim (exponentRange s D₀) (centeredIntegerVector (exponentRange s D₀) a + f)
  unfold reductionMeasure
  have hmul : totalExcess (exponentRange s D₀) (centeredIntegerVector (exponentRange s D₀) a + f) * (s + 1) ≤
      s * ((exponentRange s D₀ : ℤ) + 2 * D₀) * (s + 1) :=
    mul_le_mul_of_nonneg_right hΦ (by positivity)
  rw [hD] at hmul
  simp only [monomialCountBound]
  push_cast
  nlinarith

private def boxIndex {s : ℕ} (D : ℕ) (v : Fin s → ℤ) (hWitness : ∀ j, -(D : ℤ) ≤ v j ∧ v j < D) :
    Fin s → Fin (2 * D) :=
  fun j => ⟨(v j + D).toNat, by have := hWitness j; omega⟩

private theorem exp_to_finsupp_box_index {s : ℕ} (D : ℕ) (v : Fin s → ℤ)
    (hWitness : ∀ j, -(D : ℤ) ≤ v j ∧ v j < D) : centeredIntegerVector D (boxIndex D v hWitness) = v := by
  funext j
  have := hWitness j
  simp only [centeredIntegerVector, boxIndex]
  omega

private def reductionPolynomial {K : Type} [Field K] {s m : ℕ} (D : ℕ) (c : Fin m → K)
    (e : Fin m → Fin s → ℤ) : ℕ → (Fin s → ℤ) → (Fin s → Fin (2 * D)) → K[X]
  | 0, _ => 0
  | n + 1, v =>
    if hWitness : ∀ j, -(D : ℤ) ≤ v j ∧ v j < D then Pi.single (boxIndex D v hWitness) 1
    else if hu : ∃ j, (D : ℤ) ≤ v j then fun b =>
      reductionPolynomial D c e n (v + Pi.single hu.choose (-(2 * D : ℤ))) b +
        ∑ i, C (-(e i hu.choose : K) * c i) * X *
          reductionPolynomial D c e n (v + Pi.single hu.choose (-(D : ℤ)) + e i) b
    else if hd : ∃ j, v j < -(D : ℤ) then fun b =>
      reductionPolynomial D c e n (v + Pi.single hd.choose (2 * D : ℤ)) b +
        ∑ i, C ((e i hd.choose : K) * c i) * X *
          reductionPolynomial D c e n (v + Pi.single hd.choose (D : ℤ) + e i) b
    else 0

private theorem eval_reduction_step_sum {K : Type} [Field K] {m : ℕ} {β : Type} [Fintype β]
    (σ : K →+* ℂ) (u : ℂ) (P : β → K[X]) (Q : Fin m → β → K[X]) (a : Fin m → K) (y : β → ℂ) :
    ∑ b, (P b + ∑ i, C (a i) * X * Q i b).eval₂ σ u * y b =
      ∑ b, (P b).eval₂ σ u * y b + ∑ i, σ (a i) * u * ∑ b, (Q i b).eval₂ σ u * y b := by
  simp only [eval₂_add, eval₂_finsetSum, eval₂_mul, eval₂_C, eval₂_X, add_mul,
    Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun b _ => by ring

private theorem eval_reduction_eq_laurent_monomial {K : Type} [Field K] {s m : ℕ} (D D₀ : ℕ)
    (hD : (D : ℤ) = 2 * s * D₀ + 1) (σ : K →+* ℂ) (c : Fin m → K) (e : Fin m → Fin s → ℤ)
    (he : ∀ i j, |e i j| ≤ D₀) (u : ℂ) (x : Fin s → ℂ) (hx : ∀ j, x j ≠ 0)
    (hrel : ∀ j, x j ^ (D : ℤ) - x j ^ (-(D : ℤ)) =
      -u * ∑ i, (e i j : ℂ) * σ (c i) * monomialEval x (e i)) :
    ∀ (n : ℕ) (v : Fin s → ℤ), reductionMeasure D v < n →
      ∑ b, (reductionPolynomial D c e n v b).eval₂ σ u * monomialEval x (centeredIntegerVector D b) =
        monomialEval x v := by
  intro n
  induction n with
  | zero =>
    intro v hWitness
    have := reduction_measure_nonneg D v
    push_cast at hWitness
    omega
  | succ n ih =>
    intro v hWitness
    have hD1 : 1 ≤ D := by
      have h0 : (0 : ℤ) ≤ 2 * s * D₀ := by positivity
      have h1 : (1 : ℤ) ≤ D := by linarith
      exact_mod_cast h1
    have hMeasureLeN : reductionMeasure D v ≤ n := by push_cast at hWitness; omega
    rw [reductionPolynomial]
    split_ifs with hBound137 hu hd
    · rw [Finset.sum_eq_single (boxIndex D v hBound137)]
      · simp [exp_to_finsupp_box_index]
      · intro b _ hb
        simp [Pi.single_eq_of_ne hb]
      · simp
    · rw [eval_reduction_step_sum]
      have hj : (D : ℤ) ≤ v hu.choose := hu.choose_spec
      generalize hu.choose = j at hj ⊢
      have hMeasureLt := measure_sub_twice_side_lt D hD1 v j hj
      have hShiftLt := fun i => measure_sub_side_add_shift_lt D D₀ hD v (e i) j hj (he i)
      rw [ih _ (lt_of_lt_of_le hMeasureLt hMeasureLeN)]
      have hRec4 := fun i => ih _ (lt_of_lt_of_le (hShiftLt i) hMeasureLeN)
      simp only [hRec4]
      have hP : monomialEval x v =
          monomialEval x (v + Pi.single j (-(D : ℤ))) * x j ^ (D : ℤ) := by
        rw [← laurent_monomial_single x j, ← laurent_monomial_add hx, add_assoc, ← Pi.single_add]
        simp
      have hM : monomialEval x (v + Pi.single j (-(2 * D : ℤ))) =
          monomialEval x (v + Pi.single j (-(D : ℤ))) * x j ^ (-(D : ℤ)) := by
        rw [← laurent_monomial_single x j, ← laurent_monomial_add hx, add_assoc, ← Pi.single_add]
        congr 3
        ring
      have hr : x j ^ (D : ℤ) = x j ^ (-(D : ℤ)) +
          -u * ∑ i, (e i j : ℂ) * σ (c i) * monomialEval x (e i) := by
        rw [← hrel j]
        ring
      rw [hP, hM, hr]
      simp only [laurent_monomial_add hx, map_mul, map_neg, map_intCast, mul_add, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by ring
    · rw [eval_reduction_step_sum]
      have hj : v hd.choose < -(D : ℤ) := hd.choose_spec
      generalize hd.choose = j at hj ⊢
      have hMeasureLt := measure_add_twice_side_lt D hD1 v j hj
      have hShiftLt := fun i => measure_add_side_add_shift_lt D D₀ hD v (e i) j hj (he i)
      rw [ih _ (lt_of_lt_of_le hMeasureLt hMeasureLeN)]
      have hRec4 := fun i => ih _ (lt_of_lt_of_le (hShiftLt i) hMeasureLeN)
      simp only [hRec4]
      have hP : monomialEval x v =
          monomialEval x (v + Pi.single j (D : ℤ)) * x j ^ (-(D : ℤ)) := by
        rw [← laurent_monomial_single x j, ← laurent_monomial_add hx, add_assoc, ← Pi.single_add]
        simp
      have hM : monomialEval x (v + Pi.single j (2 * D : ℤ)) =
          monomialEval x (v + Pi.single j (D : ℤ)) * x j ^ (D : ℤ) := by
        rw [← laurent_monomial_single x j, ← laurent_monomial_add hx, add_assoc, ← Pi.single_add]
        congr 3
        ring
      have hr : x j ^ (-(D : ℤ)) = x j ^ (D : ℤ) +
          u * ∑ i, (e i j : ℂ) * σ (c i) * monomialEval x (e i) := by
        have := hrel j
        linear_combination -this
      rw [hP, hM, hr]
      simp only [laurent_monomial_add hx, map_mul, map_intCast, mul_add, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by ring
    · exfalso
      apply hBound137
      intro j
      constructor
      · by_contra h
        exact hd ⟨j, by omega⟩
      · by_contra h
        exact hu ⟨j, by omega⟩

private theorem nat_degree_reduction_step_le {K : Type} [Field K] {m : ℕ} (n : ℕ) (P : K[X])
    (Q : Fin m → K[X]) (a : Fin m → K) (hP : P.natDegree ≤ n) (hQ : ∀ i, (Q i).natDegree ≤ n) :
    (P + ∑ i, C (a i) * X * Q i).natDegree ≤ n + 1 := by
  refine (natDegree_add_le _ _).trans (max_le (hP.trans (Nat.le_succ n)) ?_)
  refine natDegree_sum_le_of_forall_le _ _ fun i _ => natDegree_mul_le.trans ?_
  have h1 : (C (a i) * X : K[X]).natDegree ≤ 1 := natDegree_mul_le.trans (by simp)
  have h2 := hQ i
  omega

private theorem reduction_polynomial_nat_degree_le {K : Type} [Field K] {s m : ℕ} (D : ℕ) (c : Fin m → K)
    (e : Fin m → Fin s → ℤ) :
    ∀ (n : ℕ) (v : Fin s → ℤ) (b : Fin s → Fin (2 * D)), (reductionPolynomial D c e n v b).natDegree ≤ n := by
  intro n
  induction n with
  | zero => intro v b; simp [reductionPolynomial]
  | succ n ih =>
    intro v b
    rw [reductionPolynomial]
    split_ifs with hBound137 hu hd
    · rw [Pi.single_apply]
      split_ifs <;> simp
    · exact nat_degree_reduction_step_le n _ _ _ (ih _ _) fun i => ih _ _
    · exact nat_degree_reduction_step_le n _ _ _ (ih _ _) fun i => ih _ _
    · simp

private theorem scalar_height_zero_le_zero {K : Type} [Field K] [NumberField K] : scalarHeight (0 : K) ≤ 0 := by
  have := (scalar_height_basic_facts K).1 Unit ∅ fun _ => (0 : K)
  simpa using this

private theorem scalar_height_one_le_zero {K : Type} [Field K] [NumberField K] : scalarHeight (1 : K) ≤ 0 := by
  have := (scalar_height_basic_facts K).2.1 Unit ∅ fun _ => (0 : K)
  simpa using this

private theorem scalar_height_int_mul_le {K : Type} [Field K] [NumberField K] (z : ℤ) (D₀ : ℕ)
    (hz : |z| ≤ D₀) (y : K) : scalarHeight ((z : K) * y) ≤ D₀ + scalarHeight y := by
  have h0 := ((scalar_height_bounds_of_identities normalized_log_height_identities) K (z : K) y).1
  have h1 := (scalar_height_basic_facts K).2.2.2.1 z
  have h2 := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < |(z : ℝ)| + 1)
  have h3 : |(z : ℝ)| ≤ D₀ := by exact_mod_cast hz
  linarith

private theorem log_two_le_one2 : Real.log 2 ≤ 1 :=
  Real.log_two_lt_d9.le.trans (by norm_num)

private theorem reduction_step_coeff_height_le {K : Type} [Field K] [NumberField K] {m : ℕ} (P : K[X])
    (Q : Fin m → K[X]) (a : Fin m → K) (F A : ℝ) (hF : 0 ≤ F) (hA : 0 ≤ A)
    (hP : ∀ l, scalarHeight (P.coeff l) ≤ F) (hQ : ∀ i l, scalarHeight ((Q i).coeff l) ≤ F)
    (ha : ∀ i, scalarHeight (a i) ≤ A) (l : ℕ) :
    scalarHeight ((P + ∑ i, C (a i) * X * Q i).coeff l) ≤ (m + 1) * (F + A + 1) := by
  have hmul := fun y z : K => (scalar_height_bounds_of_identities normalized_log_height_identities) K y z
  have hXQCoeffLe : ∀ i, scalarHeight ((X * Q i).coeff l) ≤ F := fun i => by
    cases l with
    | zero => rw [coeff_X_mul_zero]; exact scalar_height_zero_le_zero.trans hF
    | succ l => rw [coeff_X_mul]; exact hQ i l
  have hCoeffHeight10 : ∀ i, scalarHeight (a i * (X * Q i).coeff l) ≤ A + F := fun i =>
    (hmul _ _).1.trans (add_le_add (ha i) (hXQCoeffLe i))
  have hsum := (scalar_height_basic_facts K).1 (Fin m) Finset.univ
    (fun i => a i * (X * Q i).coeff l)
  simp only [Finset.card_univ, Fintype.card_fin] at hsum
  have hcoeff : (P + ∑ i, C (a i) * X * Q i).coeff l =
      P.coeff l + ∑ i, a i * (X * Q i).coeff l := by
    simp only [coeff_add, finsetSum_coeff, mul_assoc, coeff_C_mul]
  rw [hcoeff]
  have h1 := (hmul (P.coeff l) (∑ i, a i * (X * Q i).coeff l)).2
  have h2 : ∑ i, scalarHeight (a i * (X * Q i).coeff l) ≤ m * (A + F) := by
    have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hCoeffHeight10 i
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    linarith
  have hLogTwoLeOne := log_two_le_one2
  have h3 : (m : ℝ) * Real.log 2 ≤ m := mul_le_of_le_one_right (Nat.cast_nonneg m) log_two_le_one2
  have h4 := hP l
  nlinarith

private theorem reduction_coeff_height_le {K : Type} [Field K] [NumberField K] {s m : ℕ}
    (D D₀ h : ℕ) (c : Fin m → K) (e : Fin m → Fin s → ℤ) (he : ∀ i j, |e i j| ≤ D₀)
    (hc : ∀ i, scalarHeight (c i) ≤ h) :
    ∀ (n : ℕ) (v : Fin s → ℤ) (b : Fin s → Fin (2 * D)) (l : ℕ),
      scalarHeight ((reductionPolynomial D c e n v b).coeff l) ≤ n * ((m : ℝ) + 1) ^ n * (h + D₀ + 1) := by
  intro n
  induction n with
  | zero => intro v b l; simpa [reductionPolynomial] using scalar_height_zero_le_zero
  | succ n ih =>
    intro v b l
    have hF : (0 : ℝ) ≤ n * ((m : ℝ) + 1) ^ n * (h + D₀ + 1) := by positivity
    have hB : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) * ((m : ℝ) + 1) ^ (n + 1) * (h + D₀ + 1) := by positivity
    have hProductBound : ((m : ℝ) + 1) * (n * ((m : ℝ) + 1) ^ n * (h + D₀ + 1) + (D₀ + h) + 1) ≤
        ((n + 1 : ℕ) : ℝ) * ((m : ℝ) + 1) ^ (n + 1) * (h + D₀ + 1) := by
      have h1 : (1 : ℝ) ≤ ((m : ℝ) + 1) ^ n :=
        one_le_pow₀ (by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)])
      have h2 : (0 : ℝ) ≤ (h : ℝ) + D₀ + 1 := by positivity
      have h3 : (0 : ℝ) ≤ (m : ℝ) + 1 := by positivity
      push_cast
      rw [pow_succ]
      nlinarith [mul_le_mul_of_nonneg_left h1 (mul_nonneg h3 h2)]
    rw [reductionPolynomial]
    split_ifs with hBound137 hu hd
    · rw [Pi.single_apply]
      split_ifs
      · rw [coeff_one]
        split_ifs
        · exact scalar_height_one_le_zero.trans hB
        · exact scalar_height_zero_le_zero.trans hB
      · rw [coeff_zero]
        exact scalar_height_zero_le_zero.trans hB
    · refine (reduction_step_coeff_height_le _ _ _ _ (D₀ + h) hF (by positivity) (fun l => ih _ _ l)
        (fun i l => ih _ _ l) (fun i => ?_) l).trans hProductBound
      have := scalar_height_int_mul_le (-e i hu.choose) D₀ (by rw [abs_neg]; exact he _ _) (c i)
      push_cast at this
      linarith [hc i]
    · refine (reduction_step_coeff_height_le _ _ _ _ (D₀ + h) hF (by positivity) (fun l => ih _ _ l)
        (fun i l => ih _ _ l) (fun i => ?_) l).trans hProductBound
      have := scalar_height_int_mul_le (e i hd.choose) D₀ (he _ _) (c i)
      linarith [hc i]
    · rw [Pi.zero_apply, coeff_zero]
      exact scalar_height_zero_le_zero.trans hB

theorem exists_bounded_laurent_mul_matrix : CriticalValueEigenmatrixSpec := by
  intro K _ _ σ s m D₀ h c e he hc
  have hD : ((exponentRange s D₀ : ℕ) : ℤ) = 2 * s * D₀ + 1 := by simp [exponentRange]
  refine ⟨fun a b => ∑ i, C (c i) * reductionPolynomial (exponentRange s D₀) c e (monomialCountBound s D₀)
    (centeredIntegerVector (exponentRange s D₀) a + e i) b, ?_, ?_, ?_⟩
  · intro a b
    exact natDegree_sum_le_of_forall_le _ _ fun i _ =>
      (natDegree_C_mul_le _ _).trans (reduction_polynomial_nat_degree_le _ _ _ _ _ _)
  · intro a b l
    have hR := reduction_coeff_height_le (exponentRange s D₀) D₀ h c e he hc (monomialCountBound s D₀)
    simp only [finsetSum_coeff, coeff_C_mul]
    have hCoeffHeight10 : ∀ i, scalarHeight (c i * (reductionPolynomial (exponentRange s D₀) c e (monomialCountBound s D₀)
        (centeredIntegerVector (exponentRange s D₀) a + e i) b).coeff l) ≤
        h + monomialCountBound s D₀ * ((m : ℝ) + 1) ^ monomialCountBound s D₀ * (h + D₀ + 1) :=
      fun i => ((scalar_height_bounds_of_identities normalized_log_height_identities) K _ _).1.trans
        (add_le_add (hc i) (hR _ _ _))
    have hsum := (scalar_height_basic_facts K).1 (Fin m) Finset.univ (fun i => c i *
      (reductionPolynomial (exponentRange s D₀) c e (monomialCountBound s D₀)
        (centeredIntegerVector (exponentRange s D₀) a + e i) b).coeff l)
    simp only [Finset.card_univ, Fintype.card_fin] at hsum
    have h2 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hCoeffHeight10 i
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
    have h3 : (m : ℝ) * Real.log 2 ≤ m :=
      mul_le_of_le_one_right (Nat.cast_nonneg m) log_two_le_one2
    have hP : (0 : ℝ) ≤ ((m : ℝ) + 1) ^ monomialCountBound s D₀ := by positivity
    have hBound137 : (h : ℝ) + monomialCountBound s D₀ * ((m : ℝ) + 1) ^ monomialCountBound s D₀ * (h + D₀ + 1)
        + 1 ≤ ((m : ℝ) + 1) ^ monomialCountBound s D₀ * (monomialCountBound s D₀ * (h + D₀ + 1) + 1)
          + h + 1 := by nlinarith
    have hout := mul_le_mul_of_nonneg_left hBound137 (Nat.cast_nonneg (α := ℝ) m)
    unfold coeffHeightBound
    push_cast
    nlinarith
  · intro u x hx hrel a
    simp only [eval_map, eval₂_finsetSum, eval₂_mul, eval₂_C, Finset.sum_mul]
    rw [Finset.sum_comm]
    simp only [mul_assoc, ← Finset.mul_sum]
    have hi : ∀ i, ∑ b, (reductionPolynomial (exponentRange s D₀) c e (monomialCountBound s D₀)
        (centeredIntegerVector (exponentRange s D₀) a + e i) b).eval₂ σ u *
          monomialEval x (centeredIntegerVector (exponentRange s D₀) b) =
        monomialEval x (centeredIntegerVector (exponentRange s D₀) a + e i) := fun i =>
      eval_reduction_eq_laurent_monomial (exponentRange s D₀) D₀ hD σ c e he u x hx hrel _ _
        (shifted_box_measure_lt_total_bound D₀ a (e i) (he i))
    simp only [hi]
    unfold laurentPolyEval
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by rw [laurent_monomial_add hx]; ring

end ArithmeticCore.Roth2.Subspace2
