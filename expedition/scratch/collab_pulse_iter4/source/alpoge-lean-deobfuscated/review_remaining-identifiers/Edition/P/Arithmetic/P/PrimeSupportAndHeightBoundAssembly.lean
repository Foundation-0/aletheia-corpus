/- Reading edition
Combines prime support estimates, height averaging and a strict coefficient inequality
under hyperbolicity to derive the final archimedean expansion bound.
-/

module

public import P.Arithmetic.U.UltrafilterDescentForReciprocalHeights

@[expose] public section

noncomputable section

namespace ArithmeticCore.ReciprocalDifferenceHeights

open NumberField Height IsDedekindDomain Real Module ArithmeticCore.ProjectiveVanishingOrders

namespace HeightBoundFromPrimeEstimates

variable {L : Type} [Field L] [NumberField L]

theorem prime_log_sum_nonneg (S : Set (HeightOneSpectrum (𝓞 L))) : 0 ≤ placeLogNormSum S :=
  finsum_nonneg fun _ => finsum_nonneg fun _ => Real.log_natCast_nonneg _

theorem prime_log_sum_union_le {S₁ S₂ : Set (HeightOneSpectrum (𝓞 L))} (h₁ : S₁.Finite) (h₂ : S₂.Finite) :
    placeLogNormSum (S₁ ∪ S₂) ≤ placeLogNormSum S₁ + placeLogNormSum S₂ := by
  have h := finsum_mem_union_inter (f := logNorm2) h₁ h₂
  have h0 := prime_log_sum_nonneg (S₁ ∩ S₂)
  unfold placeLogNormSum at *
  linarith

theorem prime_log_sum_mono {S₁ S₂ : Set (HeightOneSpectrum (𝓞 L))} (h₂ : S₂.Finite) (h : S₁ ⊆ S₂) :
    placeLogNormSum S₁ ≤ placeLogNormSum S₂ := by
  have hu := finsum_mem_union (f := logNorm2) (Set.disjoint_sdiff_right : Disjoint S₁ (S₂ \ S₁))
    (h₂.subset h) (h₂.subset Set.sdiff_subset)
  rw [Set.union_sdiff_cancel h] at hu
  have h0 := prime_log_sum_nonneg (S₂ \ S₁)
  unfold placeLogNormSum at *
  linarith

theorem prime_log_sum_biunion_le {ι : Type} (s : Finset ι) (P : ι → Set (HeightOneSpectrum (𝓞 L)))
    (hP : ∀ i ∈ s, (P i).Finite) : placeLogNormSum (⋃ i ∈ s, P i) ≤ ∑ i ∈ s, placeLogNormSum (P i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [placeLogNormSum]
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    have hs : ∀ i ∈ s, (P i).Finite := fun i hi => hP i (Finset.mem_insert_of_mem hi)
    have hU : (⋃ i ∈ s, P i).Finite := s.finite_toSet.biUnion hs
    have h := prime_log_sum_union_le (hP a (Finset.mem_insert_self a s)) hU
    linarith [ih hs]

theorem finite_difference_support (hF : FiniteVanishingOrderSupport) {k : ℕ} (ρ : Fin (k + 1) → L) {x : L}
    (hx : rootDifferenceProduct4 ρ x ≠ 0) : (pointDifferencePlaces ρ x).Finite := by
  have h : pointDifferencePlaces ρ x = ⋃ a, {v | projectiveVanishingOrder v (x - prependZero ρ a) ≠ 0} := by
    ext v
    simp [pointDifferencePlaces]
  rw [h]
  exact Set.finite_iUnion fun a => hF L _ (Finset.prod_ne_zero_iff.mp hx a (Finset.mem_univ a))

theorem finite_bad_primes (hF : FiniteVanishingOrderSupport) {k : ℕ} (ρ : Fin (k + 1) → L) (hρ : IsNormalizedRootConfiguration ρ) :
    (badRootPlaces ρ).Finite := by
  have h : badRootPlaces ρ ⊆ ⋃ a, ⋃ b, {v | a ≠ b ∧ projectiveVanishingOrder v (prependZero ρ a - prependZero ρ b) ≠ 0} := by
    rintro v ⟨a, b, hab, hWitness⟩
    exact Set.mem_iUnion₂.mpr ⟨a, b, hab, hWitness⟩
  refine Set.Finite.subset (Set.finite_iUnion fun a => Set.finite_iUnion fun b => ?_) h
  by_cases hab : a = b
  · simp [hab]
  · exact (hF L _ (sub_ne_zero.mpr (hρ.2.ne hab))).subset fun v hWitness => hWitness.2

theorem prime_log_sum_le_base_add_new (hF : FiniteVanishingOrderSupport) {k n : ℕ} (ρ : Fin (k + 1) → L) (hρ : IsNormalizedRootConfiguration ρ)
    {x₀ : L} (hx₀ : rootDifferenceProduct4 ρ x₀ ≠ 0) (x : Fin n → L) (hx : ∀ i, rootDifferenceProduct4 ρ (x i) ≠ 0) :
    placeLogNormSum (badRootPlaces ρ ∪ ⋃ i, pointDifferencePlaces ρ (x i)) ≤ placeLogNormSum (badRootPlaces ρ ∪ pointDifferencePlaces ρ x₀) +
      ∑ i, placeLogNormSum (pointDifferencePlaces ρ (x i) \ (badRootPlaces ρ ∪ pointDifferencePlaces ρ x₀)) := by
  set S := badRootPlaces ρ ∪ pointDifferencePlaces ρ x₀
  have hS : S.Finite := (finite_bad_primes hF ρ hρ).union (finite_difference_support hF ρ hx₀)
  have hP : ∀ i ∈ (Finset.univ : Finset (Fin n)), (pointDifferencePlaces ρ (x i) \ S).Finite :=
    fun i _ => (finite_difference_support hF ρ (hx i)).subset Set.sdiff_subset
  have hU : (⋃ i ∈ (Finset.univ : Finset (Fin n)), pointDifferencePlaces ρ (x i) \ S).Finite :=
    Finset.univ.finite_toSet.biUnion hP
  have hsub : badRootPlaces ρ ∪ ⋃ i, pointDifferencePlaces ρ (x i) ⊆
      S ∪ ⋃ i ∈ (Finset.univ : Finset (Fin n)), pointDifferencePlaces ρ (x i) \ S := by
    rintro v (hWitness | hWitness)
    · exact Or.inl (Or.inl hWitness)
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hWitness
      by_cases hs : v ∈ S
      · exact Or.inl hs
      · exact Or.inr (Set.mem_biUnion (x := i) (by simp) ⟨hi, hs⟩)
  have h1 := prime_log_sum_mono (hS.union hU) hsub
  have h2 := prime_log_sum_union_le hS hU
  have h3 := prime_log_sum_biunion_le Finset.univ _ hP
  linarith

theorem sum_height_combined_coordinates {k n : ℕ} (ρ : Fin (k + 1) → L) (x : Fin n → L) :
    ∑ j, logHeight₁ (appendRootsAndPoints ρ x j) = ∑ j, logHeight₁ (ρ j) + ∑ i, logHeight₁ (x i) := by
  have h : k + 1 + n = k + n + 1 := by omega
  rw [← Fintype.sum_equiv (finCongr h) (fun j => logHeight₁ (appendRootsAndPoints ρ x (finCongr h j))) _ (fun _ => rfl),
    Fin.sum_univ_add]
  congr 1
  · refine Finset.sum_congr rfl fun j _ => ?_
    have hj : (j : ℕ) ≤ k := Nat.le_of_lt_succ j.isLt
    simp [appendRootsAndPoints, hj]
  · refine Finset.sum_congr rfl fun i _ => ?_
    have hi : ¬ k + 1 + (i : ℕ) ≤ k := by omega
    simp [appendRootsAndPoints, hi]


theorem hyperbolic_choose_bounds {N k : ℕ} (h : Hyperbolic2 N (k + 2)) :
    ((k + 3).choose 2 : ℝ) < ((N / Nat.gcd N (k + 2) * (k + 2).choose 2 : ℕ) : ℝ) ∧
      ((k + 2).choose 2 : ℝ) ≤ ((N / Nat.gcd N (k + 2) * (k + 2).choose 2 : ℕ) : ℝ) ∧
      0 < ((k + 2).choose 2 : ℝ) := by
  obtain ⟨-, hμ⟩ := h
  have h1 : k + 2 - 1 = k + 1 := by omega
  rw [h1] at hμ
  have hE : (k + 3).choose 2 * 2 = (k + 3) * (k + 2) := by
    have := Nat.add_one_mul_choose_eq (k + 2) 1
    simp only [Nat.choose_one_right] at this
    linarith
  have hB : (k + 2).choose 2 * 2 = (k + 2) * (k + 1) := by
    have := Nat.add_one_mul_choose_eq (k + 1) 1
    simp only [Nat.choose_one_right] at this
    linarith
  set μ := N / Nat.gcd N (k + 2)
  have hμ1 : 1 ≤ μ := by
    rcases Nat.eq_zero_or_pos μ with h0 | h0
    · rw [h0] at hμ
      simp at hμ
    · exact h0
  have hlt : (k + 3).choose 2 < μ * (k + 2).choose 2 := by nlinarith
  have hle : (k + 2).choose 2 ≤ μ * (k + 2).choose 2 := Nat.le_mul_of_pos_left _ hμ1
  have hpos : 0 < (k + 2).choose 2 := Nat.choose_pos (by omega)
  exact ⟨by exact_mod_cast hlt, by exact_mod_cast hle, by exact_mod_cast hpos⟩

theorem le_affine_average {n : ℕ} {s α β : ℝ} (f : Fin (n + 1) → ℝ) (h : ∀ i, s ≤ α * f i + β) :
    s ≤ α * ((∑ i, f i) / ((n : ℝ) + 1)) + β := by
  have hs : ∑ _i : Fin (n + 1), s ≤ ∑ i, (α * f i + β) := Finset.sum_le_sum fun i _ => h i
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hs
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
  push_cast at hs
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have he : α * ((∑ i, f i) / ((n : ℝ) + 1)) = α * (∑ i, f i) / ((n : ℝ) + 1) := by ring
  rw [he, ← sub_le_iff_le_add, le_div_iff₀ hpos]
  linarith

theorem normalize_height_inequality {A E B m H l δ : ℝ} (hA : 0 < A) (hBA : B ≤ A) (hl : 0 ≤ l)
    (hδ : δ = (A - E) / A) (h : A * m ≤ E * H + B * l) : m ≤ (1 - δ) * H + l := by
  have he : A * ((1 - δ) * H + l) = E * H + A * l := by
    rw [hδ]
    field_simp
    ring
  have hMulLe := mul_le_mul_of_nonneg_right hBA hl
  exact le_of_mul_le_mul_left (by linarith) hA

theorem absorb_height_error_terms {T U s uErr J M jErr D l e C c κ δ n₁ : ℝ} {k : ℕ} (hδ : 0 < δ)
    (hn : 3 * (|c| + |κ| * (3 * k + 4)) ≤ n₁ * δ) (hn₁ : 1 ≤ n₁) (hT : 0 ≤ T) (hl : 0 ≤ l)
    (h₁ : T ≤ U + δ / (3 * (3 * k + 4)) * J + D + e * C) (h₂ : U ≤ s + uErr)
    (h₃ : uErr ≤ (1 - δ) * T + n₁ * l) (h₄ : s ≤ |c| * (T / n₁) + |c| * e) (h₅ : J ≤ M + jErr)
    (h₆ : M ≤ 3 * (k + 1) * (T / n₁) + 3 * (k + 1) * l) (h₇ : jErr ≤ T + n₁ * l)
    (h₈ : D ≤ |κ| * (3 * k + 4) * (T / n₁) + |κ| * ((3 * k + 4) * l + e)) :
    T ≤ 3 / δ * (|c| * e + n₁ * l + δ / 3 * (n₁ * l) + |κ| * ((3 * k + 4) * l + e) + e * C) := by
  have hn₀ : (0 : ℝ) < n₁ := by linarith
  have ha : n₁ * (T / n₁) = T := by field_simp
  have ha0 : 0 ≤ T / n₁ := div_nonneg hT hn₀.le
  have hDivLeT : T / n₁ ≤ T := div_le_self hT hn₁
  set a := T / n₁
  have hk : (0 : ℝ) < 3 * k + 4 := by positivity
  set ε := δ / (3 * (3 * k + 4)) with hEpsDef
  have hε : ε * (3 * k + 4) = δ / 3 := by
    rw [hEpsDef]
    field_simp
  have hε0 : 0 ≤ ε := by positivity
  have hTripleSuccNonneg : (0 : ℝ) ≤ 3 * (k + 1) := by positivity
  have hJBound : J ≤ (3 * k + 4) * (T + n₁ * l) := by
    have h1 : (3 * (k + 1) : ℝ) * l ≤ 3 * (k + 1) * (n₁ * l) :=
      mul_le_mul_of_nonneg_left (by nlinarith) hTripleSuccNonneg
    have h2 : (3 * (k + 1) : ℝ) * a ≤ 3 * (k + 1) * T := mul_le_mul_of_nonneg_left hDivLeT hTripleSuccNonneg
    linarith
  have hEpsilonJBound : ε * J ≤ δ / 3 * (T + n₁ * l) := by
    calc ε * J ≤ ε * ((3 * k + 4) * (T + n₁ * l)) := mul_le_mul_of_nonneg_left hJBound hε0
      _ = ε * (3 * k + 4) * (T + n₁ * l) := by ring
      _ = δ / 3 * (T + n₁ * l) := by rw [hε]
  have hca : (|c| + |κ| * (3 * k + 4)) * a ≤ δ / 3 * T := by
    have := mul_le_mul_of_nonneg_right hn ha0
    rw [← ha]
    linarith
  have key : δ / 3 * T ≤
      |c| * e + n₁ * l + δ / 3 * (n₁ * l) + |κ| * ((3 * k + 4) * l + e) + e * C := by
    linarith
  rw [div_mul_eq_mul_div, le_div_iff₀ hδ]
  linarith

end HeightBoundFromPrimeEstimates


open HeightBoundFromPrimeEstimates in
theorem height_bound_from_prime_estimates : HeightBoundFromPrimeEstimates := by
  intro hHC hMainBound3 hChartInv hLogLeS hF N k e κ hN
  obtain ⟨c, hc⟩ := hChartInv k
  obtain ⟨boundConst, hBA, hB0⟩ := hyperbolic_choose_bounds hN
  set A : ℝ := ((N / Nat.gcd N (k + 2) * (k + 2).choose 2 : ℕ) : ℝ)
  have hA : 0 < A := hB0.trans_le hBA
  obtain ⟨δ, hDeltaEq⟩ : ∃ δ : ℝ, δ = (A - ((k + 3).choose 2 : ℝ)) / A := ⟨_, rfl⟩
  have hδ : 0 < δ := by
    rw [hDeltaEq]
    exact div_pos (by linarith) hA
  set n : ℕ := ⌈3 * (|c| + |κ| * (3 * k + 4)) / δ⌉₊ with hnEq2
  have hn : 3 * (|c| + |κ| * (3 * k + 4)) ≤ ((n : ℝ) + 1) * δ := by
    have h := Nat.le_ceil (3 * (|c| + |κ| * (3 * k + 4)) / δ)
    rw [← hnEq2, div_le_iff₀ hδ] at h
    nlinarith
  refine ⟨n, δ / (3 * (3 * k + 4)), by positivity, fun C => ⟨3 / δ * (|c| * e + ((n : ℝ) + 1) * (e * log 2) +
    δ / 3 * (((n : ℝ) + 1) * (e * log 2)) + |κ| * ((3 * k + 4) * (e * log 2) + e) + e * C) + e * log 2, ?_⟩⟩
  intro L _ _ hL ρ hρ x₀ x hx₀ hx hXExtra
  have hfin : (finrank ℚ L : ℝ) = e := by rw [hL]
  have hl : (0 : ℝ) ≤ e * log 2 := by positivity
  set l : ℝ := e * log 2
  set T : ℝ := ∑ i, reciprocalDifferenceHeight ρ (x i) with hTDef
  have hRecipHeightNonneg : ∀ i, 0 ≤ reciprocalDifferenceHeight ρ (x i) := fun i => logHeight_nonneg _
  have hT : 0 ≤ T := Finset.sum_nonneg fun i _ => hRecipHeightNonneg i
  have hHeightSumNonneg : 0 ≤ rootHeightSum2 ρ := Finset.sum_nonneg fun j _ => zero_le_logHeight₁ (ρ j)
  have hHeightComparisons : ∀ i, logHeight₁ (x i) ≤ reciprocalDifferenceHeight ρ (x i) + l ∧
      rootHeightSum2 ρ ≤ 3 * (k + 1) * (reciprocalDifferenceHeight ρ (x i) + l) := by
    intro i
    have h := hHC L k ρ (x i) hρ (hx i).1
    rw [hfin] at h
    exact h
  have hOutsidePlacesBound : ∀ i, placeLogNormSum (pointDifferencePlaces ρ (x i) \ (badRootPlaces ρ ∪ pointDifferencePlaces ρ x₀)) ≤
      (1 - δ) * reciprocalDifferenceHeight ρ (x i) + l := by
    intro i
    obtain ⟨z, hz⟩ := (hx i).2.1
    have h := hMainBound3 L N k ρ (x i) x₀ z hρ (hx i).1 hx₀ hz
    rw [hfin] at h
    exact normalize_height_inequality hA hBA hl hDeltaEq h
  have h₃ : ∑ i, placeLogNormSum (pointDifferencePlaces ρ (x i) \ (badRootPlaces ρ ∪ pointDifferencePlaces ρ x₀)) ≤ (1 - δ) * T + ((n : ℝ) + 1) * l := by
    calc _ ≤ ∑ i, ((1 - δ) * reciprocalDifferenceHeight ρ (x i) + l) := Finset.sum_le_sum fun i _ => hOutsidePlacesBound i
      _ = _ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← hTDef]
        simp
  have h₄ : placeLogNormSum (badRootPlaces ρ ∪ pointDifferencePlaces ρ x₀) ≤ |c| * (T / ((n : ℝ) + 1)) + |c| * e := by
    refine le_affine_average (fun i => reciprocalDifferenceHeight ρ (x i)) fun i => ?_
    have h := hc L ρ (x i) x₀ hρ (hx i).1 hx₀ (hx i).2.2.1
    rw [hfin] at h
    have hNonzero : 0 ≤ reciprocalDifferenceHeight ρ (x i) + e := add_nonneg (hRecipHeightNonneg i) (Nat.cast_nonneg e)
    have := mul_le_mul_of_nonneg_right (le_abs_self c) hNonzero
    linarith
  have h₈ : log |(discr L : ℝ)| ≤ |κ| * (3 * k + 4) * (T / ((n : ℝ) + 1)) + |κ| * ((3 * k + 4) * l + e) := by
    refine le_affine_average (fun i => reciprocalDifferenceHeight ρ (x i)) fun i => ?_
    have h := (hx i).2.2.2
    obtain ⟨h1, h2⟩ := hHeightComparisons i
    have hNonzero : 0 ≤ logHeight₁ (x i) + rootHeightSum2 ρ + e := by positivity
    have h3 := mul_le_mul_of_nonneg_right (le_abs_self κ) hNonzero
    have h4 : logHeight₁ (x i) + rootHeightSum2 ρ + e ≤ (3 * k + 4) * reciprocalDifferenceHeight ρ (x i) + ((3 * k + 4) * l + e) := by
      linarith
    have h5 := mul_le_mul_of_nonneg_left h4 (abs_nonneg κ)
    linarith
  have h₆ : rootHeightSum2 ρ ≤ 3 * (k + 1) * (T / ((n : ℝ) + 1)) + 3 * (k + 1) * l := by
    refine le_affine_average (fun i => reciprocalDifferenceHeight ρ (x i)) fun i => ?_
    linarith [(hHeightComparisons i).2]
  have h₇ : ∑ i, logHeight₁ (x i) ≤ T + ((n : ℝ) + 1) * l := by
    calc _ ≤ ∑ i, (reciprocalDifferenceHeight ρ (x i) + l) := Finset.sum_le_sum fun i _ => (hHeightComparisons i).1
      _ = _ := by
        rw [Finset.sum_add_distrib, ← hTDef]
        simp
  have h₅ : logHeight (appendRootsAndPoints ρ x) ≤ rootHeightSum2 ρ + ∑ i, logHeight₁ (x i) := by
    have h0 : appendRootsAndPoints ρ x 0 = 1 := by simpa [appendRootsAndPoints] using hρ.1
    have h := hLogLeS L (appendRootsAndPoints ρ x) h0
    rw [sum_height_combined_coordinates] at h
    exact h
  have h₂ := prime_log_sum_le_base_add_new hF ρ hρ hx₀ x fun i => (hx i).1
  have hbound := absorb_height_error_terms hδ hn (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]) hT hl hXExtra h₂ h₃ h₄ h₅ h₆
    h₇ h₈
  have hx0 : reciprocalDifferenceHeight ρ (x 0) ≤ T := Finset.single_le_sum (fun i _ => hRecipHeightNonneg i) (Finset.mem_univ 0)
  linarith [(hHeightComparisons 0).1]

end ArithmeticCore.ReciprocalDifferenceHeights
