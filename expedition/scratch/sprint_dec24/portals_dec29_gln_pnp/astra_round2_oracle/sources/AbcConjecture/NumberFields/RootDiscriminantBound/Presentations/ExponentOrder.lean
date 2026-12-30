import AbcConjecture.NumberFields.RootDiscriminantBound.JetFlag

namespace AbcNumberFields.DegreeFree

open Finset

private lemma mem_exps_iff {r m : ℕ} {μ : Fin r →₀ ℕ} :
    μ ∈ exps r m ↔ 1 ≤ μ.degree ∧ μ.degree < m := by
  simp only [exps, mem_biUnion, mem_Ico, mem_finsuppAntidiag, subset_univ, and_true]
  constructor
  · rintro ⟨k, hk, hμ⟩
    have hd : μ.degree = k := (Finsupp.degree_eq_sum μ).trans hμ
    rw [hd]
    exact hk
  · intro h
    exact ⟨μ.degree, h, (Finsupp.degree_eq_sum μ).symm⟩

private lemma apply_le_degree {r : ℕ} (μ : Fin r →₀ ℕ) (i : Fin r) : μ i ≤ μ.degree := by
  rw [Finsupp.degree_eq_sum]
  exact single_le_sum (fun j _ => Nat.zero_le (μ j)) (mem_univ i)

private lemma lt_mul_add {x x' c c' B : ℕ} (hx : x < x') (hc : c < B) :
    x * B + c < x' * B + c' :=
  calc x * B + c < x * B + B := by omega
    _ = (x + 1) * B := by ring
    _ ≤ x' * B := Nat.mul_le_mul_right B hx
    _ ≤ x' * B + c' := Nat.le_add_right _ _

private def orderKey {r : ℕ} (m : ℕ) (i₁ i₂ : Fin r) (μ : Fin r →₀ ℕ) : ℕ :=
  ((m - (μ.degree - μ i₁)) * (m + 1) + (m - μ i₂)) * (m + 1) + μ i₁

private lemma orderKey_lt {r m : ℕ} {i₁ i₂ : Fin r} {μ ν : Fin r →₀ ℕ} (hμ : μ ∈ exps r m)
    (hν : ν ∈ exps r m) (h : Earlier i₁ i₂ ν μ) : orderKey m i₁ i₂ ν < orderKey m i₁ i₂ μ := by
  have hμm := (mem_exps_iff.1 hμ).2
  have hνm := (mem_exps_iff.1 hν).2
  have hμ₁ := apply_le_degree μ i₁
  have hμ₂ := apply_le_degree μ i₂
  have hν₁ := apply_le_degree ν i₁
  have hν₂ := apply_le_degree ν i₂
  unfold orderKey
  rcases h with (h | ⟨h₁, h₂⟩) | ⟨h₁, h₂, h₃⟩
  · exact lt_mul_add (lt_mul_add (by omega) (by omega)) (by omega)
  · rw [h₁]
    exact lt_mul_add (by omega) (by omega)
  · rw [h₁, h₂]
    omega

private def swapExp {r : ℕ} (i₁ i₂ : Fin r) (μ : Fin r →₀ ℕ) : Fin r →₀ ℕ :=
  Finsupp.equivMapDomain (Equiv.swap i₁ i₂) μ

private lemma swapExp_apply {r : ℕ} (i₁ i₂ : Fin r) (μ : Fin r →₀ ℕ) (j : Fin r) :
    swapExp i₁ i₂ μ j = μ (Equiv.swap i₁ i₂ j) := by
  simp [swapExp, Finsupp.equivMapDomain_apply]

private lemma degree_swapExp {r : ℕ} (i₁ i₂ : Fin r) (μ : Fin r →₀ ℕ) :
    (swapExp i₁ i₂ μ).degree = μ.degree := by
  simp only [Finsupp.degree_eq_sum, swapExp_apply]
  exact Equiv.sum_comp (Equiv.swap i₁ i₂) (fun j => μ j)

private lemma swapExp_swapExp {r : ℕ} (i₁ i₂ : Fin r) (μ : Fin r →₀ ℕ) :
    swapExp i₁ i₂ (swapExp i₁ i₂ μ) = μ := by
  ext j
  simp [swapExp_apply]

private def expsUpTo (r k : ℕ) : Finset (Fin r →₀ ℕ) :=
  (range (k + 1)).biUnion fun j => finsuppAntidiag univ j

private lemma mem_expsUpTo_iff {r k : ℕ} {μ : Fin r →₀ ℕ} :
    μ ∈ expsUpTo r k ↔ μ.degree ≤ k := by
  simp only [expsUpTo, mem_biUnion, mem_range, mem_finsuppAntidiag, subset_univ, and_true]
  constructor
  · rintro ⟨j, hj, hμ⟩
    have hd : μ.degree = j := (Finsupp.degree_eq_sum μ).trans hμ
    omega
  · intro h
    exact ⟨μ.degree, by omega, (Finsupp.degree_eq_sum μ).symm⟩

private lemma card_expsUpTo_le (r k : ℕ) : (expsUpTo r k).card ≤ (r + 1) ^ k := by
  induction k with
  | zero =>
    have hsub : expsUpTo r 0 ⊆ {0} := by
      intro μ hμ
      rw [mem_expsUpTo_iff, Finsupp.degree_eq_sum, Nat.le_zero, sum_eq_zero_iff] at hμ
      rw [mem_singleton]
      ext j
      simpa using hμ j (mem_univ j)
    simpa using card_le_card hsub
  | succ k ih =>
    have hsub : expsUpTo r (k + 1) ⊆ ((univ : Finset (Option (Fin r))) ×ˢ expsUpTo r k).image
        fun p => p.2 + p.1.elim 0 fun i => Finsupp.single i 1 := by
      intro μ hμ
      rw [mem_expsUpTo_iff] at hμ
      rw [mem_image]
      by_cases hk : μ.degree ≤ k
      · exact ⟨(none, μ), mem_product.2 ⟨mem_univ _, mem_expsUpTo_iff.2 hk⟩, by simp⟩
      · have hne : ∃ i, μ i ≠ 0 := by
          by_contra hall
          simp only [not_exists, not_not] at hall
          rw [Finsupp.degree_eq_sum, sum_eq_zero fun i _ => hall i] at hk
          omega
        obtain ⟨i, hi⟩ := hne
        have hle : Finsupp.single i 1 ≤ μ := Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hi)
        have hadd : μ - Finsupp.single i 1 + Finsupp.single i 1 = μ := tsub_add_cancel_of_le hle
        have hdeg : (μ - Finsupp.single i 1).degree + 1 = μ.degree := by
          conv_rhs => rw [← hadd]
          rw [map_add, Finsupp.degree_single]
        have hν : μ - Finsupp.single i 1 ∈ expsUpTo r k := mem_expsUpTo_iff.2 (by omega)
        refine ⟨(some i, μ - Finsupp.single i 1), mem_product.2 ⟨mem_univ _, hν⟩, ?_⟩
        simpa using hadd
    calc (expsUpTo r (k + 1)).card ≤ _ := card_le_card hsub
      _ ≤ _ := card_image_le
      _ = (r + 1) * (expsUpTo r k).card := by simp [card_product]
      _ ≤ (r + 1) * (r + 1) ^ k := Nat.mul_le_mul_left _ ih
      _ = (r + 1) ^ (k + 1) := by ring

private lemma eq_single_of_degree_eq {r : ℕ} {i₁ : Fin r} {μ : Fin r →₀ ℕ}
    (h : μ.degree = μ i₁) : μ = Finsupp.single i₁ (μ i₁) := by
  rw [Finsupp.degree_eq_sum, ← add_sum_erase _ _ (mem_univ i₁)] at h
  have hz := sum_eq_zero_iff.1 (show ∑ j ∈ univ.erase i₁, μ j = 0 by omega)
  ext j
  by_cases hj : j = i₁
  · subst hj
    simp
  · rw [Finsupp.single_eq_of_ne hj]
    exact hz j (mem_erase.2 ⟨hj, mem_univ j⟩)

theorem orderFacts : OrderFacts := by
  intro r m i₁ i₂
  refine ⟨?_, ?_, ?_, ?_⟩
  · classical
    let E := exps r m
    let code : (Fin r →₀ ℕ) → ℕ := fun μ => if h : μ ∈ E then (E.equivFin ⟨μ, h⟩ : ℕ) else 0
    have hcode : ∀ μ ∈ E, code μ < E.card := by
      intro μ hμ
      simp only [code, hμ, ↓reduceDIte]
      exact (E.equivFin ⟨μ, hμ⟩).isLt
    refine ⟨fun μ => orderKey m i₁ i₂ μ * E.card + code μ, ?_, ?_⟩
    · intro μ hμ ν hν h
      have hkey : orderKey m i₁ i₂ μ = orderKey m i₁ i₂ ν := by
        rcases lt_trichotomy (orderKey m i₁ i₂ μ) (orderKey m i₁ i₂ ν) with hlt | heq | hgt
        · exact absurd h (ne_of_lt (lt_mul_add hlt (hcode μ hμ)))
        · exact heq
        · exact absurd h (ne_of_gt (lt_mul_add hgt (hcode ν hν)))
      have hc : code μ = code ν := by
        simp only [hkey] at h
        omega
      simp only [code, show μ ∈ E from hμ, show ν ∈ E from hν, ↓reduceDIte] at hc
      have := E.equivFin.injective (Fin.ext hc)
      exact congrArg Subtype.val this
    · intro μ hμ ν hν h
      exact lt_mul_add (orderKey_lt hμ hν h) (hcode ν hν)
  · simp only [mul_sub, sum_sub_distrib, sub_eq_zero]
    refine sum_nbij' (swapExp i₁ i₂) (swapExp i₁ i₂) ?_ ?_ ?_ ?_ ?_
    · intro μ hμ
      rw [mem_exps_iff, degree_swapExp]
      exact mem_exps_iff.1 hμ
    · intro μ hμ
      rw [mem_exps_iff, degree_swapExp]
      exact mem_exps_iff.1 hμ
    · intro μ _
      exact swapExp_swapExp i₁ i₂ μ
    · intro μ _
      exact swapExp_swapExp i₁ i₂ μ
    · intro μ _
      rw [degree_swapExp, swapExp_apply, Equiv.swap_apply_right]
  · calc (exps r m).card ≤ (expsUpTo r m).card := by
          refine card_le_card fun μ hμ => mem_expsUpTo_iff.2 ?_
          exact (mem_exps_iff.1 hμ).2.le
      _ ≤ (r + 1) ^ m := card_expsUpTo_le r m
  · have hsub : (exps r m).filter (fun μ => μ.degree = μ i₁) ⊆
        (Ico 1 m).image fun k => Finsupp.single i₁ k := by
      intro μ hμ
      rw [mem_filter] at hμ
      obtain ⟨hμe, hdeg⟩ := hμ
      rw [mem_image]
      refine ⟨μ i₁, ?_, (eq_single_of_degree_eq hdeg).symm⟩
      rw [mem_Ico, ← hdeg]
      exact mem_exps_iff.1 hμe
    calc _ ≤ _ := card_le_card hsub
      _ ≤ (Ico 1 m).card := card_image_le
      _ ≤ m := by simp

theorem orderFacts_holds : OrderFacts := orderFacts

end AbcNumberFields.DegreeFree
