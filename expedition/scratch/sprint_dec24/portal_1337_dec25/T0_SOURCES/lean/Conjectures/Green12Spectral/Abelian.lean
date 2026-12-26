import Conjectures.Green12Spectral.Main
import Conjectures.Green12Spectral.Fourier
import Conjectures.Green12Variance.Link

/-!
# The spectral ladder theorem for subsets of finite abelian groups
-/

open Finset
open scoped BigOperators

namespace Green12Spectral

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- Indicator count of a translate. -/
theorem card_trans (A : Finset G) (x : G) :
    ∑ y : G, (if x + y ∈ A then (1 : ℝ) else 0) = A.card := by
  have h := Fintype.sum_equiv (Equiv.addLeft x) (fun y => if x + y ∈ A then (1 : ℝ) else 0)
    (fun t => if t ∈ A then (1 : ℝ) else 0) (fun y => rfl)
  rw [h]
  simp

/-- The host attached to a nonempty subset `A` of `G`. -/
noncomputable def hostOf (A : Finset G) (hA : A.Nonempty) : Host G G where
  e := fun _ => (Real.sqrt (Fintype.card G))⁻¹
  f := fun _ => (Real.sqrt (Fintype.card G))⁻¹
  W := fun x y => if x + y ∈ A then (Fintype.card G : ℝ) / A.card else 0
  C := (Fintype.card G : ℝ) / A.card
  he := fun _ => by
    have : (0 : ℝ) < Fintype.card G := by
      have : Nonempty G := ⟨hA.choose⟩
      exact_mod_cast Fintype.card_pos
    positivity
  hf := fun _ => by
    have : (0 : ℝ) < Fintype.card G := by
      have : Nonempty G := ⟨hA.choose⟩
      exact_mod_cast Fintype.card_pos
    positivity
  he1 := by
    have : (0 : ℝ) < Fintype.card G := by
      have : Nonempty G := ⟨hA.choose⟩
      exact_mod_cast Fintype.card_pos
    simp only [inv_pow, Real.sq_sqrt this.le, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp
  hf1 := by
    have : (0 : ℝ) < Fintype.card G := by
      have : Nonempty G := ⟨hA.choose⟩
      exact_mod_cast Fintype.card_pos
    simp only [inv_pow, Real.sq_sqrt this.le, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp
  hW0 := fun x y => by
    have hm : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
    have : (0 : ℝ) < Fintype.card G := by
      have : Nonempty G := ⟨hA.choose⟩
      exact_mod_cast Fintype.card_pos
    split_ifs <;> positivity
  hWC := fun x y => by
    have hm : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
    have : (0 : ℝ) < Fintype.card G := by
      have : Nonempty G := ⟨hA.choose⟩
      exact_mod_cast Fintype.card_pos
    split_ifs
    · exact le_rfl
    · positivity
  hrow := fun x => by
    have hm : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
    have hN : (0 : ℝ) < Fintype.card G := by
      have : Nonempty G := ⟨hA.choose⟩
      exact_mod_cast Fintype.card_pos
    have h1 : ∀ y : G, ((Real.sqrt (Fintype.card G))⁻¹) ^ 2 *
        (if x + y ∈ A then (Fintype.card G : ℝ) / A.card else 0) =
        (1 / A.card : ℝ) * (if x + y ∈ A then (1 : ℝ) else 0) := by
      intro y
      simp only [inv_pow, Real.sq_sqrt hN.le]
      split_ifs
      · field_simp
      · simp
    simp_rw [h1]
    rw [← Finset.mul_sum, card_trans]
    field_simp
  hcol := fun y => by
    have hm : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
    have hN : (0 : ℝ) < Fintype.card G := by
      have : Nonempty G := ⟨hA.choose⟩
      exact_mod_cast Fintype.card_pos
    have h1 : ∀ x : G, ((Real.sqrt (Fintype.card G))⁻¹) ^ 2 *
        (if x + y ∈ A then (Fintype.card G : ℝ) / A.card else 0) =
        (1 / A.card : ℝ) * (if y + x ∈ A then (1 : ℝ) else 0) := by
      intro x
      simp only [inv_pow, Real.sq_sqrt hN.le, add_comm x y]
      split_ifs
      · field_simp
      · simp
    simp_rw [h1]
    rw [← Finset.mul_sum, card_trans]
    field_simp

/-- The (uniform-measure) Fourier coefficient of `1_A`. -/
noncomputable def ahat (A : Finset G) (χ : AddChar G ℂ) : ℂ :=
  (1 / (Fintype.card G : ℂ)) * ∑ a ∈ A, (starRingEnd ℂ) (χ a)

/-- The centred normalised indicator. -/
noncomputable def gA (A : Finset G) (t : G) : ℝ :=
  (if t ∈ A then (Fintype.card G : ℝ) / A.card else 0) - 1

omit [AddCommGroup G] in
theorem sum_gA (A : Finset G) (hA : A.Nonempty) : ∑ t, gA A t = 0 := by
  have hm : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
  have hN : (0 : ℝ) < Fintype.card G := by
    have : Nonempty G := ⟨hA.choose⟩
    exact_mod_cast Fintype.card_pos
  unfold gA
  rw [Finset.sum_sub_distrib]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  rw [← Finset.sum_filter, Finset.sum_const, Finset.filter_mem_eq_inter, Finset.univ_inter,
    nsmul_eq_mul]
  field_simp
  ring

theorem fhat_gA (A : Finset G) (hA : A.Nonempty) (χ : AddChar G ℂ) (hχ : χ ≠ 0) :
    fhat (gA A) χ = ((Fintype.card G : ℂ) / A.card) * ahat A χ := by
  have hm : (A.card : ℂ) ≠ 0 := by exact_mod_cast hA.card_pos.ne'
  have hN : (Fintype.card G : ℂ) ≠ 0 := by
    have : Nonempty G := ⟨hA.choose⟩
    exact_mod_cast Fintype.card_ne_zero
  have hsum : ∑ t, (starRingEnd ℂ) (χ t) = 0 := by
    rw [← map_sum]
    have := (AddChar.expect_eq_zero_iff_ne_zero (ψ := χ)).mpr hχ
    rw [Finset.expect_eq_sum_div_card] at this
    have h2 : ∑ t, χ t = 0 := by
      rcases div_eq_zero_iff.mp this with h | h
      · exact h
      · exact absurd h hN
    rw [h2, map_zero]
  unfold fhat ahat gA
  have h1 : ∀ t, (((if t ∈ A then (Fintype.card G : ℝ) / A.card else 0) - 1 : ℝ) : ℂ) *
      (starRingEnd ℂ) (χ t) =
      (Fintype.card G / A.card : ℂ) * (if t ∈ A then (starRingEnd ℂ) (χ t) else 0) -
        (starRingEnd ℂ) (χ t) := by
    intro t
    split_ifs <;> push_cast <;> ring
  simp_rw [h1]
  rw [Finset.sum_sub_distrib, hsum, sub_zero, ← Finset.mul_sum, Finset.sum_ite_mem,
    Finset.univ_inter]
  ring

theorem hostOf_opB (A : Finset G) (hA : A.Nonempty) (hFour : ∀ χ : AddChar G ℂ, χ ≠ 0 →
    ‖ahat A χ‖ ≤ 7 / 10 * ((A.card : ℝ) / Fintype.card G) ^ 2) :
    OpB (hostOf A hA).gh (7 / 10 * ((A.card : ℝ) / Fintype.card G)) := by
  have hm : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
  have hN : (0 : ℝ) < Fintype.card G := by
    have : Nonempty G := ⟨hA.choose⟩
    exact_mod_cast Fintype.card_pos
  have hp : (0 : ℝ) < (A.card : ℝ) / Fintype.card G := by positivity
  intro φ ψ
  have hg : ∀ x y, (hostOf A hA).gh x y = (1 / (Fintype.card G : ℝ)) * gA A (x + y) := by
    intro x y
    simp only [Host.gh, hostOf, gA]
    have : ((Real.sqrt (Fintype.card G))⁻¹) * ((Real.sqrt (Fintype.card G))⁻¹) =
        1 / (Fintype.card G : ℝ) := by
      rw [← mul_inv, Real.mul_self_sqrt hN.le, one_div]
    rw [this]
  have hχ : ∀ χ : AddChar G ℂ, χ ≠ 0 → ‖fhat (gA A) χ‖ ≤ 7 / 10 * ((A.card : ℝ) / Fintype.card G) := by
    intro χ h
    rw [fhat_gA A hA χ h, norm_mul]
    have h1 : ‖((Fintype.card G : ℂ) / A.card)‖ = (Fintype.card G : ℝ) / A.card := by
      rw [norm_div]; simp
    rw [h1]
    have h2 := hFour χ h
    have : (Fintype.card G : ℝ) / A.card = ((A.card : ℝ) / Fintype.card G)⁻¹ := by
      rw [inv_div]
    rw [this]
    calc ((A.card : ℝ) / Fintype.card G)⁻¹ * ‖ahat A χ‖
        ≤ ((A.card : ℝ) / Fintype.card G)⁻¹ * (7 / 10 * ((A.card : ℝ) / Fintype.card G) ^ 2) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = _ := by field_simp
  have key := fourier_bilin (gA A) _ (by positivity) (sum_gA A hA) hχ φ ψ
  have e : ∑ x, ∑ y, φ x * (hostOf A hA).gh x y * ψ y =
      (1 / (Fintype.card G : ℝ)) * ∑ x, ∑ y, φ x * gA A (x + y) * ψ y := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    rw [hg]; ring
  rw [e, mul_pow]
  have h3 : (1 / (Fintype.card G : ℝ)) ^ 2 * ((7 / 10 * ((A.card : ℝ) / Fintype.card G) *
      Fintype.card G) ^ 2) = (7 / 10 * ((A.card : ℝ) / Fintype.card G)) ^ 2 := by
    field_simp
  calc (1 / (Fintype.card G : ℝ)) ^ 2 * (∑ x, ∑ y, φ x * gA A (x + y) * ψ y) ^ 2
      ≤ (1 / (Fintype.card G : ℝ)) ^ 2 * ((7 / 10 * ((A.card : ℝ) / Fintype.card G) *
          Fintype.card G) ^ 2 * ((∑ x, φ x ^ 2) * ∑ y, ψ y ^ 2)) :=
        mul_le_mul_of_nonneg_left key (sq_nonneg _)
    _ = _ := by rw [← mul_assoc, h3]

/-- The count of ten-tuples with the symmetric window `l-1, l, l+1`. -/
def ladderCount' (A : Finset G) : ℕ :=
  (Finset.univ.filter (fun p : (Fin 5 → G) × (Fin 5 → G) =>
    ∀ l : Fin 5, p.1 l + p.2 (l - 1) ∈ A ∧ p.1 l + p.2 l ∈ A ∧ p.1 l + p.2 (l + 1) ∈ A)).card

theorem ladderCount'_eq (A : Finset G) : ladderCount' A = Green12Variance.ladderCount A := by
  unfold ladderCount' Green12Variance.ladderCount
  refine Finset.card_equiv (Equiv.prodCongr (Equiv.refl _)
    (Equiv.arrowCongr (Equiv.addRight (1 : Fin 5)) (Equiv.refl G))) ?_
  intro p
  obtain ⟨a, b⟩ := p
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.prodCongr_apply, Equiv.coe_refl,
    Prod.map_apply, id_eq, Equiv.arrowCongr_apply]
  have h1 : ∀ i : Fin 5, (id ∘ b ∘ ⇑(Equiv.symm (Equiv.addRight (1 : Fin 5)))) i = b (i - 1) := by
    intro i; simp [sub_eq_add_neg]
  have e2 : ∀ i : Fin 5, i + 2 - 1 = i + 1 := by
    intro i; rw [sub_eq_iff_eq_add]; decide +revert
  simp only [h1, add_sub_cancel_right, e2]

set_option linter.unusedTactic false in
set_option linter.unnecessarySeqFocus false in
theorem hostOf_ladder (A : Finset G) (hA : A.Nonempty) :
    (hostOf A hA).ladder 4 =
      ((1 / (Fintype.card G : ℝ)) ^ 2 * ((Fintype.card G : ℝ) / A.card) ^ 3) ^ 5 *
        (ladderCount' A : ℝ) := by
  have hN : (0 : ℝ) < Fintype.card G := by
    have : Nonempty G := ⟨hA.choose⟩
    exact_mod_cast Fintype.card_pos
  set K : ℝ := (1 / (Fintype.card G : ℝ)) ^ 2 * ((Fintype.card G : ℝ) / A.card) ^ 3 with hK
  have hfac : ∀ (a : Fin 5 → G) (b : Fin 5 → G) (l : Fin 5),
      (hostOf A hA).e (a l) ^ 2 * (hostOf A hA).f (b l) ^ 2 *
        ((hostOf A hA).W (a l) (b (l - 1)) * (hostOf A hA).W (a l) (b l) *
          (hostOf A hA).W (a l) (b (l + 1))) =
      K * (if (a l + b (l - 1) ∈ A ∧ a l + b l ∈ A ∧ a l + b (l + 1) ∈ A) then 1 else 0) := by
    intro a b l
    simp only [hostOf, hK, inv_pow, Real.sq_sqrt hN.le]
    by_cases h1 : a l + b (l - 1) ∈ A <;> by_cases h2 : a l + b l ∈ A <;>
      by_cases h3 : a l + b (l + 1) ∈ A <;> simp [h1, h2, h3] <;> ring
  unfold Host.ladder
  simp_rw [hfac]
  have hprod : ∀ (a b : Fin 5 → G), ∏ l : Fin 5, K *
      (if (a l + b (l - 1) ∈ A ∧ a l + b l ∈ A ∧ a l + b (l + 1) ∈ A) then (1 : ℝ) else 0) =
      K ^ 5 * (if (∀ l : Fin 5, a l + b (l - 1) ∈ A ∧ a l + b l ∈ A ∧ a l + b (l + 1) ∈ A)
        then 1 else 0) := by
    intro a b
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_boole]
    simp
  simp_rw [hprod]
  refine Eq.trans (Fintype.sum_prod_type (fun p : (Fin 5 → G) × (Fin 5 → G) => K ^ 5 *
    (if (∀ l : Fin 5, p.1 l + p.2 (l - 1) ∈ A ∧ p.1 l + p.2 l ∈ A ∧ p.1 l + p.2 (l + 1) ∈ A)
      then (1 : ℝ) else 0))).symm ?_
  rw [← Finset.mul_sum]
  unfold ladderCount'
  rw [Finset.card_filter]
  push_cast
  simp

/-- **Green's problem 12 under a Fourier condition.**  For a nonempty subset `A` of a finite
abelian group `G`, if every nonconstant Fourier coefficient of `1_A` (uniform probability
measure) has modulus at most `7 p² / 10`, where `p = |A| / |G|`, then the number of labelled
tuples `(x, y)` with `xᵢ + y_j ∈ A` for `j = i, i+1, i+2` modulo five is at least `p¹⁵ |G|¹⁰`. -/
theorem green12_spectral (A : Finset G) (hA : A.Nonempty)
    (hFour : ∀ χ : AddChar G ℂ, χ ≠ 0 →
      ‖ahat A χ‖ ≤ 7 / 10 * ((A.card : ℝ) / Fintype.card G) ^ 2) :
    ((A.card : ℝ) / Fintype.card G) ^ 15 * (Fintype.card G : ℝ) ^ 10 ≤
      (Green12Variance.ladderCount A : ℝ) := by
  have hm : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
  have hN : (0 : ℝ) < Fintype.card G := by
    have : Nonempty G := ⟨hA.choose⟩
    exact_mod_cast Fintype.card_pos
  have hB := hostOf_opB A hA hFour
  have hs : 0 ≤ 7 / 10 * ((A.card : ℝ) / Fintype.card G) := by positivity
  have hCs : (hostOf A hA).C * (7 / 10 * ((A.card : ℝ) / Fintype.card G)) ≤ 7 / 10 := by
    have : (hostOf A hA).C = (Fintype.card G : ℝ) / A.card := rfl
    rw [this]
    refine le_of_eq ?_
    field_simp
  have h1 := (hostOf A hA).spectral_ladder hs hB hCs 0 (by decide)
  have h2 := (hostOf A hA).one_le_bound 0
  have h3 := h2.trans h1
  rw [hostOf_ladder, ladderCount'_eq] at h3
  have hK : 0 < (1 / (Fintype.card G : ℝ)) ^ 2 * ((Fintype.card G : ℝ) / A.card) ^ 3 := by
    positivity
  set K := (1 / (Fintype.card G : ℝ)) ^ 2 * ((Fintype.card G : ℝ) / A.card) ^ 3 with hKdef
  have hK5 : 0 < K ^ 5 := by positivity
  have h4 : 1 / K ^ 5 ≤ (Green12Variance.ladderCount A : ℝ) := by
    rw [div_le_iff₀ hK5]; linarith
  have h5 : 1 / K ^ 5 = ((A.card : ℝ) / Fintype.card G) ^ 15 * (Fintype.card G : ℝ) ^ 10 := by
    rw [hKdef]
    field_simp
  rw [← h5]; exact h4

/-- The same bound for every subset (the empty set is trivial). -/
theorem green12_spectral_all (A : Finset G)
    (hFour : ∀ χ : AddChar G ℂ, χ ≠ 0 →
      ‖ahat A χ‖ ≤ 7 / 10 * ((A.card : ℝ) / Fintype.card G) ^ 2) :
    ((A.card : ℝ) / Fintype.card G) ^ 15 * (Fintype.card G : ℝ) ^ 10 ≤
      (Green12Variance.ladderCount A : ℝ) := by
  rcases A.eq_empty_or_nonempty with h | h
  · subst h
    simp
  · exact green12_spectral A h hFour

end Green12Spectral
