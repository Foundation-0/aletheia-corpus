module

public import AbcConjecture.Foundations.HarderNarasimhan.RankTwoBounds.Orders

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace AbcFoundations.JetTheory.RankTwoBounds

variable {k : Type} [Field k]

theorem wronskian_sub_C_mul (f g : k[X]) (c : k) : wronskian f (g - C c * f) = wronskian f g := by
  simp only [wronskian, derivative_sub, derivative_mul, derivative_C]
  ring

theorem natDegree_wronskian_le {f g : k[X]} (hW : wronskian f g ≠ 0) :
    (wronskian f g).natDegree + 2 ≤ 2 * lineDegree₂ f g := by
  have hlt := natDegree_wronskian_lt_add hW
  have hf := natDegree_left_le_lineDegree f g
  have hg := natDegree_right_le_lineDegree f g
  by_cases hfg : f.natDegree = g.natDegree
  swap
  · omega
  have hf0 : f ≠ 0 := fun e => hW (by simp [e])
  have hg0 : g ≠ 0 := fun e => hW (by simp [e])
  have hl : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hf0
  set c := g.leadingCoeff / f.leadingCoeff with hc
  have hc0 : c ≠ 0 := div_ne_zero (leadingCoeff_ne_zero.2 hg0) hl
  rw [← wronskian_sub_C_mul f g c] at hW ⊢
  have hne : g - C c * f ≠ 0 := fun e => hW (by simp [e])
  have hdeg : (g - C c * f).degree < g.degree := by
    refine degree_sub_lt_left ?_ hg0 ?_
    · rw [degree_C_mul hc0, degree_eq_natDegree hf0, degree_eq_natDegree hg0, hfg]
    · rw [leadingCoeff_mul, leadingCoeff_C, hc, div_mul_cancel₀ _ hl]
  have h₁ := natDegree_lt_natDegree hne hdeg
  have h₂ := natDegree_wronskian_lt_add hW
  omega

theorem ordAt_le_wronskian {f g : k[X]} (hW : wronskian f g ≠ 0) (v : OnePoint k) :
    ordAt v (lineDegree₂ f g) (lineVanishingForm v f g) ≤ ordAt v (2 * lineDegree₂ f g - 2) (wronskian f g) + 1 := by
  induction v using OnePoint.rec with
  | infty =>
    have hlt := natDegree_wronskian_lt_add hW
    have hg := natDegree_right_le_lineDegree f g
    have hf := natDegree_left_le_lineDegree f g
    simp only [ordAt_infty, lineVanishingForm_infty]
    omega
  | coe v =>
    simp only [ordAt_coe, lineVanishingForm_coe]
    set q := g - C v * f with hq
    set o := rootMultiplicity v q
    have h₁ : (X - C v) ^ o ∣ q := pow_rootMultiplicity_dvd q v
    have h₂ : (X - C v) ^ (o - 1) ∣ derivative q := pow_sub_one_dvd_derivative_of_pow_dvd h₁
    have h₃ : (X - C v) ^ (o - 1) ∣ q := (pow_dvd_pow _ (Nat.sub_le o 1)).trans h₁
    have h₄ : (X - C v) ^ (o - 1) ∣ wronskian f g := by
      rw [← wronskian_sub_C_mul f g v, ← hq]
      exact dvd_sub (h₂.mul_left _) (h₃.mul_left _)
    have := (le_rootMultiplicity_iff hW).2 h₄
    omega

theorem sum_ordAt_le_of_wronskian {f g : k[X]} (hW : wronskian f g ≠ 0) (N : Finset (OnePoint k)) :
    ∑ v ∈ N, ordAt v (lineDegree₂ f g) (lineVanishingForm v f g) + 2 ≤ 2 * lineDegree₂ f g + N.card := by
  have hdeg := natDegree_wronskian_le hW
  have h₁ := sum_ordAt_le hW (D := 2 * lineDegree₂ f g - 2) (by omega) N
  have h₂ := Finset.sum_le_sum fun v (_ : v ∈ N) => ordAt_le_wronskian hW v
  rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one] at h₂
  omega

theorem eq_mul_X_of_fixed {f g : k[X]} (hD : lineDegree₂ f g = 1) {N : Finset (OnePoint k)} (h3 : N.card = 3)
    (hfix : ∀ v ∈ N, ordAt v 1 (lineVanishingForm v f g) ≠ 0) : g = f * X := by
  by_contra hne
  have hq : g - f * X ≠ 0 := sub_ne_zero.2 hne
  have hf := natDegree_left_le_lineDegree f g
  have hg := natDegree_right_le_lineDegree f g
  have hdeg : (g - f * X).natDegree ≤ max g.natDegree (f.natDegree + 1) :=
    (natDegree_sub_le _ _).trans (max_le_max le_rfl (natDegree_mul_le.trans (by simp)))
  have h₁ := sum_ordAt_le hq (D := 2) (by omega) N
  have h₂ : ∀ v ∈ N, 1 ≤ ordAt v 2 (g - f * X) := by
    intro v hv
    have hv' := hfix v hv
    induction v using OnePoint.rec with
    | infty =>
      simp only [ordAt_infty, lineVanishingForm_infty] at hv' ⊢
      omega
    | coe v =>
      simp only [ordAt_coe, lineVanishingForm_coe] at hv' ⊢
      have hroot : (g - C v * f).IsRoot v := by
        by_contra hr
        exact hv' (rootMultiplicity_eq_zero hr)
      refine (rootMultiplicity_pos hq).2 ?_
      simpa [mul_comm] using hroot
  have h₃ := Finset.sum_le_sum h₂
  rw [Finset.sum_const, h3] at h₃
  simp only [smul_eq_mul] at h₃
  omega

end AbcFoundations.JetTheory.RankTwoBounds
