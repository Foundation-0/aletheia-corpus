module

public import AbcConjecture.Foundations.HarderNarasimhan.RankTwoBounds.RiemannHurwitzWronskian

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace AbcFoundations.JetTheory.RankTwoBounds

variable {p : ℕ} [Fact p.Prime]

theorem C_pow_char_pow (v : ZMod p) (i : ℕ) : (C v : (ZMod p)[X]) ^ p ^ i = C v := by
  rw [← C_pow, ZMod.pow_card_pow]

theorem lineVanishingForm_pow (v : OnePoint (ZMod p)) (f g : (ZMod p)[X]) (i : ℕ) :
    lineVanishingForm v (f ^ p ^ i) (g ^ p ^ i) = lineVanishingForm v f g ^ p ^ i := by
  induction v using OnePoint.rec with
  | infty => rfl
  | coe v => rw [lineVanishingForm_coe, lineVanishingForm_coe, sub_pow_char_pow, mul_pow, C_pow_char_pow]

theorem exists_pow_of_derivative {f : (ZMod p)[X]} (hf : derivative f = 0) : ∃ f₀, f = f₀ ^ p :=
  ⟨contract p f, by rw [← ZMod.expand_card, expand_contract p hf (Fact.out : p.Prime).ne_zero]⟩

theorem exists_separable {f g : (ZMod p)[X]} (h : IsCoprime f g) (hD : lineDegree₂ f g ≠ 0) :
    ∃ (i : ℕ) (f₀ g₀ : (ZMod p)[X]), f = f₀ ^ p ^ i ∧ g = g₀ ^ p ^ i ∧ IsCoprime f₀ g₀ ∧ wronskian f₀ g₀ ≠ 0 := by
  induction hn : lineDegree₂ f g using Nat.strong_induction_on generalizing f g with
  | _ n ih =>
    by_cases hW : wronskian f g = 0
    swap
    · exact ⟨0, f, g, by simp, by simp, h, hW⟩
    obtain ⟨hf, hg⟩ := h.wronskian_eq_zero_iff.1 hW
    obtain ⟨f₁, rfl⟩ := exists_pow_of_derivative hf
    obtain ⟨g₁, rfl⟩ := exists_pow_of_derivative hg
    have hp : 1 < p := (Fact.out : p.Prime).one_lt
    rw [lineDegree_pow] at hD hn
    have hD₁ : lineDegree₂ f₁ g₁ ≠ 0 := right_ne_zero_of_mul hD
    have h₁ : IsCoprime f₁ g₁ := (IsCoprime.pow_iff (by omega) (by omega)).1 h
    have hlt : lineDegree₂ f₁ g₁ < n := hn ▸ lt_mul_of_one_lt_left (Nat.pos_of_ne_zero hD₁) hp
    obtain ⟨i, f₀, g₀, rfl, rfl, h₀, hW₀⟩ := ih _ hlt h₁ hD₁ rfl
    exact ⟨i + 1, f₀, g₀, by rw [← pow_mul, pow_succ], by rw [← pow_mul, pow_succ], h₀, hW₀⟩

theorem ordAt_lineVanishingForm_pow {f g : (ZMod p)[X]} (h : IsCoprime f g) (hD : lineDegree₂ f g ≠ 0) (i : ℕ)
    (v : OnePoint (ZMod p)) : ordAt v (lineDegree₂ (f ^ p ^ i) (g ^ p ^ i)) (lineVanishingForm v (f ^ p ^ i) (g ^ p ^ i)) =
      p ^ i * ordAt v (lineDegree₂ f g) (lineVanishingForm v f g) := by
  rw [lineDegree_pow, lineVanishingForm_pow, ordAt_pow fun e => hD (lineDegree_eq_zero_of_lineVanishingForm h e)]

theorem mul_lineGap_pow_le (a : ℕ) {N : Finset (OnePoint (ZMod p))} (h3 : N.card = 3) {f g : (ZMod p)[X]}
    (h : IsCoprime f g) (hW : wronskian f g ≠ 0) (i : ℕ) :
    (2 * lineDegree₂ f g + 1) * lineGap (fun _ => a) N (f ^ p ^ i) (g ^ p ^ i) ≤ 3 * a := by
  have hdeg := natDegree_wronskian_le hW
  have hD : lineDegree₂ f g ≠ 0 := by omega
  have hq : p ^ i ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  have hsum := sum_ordAt_le_of_wronskian hW N
  rw [lineGap_of_pos a N h.pow (by rw [lineDegree_pow]; exact mul_ne_zero hq hD)]
  simp only [ordAt_lineVanishingForm_pow h hD]
  rw [lineDegree_pow]
  set D := lineDegree₂ f g
  set q := p ^ i
  set o : OnePoint (ZMod p) → ℕ := fun v => ordAt v D (lineVanishingForm v f g)
  have hterm : ∀ v ∈ N, (2 * D + 1 : ℤ) * min (a : ℤ) (2 * (q * o v : ℕ) - a) ≤ a + 2 * D * q * o v := by
    intro v _
    have h₁ := min_le_left (a : ℤ) (2 * (q * o v : ℕ) - a)
    have h₂ := min_le_right (a : ℤ) (2 * (q * o v : ℕ) - a)
    have h₃ := mul_le_mul_of_nonneg_left h₁ (show (0 : ℤ) ≤ D + 1 by positivity)
    have h₄ := mul_le_mul_of_nonneg_left h₂ (show (0 : ℤ) ≤ D by positivity)
    push_cast at h₃ h₄ ⊢
    linarith
  have hs := Finset.sum_le_sum hterm
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, h3, ← Finset.mul_sum] at hs
  have hsum' : (∑ v ∈ N, (o v : ℤ)) ≤ 2 * D + 1 := by
    have : ∑ v ∈ N, o v ≤ 2 * D + 1 := by
      change ∑ v ∈ N, o v + 2 ≤ 2 * D + N.card at hsum
      omega
    exact_mod_cast this
  have h₅ := mul_le_mul_of_nonneg_left hsum' (show (0 : ℤ) ≤ 2 * D * q by positivity)
  simp only [nsmul_eq_mul] at hs
  push_cast at hs ⊢
  linarith

theorem lineGap_nonpos_of_ordAt {k : Type} [Field k] (a : ℕ) {N : Finset (OnePoint k)} (h3 : N.card = 3)
    {f g : k[X]} (h : IsCoprime f g) (hD : lineDegree₂ f g ≠ 0) {v : OnePoint k} (hv : v ∈ N)
    (ho : ordAt v (lineDegree₂ f g) (lineVanishingForm v f g) = 0) : lineGap (fun _ => a) N f g ≤ 0 := by
  classical
  rw [lineGap_of_pos a N h hD, ← Finset.add_sum_erase N _ hv, ho]
  have hterm : ∀ w ∈ N.erase v, min (a : ℤ) (2 * ordAt w (lineDegree₂ f g) (lineVanishingForm w f g) - a) ≤ lineDegree₂ f g := by
    intro w _
    have := ordAt_lineVanishingForm_le h hD w
    omega
  have hs := Finset.sum_le_sum hterm
  rw [Finset.sum_const, Finset.card_erase_of_mem hv, h3] at hs
  simp only [nsmul_eq_mul] at hs
  push_cast at hs ⊢
  omega

theorem lineDegree_mul_X_pow {k : Type} [Field k] {f : k[X]} {n : ℕ} (h : IsCoprime f (f * X ^ n)) :
    lineDegree₂ f (f * X ^ n) = n := by
  have hu : IsUnit f := h.isUnit_of_dvd (dvd_mul_right _ _)
  rw [lineDegree₂, natDegree_mul_X_pow _ hu.ne_zero, natDegree_eq_zero_of_isUnit hu]
  simp

theorem lineGap_mul_X_pow_le {k : Type} [Field k] (a : ℕ) {N : Finset (OnePoint k)} (h3 : N.card = 3) {f : k[X]}
    {n : ℕ} (hn : n ≠ 0) (h : IsCoprime f (f * X ^ n)) :
    lineGap (fun _ => a) N f (f * X ^ n) ≤ min (3 * a - 2 * n : ℤ) (4 * n - 3 * a) := by
  have := lineGap_le_card_mul_min_sub a N h (by rwa [lineDegree_mul_X_pow h])
  rw [lineDegree_mul_X_pow h, h3] at this
  omega

theorem five_mul_lineGap_le (a : ℕ) {N : Finset (OnePoint (ZMod p))} (h3 : N.card = 3) {f g : (ZMod p)[X]}
    (h : IsCoprime f g) :
    5 * lineGap (fun _ => a) N f g ≤ 3 * a ∨ ∃ e, g = f * X ^ p ^ e ∧ 2 * p ^ e < 3 * a ∧ 3 * a < 4 * p ^ e := by
  by_cases hD : lineDegree₂ f g = 0
  · have := lineGap_le_of_const a N h hD
    rw [h3] at this
    left
    omega
  by_cases hneg : lineGap (fun _ => a) N f g ≤ 0
  · left
    omega
  obtain ⟨i, f₀, g₀, rfl, rfl, h₀, hW⟩ := exists_separable h hD
  have hq : p ^ i ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  have hD₀ : lineDegree₂ f₀ g₀ ≠ 0 := fun e => hD (by rw [lineDegree_pow, e, mul_zero])
  by_cases h₁ : lineDegree₂ f₀ g₀ = 1
  · have hfix : ∀ v ∈ N, ordAt v 1 (lineVanishingForm v f₀ g₀) ≠ 0 := fun v hv e =>
      hneg (lineGap_nonpos_of_ordAt a h3 h hD hv (by rw [ordAt_lineVanishingForm_pow h₀ hD₀, h₁, e, mul_zero]))
    obtain rfl := eq_mul_X_of_fixed h₁ h3 hfix
    rw [mul_pow] at h hneg ⊢
    have := lineGap_mul_X_pow_le a h3 hq h
    exact Or.inr ⟨i, rfl, by omega, by omega⟩
  · have hb := mul_lineGap_pow_le a h3 h₀ hW i
    have h₂ : (2 : ℤ) ≤ lineDegree₂ f₀ g₀ := by omega
    left
    nlinarith

theorem lineGap_frob (a e : ℕ) (N : Finset (OnePoint (ZMod p))) :
    lineGap (fun _ => a) N 1 (X ^ p ^ e) = N.card * min (a : ℤ) (2 * p ^ e - a) - 2 * p ^ e := by
  have hq : p ^ e ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  have hX : lineDegree₂ (1 : (ZMod p)[X]) X = 1 := by simp [lineDegree₂]
  have hD : lineDegree₂ (1 : (ZMod p)[X]) (X ^ p ^ e) = p ^ e := by simp [lineDegree₂]
  have ho : ∀ v : OnePoint (ZMod p), ordAt v (p ^ e) (lineVanishingForm v 1 (X ^ p ^ e)) = p ^ e := by
    intro v
    induction v using OnePoint.rec with
    | infty => simp
    | coe v =>
      rw [ordAt_coe, lineVanishingForm_coe, mul_one, ← C_pow_char_pow v e, ← sub_pow_char_pow, rootMultiplicity_X_sub_C_pow]
  rw [lineGap_of_pos a N isCoprime_one_left (by rwa [hD]), hD]
  simp [ho]

theorem lineVal_frob (e : ℕ) : lineVal (1 : (ZMod p)[X]) (X ^ p ^ e) = id := by
  have hD : lineDegree₂ (1 : (ZMod p)[X]) (X ^ p ^ e) = p ^ e := by simp [lineDegree₂]
  funext s
  induction s using OnePoint.rec with
  | infty => simp [lineVal, hD, ratio, coeff_one, (Fact.out : p.Prime).ne_zero]
  | coe v => simp [lineVal, ratio, ZMod.pow_card_pow]

end AbcFoundations.JetTheory.RankTwoBounds
