import Conjectures.Green12Variance.Five

/-!
# The six monomial integrals
-/

open Finset
open scoped BigOperators

namespace Green12Variance

variable {G : Type*} [AddCommGroup G] [Fintype G] {f : G → ℝ}

lemma I_single (hf : 𝔼 t, f t = 1) :
    E5 (fun a0 a1 a2 (_ _ : G) => Hk f a0 a1 a2) = 0 := by
  unfold E5
  simp only [Fintype.expect_const, expect_Hk_thd hf, expect_gk_snd hf]

lemma I_adj (hf : 𝔼 t, f t = 1) :
    E5 (fun a0 a1 a2 a3 (_ : G) => Hk f a0 a1 a2 * Hk f a1 a2 a3) = xx f := by
  unfold E5
  simp only [Fintype.expect_const]
  have s1 : ∀ a0 a1 a2 : G, 𝔼 a3, Hk f a0 a1 a2 * Hk f a1 a2 a3 =
      Hk f a0 a1 a2 * gk f a1 a2 := by
    intro a0 a1 a2
    rw [← mul_expect, expect_Hk_thd hf]
  simp only [s1]
  rw [ex3 (fun a0 a1 a2 => Hk f a0 a1 a2 * gk f a1 a2)]
  have s2 : ∀ a1 a2 : G, 𝔼 a0, Hk f a0 a1 a2 * gk f a1 a2 = gk f a1 a2 ^ 2 := by
    intro a1 a2
    rw [← expect_mul, expect_Hk_fst hf, sq]
  simp only [s2]
  exact expect_gk_sq hf

lemma I_two (hf : 𝔼 t, f t = 1) :
    E5 (fun a0 a1 a2 a3 a4 => Hk f a0 a1 a2 * Hk f a2 a3 a4) = 0 := by
  unfold E5
  have s1 : ∀ a0 a1 a2 a3 : G, 𝔼 a4, Hk f a0 a1 a2 * Hk f a2 a3 a4 =
      Hk f a0 a1 a2 * gk f a2 a3 := by
    intro a0 a1 a2 a3
    rw [← mul_expect, expect_Hk_thd hf]
  simp only [s1]
  have s2 : ∀ a0 a1 a2 : G, 𝔼 a3, Hk f a0 a1 a2 * gk f a2 a3 = 0 := by
    intro a0 a1 a2
    rw [← mul_expect, expect_gk_snd hf, mul_zero]
  simp [s2]

lemma I_three (hf : 𝔼 t, f t = 1) (hf0 : ∀ a, 0 ≤ f a) :
    xx f ^ 2 ≤ E5 (fun a0 a1 a2 a3 a4 => Hk f a0 a1 a2 * Hk f a1 a2 a3 * Hk f a2 a3 a4) := by
  have s1 : ∀ a0 a1 a2 a3 : G, 𝔼 a4, Hk f a0 a1 a2 * Hk f a1 a2 a3 * Hk f a2 a3 a4 =
      Hk f a0 a1 a2 * Hk f a1 a2 a3 * gk f a2 a3 := by
    intro a0 a1 a2 a3
    rw [← mul_expect, expect_Hk_thd hf]
  unfold E5
  simp only [s1]
  rw [ex4 (fun a0 a1 a2 a3 => Hk f a0 a1 a2 * Hk f a1 a2 a3 * gk f a2 a3)]
  have s2 : ∀ a1 a2 a3 : G, 𝔼 a0, Hk f a0 a1 a2 * Hk f a1 a2 a3 * gk f a2 a3 =
      gk f a1 a2 * Hk f a1 a2 a3 * gk f a2 a3 := by
    intro a1 a2 a3
    rw [← expect_mul, ← expect_mul, expect_Hk_fst hf]
  simp only [s2]
  exact triple_consec hf hf0

lemma I_skew (hf : 𝔼 t, f t = 1) :
    2 * zz f ≤ E5 (fun a0 a1 a2 a3 a4 => Hk f a0 a1 a2 * Hk f a1 a2 a3 * Hk f a3 a4 a0) := by
  have s1 : ∀ a0 a1 a2 a3 : G, 𝔼 a4, Hk f a0 a1 a2 * Hk f a1 a2 a3 * Hk f a3 a4 a0 =
      Hk f a0 a1 a2 * Hk f a1 a2 a3 * gk f a3 a0 := by
    intro a0 a1 a2 a3
    rw [← mul_expect, expect_Hk_snd hf]
  unfold E5
  simp only [s1]
  exact triple_skew hf

lemma I_sq (hf : 𝔼 t, f t = 1) :
    E5 (fun a0 a1 a2 a3 a4 => (Hk f a0 a1 a2 * Hk f a2 a3 a4) ^ 2) = dd f * dd f := by
  have s1 : ∀ a0 a1 a2 : G, 𝔼 a3, 𝔼 a4, (Hk f a0 a1 a2 * Hk f a2 a3 a4) ^ 2 =
      Hk f a0 a1 a2 ^ 2 * dd f := by
    intro a0 a1 a2
    have : ∀ a3 a4 : G, (Hk f a0 a1 a2 * Hk f a2 a3 a4) ^ 2 =
        Hk f a0 a1 a2 ^ 2 * Hk f a3 a4 a2 ^ 2 := by
      intro a3 a4; rw [Hk_cyc (f := f) a3 a4 a2]; ring
    simp only [this]
    simp only [← mul_expect]
    rw [expect_Hk_sq hf a2]
  unfold E5
  simp only [s1]
  rw [ex3b (fun a0 a1 a2 => Hk f a0 a1 a2 ^ 2 * dd f)]
  have s2 : ∀ a2 : G, 𝔼 a0, 𝔼 a1, Hk f a0 a1 a2 ^ 2 * dd f = dd f * dd f := by
    intro a2
    simp only [← expect_mul]
    rw [expect_Hk_sq hf a2]
  simp only [s2]
  simp

end Green12Variance
