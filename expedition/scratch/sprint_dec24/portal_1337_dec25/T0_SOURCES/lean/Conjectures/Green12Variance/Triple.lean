import Conjectures.Green12Variance.Moments

/-!
# The two cubic terms
-/

open Finset
open scoped BigOperators

namespace Green12Variance

variable {G : Type*} [AddCommGroup G] [Fintype G] {f : G → ℝ}

/-- Jensen's inequality for a probability weight. -/
lemma jensen {ι : Type*} [Fintype ι] (w Ψ : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (h1 : 𝔼 i, w i = 1) : (𝔼 i, w i * Ψ i) ^ 2 ≤ 𝔼 i, w i * Ψ i ^ 2 := by
  set m := 𝔼 i, w i * Ψ i with hm
  have h0 : 0 ≤ 𝔼 i, w i * (Ψ i - m) ^ 2 :=
    expect_nonneg (fun i _ => mul_nonneg (hw i) (sq_nonneg _))
  have : ∀ i, w i * (Ψ i - m) ^ 2 = w i * Ψ i ^ 2 - 2 * m * (w i * Ψ i) + m ^ 2 * w i := by
    intro i; ring
  simp only [this] at h0
  rw [expect_add_distrib, expect_sub_distrib, ← mul_expect, ← mul_expect, ← hm, h1] at h0
  nlinarith [h0]

omit [AddCommGroup G] in
lemma expect_pair (F : G → G → ℝ) : 𝔼 b, 𝔼 t, F b t = 𝔼 p : G × G, F p.1 p.2 := by
  rw [← expect_product' univ univ F, univ_product_univ]

omit [AddCommGroup G] in
lemma jensen2 (w Ψ : G → G → ℝ) (hw : ∀ b t, 0 ≤ w b t) (h1 : 𝔼 b, 𝔼 t, w b t = 1) :
    (𝔼 b, 𝔼 t, w b t * Ψ b t) ^ 2 ≤ 𝔼 b, 𝔼 t, w b t * Ψ b t ^ 2 := by
  rw [expect_pair, expect_pair]
  rw [expect_pair] at h1
  exact jensen (fun p : G × G => w p.1 p.2) (fun p => Ψ p.1 p.2) (fun p => hw _ _) h1

omit [AddCommGroup G] in
lemma ex3b (F : G → G → G → ℝ) :
    𝔼 a, 𝔼 b, 𝔼 c, F a b c = 𝔼 c, 𝔼 a, 𝔼 b, F a b c := by
  calc 𝔼 a, 𝔼 b, 𝔼 c, F a b c = 𝔼 a, 𝔼 c, 𝔼 b, F a b c :=
        expect_congr rfl (fun a _ => expect_comm _ _ _)
    _ = 𝔼 c, 𝔼 a, 𝔼 b, F a b c := expect_comm _ _ _

/-- Three consecutive centred triples: the middle integral is at least `x²`. -/
lemma triple_consec (hf : 𝔼 t, f t = 1) (hf0 : ∀ a, 0 ≤ f a) :
    xx f ^ 2 ≤ 𝔼 a, 𝔼 b, 𝔼 c, gk f a b * Hk f a b c * gk f b c := by
  have e0 : 𝔼 a, 𝔼 b, 𝔼 c, gk f a b * gk f b c = 0 := by
    have : ∀ a b : G, 𝔼 c, gk f a b * gk f b c = 0 := by
      intro a b; rw [← mul_expect, expect_gk_snd hf, mul_zero]
    simp [this]
  have e1 : ∀ a b c : G, gk f a b * Hk f a b c * gk f b c =
      gk f a b * Rk f a b c * gk f b c - gk f a b * gk f b c := by
    intro a b c; unfold Hk; ring
  simp only [e1]
  rw [show (𝔼 a, 𝔼 b, 𝔼 c, (gk f a b * Rk f a b c * gk f b c - gk f a b * gk f b c)) =
      (𝔼 a, 𝔼 b, 𝔼 c, gk f a b * Rk f a b c * gk f b c) - 0 from by
        rw [← e0]
        simp only [expect_sub_distrib]]
  rw [sub_zero]
  -- expand `Rk` and reorder
  set Ψ : G → G → ℝ := fun b t => 𝔼 a, gk f a b * f (a + t) with hΨ
  have h1 : (𝔼 a, 𝔼 b, 𝔼 c, gk f a b * Rk f a b c * gk f b c) =
      𝔼 b, 𝔼 t, f (b + t) * Ψ b t ^ 2 := by
    have s1 : ∀ a b c : G, gk f a b * Rk f a b c * gk f b c =
        𝔼 t, (gk f a b * f (a + t)) * f (b + t) * (gk f b c * f (c + t)) := by
      intro a b c
      unfold Rk
      rw [mul_expect, expect_mul]
      exact expect_congr rfl (fun t _ => by ring)
    simp only [s1]
    rw [expect_comm]
    refine expect_congr rfl (fun b _ => ?_)
    rw [ex3b (fun a c t => (gk f a b * f (a + t)) * f (b + t) * (gk f b c * f (c + t)))]
    refine expect_congr rfl (fun t _ => ?_)
    have s2 : ∀ c : G, gk f b c * f (c + t) = gk f c b * f (c + t) := by
      intro c; rw [gk_comm]
    have s3 : ∀ a : G, 𝔼 c, (gk f a b * f (a + t)) * f (b + t) * (gk f b c * f (c + t)) =
        (gk f a b * f (a + t)) * f (b + t) * Ψ b t := by
      intro a
      rw [← mul_expect]
      simp only [s2]
      rfl
    simp only [s3]
    rw [← expect_mul, ← expect_mul]
    simp only [hΨ]
    ring
  have h2 : (𝔼 b, 𝔼 t, f (b + t) * Ψ b t) = xx f := by
    have s1 : ∀ b t : G, f (b + t) * Ψ b t = 𝔼 a, gk f a b * (f (a + t) * f (b + t)) := by
      intro b t
      simp only [hΨ]
      rw [mul_expect]
      exact expect_congr rfl (fun a _ => by ring)
    simp only [s1]
    have s2 : ∀ b : G, 𝔼 t, 𝔼 a, gk f a b * (f (a + t) * f (b + t)) =
        𝔼 a, gk f a b * Pk f a b := by
      intro b
      rw [expect_comm]
      refine expect_congr rfl (fun a _ => ?_)
      rw [← mul_expect]
      rfl
    simp only [s2]
    have s3 : ∀ b : G, 𝔼 a, gk f a b * Pk f a b = 𝔼 a, gk f b a ^ 2 := by
      intro b
      have : ∀ a : G, gk f a b * Pk f a b = gk f b a ^ 2 + gk f a b := by
        intro a
        have hp : Pk f a b = gk f a b + 1 := by unfold gk; ring
        rw [hp, gk_comm (f := f) a b]; ring
      simp only [this]
      rw [expect_add_distrib, expect_gk_fst hf b, add_zero]
    simp only [s3]
    exact expect_gk_sq hf
  have hj := jensen2 (fun b t => f (b + t)) Ψ (fun b t => hf0 _) (by
    have : ∀ b : G, 𝔼 t, f (b + t) = 1 := fun b => expect_f_shift_left hf b
    simp [this])
  rw [h1, ← h2]
  exact hj

end Green12Variance
