import Conjectures.Green12Variance.Kernel

/-!
# Second and third moments of the centred kernels
-/

open Finset
open scoped BigOperators

namespace Green12Variance

variable {G : Type*} [AddCommGroup G] [Fintype G] {f : G → ℝ}

omit [AddCommGroup G] in
/-- Moving two outer variables inside two inner ones. -/
lemma ex22 (F : G → G → G → G → ℝ) :
    𝔼 a, 𝔼 b, 𝔼 t, 𝔼 s, F a b t s = 𝔼 t, 𝔼 s, 𝔼 a, 𝔼 b, F a b t s := by
  calc 𝔼 a, 𝔼 b, 𝔼 t, 𝔼 s, F a b t s = 𝔼 a, 𝔼 t, 𝔼 s, 𝔼 b, F a b t s :=
        expect_congr rfl (fun a _ => ex3 (fun b t s => F a b t s))
    _ = 𝔼 t, 𝔼 s, 𝔼 a, 𝔼 b, F a b t s := ex3 (fun a t s => 𝔼 b, F a b t s)

lemma expect_pair_row (t s : G) : 𝔼 a, f (a + t) * f (a + s) = Pk f t s := by
  unfold Pk
  exact expect_congr rfl (fun a _ => by rw [add_comm a t, add_comm a s])

lemma Rk_sq (a b c : G) :
    Rk f a b c ^ 2 = 𝔼 t, 𝔼 s, (f (a + t) * f (a + s)) * (f (b + t) * f (b + s)) *
      (f (c + t) * f (c + s)) := by
  unfold Rk
  rw [sq, expect_mul_expect]
  refine expect_congr rfl (fun t _ => expect_congr rfl (fun s _ => by ring))

/-- For each `c`, the pair expectation of `Rk²` is `𝔼 rk³`. -/
lemma expect_Rk_sq (c : G) : 𝔼 a, 𝔼 b, Rk f a b c ^ 2 = 𝔼 h, rk f h ^ 3 := by
  simp only [Rk_sq]
  rw [ex22]
  have step : ∀ t s : G, 𝔼 a, 𝔼 b, (f (a + t) * f (a + s)) * (f (b + t) * f (b + s)) *
      (f (c + t) * f (c + s)) = Pk f t s ^ 2 * (f (c + t) * f (c + s)) := by
    intro t s
    have h1 : ∀ a : G, 𝔼 b, (f (a + t) * f (a + s)) * (f (b + t) * f (b + s)) *
        (f (c + t) * f (c + s)) =
        (f (a + t) * f (a + s)) * Pk f t s * (f (c + t) * f (c + s)) := by
      intro a
      rw [← expect_mul, ← mul_expect, expect_pair_row]
    simp only [h1]
    rw [← expect_mul, ← expect_mul, expect_pair_row]
    ring
  simp only [step]
  have step2 : ∀ t s : G, Pk f t s ^ 2 * (f (c + t) * f (c + s)) =
      rk f ((c + s) - (c + t)) ^ 2 * (f (c + t) * f (c + t + ((c + s) - (c + t)))) := by
    intro t s
    rw [Pk_eq_rk]
    have : c + t + ((c + s) - (c + t)) = c + s := by abel
    rw [this]
    have h2 : rk f (s - t) = rk f ((c + s) - (c + t)) := by congr 1; abel
    rw [h2]
  simp only [step2]
  -- shift variables
  have e1 : ∀ t : G, 𝔼 s, rk f ((c + s) - (c + t)) ^ 2 *
      (f (c + t) * f (c + t + ((c + s) - (c + t)))) =
      𝔼 h, rk f h ^ 2 * (f (c + t) * f (c + t + h)) := by
    intro t
    exact Fintype.expect_equiv ((Equiv.addLeft c).trans (Equiv.subRight (c + t))) _ _
      (fun s => rfl)
  simp only [e1]
  rw [expect_comm]
  refine expect_congr rfl (fun h _ => ?_)
  rw [← mul_expect]
  have := expect_shift_left c (fun s => f s * f (s + h))
  have h3 : 𝔼 t, f (c + t) * f (c + t + h) = rk f h := this
  rw [h3]; ring

lemma expect_Rk_one (hf : 𝔼 t, f t = 1) (c : G) : 𝔼 a, 𝔼 b, Rk f a b c = 1 := by
  have : ∀ a, 𝔼 b, Rk f a b c = Pk f a c := by
    intro a
    have h1 : ∀ b, Rk f a b c = Rk f b a c := fun b => Rk_swap12 f a b c
    simp only [h1]
    exact expect_Rk_fst hf a c
  simp only [this]
  exact expect_Pk_fst hf c

/-- The second moment of `Hk` in two of the variables is `d`, whichever the third variable. -/
lemma expect_Hk_sq (hf : 𝔼 t, f t = 1) (c : G) : 𝔼 a, 𝔼 b, Hk f a b c ^ 2 = dd f := by
  have h1 : ∀ a b : G, Hk f a b c ^ 2 = Rk f a b c ^ 2 - 2 * Rk f a b c + 1 := by
    intro a b; unfold Hk; ring
  simp only [h1]
  have h2 : ∀ a : G, 𝔼 b, (Rk f a b c ^ 2 - 2 * Rk f a b c + 1) =
      (𝔼 b, Rk f a b c ^ 2) - 2 * (𝔼 b, Rk f a b c) + 1 := by
    intro a
    rw [expect_add_distrib, expect_sub_distrib, ← mul_expect, Fintype.expect_const]
  simp only [h2]
  rw [expect_add_distrib, expect_sub_distrib, ← mul_expect, Fintype.expect_const,
    expect_Rk_sq, expect_Rk_one hf]
  unfold dd; ring

end Green12Variance
