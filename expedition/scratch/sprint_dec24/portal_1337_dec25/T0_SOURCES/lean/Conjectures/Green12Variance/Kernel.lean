import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Kernels for the low-moment bound on the ten-vertex Möbius ladder

Throughout `G` is a finite abelian group and `f : G → ℝ` is a function with mean one.
We use the kernels

* `Pk f b c = 𝔼_t f(b+t) f(c+t)`,
* `Rk f a b c = 𝔼_t f(a+t) f(b+t) f(c+t)`,
* `rk f h = 𝔼_t f(t) f(t+h)`,

and their centred versions `gk = Pk - 1`, `Hk = Rk - 1`.
-/

open Finset
open scoped BigOperators

namespace Green12Variance

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- Two-point common-neighbour kernel. -/
noncomputable def Pk (f : G → ℝ) (b c : G) : ℝ := 𝔼 t, f (b + t) * f (c + t)

/-- Three-point common-neighbour kernel. -/
noncomputable def Rk (f : G → ℝ) (a b c : G) : ℝ := 𝔼 t, f (a + t) * f (b + t) * f (c + t)

/-- Autocorrelation. -/
noncomputable def rk (f : G → ℝ) (h : G) : ℝ := 𝔼 t, f t * f (t + h)

/-- Centred two-point kernel. -/
noncomputable def gk (f : G → ℝ) (b c : G) : ℝ := Pk f b c - 1

/-- Centred three-point kernel. -/
noncomputable def Hk (f : G → ℝ) (a b c : G) : ℝ := Rk f a b c - 1

section basic

variable (f : G → ℝ)

lemma expect_shift_right (a : G) (u : G → ℝ) : 𝔼 t, u (t + a) = 𝔼 t, u t :=
  Fintype.expect_equiv (Equiv.addRight a) _ _ (fun _ => rfl)

lemma expect_shift_left (a : G) (u : G → ℝ) : 𝔼 t, u (a + t) = 𝔼 t, u t :=
  Fintype.expect_equiv (Equiv.addLeft a) _ _ (fun _ => rfl)

lemma Pk_comm (b c : G) : Pk f b c = Pk f c b := by
  unfold Pk; exact expect_congr rfl (fun _ _ => mul_comm _ _)

lemma Rk_swap12 (a b c : G) : Rk f a b c = Rk f b a c := by
  unfold Rk; exact expect_congr rfl (fun _ _ => by ring)

lemma Rk_swap23 (a b c : G) : Rk f a b c = Rk f a c b := by
  unfold Rk; exact expect_congr rfl (fun _ _ => by ring)

lemma Pk_eq_rk (b c : G) : Pk f b c = rk f (c - b) := by
  unfold Pk rk
  refine Fintype.expect_equiv (Equiv.addLeft b) _ _ (fun t => ?_)
  simp only [Equiv.coe_addLeft]
  congr 2
  abel

variable {f}

lemma expect_f_shift_left (hf : 𝔼 t, f t = 1) (a : G) : 𝔼 t, f (a + t) = 1 := by
  rw [expect_shift_left a f]; exact hf

lemma expect_f_shift_right (hf : 𝔼 t, f t = 1) (a : G) : 𝔼 t, f (t + a) = 1 := by
  rw [expect_shift_right a f]; exact hf

lemma expect_rk (hf : 𝔼 t, f t = 1) : 𝔼 h, rk f h = 1 := by
  unfold rk
  rw [expect_comm]
  have : ∀ t : G, 𝔼 h, f t * f (t + h) = f t := by
    intro t
    rw [← mul_expect, expect_f_shift_left hf t, mul_one]
  simp only [this]
  exact hf

lemma expect_Pk_snd (hf : 𝔼 t, f t = 1) (b : G) : 𝔼 c, Pk f b c = 1 := by
  unfold Pk
  rw [expect_comm]
  have : ∀ t : G, 𝔼 c, f (b + t) * f (c + t) = f (b + t) := by
    intro t
    rw [← mul_expect, expect_f_shift_right hf t, mul_one]
  simp only [this]
  exact expect_f_shift_left hf b

lemma expect_Pk_fst (hf : 𝔼 t, f t = 1) (c : G) : 𝔼 b, Pk f b c = 1 := by
  simp only [Pk_comm f _ c]
  exact expect_Pk_snd hf c

lemma expect_Rk_fst (hf : 𝔼 t, f t = 1) (b c : G) : 𝔼 a, Rk f a b c = Pk f b c := by
  unfold Rk Pk
  rw [expect_comm]
  refine expect_congr rfl (fun t _ => ?_)
  have : ∀ a : G, f (a + t) * f (b + t) * f (c + t) = f (a + t) * (f (b + t) * f (c + t)) :=
    fun a => mul_assoc _ _ _
  simp only [this]
  rw [← expect_mul, expect_f_shift_right hf t, one_mul]

lemma expect_Hk_fst (hf : 𝔼 t, f t = 1) (b c : G) : 𝔼 a, Hk f a b c = gk f b c := by
  unfold Hk gk
  rw [expect_sub_distrib, expect_Rk_fst hf, Fintype.expect_const]

lemma expect_Hk_snd (hf : 𝔼 t, f t = 1) (a c : G) : 𝔼 b, Hk f a b c = gk f a c := by
  have : ∀ b, Hk f a b c = Hk f b a c := fun b => by unfold Hk; rw [Rk_swap12]
  simp only [this]; exact expect_Hk_fst hf a c

lemma Rk_cyc (a b c : G) : Rk f a b c = Rk f c a b := by
  unfold Rk; exact expect_congr rfl (fun _ _ => by ring)

lemma Hk_swap12 (a b c : G) : Hk f a b c = Hk f b a c := by unfold Hk; rw [Rk_swap12]

lemma Hk_swap23 (a b c : G) : Hk f a b c = Hk f a c b := by unfold Hk; rw [Rk_swap23]

lemma Hk_cyc (a b c : G) : Hk f a b c = Hk f c a b := by unfold Hk; rw [Rk_cyc]

lemma gk_comm (b c : G) : gk f b c = gk f c b := by unfold gk; rw [Pk_comm]

lemma expect_Hk_thd (hf : 𝔼 t, f t = 1) (a b : G) : 𝔼 c, Hk f a b c = gk f a b := by
  have : ∀ c, Hk f a b c = Hk f c a b := fun c => Hk_cyc a b c
  simp only [this]; exact expect_Hk_fst hf a b

lemma expect_gk_snd (hf : 𝔼 t, f t = 1) (b : G) : 𝔼 c, gk f b c = 0 := by
  unfold gk
  rw [expect_sub_distrib, expect_Pk_snd hf, Fintype.expect_const, sub_self]

lemma expect_gk_fst (hf : 𝔼 t, f t = 1) (c : G) : 𝔼 b, gk f b c = 0 := by
  simp only [gk_comm (f := f) _ c]; exact expect_gk_snd hf c

lemma Rk_nonneg (hf0 : ∀ a, 0 ≤ f a) (a b c : G) : 0 ≤ Rk f a b c :=
  expect_nonneg (fun _ _ => mul_nonneg (mul_nonneg (hf0 _) (hf0 _)) (hf0 _))

lemma Hk_ge (hf0 : ∀ a, 0 ≤ f a) (a b c : G) : -1 ≤ Hk f a b c := by
  have := Rk_nonneg hf0 a b c
  unfold Hk; linarith

/-- The second moment of `rk - 1` is the quantity `x`. -/
noncomputable def xx (f : G → ℝ) : ℝ := (𝔼 h, rk f h ^ 2) - 1

/-- The third-moment quantity `d`. -/
noncomputable def dd (f : G → ℝ) : ℝ := (𝔼 h, rk f h ^ 3) - 1

/-- `J(b,u) = 𝔼_a g(a,b) (f(a+u) - 1)`. -/
noncomputable def Jk (f : G → ℝ) (b u : G) : ℝ := 𝔼 a, gk f a b * (f (a + u) - 1)

/-- The quantity `z`. -/
noncomputable def zz (f : G → ℝ) : ℝ := 𝔼 b, 𝔼 u, Jk f b u ^ 2

lemma xx_nonneg (hf : 𝔼 t, f t = 1) : 0 ≤ xx f := by
  have h : 𝔼 h, (rk f h - 1) ^ 2 = xx f := by
    unfold xx
    have : ∀ h, (rk f h - 1) ^ 2 = rk f h ^ 2 - 2 * rk f h + 1 := fun h => by ring
    simp only [this]
    rw [expect_add_distrib, expect_sub_distrib, ← mul_expect, expect_rk hf, Fintype.expect_const]
    ring
  rw [← h]; exact expect_nonneg (fun _ _ => sq_nonneg _)

lemma expect_gk_sq (hf : 𝔼 t, f t = 1) : 𝔼 b, 𝔼 c, gk f b c ^ 2 = xx f := by
  have h1 : ∀ b : G, 𝔼 c, gk f b c ^ 2 = 𝔼 h, (rk f h - 1) ^ 2 := by
    intro b
    refine Fintype.expect_equiv (Equiv.subRight b) _ _ (fun c => ?_)
    simp only [Equiv.subRight_apply, gk, Pk_eq_rk]
  simp only [h1]
  rw [Fintype.expect_const]
  unfold xx
  have : ∀ h, (rk f h - 1) ^ 2 = rk f h ^ 2 - 2 * rk f h + 1 := fun h => by ring
  simp only [this]
  rw [expect_add_distrib, expect_sub_distrib, ← mul_expect, expect_rk hf, Fintype.expect_const]
  ring

lemma gk_eq_expect (hf : 𝔼 t, f t = 1) (a b : G) :
    gk f a b = 𝔼 u, (f (a + u) - 1) * (f (b + u) - 1) := by
  have : ∀ u, (f (a + u) - 1) * (f (b + u) - 1) =
      f (a + u) * f (b + u) - f (a + u) - f (b + u) + 1 := fun u => by ring
  simp only [this]
  rw [expect_add_distrib, expect_sub_distrib, expect_sub_distrib, expect_f_shift_left hf,
    expect_f_shift_left hf, Fintype.expect_const]
  unfold gk Pk; ring

end basic

omit [AddCommGroup G] in
/-- Moving the outermost of three variables innermost. -/
lemma ex3 (F : G → G → G → ℝ) :
    𝔼 a, 𝔼 b, 𝔼 c, F a b c = 𝔼 b, 𝔼 c, 𝔼 a, F a b c := by
  rw [expect_comm]
  exact expect_congr rfl (fun b _ => expect_comm _ _ _)

end Green12Variance
