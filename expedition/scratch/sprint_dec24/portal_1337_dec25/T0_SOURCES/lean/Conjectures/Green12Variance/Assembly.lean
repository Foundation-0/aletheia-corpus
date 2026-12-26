import Conjectures.Green12Variance.Monomials
import Conjectures.Green12Variance.Pentagon

/-!
# Assembly of the five-fold expectation bound
-/

open Finset
open scoped BigOperators

namespace Green12Variance

variable {G : Type*} [AddCommGroup G] [Fintype G] {f : G → ℝ}

/-- The five rotations of a five-variable function, summed. -/
def sum5 (F : G → G → G → G → G → ℝ) : G → G → G → G → G → ℝ :=
  fun a0 a1 a2 a3 a4 => F a0 a1 a2 a3 a4 + F a1 a2 a3 a4 a0 + F a2 a3 a4 a0 a1 +
    F a3 a4 a0 a1 a2 + F a4 a0 a1 a2 a3

omit [AddCommGroup G] in
lemma E5_sum5' (F : G → G → G → G → G → ℝ) : E5 (sum5 F) = 5 * E5 F := E5_sum5 F

omit [AddCommGroup G] in
lemma E5_sub (F F' : G → G → G → G → G → ℝ) :
    E5 (fun a0 a1 a2 a3 a4 => F a0 a1 a2 a3 a4 - F' a0 a1 a2 a3 a4) = E5 F - E5 F' := by
  unfold E5
  simp only [expect_sub_distrib]

/-- The integrand `∏ (1 + hᵢ)` of the ladder count. -/
noncomputable def Phi5 (f : G → ℝ) (a0 a1 a2 a3 a4 : G) : ℝ :=
  (1 + Hk f a0 a1 a2) * (1 + Hk f a1 a2 a3) * (1 + Hk f a2 a3 a4) * (1 + Hk f a3 a4 a0) *
    (1 + Hk f a4 a0 a1)

/-- The five families of monomials. -/
noncomputable def F1 (f : G → ℝ) (a0 a1 a2 _a3 _a4 : G) : ℝ := Hk f a0 a1 a2
noncomputable def F2a (f : G → ℝ) (a0 a1 a2 a3 _a4 : G) : ℝ := Hk f a0 a1 a2 * Hk f a1 a2 a3
noncomputable def F2b (f : G → ℝ) (a0 a1 a2 a3 a4 : G) : ℝ := Hk f a0 a1 a2 * Hk f a2 a3 a4
noncomputable def F3a (f : G → ℝ) (a0 a1 a2 a3 a4 : G) : ℝ :=
  Hk f a0 a1 a2 * Hk f a1 a2 a3 * Hk f a2 a3 a4
noncomputable def F3b (f : G → ℝ) (a0 a1 a2 a3 a4 : G) : ℝ :=
  Hk f a0 a1 a2 * Hk f a1 a2 a3 * Hk f a3 a4 a0
noncomputable def F4 (f : G → ℝ) (a0 a1 a2 a3 a4 : G) : ℝ :=
  (Hk f a0 a1 a2 * Hk f a2 a3 a4) ^ 2

lemma Phi5_ge (hf0 : ∀ a, 0 ≤ f a) (a0 a1 a2 a3 a4 : G) :
    1 + sum5 (F1 f) a0 a1 a2 a3 a4 + sum5 (F2a f) a0 a1 a2 a3 a4 + sum5 (F2b f) a0 a1 a2 a3 a4
      + sum5 (F3a f) a0 a1 a2 a3 a4 + sum5 (F3b f) a0 a1 a2 a3 a4
      - (Real.sqrt 3 / 2) * sum5 (F4 f) a0 a1 a2 a3 a4 ≤ Phi5 f a0 a1 a2 a3 a4 := by
  have hp := pentagon (Hk f a0 a1 a2) (Hk f a1 a2 a3) (Hk f a2 a3 a4) (Hk f a3 a4 a0)
    (Hk f a4 a0 a1) (Hk_ge hf0 _ _ _) (Hk_ge hf0 _ _ _) (Hk_ge hf0 _ _ _) (Hk_ge hf0 _ _ _)
    (Hk_ge hf0 _ _ _)
  unfold sum5 F1 F2a F2b F3a F3b F4 Phi5
  generalize Hk f a0 a1 a2 = h0 at *
  generalize Hk f a1 a2 a3 = h1 at *
  generalize Hk f a2 a3 a4 = h2 at *
  generalize Hk f a3 a4 a0 = h3 at *
  generalize Hk f a4 a0 a1 = h4 at *
  nlinarith [hp]

/-- **The five-fold bound.** -/
theorem E5_Phi_lower (hf : 𝔼 t, f t = 1) (hf0 : ∀ a, 0 ≤ f a) :
    1 + 5 * (xx f + xx f ^ 2 + 2 * zz f - Real.sqrt 3 / 2 * dd f ^ 2) ≤ E5 (Phi5 f) := by
  have hmono := E5_mono (fun a0 a1 a2 a3 a4 =>
    1 + sum5 (F1 f) a0 a1 a2 a3 a4 + sum5 (F2a f) a0 a1 a2 a3 a4 +
      sum5 (F2b f) a0 a1 a2 a3 a4 + sum5 (F3a f) a0 a1 a2 a3 a4 +
      sum5 (F3b f) a0 a1 a2 a3 a4 - (Real.sqrt 3 / 2) * sum5 (F4 f) a0 a1 a2 a3 a4)
    (Phi5 f) (Phi5_ge hf0)
  simp only [E5_sub, E5_add, E5_mul_left, E5_sum5', E5_const] at hmono
  have h1 : E5 (F1 f) = 0 := I_single hf
  have h2a : E5 (F2a f) = xx f := I_adj hf
  have h2b : E5 (F2b f) = 0 := I_two hf
  have h3a : xx f ^ 2 ≤ E5 (F3a f) := I_three hf hf0
  have h3b : 2 * zz f ≤ E5 (F3b f) := I_skew hf
  have h4 : E5 (F4 f) = dd f * dd f := I_sq hf
  rw [h1, h2a, h2b, h4] at hmono
  nlinarith [hmono, h3a, h3b]

end Green12Variance
