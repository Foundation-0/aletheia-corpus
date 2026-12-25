import Conjectures.GrekosTypicalOrder.GapBundle3

/-!
# Formal core of the hook: coefficient analysis
-/

namespace GrekosTypicalOrder

namespace GapForms

noncomputable section

open Classical Pointwise

variable (b : ℕ)

/-- Coefficient of `s_p`. -/
def sg (p : ℕ) (h : RL) : ℤ := (h.form b).coef (Var.s p)
/-- Coefficient of `u_a`. -/
def mu (a : Y) (h : RL) : ℤ := (h.form b).coef (Var.u a)

theorem coef_zero' (v : Var) : Form.coef v (0 : Form) = 0 := by
  simp [Form.coef]

theorem sm_cases (p : ℕ) (h : RL) :
    (sg b p h = 1 ∧ mu b (Sum.inr p) h = 0 ∧ h = RL.y (Sum.inr p)) ∨
    (sg b p h = -1 ∧ mu b (Sum.inr p) h = -1 ∧ h = RL.v (Sum.inr p)) ∨
    (sg b p h = 0 ∧ mu b (Sum.inr p) h = 1 ∧ h = RL.u (Sum.inr p)) ∨
    (sg b p h = 0 ∧ mu b (Sum.inr p) h = 0) := by
  unfold sg mu
  cases h with
  | y a =>
    cases a with
    | inl o => right; right; right; simp [RL.form, Y.form]
    | inr p' =>
      by_cases e : p' = p
      · subst e; left; simp [RL.form, Y.form]
      · right; right; right; simp [RL.form, Y.form, Ne.symm e]
  | z => right; right; right; simp [RL.form]
  | t i => right; right; right; simp [RL.form]
  | u a =>
    by_cases e : a = Sum.inr p
    · subst e; right; right; left; simp [RL.form]
    · right; right; right; simp [RL.form, Ne.symm e]
  | v a =>
    cases a with
    | inl o =>
      right; right; right; simp [RL.form, Y.form]
    | inr p' =>
      by_cases e : p' = p
      · subst e; right; left; simp [RL.form, Y.form]
      · right; right; right; simp [RL.form, Y.form, Ne.symm e]

/-- The coefficient analysis. -/
theorem hook_core (p : ℕ) (h1 h2 h3 h4 : RL)
    (hid : h3.form b + h4.form b - h1.form b - h2.form b + Form.const p - Form.var (Var.s p) = 0)
    (hm1 : ¬ (h1 = RL.u (Sum.inr p) ∧ h2 = RL.v (Sum.inr p)))
    (hm2 : ¬ (h1 = RL.v (Sum.inr p) ∧ h2 = RL.u (Sum.inr p))) :
    h3 = RL.y (Sum.inr p) ∨ h4 = RL.y (Sum.inr p) := by
  have e1 : sg b p h3 + sg b p h4 - sg b p h1 - sg b p h2 - 1 = 0 := by
    have := congrArg (fun f => Form.coef (Var.s p) f) hid
    simp only [Form.coef_add, Form.coef_sub, Form.coef_const, Form.coef_var, coef_zero'] at this
    simp only [sg]; simpa using this
  have e2 : mu b (Sum.inr p) h3 + mu b (Sum.inr p) h4 - mu b (Sum.inr p) h1 -
      mu b (Sum.inr p) h2 = 0 := by
    have := congrArg (fun f => Form.coef (Var.u (Sum.inr p)) f) hid
    simp only [Form.coef_add, Form.coef_sub, Form.coef_const, Form.coef_var, coef_zero'] at this
    simp only [mu]; simpa using this
  rcases sm_cases b p h1 with ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩ | ⟨a1, a2⟩ <;>
  rcases sm_cases b p h2 with ⟨b1, b2, b3⟩ | ⟨b1, b2, b3⟩ | ⟨b1, b2, b3⟩ | ⟨b1, b2⟩ <;>
  rcases sm_cases b p h3 with ⟨c1, c2, c3⟩ | ⟨c1, c2, c3⟩ | ⟨c1, c2, c3⟩ | ⟨c1, c2⟩ <;>
  rcases sm_cases b p h4 with ⟨d1, d2, d3⟩ | ⟨d1, d2, d3⟩ | ⟨d1, d2, d3⟩ | ⟨d1, d2⟩ <;>
  first
  | (left; assumption)
  | (right; assumption)
  | (exfalso; omega)
  | (exfalso; first | exact hm1 ⟨a3, b3⟩ | exact hm2 ⟨a3, b3⟩)

end

end GapForms

end GrekosTypicalOrder
