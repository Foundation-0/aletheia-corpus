import Conjectures.GrekosTypicalOrder.GapTable
import Conjectures.GrekosTypicalOrder.GapLabels

/-!
# Class bookkeeping for the labels
-/

namespace GrekosTypicalOrder

namespace GapForms

noncomputable section

open Classical

/-- A label whose form is a constant is a constant of `O`. -/
theorem RL.form_const {b : ℕ} {h : RL} {x : ℕ} (e : h.form b = Form.const x) :
    h = RL.y (Sum.inl x) := by
  cases h with
  | y a =>
    cases a with
    | inl o =>
      have : (o : ℤ) = x := by
        have := congrArg Prod.snd e
        simpa [RL.form, Y.form, Form.const_snd] using this
      have ho : o = x := by exact_mod_cast this
      rw [ho]
    | inr p =>
      exfalso
      have := congrArg (Form.coef (Var.s p)) e
      simp [RL.form, Y.form] at this
  | z =>
    exfalso
    have := congrArg (Form.coef Var.z) e
    simp [RL.form] at this
  | u a =>
    exfalso
    have := congrArg (Form.coef (Var.u a)) e
    simp [RL.form] at this
  | v a =>
    exfalso
    have := congrArg (Form.coef Var.n) e
    have h1 := Item.coef_n_v b a
    simp only [Item.form] at h1
    rw [h1] at this
    simp at this
  | t i =>
    exfalso
    have := congrArg (Form.coef (Var.t i)) e
    simp [RL.form] at this

/-- The class-`r` predicate on labels excludes every mark (`hrx` of `un_F`). -/
theorem hrx_of {O C : Finset ℕ} {T : Set ℕ} {M b q c : ℕ} (hI : GapInput O C T M b q c)
    (Cls : RL → Prop) (hC : ∀ o, Cls (RL.y (Sum.inl o)) → 2 * o ≡ b + c [MOD q])
    (x : ℕ) (hx : x ∈ C) : ∀ f', Cls f' → f'.form b ≠ Form.const x := by
  intro f' cf e
  have := RL.form_const e
  subst this
  exact (hI.hmarks x hx).2 (by simpa [add_comm] using (hC x cf).symm)

end

end GapForms

end GrekosTypicalOrder
