import Conjectures.GrekosTypicalOrder.GapOmL

/-!
# Uniqueness at marks with the labels `l_P` (`finite.md`, "Uniqueness at the marks")
-/

namespace GrekosTypicalOrder

namespace GapForms

noncomputable section

open Classical

/-- `t`-coefficient vector of `H_P + Q_P` for `P = (h1, h2)`, `Q_P = t_i + t_j`. -/
def wv (h1 h2 : RL) (i j m : ℕ) : ℤ :=
  (if h1 = RL.t m then 1 else 0) + (if h2 = RL.t m then 1 else 0) + (if m = i then 1 else 0) +
    (if m = j then 1 else 0)

theorem lForm_coef_t (b : ℕ) (h1 h2 : RL) (i j m : ℕ) :
    (lForm b (h1, h2) (Form.var (Var.t i) + Form.var (Var.t j))).coef (Var.t m) =
      - wv h1 h2 i j m := by
  simp only [lForm, Pr.sum, wv, Form.coef_sub, Form.coef_add, Form.coef_var, Form.coef_const,
    RL.coef_t, Var.t.injEq]
  simp only [reduceCtorEq, ite_false]
  ring

theorem Form.var_snd (w : Var) : (Form.var w).2 = 0 := rfl
theorem Form.const_snd (c : ℤ) : (Form.const c).2 = c := rfl

/-- If `x + h1 + h2 = 2b + z` for labels of `R`, then a member of the pair is `b`. -/
theorem l_fin1 (b : ℕ) (S : Set ℕ) (hbU : UniqueAt S b) (hbS : b ∈ S) (x : ℕ) (hxS : x ∈ S)
    (h1 h2 : RL) (v1 : Item.valid S (Sum.inl h1)) (v2 : Item.valid S (Sum.inl h2))
    (nb1 : ¬ Item.isB b (Sum.inl h1)) (nb2 : ¬ Item.isB b (Sum.inl h2))
    (h : Form.const x + h1.form b + h2.form b = Form.const (b + b) + Form.var Var.z) : False := by
  have hn := congrArg (Form.coef Var.n) h
  have hnz : (Var.n = Var.z) = False := by simp
  simp only [Form.coef_add, Form.coef_const, Form.coef_var, hnz] at hn
  have c1 := Item.coef_n_nonneg b (Sum.inl h1)
  have c2 := Item.coef_n_nonneg b (Sum.inl h2)
  simp only [Item.form] at c1 c2
  have nv1 : ∀ a, (Sum.inl h1 : Item) ≠ Sum.inl (RL.v a) := by
    refine nonv_of_coef_zero b _ ?_
    simp only [Item.form]; simp only [ite_false] at hn; omega
  have nv2 : ∀ a, (Sum.inl h2 : Item) ≠ Sum.inl (RL.v a) := by
    refine nonv_of_coef_zero b _ ?_
    simp only [Item.form]; simp only [ite_false] at hn; omega
  have hc := congrArg Prod.snd h
  simp only [Prod.snd_add, Form.const_snd] at hc
  have hz := congrArg (Form.coef Var.z) h
  simp only [Form.coef_add, Form.coef_const, Form.coef_var] at hz
  rcases item_nonv_shape b S _ nv1 v1 with ⟨w1, e1⟩ | ⟨k1, hk1, e1⟩ <;>
  rcases item_nonv_shape b S _ nv2 v2 with ⟨w2, e2⟩ | ⟨k2, hk2, e2⟩ <;>
  simp only [Item.form] at e1 e2 <;> rw [e1, e2] at hc hz h <;>
  simp only [Form.var_snd, Form.const_snd] at hc <;>
  simp only [Form.coef_const, Form.coef_var] at hz
  · have q1 := congrArg (Form.coef w1) h
    have q2 := congrArg (Form.coef w2) h
    simp only [Form.coef_add, Form.coef_const, Form.coef_var] at q1 q2
    by_cases a1 : w1 = Var.z <;> by_cases a2 : w2 = Var.z <;> by_cases a3 : w1 = w2 <;>
      simp_all
  · have a1 : Var.z = w1 := by
      by_contra hne
      simp only [hne, ite_false, ite_true] at hz
      omega
    have := hbU b hbS x hxS k2 hk2 (by omega)
    have hk : (k2 : ℤ) = b := by
      rcases this with e | e <;> omega
    refine nb2 (Item.isB_of_form_all b (Sum.inl h2) ?_)
    simp only [Item.form] at e2 ⊢
    rw [e2, hk]
  · have a1 : Var.z = w2 := by
      by_contra hne
      simp only [hne, ite_false, ite_true] at hz
      omega
    have := hbU b hbS x hxS k1 hk1 (by omega)
    have hk : (k1 : ℤ) = b := by
      rcases this with e | e <;> omega
    refine nb1 (Item.isB_of_form_all b (Sum.inl h1) ?_)
    simp only [Item.form] at e1 ⊢
    rw [e1, hk]
  · simp only [add_zero, ite_true] at hz; omega

end

end GapForms

end GrekosTypicalOrder
