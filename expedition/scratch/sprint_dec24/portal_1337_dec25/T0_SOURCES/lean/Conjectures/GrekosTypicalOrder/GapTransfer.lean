import Conjectures.GrekosTypicalOrder.GapBundle2

/-!
# From formal identities to the numerical statements

Uniqueness at the marks and omission of `n`, for any numerical realization that is generic for the
family `FamOf`.
-/

namespace GrekosTypicalOrder

namespace GapForms

noncomputable section

open Classical

theorem unique_transfer (O C : Finset ℕ) (b c q : ℕ) (TJ : Finset ℕ) (S : Set ℕ) (x : ℕ)
    (hx : UniqueAt S x) (hbU : UniqueAt S b) (hbS : b ∈ S) (hxS : x ∈ S) (hxC : x ∈ C)
    (Sel : RL → RL → Prop) (Qf : RL → RL → ℕ × ℕ) (Cls : RL → Prop) (tab : LTab Sel Qf Cls)
    (hrx : ∀ f', Cls f' → f'.form b ≠ Form.const x)
    (hCv : ∀ f', Cls f' → Item.valid S (Sum.inl f'))
    (xv : Var → ℕ) (hgen : ∀ f ∈ FamOf O C b c q TJ, evalV xv f = 0 → f = 0)
    (a f g : FItem) (ha : a ∈ itemsJ O b c q TJ) (hf : f ∈ itemsJ O b c q TJ)
    (hg : g ∈ itemsJ O b c q TJ)
    (oa : a.okT Sel Qf S b) (of : f.okT Sel Qf S b) (og : g.okT Sel Qf S b)
    (h : (x : ℤ) + evalV xv (a.form b) = evalV xv (f.form b) + evalV xv (g.form b)) :
    evalV xv (f.form b) = x ∨ evalV xv (g.form b) = x := by
  have hmem : Form.const x + a.form b - f.form b - g.form b ∈ FamOf O C b c q TJ := by
    unfold FamOf
    refine Finset.mem_union_left _ (Finset.mem_image.2 ⟨(x, a, f, g), ?_, rfl⟩)
    simp only [Finset.mem_product]
    exact ⟨hxC, ha, hf, hg⟩
  have h0 : evalV xv (Form.const x + a.form b - f.form b - g.form b) = 0 := by
    simp only [evalV_sub, evalV_add, evalV_const]
    linarith
  have h1 := hgen _ hmem h0
  have h2 : Form.const x + a.form b = f.form b + g.form b := by
    have := sub_eq_zero.1 (show Form.const x + a.form b - f.form b - g.form b = 0 from h1)
    exact sub_eq_zero.1 (by rw [← this]; abel)
  rcases un_F b S x hx hbU hbS hxS Sel Qf Cls tab hrx hCv a f g oa of og h2 with e | e
  · left; rw [e, evalV_const]
  · right; rw [e, evalV_const]

theorem omit_transfer (O C : Finset ℕ) (b c q : ℕ) (TJ : Finset ℕ) (S : Set ℕ)
    (hbU : UniqueAt S b)
    (xv : Var → ℕ) (hgen : ∀ f ∈ FamOf O C b c q TJ, evalV xv f = 0 → f = 0)
    (e1 e2 e3 e4 : FItem) (h1 : e1 ∈ itemsJ O b c q TJ) (h2 : e2 ∈ itemsJ O b c q TJ)
    (h3 : e3 ∈ itemsJ O b c q TJ) (h4 : e4 ∈ itemsJ O b c q TJ)
    (o1 : e1.ok S b) (o2 : e2.ok S b) (o3 : e3.ok S b) (o4 : e4.ok S b)
    (h : evalV xv (e1.form b) + evalV xv (e2.form b) + evalV xv (e3.form b) +
      evalV xv (e4.form b) = xv Var.n) : False := by
  have hmem : e1.form b + e2.form b + e3.form b + e4.form b - Form.var Var.n ∈
      FamOf O C b c q TJ := by
    unfold FamOf
    refine Finset.mem_union_right _ (Finset.mem_image.2 ⟨((e1, e2), (e3, e4)), ?_, rfl⟩)
    simp only [Finset.mem_product]
    exact ⟨⟨h1, h2⟩, h3, h4⟩
  have h0 : evalV xv (e1.form b + e2.form b + e3.form b + e4.form b - Form.var Var.n) = 0 := by
    simp only [evalV_sub, evalV_add, evalV_var]
    linarith
  have := hgen _ hmem h0
  exact om_F b S hbU e1 e2 e3 e4 o1 o2 o3 o4 (sub_eq_zero.1 this)

end

end GapForms

end GrekosTypicalOrder
