import Conjectures.GrekosTypicalOrder.GapOmR

/-!
# Omission and uniqueness with the labels `k_i` (`finite.md`)

`KItem` adds the labels `k_i = n - b - z - t_i` to the items of `GapOmR`.  We prove that no four
items avoiding `b` sum formally to `n`.
-/

namespace GrekosTypicalOrder

namespace GapForms

noncomputable section

open Classical

abbrev KItem := Item ⊕ ℕ

def KItem.form (b : ℕ) : KItem → Form
  | Sum.inl e => e.form b
  | Sum.inr i => kForm b i

def KItem.isB (b : ℕ) : KItem → Prop
  | Sum.inl e => e.isB b
  | Sum.inr _ => False

theorem Item.coef_t_nonv (b : ℕ) (e : Item) (he : ∀ a, e ≠ Sum.inl (RL.v a)) (i : ℕ) :
    (e.form b).coef (Var.t i) = if e = Sum.inl (RL.t i) then 1 else 0 := by
  rcases e with (x | c)
  · cases x with
    | y x => cases x <;> simp [Item.form, RL.form, Y.form]
    | z => simp [Item.form, RL.form]
    | u x => simp [Item.form, RL.form]
    | v x => exact absurd rfl (he x)
    | t j =>
      simp only [Item.form, RL.form, Form.coef_var, Var.t.injEq, Sum.inl.injEq, RL.t.injEq]
      by_cases h : i = j <;> simp [h, eq_comm]
  · simp [Item.form]

theorem Item.coef_z_nonv (b : ℕ) (e : Item) (he : ∀ a, e ≠ Sum.inl (RL.v a)) :
    (e.form b).coef Var.z = if e = Sum.inl RL.z then 1 else 0 := by
  rcases e with (x | c)
  · cases x with
    | y x => cases x <;> simp [Item.form, RL.form, Y.form]
    | z => simp [Item.form, RL.form]
    | u x => simp [Item.form, RL.form]
    | v x => exact absurd rfl (he x)
    | t j => simp [Item.form, RL.form]
  · simp [Item.form]

theorem Item.isB_of_form (b : ℕ) (e : Item) (he : ∀ a, e ≠ Sum.inl (RL.v a))
    (h : e.form b = Form.const b) : e.isB b := by
  have hd := congrArg Form.deg h
  rcases e with (x | c)
  · cases x with
    | y x =>
      cases x with
      | inl o =>
        left
        simp only [Item.form, RL.form, Y.form, Form.const, Prod.mk.injEq] at h
        simp only [RL.y.injEq, Sum.inl.injEq]
        exact_mod_cast h.2
      | inr p => simp [Item.form, RL.form, Y.form, Form.deg_var, Form.deg_const] at hd
    | z => simp [Item.form, RL.form, Form.deg_var, Form.deg_const] at hd
    | u x => simp [Item.form, RL.form, Form.deg_var, Form.deg_const] at hd
    | v x => exact absurd rfl (he x)
    | t j => simp [Item.form, RL.form, Form.deg_var, Form.deg_const] at hd
  · right
    simp only [Item.form, Form.const, Prod.mk.injEq] at h
    simp only [Sum.inr.injEq]
    exact_mod_cast h.2

theorem solve_e (b i : ℕ) (e : Form)
    (h : kForm b i + Form.var (Var.t i) + Form.var Var.z + e = Form.var Var.n) :
    e = Form.const b := by
  have : e = Form.var Var.n - (kForm b i + Form.var (Var.t i) + Form.var Var.z) := by
    rw [← h]; abel
  rw [this]; simp only [kForm]; abel

theorem pick3 {A B C : Prop} [Decidable A] [Decidable B] [Decidable C] (h : (if A then (1 : ℤ) else 0) + (if B then 1 else 0) +
    (if C then 1 else 0) = 1) : (A ∧ ¬ B ∧ ¬ C) ∨ (¬ A ∧ B ∧ ¬ C) ∨ (¬ A ∧ ¬ B ∧ C) := by
  by_cases hA : A <;> by_cases hB : B <;> by_cases hC : C <;> simp [hA, hB, hC] at h ⊢

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
set_option linter.unnecessarySeqFocus false in
theorem after_k (b i : ℕ) (e2 e3 e4 : Item)
    (nb2 : ¬ e2.isB b) (nb3 : ¬ e3.isB b) (nb4 : ¬ e4.isB b)
    (nv2 : ∀ a, e2 ≠ Sum.inl (RL.v a)) (nv3 : ∀ a, e3 ≠ Sum.inl (RL.v a))
    (nv4 : ∀ a, e4 ≠ Sum.inl (RL.v a))
    (h : kForm b i + e2.form b + e3.form b + e4.form b = Form.var Var.n) : False := by
  have ht := congrArg (Form.coef (Var.t i)) h
  have hz := congrArg (Form.coef Var.z) h
  have hkt : (kForm b i).coef (Var.t i) = -1 := by simp [kForm]
  have hkz : (kForm b i).coef Var.z = -1 := by simp [kForm]
  simp only [Form.coef_add, hkt, hkz, Item.coef_t_nonv b e2 nv2, Item.coef_t_nonv b e3 nv3,
    Item.coef_t_nonv b e4 nv4, Item.coef_z_nonv b e2 nv2, Item.coef_z_nonv b e3 nv3,
    Item.coef_z_nonv b e4 nv4, Form.coef_var, reduceCtorEq, ite_false] at ht hz
  have ht' := pick3 (A := e2 = Sum.inl (RL.t i)) (B := e3 = Sum.inl (RL.t i))
    (C := e4 = Sum.inl (RL.t i)) (by linarith)
  have hz' := pick3 (A := e2 = Sum.inl RL.z) (B := e3 = Sum.inl RL.z) (C := e4 = Sum.inl RL.z)
    (by linarith)
  rcases ht' with ⟨t2, -, -⟩ | ⟨-, t3, -⟩ | ⟨-, -, t4⟩ <;>
    rcases hz' with ⟨z2, -, -⟩ | ⟨-, z3, -⟩ | ⟨-, -, z4⟩
  all_goals first
    | (exfalso; simp_all; done)
    | (subst t2; subst z3
       exact nb4 (Item.isB_of_form b e4 nv4 (solve_e b i _ (by
         rw [← h]; simp only [Item.form, RL.form] <;> abel))))
    | (subst t2; subst z4
       exact nb3 (Item.isB_of_form b e3 nv3 (solve_e b i _ (by
         rw [← h]; simp only [Item.form, RL.form] <;> abel))))
    | (subst t3; subst z2
       exact nb4 (Item.isB_of_form b e4 nv4 (solve_e b i _ (by
         rw [← h]; simp only [Item.form, RL.form] <;> abel))))
    | (subst t3; subst z4
       exact nb2 (Item.isB_of_form b e2 nv2 (solve_e b i _ (by
         rw [← h]; simp only [Item.form, RL.form] <;> abel))))
    | (subst t4; subst z2
       exact nb3 (Item.isB_of_form b e3 nv3 (solve_e b i _ (by
         rw [← h]; simp only [Item.form, RL.form] <;> abel))))
    | (subst t4; subst z3
       exact nb2 (Item.isB_of_form b e2 nv2 (solve_e b i _ (by
         rw [← h]; simp only [Item.form, RL.form] <;> abel))))

theorem Item.coef_n_nonneg (b : ℕ) (e : Item) : 0 ≤ (e.form b).coef Var.n := by
  rw [Item.coef_n_eq]; split_ifs <;> omega

theorem nonv_of_coef_zero (b : ℕ) (e : Item) (h : (e.form b).coef Var.n = 0) :
    ∀ a, e ≠ Sum.inl (RL.v a) := by
  intro a ha; subst ha; rw [Item.coef_n_v] at h; omega

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
set_option linter.unnecessarySeqFocus false in
/-- No four items (labels of `R`, constants, or `k_i`) avoiding `b` sum formally to `n`. -/
theorem om_K (b : ℕ) (S : Set ℕ) (hbU : UniqueAt S b) (e1 e2 e3 e4 : KItem)
    (v1 : ∀ x, e1 = Sum.inl x → x.valid S) (v2 : ∀ x, e2 = Sum.inl x → x.valid S)
    (v3 : ∀ x, e3 = Sum.inl x → x.valid S) (v4 : ∀ x, e4 = Sum.inl x → x.valid S)
    (nb1 : ¬ e1.isB b) (nb2 : ¬ e2.isB b) (nb3 : ¬ e3.isB b) (nb4 : ¬ e4.isB b)
    (h : e1.form b + e2.form b + e3.form b + e4.form b = Form.var Var.n) : False := by
  have hn := congrArg (Form.coef Var.n) h
  simp only [Form.coef_add, Form.coef_var, ite_true] at hn
  have nn : ∀ e : KItem, 0 ≤ (e.form b).coef Var.n := by
    intro e; rcases e with x | i
    · exact Item.coef_n_nonneg b x
    · simp [KItem.form, kForm_coef_n]
  have n1 := nn e1
  have n2 := nn e2
  have n3 := nn e3
  have n4 := nn e4
  rcases e1 with x1 | i1 <;> rcases e2 with x2 | i2 <;> rcases e3 with x3 | i3 <;>
    rcases e4 with x4 | i4
  all_goals simp only [KItem.form, kForm_coef_n] at hn n1 n2 n3 n4
  all_goals first
    | exact om_R b S hbU x1 x2 x3 x4 (v1 _ rfl) (v2 _ rfl) (v3 _ rfl) (v4 _ rfl) nb1 nb2 nb3 nb4 h
    | omega
    | (exact after_k b i1 x2 x3 x4 nb2 nb3 nb4 (nonv_of_coef_zero b x2 (by omega))
         (nonv_of_coef_zero b x3 (by omega)) (nonv_of_coef_zero b x4 (by omega)) h)
    | (exact after_k b i2 x1 x3 x4 nb1 nb3 nb4 (nonv_of_coef_zero b x1 (by omega))
         (nonv_of_coef_zero b x3 (by omega)) (nonv_of_coef_zero b x4 (by omega))
         (by rw [← h]; simp only [KItem.form]; abel))
    | (exact after_k b i3 x1 x2 x4 nb1 nb2 nb4 (nonv_of_coef_zero b x1 (by omega))
         (nonv_of_coef_zero b x2 (by omega)) (nonv_of_coef_zero b x4 (by omega))
         (by rw [← h]; simp only [KItem.form]; abel))
    | (exact after_k b i4 x1 x2 x3 nb1 nb2 nb3 (nonv_of_coef_zero b x1 (by omega))
         (nonv_of_coef_zero b x2 (by omega)) (nonv_of_coef_zero b x3 (by omega))
         (by rw [← h]; simp only [KItem.form]; abel))

theorem kForm_coef_u (b j : ℕ) (a : Y) : (kForm b j).coef (Var.u a) = 0 := by simp [kForm]

theorem kForm_coef_z (b j : ℕ) : (kForm b j).coef Var.z = -1 := by simp [kForm]

theorem Item.coef_u_v (b : ℕ) (a : Y) : (Item.form b (Sum.inl (RL.v a))).coef (Var.u a) = -1 := by
  cases a <;> simp [Item.form, RL.form, Y.form]

theorem Item.coef_z_v (b : ℕ) (a : Y) : (Item.form b (Sum.inl (RL.v a))).coef Var.z = 0 := by
  cases a <;> simp [Item.form, RL.form, Y.form]

theorem Item.coef_u_nonneg (b : ℕ) (e : Item) (he : ∀ a, e ≠ Sum.inl (RL.v a)) (a : Y) :
    0 ≤ (e.form b).coef (Var.u a) := by
  rw [Item.coef_u_nonv b e he]; split_ifs <;> omega

theorem Item.coef_z_nonneg (b : ℕ) (e : Item) (he : ∀ a, e ≠ Sum.inl (RL.v a)) :
    0 ≤ (e.form b).coef Var.z := by
  rw [Item.coef_z_nonv b e he]; split_ifs <;> omega

theorem Item.coef_n_le (b : ℕ) (e : Item) : (e.form b).coef Var.n ≤ 1 := by
  rw [Item.coef_n_eq]; split_ifs <;> omega

/-- `un_K`, case `a` an item and exactly one of `f`, `g` a label `k_j`: impossible. -/
theorem un_K_one_k (b x : ℕ) (A F : Item) (j : ℕ)
    (h : Form.const x + A.form b = F.form b + kForm b j) : False := by
  have hn := congrArg (Form.coef Var.n) h
  simp only [Form.coef_add, Form.coef_const, zero_add, kForm_coef_n] at hn
  have hA : ∃ a', A = Sum.inl (RL.v a') := by
    by_contra hne
    have := Item.coef_n_nonv b A (fun a' h' => hne ⟨a', h'⟩)
    have := Item.coef_n_nonneg b F
    omega
  obtain ⟨a', rfl⟩ := hA
  have hF : ∀ a, F ≠ Sum.inl (RL.v a) := by
    refine nonv_of_coef_zero b F ?_
    have := Item.coef_n_nonneg b F
    rw [Item.coef_n_v] at hn
    omega
  have hu := congrArg (Form.coef (Var.u a')) h
  simp only [Form.coef_add, Form.coef_const, zero_add, Item.coef_u_v, kForm_coef_u] at hu
  have := Item.coef_u_nonneg b F hF a'
  omega

theorem Item.coef_t_nonneg (b : ℕ) (e : Item) (he : ∀ a, e ≠ Sum.inl (RL.v a)) (i : ℕ) :
    0 ≤ (e.form b).coef (Var.t i) := by
  rw [Item.coef_t_nonv b e he]; split_ifs <;> omega

theorem un_K_k_v (b x i : ℕ) (a' : Y) (G : Item) (hG : ∀ a, G ≠ Sum.inl (RL.v a))
    (h : Form.const x + kForm b i = Item.form b (Sum.inl (RL.v a')) + G.form b) : False := by
  have hz := congrArg (Form.coef Var.z) h
  simp only [Form.coef_add, Form.coef_const, zero_add, kForm_coef_z, Item.coef_z_v] at hz
  have := Item.coef_z_nonneg b G hG
  omega

theorem un_K_k_item (b x i j : ℕ) (F : Item) (hF : ∀ a, F ≠ Sum.inl (RL.v a))
    (h : Form.const x + kForm b i = F.form b + kForm b j) : F.form b = Form.const x := by
  have ht := congrArg (Form.coef (Var.t i)) h
  simp only [Form.coef_add, Form.coef_const, zero_add, kForm_coef_t] at ht
  have := Item.coef_t_nonneg b F hF i
  have hij : i = j := by
    by_contra hne
    simp [hne] at ht
    omega
  subst hij
  have : kForm b i + Form.const x = kForm b i + F.form b := (add_comm _ _).trans (h.trans (add_comm _ _))
  exact (add_left_cancel this).symm

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
set_option linter.unnecessarySeqFocus false in
/-- Uniqueness at a mark for `R ∪ T_J ∪ {k_i}`. -/
theorem un_K (b : ℕ) (S : Set ℕ) (x : ℕ) (hx : UniqueAt S x) (a f g : KItem)
    (va : ∀ y, a = Sum.inl y → y.valid S) (vf : ∀ y, f = Sum.inl y → y.valid S)
    (vg : ∀ y, g = Sum.inl y → y.valid S)
    (h : Form.const x + a.form b = f.form b + g.form b) :
    f.form b = Form.const x ∨ g.form b = Form.const x := by
  have hn := congrArg (Form.coef Var.n) h
  simp only [Form.coef_add, Form.coef_const, zero_add] at hn
  rcases a with A | i <;> rcases f with F | j <;> rcases g with G | l
  all_goals simp only [KItem.form] at h
  · exact un_R b S x hx A F G (va _ rfl) (vf _ rfl) (vg _ rfl) h
  · exact (un_K_one_k b x A F l h).elim
  · exact (un_K_one_k b x A G j (by rw [h, add_comm])).elim
  · simp only [KItem.form, kForm_coef_n] at hn
    have := Item.coef_n_le b A
    omega
  · -- a = k_i, f, g items
    simp only [KItem.form, kForm_coef_n] at hn
    have c1 := Item.coef_n_nonneg b F
    have c2 := Item.coef_n_nonneg b G
    by_cases pf : ∃ a', F = Sum.inl (RL.v a')
    · obtain ⟨a', rfl⟩ := pf
      have hG : ∀ a, G ≠ Sum.inl (RL.v a) := by
        refine nonv_of_coef_zero b G ?_
        rw [Item.coef_n_v] at hn; omega
      exact (un_K_k_v b x i a' G hG h).elim
    · have hF : ∀ a, F ≠ Sum.inl (RL.v a) := fun a h' => pf ⟨a, h'⟩
      have hF0 := Item.coef_n_nonv b F hF
      have hGv : ∃ a', G = Sum.inl (RL.v a') := by
        by_contra hne
        have := Item.coef_n_nonv b G (fun a' h' => hne ⟨a', h'⟩)
        omega
      obtain ⟨a', rfl⟩ := hGv
      exact (un_K_k_v b x i a' F hF (by rw [h, add_comm])).elim
  · -- a = k_i, f item, g = k_l
    simp only [KItem.form, kForm_coef_n] at hn
    have c1 := Item.coef_n_nonneg b F
    have hF : ∀ a, F ≠ Sum.inl (RL.v a) := by
      refine nonv_of_coef_zero b F ?_
      omega
    exact Or.inl (un_K_k_item b x i l F hF h)
  · simp only [KItem.form, kForm_coef_n] at hn
    have c2 := Item.coef_n_nonneg b G
    have hG : ∀ a, G ≠ Sum.inl (RL.v a) := by
      refine nonv_of_coef_zero b G ?_
      omega
    exact Or.inr (un_K_k_item b x i j G hG (by rw [h, add_comm]))
  · simp only [KItem.form, kForm_coef_n] at hn
    omega

end

end GapForms

end GrekosTypicalOrder
