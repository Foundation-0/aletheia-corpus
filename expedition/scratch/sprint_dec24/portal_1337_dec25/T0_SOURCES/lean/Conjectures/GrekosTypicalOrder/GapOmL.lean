import Conjectures.GrekosTypicalOrder.GapOmK

/-!
# Omission with the labels `l_P` (`finite.md`, "No forbidden sum of four")

`FItem` adds the labels `l_P = n + b - H_P - (t_i + t_j)`.  The proof uses the total coefficient
of the auxiliary variables `t` ("mass"): items of `R` have mass `0` or `1`, `k_i` has mass `-1`
and `l_P` has mass `-2 - (number of auxiliary members of P)`.
-/

namespace GrekosTypicalOrder

namespace GapForms

noncomputable section

open Classical

/-- Total coefficient of the variables `t_i`. -/
def Form.tmass (f : Form) : ℤ := f.1.sum fun v c => match v with | Var.t _ => c | _ => 0

theorem Form.tmass_add (f g : Form) : (f + g).tmass = f.tmass + g.tmass := by
  simp only [Form.tmass, Prod.fst_add]
  refine Finsupp.sum_add_index' (fun v => ?_) (fun v c d => ?_)
  · cases v <;> rfl
  · cases v <;> simp

theorem Form.tmass_neg (f : Form) : (-f).tmass = - f.tmass := by
  have : (-f) + f = 0 := neg_add_cancel f
  have h := congrArg Form.tmass this
  rw [Form.tmass_add] at h
  have h0 : (0 : Form).tmass = 0 := by simp [Form.tmass]
  omega

theorem Form.tmass_sub (f g : Form) : (f - g).tmass = f.tmass - g.tmass := by
  rw [sub_eq_add_neg, Form.tmass_add, Form.tmass_neg]; ring

theorem Form.tmass_var_t (i : ℕ) : (Form.var (Var.t i)).tmass = 1 := by
  simp [Form.tmass, Form.var]

theorem Form.tmass_var_other (v : Var) (h : ∀ i, v ≠ Var.t i) : (Form.var v).tmass = 0 := by
  cases v with
  | n => simp [Form.tmass, Form.var]
  | s p => simp [Form.tmass, Form.var]
  | z => simp [Form.tmass, Form.var]
  | t i => exact absurd rfl (h i)
  | u a => simp [Form.tmass, Form.var]

theorem Form.tmass_const (c : ℤ) : (Form.const c).tmass = 0 := by
  simp [Form.tmass, Form.const]

theorem Y.tmass (a : Y) : a.form.tmass = 0 := by
  cases a with
  | inl o => simp [Y.form, Form.tmass_const]
  | inr p => exact Form.tmass_var_other _ (fun i => by simp)

theorem RL.tmass (b : ℕ) (h : RL) :
    (h.form b).tmass = if ∃ m, h = RL.t m then 1 else 0 := by
  cases h with
  | y a => simp [RL.form, Y.tmass]
  | z => simp [RL.form, Form.tmass_var_other]
  | u a => simp [RL.form, Form.tmass_var_other]
  | v a =>
    simp only [RL.form, Form.tmass_sub, Y.tmass]
    rw [Form.tmass_var_other _ (fun i => by simp), Form.tmass_var_other _ (fun i => by simp),
      Form.tmass_const]
    simp
  | t i => simp [RL.form, Form.tmass_var_t]

theorem Item.tmass_eq (b : ℕ) (e : Item) :
    (e.form b).tmass = if ∃ m, e = Sum.inl (RL.t m) then 1 else 0 := by
  rcases e with h | c
  · rw [show Item.form b (Sum.inl h) = h.form b from rfl, RL.tmass]
    by_cases hp : ∃ m, h = RL.t m
    · obtain ⟨m, rfl⟩ := hp; simp
    · simp [hp]
  · simp [Item.form, Form.tmass_const]

theorem kForm_tmass (b i : ℕ) : (kForm b i).tmass = -1 := by
  simp only [kForm, Form.tmass_sub, Form.tmass_var_t, Form.tmass_const]
  rw [Form.tmass_var_other _ (fun i => by simp), Form.tmass_var_other _ (fun i => by simp)]
  simp

theorem lForm_tmass (b : ℕ) (h1 h2 : RL) (i j : ℕ) :
    (lForm b (h1, h2) (Form.var (Var.t i) + Form.var (Var.t j))).tmass =
      -2 - (if ∃ m, h1 = RL.t m then 1 else 0) - (if ∃ m, h2 = RL.t m then 1 else 0) := by
  simp only [lForm, Pr.sum, Form.tmass_sub, Form.tmass_add, Form.tmass_var_t, Form.tmass_const,
    RL.tmass]
  rw [Form.tmass_var_other _ (fun i => by simp)]
  ring

theorem Form.ext' {f g : Form} (h : ∀ v, f.coef v = g.coef v) (hc : f.2 = g.2) : f = g :=
  Prod.ext (Finsupp.ext h) hc

theorem RL.coef_t (b : ℕ) (h : RL) (m : ℕ) :
    (h.form b).coef (Var.t m) = if h = RL.t m then 1 else 0 := by
  cases h with
  | y a => simp [RL.form, Y.coef_t]
  | z => simp [RL.form]
  | u a => simp [RL.form]
  | v a => simp [RL.form, Y.coef_t]
  | t i =>
    simp only [RL.form, Form.coef_var, Var.t.injEq, RL.t.injEq]
    by_cases hh : m = i <;> simp [hh, eq_comm]

theorem Item.coef_t_ge (b : ℕ) (e : Item) (m : ℕ) : 0 ≤ (e.form b).coef (Var.t m) := by
  rcases e with h | c
  · rw [show Item.form b (Sum.inl h) = h.form b from rfl, RL.coef_t]
    split_ifs <;> omega
  · simp [Item.form]

theorem Item.isB_of_form_all (b : ℕ) (e : Item) (h : e.form b = Form.const b) : e.isB b := by
  by_cases hv : ∃ a, e = Sum.inl (RL.v a)
  · obtain ⟨a, rfl⟩ := hv
    have := congrArg (Form.coef Var.n) h
    rw [Item.coef_n_v] at this
    simp at this
  · exact Item.isB_of_form b e (fun a h' => hv ⟨a, h'⟩) h

theorem Form.tmass_coef_zero (f : Form) (hnn : ∀ i, 0 ≤ f.coef (Var.t i)) (h : f.tmass = 0)
    (i : ℕ) : f.coef (Var.t i) = 0 := by
  have hsum : ∑ v ∈ f.1.support, (match v with | Var.t _ => f.1 v | _ => 0) = 0 := h
  have hterm : ∀ v ∈ f.1.support, 0 ≤ (match v with | Var.t _ => f.1 v | _ => 0) := by
    intro v _
    cases v with
    | t i => exact hnn i
    | n => simp
    | s p => simp
    | z => simp
    | u a => simp
  have := (Finset.sum_eq_zero_iff_of_nonneg hterm).1 hsum
  by_cases hi : Var.t i ∈ f.1.support
  · exact this (Var.t i) hi
  · exact Finsupp.notMem_support_iff.1 hi

/-- A form built from `t`-variables only whose `t`-coefficients vanish is zero. -/
theorem Form.zero_of_t (c : Form) (hc : ∀ m, c.coef (Var.t m) = 0)
    (ho : ∀ v, (∀ m, v ≠ Var.t m) → c.coef v = 0) (h2 : c.2 = 0) : c = 0 := by
  refine Form.ext' (fun v => ?_) h2
  by_cases hv : ∃ m, v = Var.t m
  · obtain ⟨m, rfl⟩ := hv
    simpa [Form.coef] using hc m
  · push Not at hv
    simpa [Form.coef] using ho v hv

theorem tcomb_other (v : Var) (hv : ∀ m, v ≠ Var.t m) (i j m1 m2 : ℕ) :
    (Form.var (Var.t i) + Form.var (Var.t j) - Form.var (Var.t m1) - Form.var (Var.t m2)).coef v
      = 0 := by
  simp only [Form.coef_sub, Form.coef_add, Form.coef_var]
  have h1 := hv i
  have h2 := hv j
  have h3 := hv m1
  have h4 := hv m2
  simp [h1, h2, h3, h4]

theorem l_core0 (b : ℕ) (h1 h2 : RL) (n1 : ¬ ∃ m, h1 = RL.t m) (n2 : ¬ ∃ m, h2 = RL.t m)
    (i j m1 m2 : ℕ) (e : Item) (hn : ¬ ∃ m, e = Sum.inl (RL.t m))
    (hid : lForm b (h1, h2) (Form.var (Var.t i) + Form.var (Var.t j)) + Form.var (Var.t m1) +
      Form.var (Var.t m2) + e.form b = Form.var Var.n) :
    Form.const b + e.form b = h1.form b + h2.form b := by
  have he : e.form b = (h1.form b + h2.form b - Form.const b) +
      (Form.var (Var.t i) + Form.var (Var.t j) - Form.var (Var.t m1) - Form.var (Var.t m2)) := by
    calc e.form b = Form.var Var.n - (lForm b (h1, h2) (Form.var (Var.t i) + Form.var (Var.t j))
          + Form.var (Var.t m1) + Form.var (Var.t m2)) := by rw [← hid]; abel
      _ = _ := by simp only [lForm, Pr.sum]; abel
  have hm0 : (e.form b).tmass = 0 := by rw [Item.tmass_eq]; simp [hn]
  have hez : ∀ m, (e.form b).coef (Var.t m) = 0 :=
    fun m => Form.tmass_coef_zero _ (fun m => Item.coef_t_ge b e m) hm0 m
  have hc0 : (Form.var (Var.t i) + Form.var (Var.t j) - Form.var (Var.t m1) -
      Form.var (Var.t m2)) = 0 := by
    refine Form.zero_of_t _ (fun m => ?_) (fun v hv => tcomb_other v hv i j m1 m2) (by simp [Form.var])
    have := hez m
    rw [he] at this
    simp only [Form.coef_add, Form.coef_sub, Form.coef_const, RL.coef_t] at this
    have a1 : ¬ h1 = RL.t m := fun h => n1 ⟨m, h⟩
    have a2 : ¬ h2 = RL.t m := fun h => n2 ⟨m, h⟩
    simp only [a1, a2, ite_false] at this
    simpa using this
  rw [he, hc0]
  abel

theorem tcomb6_other (v : Var) (hv : ∀ m, v ≠ Var.t m) (m0 i j m2 m3 m4 : ℕ) :
    (Form.var (Var.t m2) + Form.var (Var.t m3) + Form.var (Var.t m4) - Form.var (Var.t m0) -
      Form.var (Var.t i) - Form.var (Var.t j)).coef v = 0 := by
  simp only [Form.coef_sub, Form.coef_add, Form.coef_var]
  have h0 := hv m0
  have h1 := hv i
  have h2 := hv j
  have h3 := hv m2
  have h4 := hv m3
  have h5 := hv m4
  simp [h0, h1, h2, h3, h4, h5]

theorem l_core1 (b : ℕ) (m0 : ℕ) (h2 : RL) (n2 : ¬ ∃ m, h2 = RL.t m)
    (i j m2 m3 m4 : ℕ)
    (hid : lForm b (RL.t m0, h2) (Form.var (Var.t i) + Form.var (Var.t j)) +
      Form.var (Var.t m2) + Form.var (Var.t m3) + Form.var (Var.t m4) = Form.var Var.n) :
    h2.form b = Form.const b := by
  have he : h2.form b = Form.const b +
      (Form.var (Var.t m2) + Form.var (Var.t m3) + Form.var (Var.t m4) - Form.var (Var.t m0) -
        Form.var (Var.t i) - Form.var (Var.t j)) := by
    have key : h2.form b - (Form.const b + (Form.var (Var.t m2) + Form.var (Var.t m3) +
        Form.var (Var.t m4) - Form.var (Var.t m0) - Form.var (Var.t i) - Form.var (Var.t j))) =
        Form.var Var.n - (lForm b (RL.t m0, h2) (Form.var (Var.t i) + Form.var (Var.t j)) +
        Form.var (Var.t m2) + Form.var (Var.t m3) + Form.var (Var.t m4)) := by
      simp only [lForm, Pr.sum, RL.form]; abel
    rw [hid, sub_self] at key
    exact sub_eq_zero.1 key
  have hm0 : (h2.form b).tmass = 0 := by rw [RL.tmass]; simp [n2]
  have hnn : ∀ m, 0 ≤ (h2.form b).coef (Var.t m) := fun m => by
    rw [RL.coef_t]; split_ifs <;> omega
  have hez : ∀ m, (h2.form b).coef (Var.t m) = 0 := fun m => Form.tmass_coef_zero _ hnn hm0 m
  have hc0 : (Form.var (Var.t m2) + Form.var (Var.t m3) + Form.var (Var.t m4) -
      Form.var (Var.t m0) - Form.var (Var.t i) - Form.var (Var.t j)) = 0 := by
    refine Form.zero_of_t _ (fun m => ?_) (fun v hv => tcomb6_other v hv m0 i j m2 m3 m4)
      (by simp [Form.var])
    have := hez m
    rw [he] at this
    simpa using this
  rw [he, hc0]
  abel

theorem l_fin0 (b : ℕ) (S : Set ℕ) (hbU : UniqueAt S b) (h1 h2 : RL)
    (v1 : Item.valid S (Sum.inl h1)) (v2 : Item.valid S (Sum.inl h2))
    (nb1 : ¬ Item.isB b (Sum.inl h1)) (nb2 : ¬ Item.isB b (Sum.inl h2))
    (e : Item) (ve : e.valid S) (hc : Form.const b + e.form b = h1.form b + h2.form b) : False := by
  rcases un_R b S b hbU e (Sum.inl h1) (Sum.inl h2) ve v1 v2 hc with h | h
  · exact nb1 (Item.isB_of_form_all b _ h)
  · exact nb2 (Item.isB_of_form_all b _ h)

theorem lForm_swap (b : ℕ) (h1 h2 : RL) (Q : Form) : lForm b (h1, h2) Q = lForm b (h2, h1) Q := by
  simp only [lForm, Pr.sum]; abel

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
set_option linter.unnecessarySeqFocus false in
/-- Exactly one `l_P` among four items summing to `n`: impossible. -/
theorem after_l (b : ℕ) (S : Set ℕ) (hbU : UniqueAt S b) (h1 h2 : RL) (i j : ℕ)
    (v1 : Item.valid S (Sum.inl h1)) (v2 : Item.valid S (Sum.inl h2))
    (nb1 : ¬ Item.isB b (Sum.inl h1)) (nb2 : ¬ Item.isB b (Sum.inl h2))
    (e2 e3 e4 : Item) (v3 : e2.valid S) (v4 : e3.valid S) (v5 : e4.valid S)
    (h : lForm b (h1, h2) (Form.var (Var.t i) + Form.var (Var.t j)) + e2.form b + e3.form b +
      e4.form b = Form.var Var.n) : False := by
  have hm := congrArg Form.tmass h
  simp only [Form.tmass_add, lForm_tmass, Item.tmass_eq] at hm
  rw [Form.tmass_var_other _ (fun i => by simp)] at hm
  by_cases a1 : ∃ m, h1 = RL.t m <;> by_cases a2 : ∃ m, h2 = RL.t m <;>
    by_cases c2 : ∃ m, e2 = Sum.inl (RL.t m) <;> by_cases c3 : ∃ m, e3 = Sum.inl (RL.t m) <;>
    by_cases c4 : ∃ m, e4 = Sum.inl (RL.t m) <;> simp only [a1, a2, c2, c3, c4, ite_true, ite_false] at hm
  all_goals first
    | omega
    | (obtain ⟨m0, rfl⟩ := a1
       obtain ⟨m2, rfl⟩ := c2
       obtain ⟨m3, rfl⟩ := c3
       obtain ⟨m4, rfl⟩ := c4
       exact nb2 (Item.isB_of_form_all b (Sum.inl h2)
         (l_core1 b m0 h2 a2 i j m2 m3 m4 (by simpa only [Item.form, RL.form] using h))))
    | (obtain ⟨m0, rfl⟩ := a2
       obtain ⟨m2, rfl⟩ := c2
       obtain ⟨m3, rfl⟩ := c3
       obtain ⟨m4, rfl⟩ := c4
       rw [lForm_swap] at h
       exact nb1 (Item.isB_of_form_all b (Sum.inl h1)
         (l_core1 b m0 h1 a1 i j m2 m3 m4 (by simpa only [Item.form, RL.form] using h))))
    | (obtain ⟨m2, rfl⟩ := c2
       obtain ⟨m3, rfl⟩ := c3
       exact l_fin0 b S hbU h1 h2 v1 v2 nb1 nb2 e4 v5
         (l_core0 b h1 h2 a1 a2 i j m2 m3 e4 c4 (by simpa only [Item.form, RL.form] using h)))
    | (obtain ⟨m2, rfl⟩ := c2
       obtain ⟨m4, rfl⟩ := c4
       exact l_fin0 b S hbU h1 h2 v1 v2 nb1 nb2 e3 v4
         (l_core0 b h1 h2 a1 a2 i j m2 m4 e3 c3
           (by rw [← h]; simp only [Item.form, RL.form]; abel)))
    | (obtain ⟨m3, rfl⟩ := c3
       obtain ⟨m4, rfl⟩ := c4
       exact l_fin0 b S hbU h1 h2 v1 v2 nb1 nb2 e2 v3
         (l_core0 b h1 h2 a1 a2 i j m3 m4 e2 c2
           (by rw [← h]; simp only [Item.form, RL.form]; abel)))

/-- All labels: items of `R`/constants, `k_i`, and `l_P` with `Q_P = t_i + t_j`. -/
inductive FItem
  | r (e : Item)
  | k (i : ℕ)
  | l (h1 h2 : RL) (i j : ℕ)

def FItem.form (b : ℕ) : FItem → Form
  | FItem.r e => e.form b
  | FItem.k i => kForm b i
  | FItem.l h1 h2 i j => lForm b (h1, h2) (Form.var (Var.t i) + Form.var (Var.t j))

def FItem.ok (S : Set ℕ) (b : ℕ) : FItem → Prop
  | FItem.r e => e.valid S ∧ ¬ e.isB b
  | FItem.k _ => True
  | FItem.l h1 h2 _ _ => Item.valid S (Sum.inl h1) ∧ Item.valid S (Sum.inl h2) ∧
      ¬ Item.isB b (Sum.inl h1) ∧ ¬ Item.isB b (Sum.inl h2)

def FItem.lo : FItem → ℤ
  | FItem.r _ => 0
  | FItem.k _ => -1
  | FItem.l .. => -4

def FItem.hi : FItem → ℤ
  | FItem.r _ => 1
  | FItem.k _ => -1
  | FItem.l .. => -2

def FItem.nlo : FItem → ℤ
  | FItem.r _ => 0
  | FItem.k _ => 1
  | FItem.l .. => -1

theorem FItem.bounds (b : ℕ) (e : FItem) :
    e.lo ≤ (e.form b).tmass ∧ (e.form b).tmass ≤ e.hi := by
  cases e with
  | r x => rw [FItem.form, Item.tmass_eq]; simp only [FItem.lo, FItem.hi]; split_ifs <;> omega
  | k i => simp [FItem.form, FItem.lo, FItem.hi, kForm_tmass]
  | l h1 h2 i j =>
    rw [FItem.form, lForm_tmass]; simp only [FItem.lo, FItem.hi]; split_ifs <;> omega

theorem FItem.nbound (b : ℕ) (e : FItem) : e.nlo ≤ (e.form b).coef Var.n := by
  cases e with
  | r x => exact Item.coef_n_nonneg b x
  | k i => simp [FItem.form, FItem.nlo, kForm_coef_n]
  | l h1 h2 i j =>
    simp only [FItem.form, FItem.nlo, lForm, Pr.sum, Form.coef_sub, Form.coef_add, Form.coef_var,
      Form.coef_const, ite_true]
    have a1 := Item.coef_n_le b (Sum.inl h1)
    have a2 := Item.coef_n_le b (Sum.inl h2)
    have a3 := Item.coef_n_nonneg b (Sum.inl h1)
    have a4 := Item.coef_n_nonneg b (Sum.inl h2)
    simp only [Item.form] at a1 a2 a3 a4
    simp
    omega

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
set_option linter.unnecessarySeqFocus false in
/-- No four labels avoiding `b` sum formally to `n` (`finite.md`, "No forbidden sum of four"). -/
theorem om_F (b : ℕ) (S : Set ℕ) (hbU : UniqueAt S b) (e1 e2 e3 e4 : FItem)
    (o1 : e1.ok S b) (o2 : e2.ok S b) (o3 : e3.ok S b) (o4 : e4.ok S b)
    (h : e1.form b + e2.form b + e3.form b + e4.form b = Form.var Var.n) : False := by
  have hp2 : e2.form b + e1.form b + e3.form b + e4.form b = Form.var Var.n := by
    rw [← h]; abel
  have hp3 : e3.form b + e1.form b + e2.form b + e4.form b = Form.var Var.n := by
    rw [← h]; abel
  have hp4 : e4.form b + e1.form b + e2.form b + e3.form b = Form.var Var.n := by
    rw [← h]; abel
  have hm := congrArg Form.tmass h
  simp only [Form.tmass_add] at hm
  rw [Form.tmass_var_other _ (fun i => by simp)] at hm
  have hn := congrArg (Form.coef Var.n) h
  simp only [Form.coef_add, Form.coef_var, ite_true] at hn
  have m1 := FItem.bounds b e1
  have m2 := FItem.bounds b e2
  have m3 := FItem.bounds b e3
  have m4 := FItem.bounds b e4
  have q1 := FItem.nbound b e1
  have q2 := FItem.nbound b e2
  have q3 := FItem.nbound b e3
  have q4 := FItem.nbound b e4
  rcases e1 with x1 | i1 | ⟨a1, a2, i1, j1⟩ <;> rcases e2 with x2 | i2 | ⟨b1, b2, i2, j2⟩ <;>
    rcases e3 with x3 | i3 | ⟨c1, c2, i3, j3⟩ <;> rcases e4 with x4 | i4 | ⟨d1, d2, i4, j4⟩
  all_goals simp only [FItem.lo, FItem.hi, FItem.nlo] at m1 m2 m3 m4 q1 q2 q3 q4
  all_goals first
    | omega
    | exact om_R b S hbU x1 x2 x3 x4 o1.1 o2.1 o3.1 o4.1 o1.2 o2.2 o3.2 o4.2 h
    | (refine after_k b i1 x2 x3 x4 o2.2 o3.2 o4.2 ?_ ?_ ?_ h
       all_goals (simp only [FItem.form, kForm_coef_n] at hn q1 q2 q3 q4
                  refine nonv_of_coef_zero b _ ?_
                  omega))
    | (refine after_k b i2 x1 x3 x4 o1.2 o3.2 o4.2 ?_ ?_ ?_ hp2
       all_goals (simp only [FItem.form, kForm_coef_n] at hn q1 q2 q3 q4
                  refine nonv_of_coef_zero b _ ?_
                  omega))
    | (refine after_k b i3 x1 x2 x4 o1.2 o2.2 o4.2 ?_ ?_ ?_ hp3
       all_goals (simp only [FItem.form, kForm_coef_n] at hn q1 q2 q3 q4
                  refine nonv_of_coef_zero b _ ?_
                  omega))
    | (refine after_k b i4 x1 x2 x3 o1.2 o2.2 o3.2 ?_ ?_ ?_ hp4
       all_goals (simp only [FItem.form, kForm_coef_n] at hn q1 q2 q3 q4
                  refine nonv_of_coef_zero b _ ?_
                  omega))
    | exact after_l b S hbU a1 a2 i1 j1 o1.1 o1.2.1 o1.2.2.1 o1.2.2.2 x2 x3 x4 o2.1 o3.1 o4.1 h
    | exact after_l b S hbU b1 b2 i2 j2 o2.1 o2.2.1 o2.2.2.1 o2.2.2.2 x1 x3 x4 o1.1 o3.1 o4.1 hp2
    | exact after_l b S hbU c1 c2 i3 j3 o3.1 o3.2.1 o3.2.2.1 o3.2.2.2 x1 x2 x4 o1.1 o2.1 o4.1 hp3
    | exact after_l b S hbU d1 d2 i4 j4 o4.1 o4.2.1 o4.2.2.1 o4.2.2.2 x1 x2 x3 o1.1 o2.1 o3.1 hp4

end

end GapForms

end GrekosTypicalOrder
