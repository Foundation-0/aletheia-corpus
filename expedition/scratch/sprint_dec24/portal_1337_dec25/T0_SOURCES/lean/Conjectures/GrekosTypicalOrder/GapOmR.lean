import Conjectures.GrekosTypicalOrder.GapForms
import Conjectures.GrekosTypicalOrder.Modular

/-!
# The omission part of the finite check for `R ∪ T_J` (`finite.md`, first section)

Items are labels of `R` or constants (elements of `T_J`).  We show there is no formal identity
`e₁ + e₂ + e₃ + e₄ = n` among items avoiding `b`.
-/

namespace GrekosTypicalOrder

namespace GapForms

noncomputable section

open Classical

/-- An item: a label of `R` or a constant. -/
abbrev Item := RL ⊕ ℕ

def Item.form (b : ℕ) : Item → Form
  | Sum.inl a => a.form b
  | Sum.inr c => Form.const c

/-- Validity: the constants lie in `S = O ∪ T`. -/
def Item.valid (S : Set ℕ) : Item → Prop
  | Sum.inl (RL.y (Sum.inl o)) => o ∈ S
  | Sum.inl (RL.v (Sum.inl o)) => o ∈ S
  | Sum.inr c => c ∈ S
  | _ => True

/-- The item is the number `b`. -/
def Item.isB (b : ℕ) (e : Item) : Prop :=
  e = Sum.inl (RL.y (Sum.inl b)) ∨ e = Sum.inr b

/-- Items other than `v`-labels have nonnegative coefficients. -/
theorem Item.coef_nonneg (b : ℕ) (e : Item) (he : ∀ a, e ≠ Sum.inl (RL.v a)) (w : Var) :
    0 ≤ (e.form b).coef w := by
  rcases e with (a | c)
  · cases a with
    | y a =>
      cases a with
      | inl o => simp [Item.form, RL.form, Y.form]
      | inr p => simp [Item.form, RL.form, Y.form]; split_ifs <;> omega
    | z => simp [Item.form, RL.form]; split_ifs <;> omega
    | u a => simp [Item.form, RL.form]; split_ifs <;> omega
    | v a => exact absurd rfl (he a)
    | t i => simp [Item.form, RL.form]; split_ifs <;> omega
  · simp [Item.form]

theorem Y.coef_z (a : Y) : a.form.coef Var.z = 0 := by cases a <;> simp [Y.form]
theorem Y.coef_t (a : Y) (i : ℕ) : a.form.coef (Var.t i) = 0 := by cases a <;> simp [Y.form]
theorem Y.coef_u (a : Y) (a' : Y) : a.form.coef (Var.u a') = 0 := by cases a <;> simp [Y.form]
theorem Y.coef_s (a : Y) (p : ℕ) : a.form.coef (Var.s p) = if a = Sum.inr p then 1 else 0 := by
  cases a with
  | inl o => simp [Y.form]
  | inr p' =>
    simp only [Y.form, Form.coef_var, Var.s.injEq, Sum.inr.injEq]
    by_cases h : p = p' <;> simp [h, eq_comm]

theorem item_simple (b : ℕ) (e : Item) (nv : ∀ a, e ≠ Sum.inl (RL.v a))
    (hz : (e.form b).coef Var.z = 0) (ht : ∀ i, (e.form b).coef (Var.t i) = 0)
    (hu : ∀ a', (e.form b).coef (Var.u a') = 0) :
    (∃ o, e = Sum.inl (RL.y (Sum.inl o))) ∨ (∃ p, e = Sum.inl (RL.y (Sum.inr p))) ∨
      ∃ c, e = Sum.inr c := by
  rcases e with (a | c)
  · cases a with
    | y a =>
      cases a with
      | inl o => exact Or.inl ⟨o, rfl⟩
      | inr p => exact Or.inr (Or.inl ⟨p, rfl⟩)
    | z => simp [Item.form, RL.form] at hz
    | u a => simpa [Item.form, RL.form] using hu a
    | v a => exact absurd rfl (nv a)
    | t i => simpa [Item.form, RL.form] using ht i
  · exact Or.inr (Or.inr ⟨c, rfl⟩)

theorem uniq_const {S : Set ℕ} {b : ℕ} (hbU : UniqueAt S b) (x3 x4 x : ℕ) (hx : x ∈ S)
    (h3 : x3 ∈ S) (h4 : x4 ∈ S) (h : (x3 : ℤ) + x4 = b + x) : x3 = b ∨ x4 = b := by
  have h' : b + x = x3 + x4 := by omega
  rcases hbU x hx x3 h3 x4 h4 h' with h | h
  · exact Or.inl h.symm
  · exact Or.inr h.symm

set_option linter.unusedTactic false in
/-- The two remaining terms of a mate completion. -/
theorem core_two (b : ℕ) (S : Set ℕ) (hbU : UniqueAt S b) (a : Y) (haS : ∀ o, a = Sum.inl o → o ∈ S)
    (e3 e4 : Item) (v3 : e3.valid S) (v4 : e4.valid S) (nb3 : ¬ e3.isB b) (nb4 : ¬ e4.isB b)
    (nv3 : ∀ a, e3 ≠ Sum.inl (RL.v a)) (nv4 : ∀ a, e4 ≠ Sum.inl (RL.v a))
    (h : e3.form b + e4.form b = Form.const b + a.form) : False := by
  have n3 := fun w => Item.coef_nonneg b e3 nv3 w
  have n4 := fun w => Item.coef_nonneg b e4 nv4 w
  have hc := congrArg Prod.snd h
  have hzero : ∀ w, (Form.const (b : ℤ) + a.form).coef w = a.form.coef w := by
    intro w; simp
  have hz := congrArg (Form.coef Var.z) h
  have ht := fun i => congrArg (Form.coef (Var.t i)) h
  have hu := fun a' => congrArg (Form.coef (Var.u a')) h
  have hs := fun p => congrArg (Form.coef (Var.s p)) h
  simp only [Form.coef_add, hzero, Y.coef_z, Y.coef_t, Y.coef_u] at hz ht hu
  have s3 := item_simple b e3 nv3 (by linarith [n3 Var.z, n4 Var.z])
    (fun i => by linarith [n3 (Var.t i), n4 (Var.t i), ht i])
    (fun a' => by linarith [n3 (Var.u a'), n4 (Var.u a'), hu a'])
  have s4 := item_simple b e4 nv4 (by linarith [n3 Var.z, n4 Var.z])
    (fun i => by linarith [n3 (Var.t i), n4 (Var.t i), ht i])
    (fun a' => by linarith [n3 (Var.u a'), n4 (Var.u a'), hu a'])
  simp only [Form.coef_add, hzero, Y.coef_s] at hs
  rcases s3 with ⟨x3, rfl⟩ | ⟨x3, rfl⟩ | ⟨x3, rfl⟩ <;>
    rcases s4 with ⟨x4, rfl⟩ | ⟨x4, rfl⟩ | ⟨x4, rfl⟩ <;> rcases a with x | x
  all_goals simp only [Item.form, RL.form, Y.form, Form.const, Prod.snd_add] at hc
  all_goals first
    | (exfalso; have h1 := hs x3; have h2 := hs x4; have h3 := hs x
       simp [Item.form, RL.form, Y.form] at h1 h2 h3 <;> (split_ifs at h1 h2 h3 <;> omega))
    | (have := uniq_const hbU x3 x4 x (haS x rfl) (by simpa [Item.valid] using v3)
          (by simpa [Item.valid] using v4) (by exact_mod_cast hc)
       rcases this with rfl | rfl
       · exact nb3 (by simp [Item.isB])
       · exact nb4 (by simp [Item.isB]))
    | (simp [Form.var] at hc
       first
       | exact nb3 (by simp [Item.isB]; omega)
       | exact nb4 (by simp [Item.isB]; omega))

theorem Item.coef_n_v (b : ℕ) (a : Y) : (Item.form b (Sum.inl (RL.v a))).coef Var.n = 1 := by
  cases a <;> simp [Item.form, RL.form, Y.form]

theorem Item.coef_n_nonv (b : ℕ) (e : Item) (he : ∀ a, e ≠ Sum.inl (RL.v a)) :
    (e.form b).coef Var.n = 0 := by
  rcases e with (a | c)
  · cases a with
    | y a => cases a <;> simp [Item.form, RL.form, Y.form]
    | z => simp [Item.form, RL.form]
    | u a => simp [Item.form, RL.form]
    | v a => exact absurd rfl (he a)
    | t i => simp [Item.form, RL.form]
  · simp [Item.form]

theorem Item.coef_u_nonv (b : ℕ) (e : Item) (he : ∀ a, e ≠ Sum.inl (RL.v a)) (a : Y) :
    (e.form b).coef (Var.u a) = if e = Sum.inl (RL.u a) then 1 else 0 := by
  rcases e with (x | c)
  · cases x with
    | y x => cases x <;> simp [Item.form, RL.form, Y.form]
    | z => simp [Item.form, RL.form]
    | u x =>
      simp only [Item.form, RL.form, Form.coef_var, Var.u.injEq, Sum.inl.injEq, RL.u.injEq]
      by_cases h : a = x <;> simp [h, eq_comm]
    | v x => exact absurd rfl (he x)
    | t i => simp [Item.form, RL.form]
  · simp [Item.form]

/-- Four items cannot sum to `n` (formally) while avoiding `b`. -/
theorem after_v (b : ℕ) (S : Set ℕ) (hbU : UniqueAt S b) (a : Y)
    (haS : ∀ o, a = Sum.inl o → o ∈ S) (e2 e3 e4 : Item)
    (v2 : e2.valid S) (v3 : e3.valid S) (v4 : e4.valid S)
    (nb2 : ¬ e2.isB b) (nb3 : ¬ e3.isB b) (nb4 : ¬ e4.isB b)
    (nv2 : ∀ a, e2 ≠ Sum.inl (RL.v a)) (nv3 : ∀ a, e3 ≠ Sum.inl (RL.v a))
    (nv4 : ∀ a, e4 ≠ Sum.inl (RL.v a))
    (h : Item.form b (Sum.inl (RL.v a)) + e2.form b + e3.form b + e4.form b = Form.var Var.n) :
    False := by
  have hu := congrArg (Form.coef (Var.u a)) h
  have hv : (Item.form b (Sum.inl (RL.v a))).coef (Var.u a) = -1 := by
    cases a <;> simp [Item.form, RL.form, Y.form]
  simp only [Form.coef_add, hv, Item.coef_u_nonv b e2 nv2, Item.coef_u_nonv b e3 nv3,
    Item.coef_u_nonv b e4 nv4, Form.coef_var] at hu
  have hmain : e2.form b + e3.form b + e4.form b =
      Form.var (Var.u a) + (Form.const b + a.form) := by
    have hV : Item.form b (Sum.inl (RL.v a)) = Form.var Var.n - Form.const b - a.form -
        Form.var (Var.u a) := rfl
    calc e2.form b + e3.form b + e4.form b
        = (Item.form b (Sum.inl (RL.v a)) + e2.form b + e3.form b + e4.form b) -
          Item.form b (Sum.inl (RL.v a)) := by abel
      _ = Form.var Var.n - (Form.var Var.n - Form.const b - a.form - Form.var (Var.u a)) := by
          rw [h, hV]
      _ = Form.var (Var.u a) + (Form.const b + a.form) := by abel
  have hform : Item.form b (Sum.inl (RL.u a)) = Form.var (Var.u a) := rfl
  simp only [reduceCtorEq, ite_false] at hu
  by_cases c2 : e2 = Sum.inl (RL.u a)
  · subst c2
    rw [hform, add_assoc] at hmain
    exact core_two b S hbU a haS e3 e4 v3 v4 nb3 nb4 nv3 nv4 (add_left_cancel hmain)
  · by_cases c3 : e3 = Sum.inl (RL.u a)
    · subst c3
      rw [hform] at hmain
      have : e2.form b + e4.form b = Form.const b + a.form := by
        apply add_left_cancel (a := Form.var (Var.u a))
        rw [← hmain]; abel
      exact core_two b S hbU a haS e2 e4 v2 v4 nb2 nb4 nv2 nv4 this
    · by_cases c4 : e4 = Sum.inl (RL.u a)
      · subst c4
        rw [hform] at hmain
        have : e2.form b + e3.form b = Form.const b + a.form := by
          apply add_left_cancel (a := Form.var (Var.u a))
          rw [← hmain]; abel
        exact core_two b S hbU a haS e2 e3 v2 v3 nb2 nb3 nv2 nv3 this
      · simp [c2, c3, c4] at hu

theorem om_R (b : ℕ) (S : Set ℕ) (hbU : UniqueAt S b) (e1 e2 e3 e4 : Item)
    (v1 : e1.valid S) (v2 : e2.valid S) (v3 : e3.valid S) (v4 : e4.valid S)
    (nb1 : ¬ e1.isB b) (nb2 : ¬ e2.isB b) (nb3 : ¬ e3.isB b) (nb4 : ¬ e4.isB b)
    (h : e1.form b + e2.form b + e3.form b + e4.form b = Form.var Var.n) : False := by
  have hn := congrArg (Form.coef Var.n) h
  simp only [Form.coef_add, Form.coef_var, ite_true] at hn
  have haS : ∀ (x : Item) (a : Y), x = Sum.inl (RL.v a) → x.valid S → ∀ o, a = Sum.inl o → o ∈ S := by
    intro x a hx hv o ho
    subst hx; subst ho
    exact hv
  have cn : ∀ e : Item, (e.form b).coef Var.n = if ∃ a, e = Sum.inl (RL.v a) then 1 else 0 := by
    intro e
    by_cases hp : ∃ a, e = Sum.inl (RL.v a)
    · obtain ⟨a, rfl⟩ := hp
      simp [Item.coef_n_v]
    · simp only [hp, ite_false]
      exact Item.coef_n_nonv b e (fun a h => hp ⟨a, h⟩)
  rw [cn e1, cn e2, cn e3, cn e4] at hn
  by_cases p1 : ∃ a, e1 = Sum.inl (RL.v a) <;> by_cases p2 : ∃ a, e2 = Sum.inl (RL.v a) <;>
    by_cases p3 : ∃ a, e3 = Sum.inl (RL.v a) <;> by_cases p4 : ∃ a, e4 = Sum.inl (RL.v a) <;>
    simp only [p1, p2, p3, p4, ite_true, ite_false] at hn
  all_goals first
    | omega
    | (obtain ⟨a, rfl⟩ := p1
       exact after_v b S hbU a (haS _ a rfl v1) e2 e3 e4 v2 v3 v4 nb2 nb3 nb4
         (fun a h => p2 ⟨a, h⟩) (fun a h => p3 ⟨a, h⟩) (fun a h => p4 ⟨a, h⟩) h)
    | (obtain ⟨a, rfl⟩ := p2
       exact after_v b S hbU a (haS _ a rfl v2) e1 e3 e4 v1 v3 v4 nb1 nb3 nb4
         (fun a h => p1 ⟨a, h⟩) (fun a h => p3 ⟨a, h⟩) (fun a h => p4 ⟨a, h⟩)
         (by rw [← h]; abel))
    | (obtain ⟨a, rfl⟩ := p3
       exact after_v b S hbU a (haS _ a rfl v3) e1 e2 e4 v1 v2 v4 nb1 nb2 nb4
         (fun a h => p1 ⟨a, h⟩) (fun a h => p2 ⟨a, h⟩) (fun a h => p4 ⟨a, h⟩)
         (by rw [← h]; abel))
    | (obtain ⟨a, rfl⟩ := p4
       exact after_v b S hbU a (haS _ a rfl v4) e1 e2 e3 v1 v2 v3 nb1 nb2 nb3
         (fun a h => p1 ⟨a, h⟩) (fun a h => p2 ⟨a, h⟩) (fun a h => p3 ⟨a, h⟩)
         (by rw [← h]; abel))

/-- Total degree of a form (sum of the coefficients of the variables). -/
def Form.deg (f : Form) : ℤ := f.1.sum fun _ c => c

theorem Form.deg_add (f g : Form) : (f + g).deg = f.deg + g.deg := by
  simp only [Form.deg, Prod.fst_add]
  exact Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)

theorem Form.deg_var (w : Var) : (Form.var w).deg = 1 := by
  simp [Form.deg, Form.var]

theorem Form.deg_const (c : ℤ) : (Form.const c).deg = 0 := by
  simp [Form.deg, Form.const]

/-- Items that are not `v`-labels are a single variable or a constant of `S`. -/
theorem item_nonv_shape (b : ℕ) (S : Set ℕ) (e : Item) (nv : ∀ a, e ≠ Sum.inl (RL.v a))
    (hv : e.valid S) :
    (∃ w, e.form b = Form.var w) ∨ ∃ k : ℕ, k ∈ S ∧ e.form b = Form.const k := by
  rcases e with (a | c)
  · cases a with
    | y a =>
      cases a with
      | inl o => exact Or.inr ⟨o, hv, rfl⟩
      | inr p => exact Or.inl ⟨Var.s p, rfl⟩
    | z => exact Or.inl ⟨Var.z, rfl⟩
    | u a => exact Or.inl ⟨Var.u a, rfl⟩
    | v a => exact absurd rfl (nv a)
    | t i => exact Or.inl ⟨Var.t i, rfl⟩
  · exact Or.inr ⟨c, hv, rfl⟩

theorem Item.coef_n_eq (b : ℕ) (e : Item) :
    (e.form b).coef Var.n = if ∃ a, e = Sum.inl (RL.v a) then 1 else 0 := by
  by_cases hp : ∃ a, e = Sum.inl (RL.v a)
  · obtain ⟨a, rfl⟩ := hp
    simp [Item.coef_n_v]
  · simp only [hp, ite_false]
    exact Item.coef_n_nonv b e (fun a h => hp ⟨a, h⟩)

theorem un_R_v (b : ℕ) (x : ℕ) (a' a'' : Y) (g : Item) (pg : ∀ a, g ≠ Sum.inl (RL.v a))
    (h : Form.const x + Item.form b (Sum.inl (RL.v a')) =
      Item.form b (Sum.inl (RL.v a'')) + g.form b) : g.form b = Form.const x := by
  have hu := congrArg (Form.coef (Var.u a')) h
  have hv1 : (Item.form b (Sum.inl (RL.v a'))).coef (Var.u a') = -1 := by
    cases a' <;> simp [Item.form, RL.form, Y.form]
  have hv2 : (Item.form b (Sum.inl (RL.v a''))).coef (Var.u a') =
      if a'' = a' then -1 else 0 := by
    simp only [Item.form, RL.form, Form.coef_sub, Form.coef_var, Form.coef_const, Y.coef_u]
    by_cases hh : a'' = a'
    · simp [hh]
    · have hh' : ¬ a' = a'' := fun e => hh e.symm
      simp [hh, hh']
  simp only [Form.coef_add, Form.coef_const, zero_add, hv1, hv2,
    Item.coef_u_nonv b g pg] at hu
  have hae : a'' = a' := by
    by_contra hne
    simp only [hne, ite_false] at hu
    split_ifs at hu <;> omega
  subst hae
  have : Item.form b (Sum.inl (RL.v a'')) + Form.const x =
      Item.form b (Sum.inl (RL.v a'')) + g.form b :=
    (add_comm _ _).trans h
  exact (add_left_cancel this).symm

/-- Uniqueness at a mark for `R ∪ T_J` (`finite.md`, first section): formal version. -/
theorem un_R (b : ℕ) (S : Set ℕ) (x : ℕ) (hx : UniqueAt S x) (a f g : Item)
    (va : a.valid S) (vf : f.valid S) (vg : g.valid S)
    (h : Form.const x + a.form b = f.form b + g.form b) :
    f.form b = Form.const x ∨ g.form b = Form.const x := by
  have hn := congrArg (Form.coef Var.n) h
  simp only [Form.coef_add, Form.coef_const, zero_add] at hn
  rw [Item.coef_n_eq b a, Item.coef_n_eq b f, Item.coef_n_eq b g] at hn
  by_cases pa : ∃ a', a = Sum.inl (RL.v a')
  · obtain ⟨a', rfl⟩ := pa
    by_cases pf : ∃ a'', f = Sum.inl (RL.v a'')
    · obtain ⟨a'', rfl⟩ := pf
      have pg : ∀ a, g ≠ Sum.inl (RL.v a) := by
        intro a hg
        have : ∃ a'', g = Sum.inl (RL.v a'') := ⟨a, hg⟩
        simp [this] at hn
      exact Or.inr (un_R_v b x a' a'' g pg h)
    · by_cases pg : ∃ a'', g = Sum.inl (RL.v a'')
      · obtain ⟨a'', rfl⟩ := pg
        have h' : Form.const x + Item.form b (Sum.inl (RL.v a')) =
            Item.form b (Sum.inl (RL.v a'')) + f.form b := by rw [h, add_comm]
        exact Or.inl (un_R_v b x a' a'' f (fun a hf => pf ⟨a, hf⟩) h')
      · simp [pf, pg] at hn
  · have pf : ¬ ∃ a'', f = Sum.inl (RL.v a'') := by
      intro hf; by_cases pg : ∃ a'', g = Sum.inl (RL.v a'') <;> simp [pa, hf, pg] at hn
    have pg : ¬ ∃ a'', g = Sum.inl (RL.v a'') := by
      intro hg; by_cases pf' : ∃ a'', f = Sum.inl (RL.v a'') <;> simp [pa, hg, pf'] at hn
    have nva : ∀ a', a ≠ Sum.inl (RL.v a') := fun a' h => pa ⟨a', h⟩
    have nvf : ∀ a', f ≠ Sum.inl (RL.v a') := fun a' h => pf ⟨a', h⟩
    have nvg : ∀ a', g ≠ Sum.inl (RL.v a') := fun a' h => pg ⟨a', h⟩
    have hd := congrArg Form.deg h
    rw [Form.deg_add, Form.deg_add, Form.deg_const] at hd
    have hc := congrArg Prod.snd h
    rcases item_nonv_shape b S a nva va with ⟨wa, ea⟩ | ⟨ka, hka, ea⟩ <;>
    rcases item_nonv_shape b S f nvf vf with ⟨wf, ef⟩ | ⟨kf, hkf, ef⟩ <;>
    rcases item_nonv_shape b S g nvg vg with ⟨wg, eg⟩ | ⟨kg, hkg, eg⟩ <;>
    rw [ea, ef, eg] at hd h hc <;>
    simp only [Form.deg_var, Form.deg_const] at hd
    all_goals try omega
    · right
      simp only [Form.const, Form.var, Prod.snd_add] at hc
      rw [eg]; simp only [Form.const]; congr 1; omega
    · left
      simp only [Form.const, Form.var, Prod.snd_add] at hc
      rw [ef]; simp only [Form.const]; congr 1; omega
    · simp only [Form.const, Prod.snd_add] at hc
      rcases hx ka hka kf hkf kg hkg (by omega) with e | e
      · left; rw [ef, e]
      · right; rw [eg, e]

end

end GapForms

end GrekosTypicalOrder
