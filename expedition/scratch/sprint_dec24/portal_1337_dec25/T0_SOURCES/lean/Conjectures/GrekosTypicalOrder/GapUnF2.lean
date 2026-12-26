import Conjectures.GrekosTypicalOrder.GapUnF

/-!
# Uniqueness at the marks for all labels (`finite.md`, "Uniqueness at the marks")
-/

namespace GrekosTypicalOrder

namespace GapForms

noncomputable section

open Classical

/-- A member of `R` that is an auxiliary variable `t_m`. -/
def IsT (h : RL) : Prop := ∃ m, h = RL.t m

/-- The pairs `P` and `P'` are equal as unordered pairs. -/
def PEq (P P' : RL × RL) : Prop := P' = P ∨ P' = (P.2, P.1)

/-- The coefficient vector `w_P` of the assigned `t`-indices. -/
def Wv (Qf : RL → RL → ℕ × ℕ) (h1 h2 : RL) (m : ℕ) : ℤ :=
  wv h1 h2 (Qf h1 h2).1 (Qf h1 h2).2 m

/-- The combinatorial facts of the index table (`finite.md`, facts 1-3). -/
structure LTab (Sel : RL → RL → Prop) (Qf : RL → RL → ℕ × ℕ) (Cls : RL → Prop) : Prop where
  sel_symm : ∀ h1 h2, Sel h1 h2 → Sel h2 h1
  qsym : ∀ h1 h2, Sel h1 h2 → Qf h2 h1 = Qf h1 h2
  t1 : ∀ h1 h2 h1' h2' i, Sel h1 h2 → Sel h1' h2' →
    ¬ (∀ m, Wv Qf h1 h2 m = Wv Qf h1' h2' m + if m = i then 1 else 0)
  t2 : ∀ h1 h2 h1' h2' h1'' h2'', Sel h1 h2 → Sel h1' h2' → Sel h1'' h2'' →
    (∀ m, Wv Qf h1 h2 m = Wv Qf h1' h2' m + Wv Qf h1'' h2'' m) →
    ¬ IsT h1' → ¬ IsT h2' → ¬ IsT h1'' → ¬ IsT h2'' → PEq (h1', h2') (h1'', h2'')
  t3 : ∀ h1 h2 h1' h2', Sel h1 h2 → Sel h1' h2' →
    (∀ m, Wv Qf h1 h2 m = Wv Qf h1' h2' m) →
    PEq (h1, h2) (h1', h2') ∨ ∃ i f' g', PEq (h1, h2) (RL.t i, f') ∧ PEq (h1', h2') (RL.t i, g') ∧
      Cls f' ∧ Cls g' ∧ ¬ IsT f' ∧ ¬ IsT g' ∧
      Form.var (Var.t (Qf h1 h2).1) + Form.var (Var.t (Qf h1 h2).2) =
        Form.var (Var.t (Qf h1' h2').1) + Form.var (Var.t (Qf h1' h2').2)

/-- Admissible labels: the `l`-labels are those of the table. -/
def FItem.okU (S : Set ℕ) (b : ℕ) : FItem → Prop
  | FItem.r e => e.valid S
  | FItem.k _ => True
  | FItem.l h1 h2 _ _ => Item.valid S (Sum.inl h1) ∧ Item.valid S (Sum.inl h2) ∧
      ¬ Item.isB b (Sum.inl h1) ∧ ¬ Item.isB b (Sum.inl h2)

def FItem.okT (Sel : RL → RL → Prop) (Qf : RL → RL → ℕ × ℕ) (S : Set ℕ) (b : ℕ) (e : FItem) :
    Prop :=
  e.okU S b ∧ ∀ h1 h2 i j, e = FItem.l h1 h2 i j → Sel h1 h2 ∧ (i, j) = Qf h1 h2

theorem FItem.nhi (b : ℕ) (e : FItem) : (e.form b).coef Var.n ≤ 1 := by
  cases e with
  | r x => exact Item.coef_n_le b x
  | k i => simp [FItem.form, kForm_coef_n]
  | l h1 h2 i j =>
    simp only [FItem.form, lForm, Pr.sum, Form.coef_sub, Form.coef_add, Form.coef_var,
      Form.coef_const, ite_true]
    have a3 := Item.coef_n_nonneg b (Sum.inl h1)
    have a4 := Item.coef_n_nonneg b (Sum.inl h2)
    simp only [Item.form] at a3 a4
    simp
    omega

theorem FItem.coef_t (b : ℕ) (e : FItem) (m : ℕ) : (e.form b).coef (Var.t m) =
    match e with
    | FItem.r x => if x = Sum.inl (RL.t m) then 1 else 0
    | FItem.k i => if m = i then -1 else 0
    | FItem.l h1 h2 i j => - wv h1 h2 i j m := by
  cases e with
  | r x =>
    rcases x with h | c
    · simp only [FItem.form, Item.form, RL.coef_t, Sum.inl.injEq]
    · simp [FItem.form, Item.form]
  | k i => simp [FItem.form, kForm_coef_t]
  | l h1 h2 i j => exact lForm_coef_t b h1 h2 i j m

theorem Form.const_add' (a c : ℤ) : Form.const (a + c) = Form.const a + Form.const c := by
  simp [Form.const]

theorem RL.coef_t_nont (b : ℕ) (h : RL) (hn : ¬ IsT h) (m : ℕ) : (h.form b).coef (Var.t m) = 0 := by
  rw [RL.coef_t]
  have : ¬ h = RL.t m := fun e => hn ⟨m, e⟩
  simp [this]

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
/-- `a = k_i` against a `t`-label and an `l`-label (`finite.md`, Uniqueness, `k_i` case). -/
theorem kl_case (b : ℕ) (S : Set ℕ) (hbU : UniqueAt S b) (hbS : b ∈ S) (x : ℕ) (hxS : x ∈ S)
    (i : ℕ) (xf : Item) (g1 g2 : RL) (gi gj : ℕ)
    (v1 : Item.valid S (Sum.inl g1)) (v2 : Item.valid S (Sum.inl g2))
    (nb1 : ¬ Item.isB b (Sum.inl g1)) (nb2 : ¬ Item.isB b (Sum.inl g2))
    (h : Form.const x + kForm b i = xf.form b + lForm b (g1, g2)
      (Form.var (Var.t gi) + Form.var (Var.t gj))) : False := by
  have hm := congrArg Form.tmass h
  simp only [Form.tmass_add, Form.tmass_const, zero_add, kForm_tmass, lForm_tmass,
    Item.tmass_eq] at hm
  have n1 : ¬ IsT g1 := by
    intro hh; unfold IsT at hh; split_ifs at hm <;> first | omega | (exfalso; tauto)
  have n2 : ¬ IsT g2 := by
    intro hh; unfold IsT at hh; split_ifs at hm <;> first | omega | (exfalso; tauto)
  have ht : ∃ m, xf = Sum.inl (RL.t m) := by
    by_contra hh
    split_ifs at hm <;> first | omega | (exfalso; tauto)
  obtain ⟨m0, rfl⟩ := ht
  have key : Form.const x + g1.form b + g2.form b = Form.const (b + b) + Form.var Var.z +
      (Form.var (Var.t m0) + Form.var (Var.t i) - Form.var (Var.t gi) - Form.var (Var.t gj)) := by
    have e : Form.const x + g1.form b + g2.form b - (Form.const (b + b) + Form.var Var.z +
        (Form.var (Var.t m0) + Form.var (Var.t i) - Form.var (Var.t gi) - Form.var (Var.t gj))) =
        (Form.const x + kForm b i) - (Item.form b (Sum.inl (RL.t m0)) + lForm b (g1, g2)
          (Form.var (Var.t gi) + Form.var (Var.t gj))) := by
      have ht0 : RL.form b (RL.t m0) = Form.var (Var.t m0) := rfl
      simp only [kForm, lForm, Pr.sum, Item.form, ht0, Form.const_add']
      abel
    rw [h, sub_self] at e
    exact sub_eq_zero.1 e
  have hc0 : (Form.var (Var.t m0) + Form.var (Var.t i) - Form.var (Var.t gi) -
      Form.var (Var.t gj)) = 0 := by
    refine Form.zero_of_t _ (fun m => ?_) (fun v hv => tcomb_other v hv m0 i gi gj)
      (by simp [Form.var])
    have := congrArg (Form.coef (Var.t m)) key
    simp only [Form.coef_add, Form.coef_const, Form.coef_var, RL.coef_t_nont b g1 n1,
      RL.coef_t_nont b g2 n2] at this
    have hz : (Var.t m = Var.z) = False := by simp
    simp only [hz, ite_false] at this
    simpa using this.symm
  rw [hc0, add_zero] at key
  exact l_fin1 b S hbU hbS x hxS g1 g2 v1 v2 nb1 nb2 key

theorem Wv_eq (Qf : RL → RL → ℕ × ℕ) (h1 h2 : RL) (i j : ℕ) (hq : Qf h1 h2 = (i, j)) (m : ℕ) :
    Wv Qf h1 h2 m = wv h1 h2 i j m := by
  simp [Wv, hq]

theorem PEq.cases_t {h1 h2 f' : RL} {i : ℕ} (h : PEq (h1, h2) (RL.t i, f')) :
    (h1 = RL.t i ∧ h2 = f') ∨ (h2 = RL.t i ∧ h1 = f') := by
  rcases h with h | h
  · simp only [Prod.mk.injEq] at h; exact Or.inl ⟨h.1.symm, h.2.symm⟩
  · simp only [Prod.mk.injEq] at h; exact Or.inr ⟨h.1.symm, h.2.symm⟩

theorem PEq.sum_t {h1 h2 f' : RL} {i : ℕ} (b : ℕ) (h : PEq (h1, h2) (RL.t i, f')) :
    h1.form b + h2.form b = Form.var (Var.t i) + f'.form b := by
  rcases PEq.cases_t h with ⟨a, c⟩ | ⟨a, c⟩
  · subst a; subst c; rfl
  · subst a; subst c; exact add_comm _ _

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
set_option linter.unnecessarySeqFocus false in
/-- `a = l_P` against an item of `R ∪ T_J` and an `l_{P'}`. -/
theorem la_r (b : ℕ) (S : Set ℕ) (x : ℕ) (hx : UniqueAt S x)
    (Sel : RL → RL → Prop) (Qf : RL → RL → ℕ × ℕ) (Cls : RL → Prop) (tab : LTab Sel Qf Cls)
    (hrx : ∀ f', Cls f' → f'.form b ≠ Form.const x)
    (hCv : ∀ f', Cls f' → Item.valid S (Sum.inl f'))
    (xf : Item) (vf : xf.valid S) (a1 a2 g1 g2 : RL) (ai aj gi gj : ℕ)
    (sa : Sel a1 a2) (sg : Sel g1 g2) (hqa : Qf a1 a2 = (ai, aj)) (hqg : Qf g1 g2 = (gi, gj))
    (h : Form.const x + lForm b (a1, a2) (Form.var (Var.t ai) + Form.var (Var.t aj)) =
      xf.form b + lForm b (g1, g2) (Form.var (Var.t gi) + Form.var (Var.t gj))) :
    xf.form b = Form.const x := by
  have hm := congrArg Form.tmass h
  simp only [Form.tmass_add, Form.tmass_const, zero_add, lForm_tmass, Item.tmass_eq] at hm
  have hc : ∀ m, wv a1 a2 ai aj m = wv g1 g2 gi gj m - (xf.form b).coef (Var.t m) := by
    intro m
    have := congrArg (Form.coef (Var.t m)) h
    simp only [Form.coef_add, Form.coef_const, zero_add, lForm_coef_t] at this
    omega
  by_cases ht : ∃ m0, xf = Sum.inl (RL.t m0)
  · exfalso
    obtain ⟨m0, rfl⟩ := ht
    refine tab.t1 g1 g2 a1 a2 m0 sg sa (fun m => ?_)
    rw [Wv_eq Qf g1 g2 gi gj hqg, Wv_eq Qf a1 a2 ai aj hqa, hc m]
    simp only [Item.form, RL.coef_t, RL.t.injEq]
    by_cases hm0 : m0 = m
    · subst hm0; simp
    · have : ¬ m = m0 := fun e => hm0 e.symm
      simp [hm0, this]
  · have hm0 : (xf.form b).tmass = 0 := by rw [Item.tmass_eq]; simp [ht]
    have hz : ∀ m, (xf.form b).coef (Var.t m) = 0 :=
      fun m => Form.tmass_coef_zero _ (fun m => Item.coef_t_ge b xf m) hm0 m
    have hW : ∀ m, Wv Qf a1 a2 m = Wv Qf g1 g2 m := by
      intro m
      rw [Wv_eq Qf a1 a2 ai aj hqa, Wv_eq Qf g1 g2 gi gj hqg, hc m, hz m]; ring
    rcases tab.t3 a1 a2 g1 g2 sa sg hW with hp | ⟨i, f', g', hpa, hpg, cf, cg, nf, ng, hQ⟩
    · have hsw : lForm b (g1, g2) (Form.var (Var.t gi) + Form.var (Var.t gj)) =
          lForm b (a1, a2) (Form.var (Var.t ai) + Form.var (Var.t aj)) := by
        rcases hp with hp | hp
        · simp only [Prod.mk.injEq] at hp
          obtain ⟨e1, e2⟩ := hp
          rw [e1, e2] at hqg ⊢
          rw [hqa] at hqg
          simp only [Prod.mk.injEq] at hqg
          obtain ⟨rfl, rfl⟩ := hqg
          rfl
        · simp only [Prod.mk.injEq] at hp
          obtain ⟨e1, e2⟩ := hp
          have hq2 := tab.qsym a1 a2 sa
          rw [e1, e2] at hqg ⊢
          rw [hq2, hqa] at hqg
          simp only [Prod.mk.injEq] at hqg
          obtain ⟨rfl, rfl⟩ := hqg
          rw [lForm_swap]
      rw [hsw] at h
      exact (add_right_cancel (h.symm)).symm ▸ rfl
    · rw [hqa, hqg] at hQ
      simp only at hQ
      have e1 := PEq.sum_t b hpa
      have e2 := PEq.sum_t b hpg
      have key : Form.const x + g'.form b = f'.form b + xf.form b := by
        have e : Form.const x + g'.form b - (f'.form b + xf.form b) =
            (Form.const x + lForm b (a1, a2) (Form.var (Var.t ai) + Form.var (Var.t aj))) -
            (xf.form b + lForm b (g1, g2) (Form.var (Var.t gi) + Form.var (Var.t gj))) := by
          simp only [lForm, Pr.sum]
          have ea : a1.form b + a2.form b = Form.var (Var.t i) + f'.form b := e1
          have eg : g1.form b + g2.form b = Form.var (Var.t i) + g'.form b := e2
          rw [ea, eg, ← hQ]
          abel
        rw [h, sub_self] at e
        exact sub_eq_zero.1 e
      have vg' : Item.valid S (Sum.inl g') := hCv g' cg
      have vf' : Item.valid S (Sum.inl f') := hCv f' cf
      rcases un_R b S x hx (Sum.inl g') (Sum.inl f') xf vg' vf' vf key with e | e
      · exact absurd e (hrx f' cf)
      · exact e

/-- `a = l_P` against a `k_j` and an `l_{P'}`: excluded by fact 1. -/
theorem la_k (x : ℕ) (b : ℕ)
    (Sel : RL → RL → Prop) (Qf : RL → RL → ℕ × ℕ) (Cls : RL → Prop) (tab : LTab Sel Qf Cls)
    (j : ℕ) (a1 a2 g1 g2 : RL) (ai aj gi gj : ℕ)
    (sa : Sel a1 a2) (sg : Sel g1 g2) (hqa : Qf a1 a2 = (ai, aj)) (hqg : Qf g1 g2 = (gi, gj))
    (h : Form.const x + lForm b (a1, a2) (Form.var (Var.t ai) + Form.var (Var.t aj)) =
      kForm b j + lForm b (g1, g2) (Form.var (Var.t gi) + Form.var (Var.t gj))) : False := by
  refine tab.t1 a1 a2 g1 g2 j sa sg (fun m => ?_)
  rw [Wv_eq Qf g1 g2 gi gj hqg, Wv_eq Qf a1 a2 ai aj hqa]
  have := congrArg (Form.coef (Var.t m)) h
  simp only [Form.coef_add, Form.coef_const, zero_add, lForm_coef_t, kForm_coef_t] at this
  split_ifs at this ⊢ <;> omega

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
set_option linter.unnecessarySeqFocus false in
/-- `a = l_P` against two `l` labels: excluded by fact 2 and parity. -/
theorem la_l (x : ℕ) (b : ℕ)
    (Sel : RL → RL → Prop) (Qf : RL → RL → ℕ × ℕ) (Cls : RL → Prop) (tab : LTab Sel Qf Cls)
    (a1 a2 f1 f2 g1 g2 : RL) (ai aj fi fj gi gj : ℕ)
    (sa : Sel a1 a2) (sf : Sel f1 f2) (sg : Sel g1 g2) (hqa : Qf a1 a2 = (ai, aj))
    (hqf : Qf f1 f2 = (fi, fj)) (hqg : Qf g1 g2 = (gi, gj))
    (h : Form.const x + lForm b (a1, a2) (Form.var (Var.t ai) + Form.var (Var.t aj)) =
      lForm b (f1, f2) (Form.var (Var.t fi) + Form.var (Var.t fj)) +
      lForm b (g1, g2) (Form.var (Var.t gi) + Form.var (Var.t gj))) : False := by
  have hm := congrArg Form.tmass h
  simp only [Form.tmass_add, Form.tmass_const, zero_add, lForm_tmass] at hm
  have hn := congrArg (Form.coef Var.n) h
  simp only [Form.coef_add, Form.coef_const, zero_add] at hn
  have hc : ∀ m, wv a1 a2 ai aj m = wv f1 f2 fi fj m + wv g1 g2 gi gj m := by
    intro m
    have := congrArg (Form.coef (Var.t m)) h
    simp only [Form.coef_add, Form.coef_const, zero_add, lForm_coef_t] at this
    omega
  have nf1 : ¬ IsT f1 := by intro hh; unfold IsT at hh; split_ifs at hm <;> first | omega | (exfalso; tauto)
  have nf2 : ¬ IsT f2 := by intro hh; unfold IsT at hh; split_ifs at hm <;> first | omega | (exfalso; tauto)
  have ng1 : ¬ IsT g1 := by intro hh; unfold IsT at hh; split_ifs at hm <;> first | omega | (exfalso; tauto)
  have ng2 : ¬ IsT g2 := by intro hh; unfold IsT at hh; split_ifs at hm <;> first | omega | (exfalso; tauto)
  have ta1 : IsT a1 := by
    by_contra hh; unfold IsT at hh nf1 nf2 ng1 ng2; split_ifs at hm <;> first | omega | (exfalso; tauto)
  have ta2 : IsT a2 := by
    by_contra hh; unfold IsT at hh nf1 nf2 ng1 ng2; split_ifs at hm <;> first | omega | (exfalso; tauto)
  have hp := tab.t2 a1 a2 f1 f2 g1 g2 sa sf sg (fun m => by
    rw [Wv_eq Qf a1 a2 ai aj hqa, Wv_eq Qf f1 f2 fi fj hqf, Wv_eq Qf g1 g2 gi gj hqg]; exact hc m)
    nf1 nf2 ng1 ng2
  have hsame : lForm b (f1, f2) (Form.var (Var.t fi) + Form.var (Var.t fj)) =
      lForm b (g1, g2) (Form.var (Var.t gi) + Form.var (Var.t gj)) := by
    rcases hp with hp | hp
    · simp only [Prod.mk.injEq] at hp
      obtain ⟨e1, e2⟩ := hp
      rw [e1, e2] at hqg ⊢
      rw [hqf] at hqg
      simp only [Prod.mk.injEq] at hqg
      obtain ⟨rfl, rfl⟩ := hqg
      rfl
    · simp only [Prod.mk.injEq] at hp
      obtain ⟨e1, e2⟩ := hp
      have hq2 := tab.qsym f1 f2 sf
      rw [e1, e2] at hqg ⊢
      rw [hq2, hqf] at hqg
      simp only [Prod.mk.injEq] at hqg
      obtain ⟨rfl, rfl⟩ := hqg
      rw [lForm_swap]
  rw [hsame] at hn
  obtain ⟨ma, rfl⟩ := ta1
  obtain ⟨mb, rfl⟩ := ta2
  simp only [lForm, Pr.sum, Form.coef_sub, Form.coef_add, Form.coef_var, Form.coef_const,
    RL.form, ite_true] at hn
  simp at hn
  omega

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
set_option linter.unnecessarySeqFocus false in
theorem un_F (b : ℕ) (S : Set ℕ) (x : ℕ) (hx : UniqueAt S x) (hbU : UniqueAt S b)
    (hbS : b ∈ S) (hxS : x ∈ S)
    (Sel : RL → RL → Prop) (Qf : RL → RL → ℕ × ℕ) (Cls : RL → Prop) (tab : LTab Sel Qf Cls)
    (hrx : ∀ f', Cls f' → f'.form b ≠ Form.const x)
    (hCv : ∀ f', Cls f' → Item.valid S (Sum.inl f'))
    (a f g : FItem) (oa : a.okT Sel Qf S b) (of : f.okT Sel Qf S b) (og : g.okT Sel Qf S b)
    (h : Form.const x + a.form b = f.form b + g.form b) :
    f.form b = Form.const x ∨ g.form b = Form.const x := by
  have hm := congrArg Form.tmass h
  simp only [Form.tmass_add, Form.tmass_const, zero_add] at hm
  have hn := congrArg (Form.coef Var.n) h
  simp only [Form.coef_add, Form.coef_const, zero_add] at hn
  have m1 := FItem.bounds b a
  have m2 := FItem.bounds b f
  have m3 := FItem.bounds b g
  have q1 := FItem.nbound b a
  have q2 := FItem.nbound b f
  have q3 := FItem.nbound b g
  have r1 := FItem.nhi b a
  have r2 := FItem.nhi b f
  have r3 := FItem.nhi b g
  have ht : ∀ m, (a.form b).coef (Var.t m) = (f.form b).coef (Var.t m) + (g.form b).coef (Var.t m) := by
    intro m
    have := congrArg (Form.coef (Var.t m)) h
    simpa only [Form.coef_add, Form.coef_const, zero_add] using this
  rcases a with xa | ia | ⟨a1, a2, ai, aj⟩ <;> rcases f with xf | jf | ⟨f1, f2, fi, fj⟩ <;>
    rcases g with xg | jg | ⟨g1, g2, gi, gj⟩
  all_goals simp only [FItem.lo, FItem.hi, FItem.nlo] at m1 m2 m3 q1 q2 q3
  all_goals simp only [FItem.form, kForm_coef_n] at hn q1 q2 q3 r1 r2 r3
  all_goals first
    | (exfalso; simp only [FItem.form, lForm_tmass, kForm_tmass, Item.tmass_eq] at hm m1 m2 m3
       split_ifs at hm m1 m2 m3 <;> omega)
    | skip
  case r.r.r =>
    exact un_K b S x hx (Sum.inl xa) (Sum.inl xf) (Sum.inl xg)
        (fun y hy => by cases hy; exact oa.1) (fun y hy => by cases hy; exact of.1)
        (fun y hy => by cases hy; exact og.1) h
  case r.r.k =>
    exact un_K b S x hx (Sum.inl xa) (Sum.inl xf) (Sum.inr jg)
        (fun y hy => by cases hy; exact oa.1) (fun y hy => by cases hy; exact of.1)
        (fun y hy => by cases hy) h
  case r.k.r =>
    exact un_K b S x hx (Sum.inl xa) (Sum.inr jf) (Sum.inl xg)
        (fun y hy => by cases hy; exact oa.1) (fun y hy => by cases hy)
        (fun y hy => by cases hy; exact og.1) h
  case k.r.k =>
    exact un_K b S x hx (Sum.inr ia) (Sum.inl xf) (Sum.inr jg)
        (fun y hy => by cases hy) (fun y hy => by cases hy; exact of.1)
        (fun y hy => by cases hy) h
  case k.k.r =>
    exact un_K b S x hx (Sum.inr ia) (Sum.inr jf) (Sum.inl xg)
        (fun y hy => by cases hy) (fun y hy => by cases hy)
        (fun y hy => by cases hy; exact og.1) h
  case k.k.k =>
    exact un_K b S x hx (Sum.inr ia) (Sum.inr jf) (Sum.inr jg)
        (fun y hy => by cases hy) (fun y hy => by cases hy) (fun y hy => by cases hy) h
  case k.r.l =>
    exact (kl_case b S hbU hbS x hxS ia xf g1 g2 gi gj og.1.1 og.1.2.1 og.1.2.2.1
        og.1.2.2.2 h).elim
  case k.l.r =>
    exact (kl_case b S hbU hbS x hxS ia xg f1 f2 fi fj of.1.1 of.1.2.1 of.1.2.2.1
        of.1.2.2.2 (h.trans (add_comm _ _))).elim
  case l.r.l =>
    exact Or.inl (la_r b S x hx Sel Qf Cls tab hrx hCv xf of.1 a1 a2 g1 g2 ai aj gi gj
        (oa.2 a1 a2 ai aj rfl).1 (og.2 g1 g2 gi gj rfl).1
        (oa.2 a1 a2 ai aj rfl).2.symm (og.2 g1 g2 gi gj rfl).2.symm h)
  case l.l.r =>
    exact Or.inr (la_r b S x hx Sel Qf Cls tab hrx hCv xg og.1 a1 a2 f1 f2 ai aj fi fj
        (oa.2 a1 a2 ai aj rfl).1 (of.2 f1 f2 fi fj rfl).1
        (oa.2 a1 a2 ai aj rfl).2.symm (of.2 f1 f2 fi fj rfl).2.symm (h.trans (add_comm _ _)))
  case l.k.l =>
    exact (la_k x b Sel Qf Cls tab jf a1 a2 g1 g2 ai aj gi gj
        (oa.2 a1 a2 ai aj rfl).1 (og.2 g1 g2 gi gj rfl).1
        (oa.2 a1 a2 ai aj rfl).2.symm (og.2 g1 g2 gi gj rfl).2.symm h).elim
  case l.l.k =>
    exact (la_k x b Sel Qf Cls tab jg a1 a2 f1 f2 ai aj fi fj
        (oa.2 a1 a2 ai aj rfl).1 (of.2 f1 f2 fi fj rfl).1
        (oa.2 a1 a2 ai aj rfl).2.symm (of.2 f1 f2 fi fj rfl).2.symm (h.trans (add_comm _ _))).elim
  case l.l.l =>
    exact (la_l x b Sel Qf Cls tab a1 a2 f1 f2 g1 g2 ai aj fi fj gi gj
        (oa.2 a1 a2 ai aj rfl).1 (of.2 f1 f2 fi fj rfl).1 (og.2 g1 g2 gi gj rfl).1
        (oa.2 a1 a2 ai aj rfl).2.symm (of.2 f1 f2 fi fj rfl).2.symm
        (og.2 g1 g2 gi gj rfl).2.symm h).elim

end

end GapForms

end GrekosTypicalOrder
