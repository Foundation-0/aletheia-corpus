module

public import AbcConjecture.Foundations.Tiling.TileLimitDefs

@[expose] public section

noncomputable section
namespace AbcFoundations.Tiling.AdditiveLaws

variable {ρ κ ρ' κ' ρ'' κ'' : Type} {I : Finset Bit} {E : Finset ℝ}

theorem valid_sum [DecidableEq ρ] [DecidableEq ρ'] {Q : LeveledPartitionParty Bit → Prop} {s : Sys Bit ρ κ} {s' : Sys Bit ρ' κ'}
    (hs : s.Valid Q) (hs' : s'.Valid Q) : (s.sum s').Valid Q := by
  refine ⟨fun i => by cases i; exacts [hs.1 _, hs'.1 _], fun j => ?_⟩
  rcases j with j | j
  · obtain ⟨i, hi⟩ := hs.2 j
    exact ⟨.inl i, fun j' => by cases j' <;> simp [Sys.sum, Sys.block, hi]⟩
  · obtain ⟨i, hi⟩ := hs'.2 j
    exact ⟨.inr i, fun j' => by cases j' <;> simp [Sys.sum, Sys.block, hi]⟩

theorem valid_diag [DecidableEq ρ] {Q : LeveledPartitionParty Bit → Prop} {x : ρ → LeveledPartitionParty Bit} (hx : ∀ j, Q (x j)) (β : ρ → ℝ) :
    (Sys.diag x β).Valid Q := ⟨hx, fun j => ⟨j, fun _ => Matrix.one_apply⟩⟩

structure Along (s : Sys Bit ρ κ) (s' : Sys Bit ρ' κ') (e : ρ → ρ') (g : κ → κ') : Prop where
  v : ∀ j i, s.v j i = s'.v (e j) (g i)
  x : ∀ i, s.x i = s'.x (g i)
  β : ∀ i, s.β i = s'.β (g i)

theorem Along.sum {ρ₁ κ₁ ρ₁' κ₁' : Type} {s : Sys Bit ρ κ} {s' : Sys Bit ρ' κ'} {t : Sys Bit ρ₁ κ₁}
    {t' : Sys Bit ρ₁' κ₁'} {e : ρ → ρ'} {g : κ → κ'} {e₁ : ρ₁ → ρ₁'} {g₁ : κ₁ → κ₁'} (h : Along s s' e g)
    (h₁ : Along t t' e₁ g₁) : Along (s.sum t) (s'.sum t') (Sum.map e e₁) (Sum.map g g₁) where
  v j i := by cases j <;> cases i; exacts [h.v _ _, rfl, rfl, h₁.v _ _]
  x i := by cases i; exacts [h.x _, h₁.x _]
  β i := by cases i; exacts [h.β _, h₁.β _]

theorem Along.refl (s : Sys Bit ρ κ) : Along s s id id := ⟨fun _ _ => rfl, fun _ => rfl, fun _ => rfl⟩

theorem Along.le [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ'] [Fintype κ']
    {f : SysFun Bit} (hf : LawMono I E f) {s : Sys Bit ρ κ} {s' : Sys Bit ρ' κ'} (hs : s.Valid (Local I E))
    (hs' : s'.Valid (Local I E)) {e : ρ ≃ ρ'} {g : κ → κ'} (h : Along s s' e g) : f s ≤ f s' := by
  classical
  refine hf s' s ((1 : Matrix ρ' ρ' ℤ).submatrix e (Equiv.refl _)) ((1 : Matrix ρ' ρ' ℤ).submatrix (Equiv.refl _) e)
    ((1 : Matrix κ' κ' ℤ).submatrix (Equiv.refl _) g) hs' hs ?_ ?_ ?_ fun i i' hi => ?_
  · rw [Matrix.submatrix_mul_equiv, Matrix.one_mul, Matrix.submatrix_one_equiv]
  · rw [Matrix.submatrix_mul_equiv, Matrix.one_mul, Matrix.submatrix_one_equiv]
  · rw [Matrix.one_submatrix_mul, Matrix.mul_submatrix_one]
    ext j i
    exact h.v j i
  · obtain rfl : i = g i' := by
      by_contra hne
      exact hi (Matrix.one_apply_ne hne)
    exact ⟨(h.x i').symm, (h.β i').le⟩

def Iso (s : Sys Bit ρ κ) (s' : Sys Bit ρ' κ') : Prop := ∃ (e : ρ ≃ ρ') (g : κ ≃ κ'), Along s s' e g

theorem Iso.refl (s : Sys Bit ρ κ) : Iso s s := ⟨.refl _, .refl _, Along.refl s⟩

theorem Iso.symm {s : Sys Bit ρ κ} {s' : Sys Bit ρ' κ'} (h : Iso s s') : Iso s' s := by
  obtain ⟨e, g, h⟩ := h
  exact ⟨e.symm, g.symm, fun j i => by simp [h.v], fun i => by simp [h.x], fun i => by simp [h.β]⟩

theorem Iso.trans {s : Sys Bit ρ κ} {s' : Sys Bit ρ' κ'} {s'' : Sys Bit ρ'' κ''} (h : Iso s s') (h' : Iso s' s'') :
    Iso s s'' := by
  obtain ⟨e, g, h⟩ := h
  obtain ⟨e', g', h'⟩ := h'
  exact ⟨e.trans e', g.trans g', fun j i => (h.v j i).trans (h'.v _ _), fun i => (h.x i).trans (h'.x _),
    fun i => (h.β i).trans (h'.β _)⟩

theorem Iso.sum {ρ₁ κ₁ ρ₁' κ₁' : Type} {s : Sys Bit ρ κ} {s' : Sys Bit ρ' κ'} {t : Sys Bit ρ₁ κ₁}
    {t' : Sys Bit ρ₁' κ₁'} (h : Iso s s') (h₁ : Iso t t') : Iso (s.sum t) (s'.sum t') := by
  obtain ⟨e, g, h⟩ := h
  obtain ⟨e₁, g₁, h₁⟩ := h₁
  exact ⟨e.sumCongr e₁, g.sumCongr g₁, h.sum h₁⟩

theorem iso_comm (s : Sys Bit ρ κ) (s' : Sys Bit ρ' κ') : Iso (s.sum s') (s'.sum s) :=
  ⟨.sumComm _ _, .sumComm _ _, by rintro (j | j) (i | i) <;> rfl, by rintro (i | i) <;> rfl,
    by rintro (i | i) <;> rfl⟩

theorem iso_assoc (s : Sys Bit ρ κ) (s' : Sys Bit ρ' κ') (s'' : Sys Bit ρ'' κ'') :
    Iso ((s.sum s').sum s'') (s.sum (s'.sum s'')) :=
  ⟨.sumAssoc _ _ _, .sumAssoc _ _ _, by rintro ((j | j) | j) ((i | i) | i) <;> rfl,
    by rintro ((i | i) | i) <;> rfl, by rintro ((i | i) | i) <;> rfl⟩

def nil : Sys Bit Empty Empty := Sys.diag Empty.elim Empty.elim

theorem valid_nil {Q : LeveledPartitionParty Bit → Prop} : nil.Valid Q := valid_diag (fun j => j.elim) _

theorem iso_nil (s : Sys Bit ρ κ) : Iso (nil.sum s) s :=
  ⟨.emptySum _ _, .emptySum _ _, by rintro (⟨⟨⟩⟩ | j) (⟨⟨⟩⟩ | i); rfl, by rintro (⟨⟨⟩⟩ | i); rfl,
    by rintro (⟨⟨⟩⟩ | i); rfl⟩

theorem Iso.eq [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ'] [Fintype κ']
    {f : SysFun Bit} (hf : LawMono I E f) {s : Sys Bit ρ κ} {s' : Sys Bit ρ' κ'} (hs : s.Valid (Local I E))
    (hs' : s'.Valid (Local I E)) (h : Iso s s') : f s = f s' := by
  obtain ⟨_, _, h₁⟩ := h.symm
  obtain ⟨_, _, h₂⟩ := h
  exact le_antisymm (h₂.le hf hs hs') (h₁.le hf hs' hs)

variable (I E) in
structure FiniteValidSystem : Type 1 where
  {ρ : Type}
  {κ : Type}
  [finρ : Fintype ρ]
  [decρ : DecidableEq ρ]
  [finκ : Fintype κ]
  {s : Sys Bit ρ κ}
  valid : s.Valid (Local I E)

attribute [instance] FiniteValidSystem.finρ FiniteValidSystem.decρ FiniteValidSystem.finκ

instance : Setoid (FiniteValidSystem I E) := ⟨fun a b => Iso a.s b.s, fun a => Iso.refl a.s, Iso.symm, Iso.trans⟩

variable (I E) in
def Cls : Type 1 := Quotient (inferInstance : Setoid (FiniteValidSystem I E))

def cls [Fintype ρ] [DecidableEq ρ] [Fintype κ] {s : Sys Bit ρ κ} (hs : s.Valid (Local I E)) : Cls I E :=
  Quotient.mk _ ⟨hs⟩

@[elab_as_elim]
theorem Cls.ind {p : Cls I E → Prop} (a : Cls I E) (h : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ]
    {s : Sys Bit ρ κ} (hs : s.Valid (Local I E)), p (cls hs)) : p a :=
  Quotient.inductionOn a fun a => h a.valid

instance : Add (Cls I E) :=
  ⟨Quotient.map₂ (fun a b => ⟨valid_sum a.valid b.valid⟩) fun _ _ h _ _ h' => Iso.sum h h'⟩

instance : Zero (Cls I E) := ⟨cls valid_nil⟩

theorem cls_add [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ'] [Fintype κ'] {s : Sys Bit ρ κ}
    {s' : Sys Bit ρ' κ'} (hs : s.Valid (Local I E)) (hs' : s'.Valid (Local I E)) :
    cls hs + cls hs' = cls (valid_sum hs hs') := rfl

theorem Cls.add_assoc (a b c : Cls I E) : a + b + c = a + (b + c) :=
  Quotient.inductionOn₃ a b c fun _ _ _ => Quotient.sound (iso_assoc _ _ _)

theorem Cls.add_comm (a b : Cls I E) : a + b = b + a :=
  Quotient.inductionOn₂ a b fun _ _ => Quotient.sound (iso_comm _ _)

theorem Cls.zero_add (a : Cls I E) : 0 + a = a := Quotient.inductionOn a fun _ => Quotient.sound (iso_nil _)

instance : AddCommMonoid (Cls I E) where
  add_assoc := Cls.add_assoc
  zero_add := Cls.zero_add
  add_zero a := (Cls.add_comm a 0).trans (Cls.zero_add a)
  add_comm := Cls.add_comm
  nsmul := nsmulRec

def onCls (f : SysFun Bit) (a : Cls I E) : ℝ := f (Quotient.out a).s

theorem onCls_cls [Fintype ρ] [DecidableEq ρ] [Fintype κ] {f : SysFun Bit} (hf : LawMono I E f) {s : Sys Bit ρ κ}
    (hs : s.Valid (Local I E)) : onCls f (cls hs) = f s :=
  Iso.eq hf (Quotient.out (cls hs)).valid hs (Quotient.mk_out (⟨hs⟩ : FiniteValidSystem I E))

def ofCls (Δ : Cls I E → ℝ) : SysFun Bit := fun {ρ κ} s =>
  Δ (@Classical.epsilon _ ⟨0⟩ fun a => ∃ (_ : Fintype ρ) (_ : DecidableEq ρ) (_ : Fintype κ)
    (hs : s.Valid (Local I E)), a = cls hs)

theorem ofCls_eq [Fintype ρ] [DecidableEq ρ] [Fintype κ] (Δ : Cls I E → ℝ) {s : Sys Bit ρ κ}
    (hs : s.Valid (Local I E)) : ofCls Δ s = Δ (cls hs) := by
  obtain ⟨_, _, _, hs', h⟩ := Classical.epsilon_spec (p := fun a => ∃ (_ : Fintype ρ) (_ : DecidableEq ρ)
    (_ : Fintype κ) (hs : s.Valid (Local I E)), a = cls hs) ⟨cls hs, _, _, _, hs, rfl⟩
  exact congrArg Δ (h.trans (Quotient.sound (Iso.refl s)))

end AbcFoundations.Tiling.AdditiveLaws
