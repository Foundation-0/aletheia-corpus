import UniversalDet.Separation
import UniversalDet.SequenceImage

/-!
# Finite table syntax for the stationary-tower test

We use finite nested ordered pairs as rows. Tuple membership and bounded
quantifiers below are represented by ordinary formulas of the pure set
language. No extra predicate for correctness is required.
-/

namespace UniversalDet.Search
noncomputable section
open ZFSet

variable {α β : Type}

private theorem bind_mem {W a : Z} {v : α → Z} (hv : InModel W v) (ha : a ∈ W) :
    InModel W (bindVar a v)
  | none => ha
  | some i => hv i

private theorem components {W x y : Z} (hw : W.IsTransitive) (h : pair x y ∈ W) :
    x ∈ W ∧ y ∈ W := by
  have both : ({x,y} : Z) ∈ W := hw _ h (mem_pair.mpr (Or.inr rfl))
  exact ⟨hw _ both (mem_pair.mpr (.inl rfl)),hw _ both (mem_pair.mpr (.inr rfl))⟩

inductive Row (α : Type) where
  | col (i : α)
  | join (s t : Row α)

namespace Row

def eval (v : α → Z) : Row α → Z
  | .col i => v i
  | .join s t => pair (s.eval v) (t.eval v)

def syntaxAt : Row α → {β : Type} → (α → β) → β → Form β
  | .col i, _, f, k => .eq k (f i)
  | .join s t, _, f, k =>
    let g := fun a => some (some (f a))
    .ex (.ex (.conj (Form.ordered (some none) none (some (some k)))
      (.conj (s.syntaxAt g (some none)) (t.syntaxAt g none))))

theorem sat {W : Z} (hw : W.IsTransitive) (S : Z → Prop) (r : Row α)
    (v : β → Z) (hv : InModel W v) (f : α → β) (k : β) :
    (r.syntaxAt f k).sat W S v ↔ v k = r.eval (v ∘ f) := by
  induction r generalizing β with
  | col i => rfl
  | join s t ihs iht =>
    let g := fun i => some (some (f i))
    let u := fun a b => bindVar b (bindVar a v)
    have compute (a b : Z) (ha : a ∈ W) (hb : b ∈ W) :
        ((Form.ordered (some none) none (some (some k))).sat W S (u a b) ∧
        (s.syntaxAt g (some none)).sat W S (u a b) ∧
        (t.syntaxAt g none).sat W S (u a b)) ↔
        v k = pair a b ∧ a = s.eval (v ∘ f) ∧ b = t.eval (v ∘ f) :=
      and_congr (Form.sat_ordered hw S (u a b) (some none) none (some (some k)) (hv k))
        (and_congr (ihs (u a b) (bind_mem (bind_mem hv ha) hb) g (some none))
          (iht (u a b) (bind_mem (bind_mem hv ha) hb) g none))
    constructor
    · rintro ⟨a,ha,b,hb,h⟩
      obtain ⟨e,rfl,rfl⟩ := (compute a b ha hb).mp h
      exact e
    · intro eq
      have cc := components hw (show pair (s.eval (v ∘ f)) (t.eval (v ∘ f)) ∈ W from
        (show (s.join t).eval (v ∘ f) ∈ W from eq ▸ hv k))
      exact ⟨_,cc.1,_,cc.2,(compute _ _ cc.1 cc.2).mpr ⟨eq,rfl,rfl⟩⟩
end Row

/-- A bounded condition together with a proof of its pure-language translation. -/
structure Clause (α : Type) where
  sem : (α → Z) → Prop
  form : Form α
  sat : ∀ {W : Z}, W.IsTransitive → ∀ (S : Z → Prop) (v : α → Z),
    InModel W v → (form.sat W S v ↔ sem v)

namespace Clause

def mem (a b : α) : Clause α :=
  ⟨fun v => v a ∈ v b,.mem a b,fun _ _ _ _ => Iff.rfl⟩

def entry (r : Row α) (a : α) : Clause α where
  sem := fun v => r.eval v ∈ v a
  form := .under a (r.syntaxAt some none)
  sat := by
    intro W h S v hv
    rw [Form.sat_under h S v _ _ (hv a)]
    constructor
    · rintro ⟨z,hz,hv'⟩
      have eq : z = r.eval v :=
        (r.sat h S (bindVar z v) (bind_mem hv (h _ (hv a) hz)) some none).mp hv'
      exact eq ▸ hz
    · intro hr
      exact ⟨_,hr,(r.sat h S (bindVar _ v) (bind_mem hv (h _ (hv a) hr)) some none).mpr rfl⟩

def two (a b r : α) : Clause α := entry (.join (.col a) (.col b)) r

def three (a b c r : α) : Clause α :=
  entry (.join (.join (.col a) (.col b)) (.col c)) r

def four (a b c d r : α) : Clause α :=
  entry (.join (.join (.join (.col a) (.col b)) (.col c)) (.col d)) r

def five (a b c d e r : α) : Clause α :=
  entry (.join (.join (.join (.join (.col a) (.col b)) (.col c)) (.col d)) (.col e)) r

def neg (a : Clause α) : Clause α :=
  ⟨fun v => ¬ a.sem v,.neg a.form,fun h S v hv => not_congr (a.sat h S v hv)⟩

def conj (a b : Clause α) : Clause α :=
  ⟨fun v => a.sem v ∧ b.sem v,.conj a.form b.form,
    fun h S v hv => and_congr (a.sat h S v hv) (b.sat h S v hv)⟩

def disj (a b : Clause α) : Clause α where
  sem := fun v => a.sem v ∨ b.sem v
  form := (neg (conj (neg a) (neg b))).form
  sat := by
    intro W h S v hv
    rw [(neg (conj (neg a) (neg b))).sat h S v hv]
    change (¬ (¬ a.sem v ∧ ¬ b.sem v)) ↔ _
    simp only [not_and,not_not,← or_iff_not_imp_left]

def ex (a : α) (p : Clause (Option α)) : Clause α where
  sem := fun v => ∃ z ∈ v a, p.sem (bindVar z v)
  form := .under a p.form
  sat := by
    intro W h S v hv
    rw [Form.sat_under h S v a _ (hv a)]
    exact exists_congr (fun z => and_congr_right (fun hz =>
      p.sat h S _ (bind_mem hv (h _ (hv a) hz))))

def all (a : α) (p : Clause (Option α)) : Clause α where
  sem := fun v => ∀ z ∈ v a, p.sem (bindVar z v)
  form := (neg (ex a p.neg)).form
  sat := by
    intro W h S v hv
    rw [(neg (ex a p.neg)).sat h S v hv]
    change (¬ ∃ z ∈ v a, ¬ p.sem (bindVar z v)) ↔ _
    simp only [not_exists, not_and, not_not]

def imp (a b : Clause α) : Clause α where
  sem := fun v => a.sem v → b.sem v
  form := a.form.imp b.form
  sat := fun h S v hv => (Form.sat_imp _ S v _ _).trans
    (imp_congr (a.sat h S v hv) (b.sat h S v hv))

theorem transfer {M N : Z} {S : Z → Prop} {j : Z → Z} (e : Elementary S M N j)
    (hm : M.IsTransitive) (hn : N.IsTransitive)
    {n : ℕ} (p : Clause (Fin n)) (v : Fin n → Z) (hv : InModel M v) :
    p.sem v ↔ p.sem (j ∘ v) :=
  (p.sat hm S v hv).symm.trans ((e.2 n p.form v hv).trans
    (p.sat hn S _ (fun i => e.maps (hv i))))

end Clause
end
end UniversalDet.Search
