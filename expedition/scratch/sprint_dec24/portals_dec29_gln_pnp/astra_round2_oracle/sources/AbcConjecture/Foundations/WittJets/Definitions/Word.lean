module

public import AbcConjecture.Foundations.Heights.Transfer.ZetaCone

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace AbcFoundations.WittJets

inductive LatticeWord (α : Type)
  | atom (a : α)
  | sup (x y : LatticeWord α)
  | inf (x y : LatticeWord α)

namespace LatticeWord
variable {α β γ : Type}
instance : Max (LatticeWord α) := ⟨sup⟩
instance : Min (LatticeWord α) := ⟨inf⟩
def eval {L : Type*} [Lattice L] (f : α → L) : LatticeWord α → L
  | atom a => f a
  | sup x y => x.eval f ⊔ y.eval f
  | inf x y => x.eval f ⊓ y.eval f
def bind (f : α → LatticeWord β) : LatticeWord α → LatticeWord β
  | atom a => f a
  | sup x y => sup (x.bind f) (y.bind f)
  | inf x y => inf (x.bind f) (y.bind f)
def map (f : α → β) (x : LatticeWord α) : LatticeWord β := x.bind fun a => atom (f a)
def All (q : α → Prop) : LatticeWord α → Prop
  | atom a => q a
  | sup x y => x.All q ∧ y.All q
  | inf x y => x.All q ∧ y.All q
def sups (x₀ : LatticeWord α) (l : List (LatticeWord α)) : LatticeWord α := l.foldr sup x₀
def infs (x₀ : LatticeWord α) (l : List (LatticeWord α)) : LatticeWord α := l.foldr inf x₀

section FlatFamilyAndSectionProperties
variable {L : Type*} [Lattice L] (f : α → L)
@[simp] theorem eval_atom (a : α) : (atom a).eval f = f a := rfl
@[simp] theorem eval_sup (x y : LatticeWord α) : (x ⊔ y).eval f = x.eval f ⊔ y.eval f := rfl
@[simp] theorem eval_inf (x y : LatticeWord α) : (x ⊓ y).eval f = x.eval f ⊓ y.eval f := rfl
@[simp] theorem all_atom (q : α → Prop) (a : α) : (atom a).All q ↔ q a := Iff.rfl
@[simp] theorem bind_atom (g : α → LatticeWord β) (a : α) : (atom a).bind g = g a := rfl
@[simp] theorem bind_sup (g : α → LatticeWord β) (x y : LatticeWord α) : (x ⊔ y).bind g = x.bind g ⊔ y.bind g := rfl
@[simp] theorem bind_inf (g : α → LatticeWord β) (x y : LatticeWord α) : (x ⊓ y).bind g = x.bind g ⊓ y.bind g := rfl
theorem eval_bind (h : β → L) (g : α → LatticeWord β) (x : LatticeWord α) : (x.bind g).eval h = x.eval fun a => (g a).eval h := by
  induction x with
  | atom a => rfl
  | sup x y ih ih' => exact congrArg₂ (· ⊔ ·) ih ih'
  | inf x y ih ih' => exact congrArg₂ (· ⊓ ·) ih ih'
theorem eval_map (h : β → L) (g : α → β) (x : LatticeWord α) : (x.map g).eval h = x.eval (h ∘ g) := eval_bind h _ x
theorem bind_bind (g : α → LatticeWord β) (h : β → LatticeWord γ) (x : LatticeWord α) : (x.bind g).bind h = x.bind fun a => (g a).bind h := by
  induction x with
  | atom a => rfl
  | sup x y ih ih' => exact congrArg₂ sup ih ih'
  | inf x y ih ih' => exact congrArg₂ inf ih ih'
theorem All.mono {q q' : α → Prop} (h : ∀ a, q a → q' a) {x : LatticeWord α} (hx : x.All q) : x.All q' := by
  induction x with
  | atom a => exact h a hx
  | sup x y ih ih' => exact ⟨ih hx.1, ih' hx.2⟩
  | inf x y ih ih' => exact ⟨ih hx.1, ih' hx.2⟩
theorem All.bind {q : α → Prop} {q' : β → Prop} {g : α → LatticeWord β} (h : ∀ a, q a → (g a).All q') {x : LatticeWord α}
    (hx : x.All q) : (x.bind g).All q' := by
  induction x with
  | atom a => exact h a hx
  | sup x y ih ih' => exact ⟨ih hx.1, ih' hx.2⟩
  | inf x y ih ih' => exact ⟨ih hx.1, ih' hx.2⟩
theorem All.eval_mem {S : Set L} (hs : ∀ x ∈ S, ∀ y ∈ S, x ⊔ y ∈ S) (hi : ∀ x ∈ S, ∀ y ∈ S, x ⊓ y ∈ S) {x : LatticeWord α}
    (hx : x.All fun a => f a ∈ S) : x.eval f ∈ S := by
  induction x with
  | atom a => exact hx
  | sup x y ih ih' => exact hs _ (ih hx.1) _ (ih' hx.2)
  | inf x y ih ih' => exact hi _ (ih hx.1) _ (ih' hx.2)
theorem all_sups (q : α → Prop) (x₀ : LatticeWord α) (l : List (LatticeWord α)) : (sups x₀ l).All q ↔ x₀.All q ∧ ∀ x ∈ l, x.All q := by
  induction l with
  | nil => simp [sups]
  | cons y l ih => simp only [sups, List.foldr_cons, All, List.forall_mem_cons] at ih ⊢; tauto
theorem all_infs (q : α → Prop) (x₀ : LatticeWord α) (l : List (LatticeWord α)) : (infs x₀ l).All q ↔ x₀.All q ∧ ∀ x ∈ l, x.All q := by
  induction l with
  | nil => simp [infs]
  | cons y l ih => simp only [infs, List.foldr_cons, All, List.forall_mem_cons] at ih ⊢; tauto
theorem eval_sups_le {x₀ : LatticeWord α} {l : List (LatticeWord α)} {b : L} :
    (sups x₀ l).eval f ≤ b ↔ x₀.eval f ≤ b ∧ ∀ x ∈ l, x.eval f ≤ b := by
  induction l with
  | nil => simp [sups]
  | cons y l ih => simp only [sups, List.foldr_cons, eval, sup_le_iff, List.forall_mem_cons] at ih ⊢; tauto
theorem le_eval_infs {x₀ : LatticeWord α} {l : List (LatticeWord α)} {b : L} :
    b ≤ (infs x₀ l).eval f ↔ b ≤ x₀.eval f ∧ ∀ x ∈ l, b ≤ x.eval f := by
  induction l with
  | nil => simp [infs]
  | cons y l ih => simp only [infs, List.foldr_cons, eval, le_inf_iff, List.forall_mem_cons] at ih ⊢; tauto
theorem bind_sups (g : α → LatticeWord β) (x₀ : LatticeWord α) (l : List (LatticeWord α)) :
    (sups x₀ l).bind g = sups (x₀.bind g) (l.map (bind g)) := by
  induction l with
  | nil => rfl
  | cons y l ih => exact congrArg (sup _) ih
theorem bind_infs (g : α → LatticeWord β) (x₀ : LatticeWord α) (l : List (LatticeWord α)) :
    (infs x₀ l).bind g = infs (x₀.bind g) (l.map (bind g)) := by
  induction l with
  | nil => rfl
  | cons y l ih => exact congrArg (inf _) ih
end FlatFamilyAndSectionProperties
end LatticeWord

abbrev Pt (A : Type) := Fin 7 → A
abbrev Blk (n : ℕ) := Option (Fin 6 × Fin n)
def Blk.l {n : ℕ} : Blk n → Fin 7
  | none => 6
  | some q => q.1.castSucc
def Blk.j {n : ℕ} : Blk n → ℕ
  | none => 0
  | some q => q.2
abbrev BlockName₂ (n : ℕ) := Blk n × Bool
abbrev NameWeight (n : ℕ) := BlockName₂ n × Fin n → ℝ≥0

def fr {A M : Type} [SMul A M] [Add M] {n : ℕ} (y : Pt A) (E : BlockName₂ n → M) : BlockName₂ n → M
  | (β, false) => E (β, false) + y β.l • E (β, true)
  | (β, true) => E (β, true)

def wt {n : ℕ} (s t : Blk n → ℝ≥0) : NameWeight n := fun q =>
  if (q.2 : ℕ) = q.1.1.j then (if q.1.2 then t q.1.1 else s q.1.1) else 0
def nb (n : ℕ) (T : Finset (Fin 7)) : ℕ := (Finset.univ.filter fun β : Blk n => β.l ∈ T).card

structure Atom (V : Type) (n : ℕ) where
  y : V
  s : Blk n → ℝ≥0
  t : Blk n → ℝ≥0
  β : ℝ
def Atom.map {V V' : Type} {n : ℕ} (f : V → V') (x : Atom V n) : Atom V' n := ⟨f x.y, x.s, x.t, x.β⟩
def Atom.Pos {V : Type} {n : ℕ} (x : Atom V n) : Prop := x.s ≠ 0 ∨ x.t ≠ 0

def atP {p : ℕ} [Fact p.Prime] [NeZero p] {W : JetTheory.ResData p} {n : ℕ} (ζ : Heights.Comb W n)
    (E : BlockName₂ n → Heights.NameSampleSpace → ZMod (p ^ n)) (σ : ℝ) (x : Atom (Pt (ZMod (p ^ n))) n) : W.M.Sub Unit :=
  (ζ (fr x.y E) (wt x.s x.t)).step (x.β * σ)

inductive Letter (V : Type)
  | t (z : V) (T : Finset (Fin 7)) (θ : ℝ)
  | c (ω : Fin 7 → ℝ≥0) (γ : ℝ)
def Letter.map {V V' : Type} (f : V → V') : Letter V → Letter V'
  | .t z T θ => .t (f z) T θ
  | .c ω γ => .c ω γ
def Letter.IsAdmissibleLetter {V : Type} : Letter V → Prop
  | .t _ T θ => T.Nonempty ∧ 0 ≤ θ
  | .c ω γ => (∀ l, ω l ≤ 1) ∧ (∃ l, 1 / 2 ≤ ω l) ∧ 0 ≤ γ

structure Scale where
  A : ℝ
  ε : ℝ
  A_pos : 0 < A
  ε_pos : 0 < ε

namespace Scale
variable (s : Scale) (n : ℕ) {V : Type} [Zero V]
def N : ℝ := s.ε / s.A
theorem N_pos : 0 < s.N := div_pos s.ε_pos s.A_pos
def vol (β : Blk n) (α : ℝ) : Atom V n := ⟨0, Pi.single β 1, Pi.single β 1, α⟩
def cut (ω : Fin 7 → ℝ≥0) (γ : ℝ) : Atom V n := ⟨0, 0, fun β => ω β.l, γ * s.N⟩
def near (z : V) (T : Finset (Fin 7)) (θ : ℝ) : Atom V n :=
  ⟨z, fun β => if β.l ∈ T then 1 else 0, 0, nb n T * s.A - θ * s.N⟩
def M : LatticeWord (Atom V n) :=
  .infs (.atom (vol n none s.A)) ((Finset.univ : Finset (Blk n)).toList.map fun β =>
    .atom (vol n β s.A) ⊓ .atom ⟨0, 0, Pi.single β 1, 0⟩)
def O : LatticeWord (Atom V n) :=
  s.M n ⊓ .sups (.atom (s.cut n 1 1)) ((Finset.univ : Finset (Blk n)).toList.map fun β =>
    .atom (vol n β (s.A + s.ε * s.N)))
def S : Letter V → LatticeWord (Atom V n)
  | .t z T θ => (s.M n ⊓ .atom (s.near n z T θ)) ⊔ s.O n
  | .c ω γ => (s.M n ⊓ .atom (s.cut n ω γ)) ⊔ s.O n
end Scale

end AbcFoundations.WittJets
