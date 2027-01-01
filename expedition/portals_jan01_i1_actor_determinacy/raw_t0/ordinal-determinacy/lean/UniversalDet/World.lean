import Mathlib.SetTheory.ZFC.VonNeumann
import Mathlib.SetTheory.ZFC.Ordinal
import Mathlib.SetTheory.Cardinal.Regular

/-!
Semantic target language. Structures are actual sets with inherited membership.
An additional unary predicate is used only for tagged rank embeddings. In the
pure language the predicate is interpreted by the empty set, so its atoms
can always be eliminated by replacing them by false.
-/
namespace UniversalDet
noncomputable section
abbrev Z := ZFSet.{0}
abbrev Ord := Ordinal.{0}
open ZFSet

/-- Finite first-order formulas over variable labels α. An existential
quantifier binds the fresh variable none. -/
inductive Form : Type → Type 1 where
  | eq {α} (i j : α) : Form α
  | mem {α} (i j : α) : Form α
  | pred {α} (i : α) : Form α
  | neg {α} (p : Form α) : Form α
  | conj {α} (p q : Form α) : Form α
  | ex {α} (p : Form (Option α)) : Form α

variable {α : Type}
def bindVar (x : Z) (v : α → Z) : Option α → Z
  | none => x
  | some i => v i

def Form.sat (W : Z) (S : Z → Prop) : {α : Type} → Form α → (α → Z) → Prop
  | _, .eq i j, v => v i = v j
  | _, .mem i j, v => v i ∈ v j
  | _, .pred i, v => S (v i)
  | _, .neg p, v => ¬ p.sat W S v
  | _, .conj p q, v => p.sat W S v ∧ q.sat W S v
  | _, .ex p, v => ∃ x ∈ W, p.sat W S (bindVar x v)

def Holds (W : Z) (p : Form α) (v : α → Z) := p.sat W (fun _ => False) v
def InModel (W : Z) (v : α → Z) := ∀ i, v i ∈ W

/-- Unique definition over W with any finite tuple of ordinals of W. -/
def OD (W a : Z) : Prop :=
  a ∈ W ∧ ∃ (n : ℕ) (p : Form (Option (Fin n))) (v : Fin n → Z),
    InModel W v ∧ (∀ i, (v i).IsOrdinal) ∧
    ∀ x ∈ W, Holds W p (bindVar x v) ↔ x = a

def Separates (W : Z) : Prop :=
  ∀ (n : ℕ) (p : Form (Option (Fin n))) (v : Fin n → Z), InModel W v →
    ∀ a ∈ W, (ZFSet.sep (fun x => Holds W p (bindVar x v)) a) ∈ W

def Replaces (W : Z) : Prop :=
  ∀ (n : ℕ) (p : Form (Option (Option (Fin n)))) (v : Fin n → Z), InModel W v →
    ∀ a ∈ W, (∀ x ∈ a, ∃! y, y ∈ W ∧ Holds W p (bindVar y (bindVar x v))) →
      ∃ b ∈ W, ∀ y : Z, y ∈ b ↔ y ∈ W ∧ ∃ x ∈ a, Holds W p (bindVar y (bindVar x v))

/-- For transitive carriers, extensionality and foundation are inherited.
The internal power set contains exactly the subsets belonging to W. -/
structure ModelsZF (W : Z) : Prop where
  trans : W.IsTransitive
  empty : (∅ : Z) ∈ W
  pair : ∀ x ∈ W, ∀ y ∈ W, ({x, y} : Z) ∈ W
  union : ∀ a ∈ W, ⋃₀ a ∈ W
  power : ∀ a ∈ W, a.powerset ∩ W ∈ W
  infinity : ZFSet.omega ∈ W
  sep : Separates W
  repl : Replaces W

def ChoiceIn (W : Z) : Prop :=
  ∀ a ∈ W, (∀ x ∈ a, ZFSet.Nonempty x) →
    ∃ f ∈ W, ZFSet.IsFunc a (⋃₀ a) f ∧
      ∀ x ∈ a, ∀ y : Z, ZFSet.pair x y ∈ f → y ∈ x

def ModelsZFC (W : Z) := ModelsZF W ∧ ChoiceIn W

def rankIn (W : Z) (η : Ord) : Z := W ∩ ZFSet.vonNeumann η

def graphOn (a : Z) (j : Z → Z) : Z :=
  ZFSet.range fun x : a => ZFSet.pair x.val (j x.val)

def Elementary (S : Z → Prop) (M N : Z) (j : Z → Z) : Prop :=
  (∀ x ∈ M, j x ∈ N) ∧ ∀ (n : ℕ) (p : Form (Fin n)) (v : Fin n → Z),
    InModel M v → (p.sat M S v ↔ p.sat N S (j ∘ v))

def MovesPast (j : Z → Z) (κ η : Ord) : Prop :=
  (∀ α < κ, j α.toZFSet = α.toZFSet) ∧ η.toZFSet ∈ j κ.toZFSet

def CardinalIn (W : Z) (κ : Ord) : Prop :=
  κ.toZFSet ∈ W ∧ ∀ β < κ, ¬ ∃ f ∈ W, IsFunc β.toZFSet κ.toZFSet f ∧
    ∀ y ∈ κ.toZFSet, ∃ x ∈ β.toZFSet, ZFSet.pair x y ∈ f

def ExtendibleIn (W : Z) (κ : Ord) : Prop :=
  Ordinal.omega0 < κ ∧ CardinalIn W κ ∧
  ∀ η > κ, η.toZFSet ∈ W → ∃ (ζ : Ord) (j : Z → Z), ζ.toZFSet ∈ W ∧
    graphOn (rankIn W η) j ∈ W ∧
    Elementary (fun _ => False) (rankIn W η) (rankIn W ζ) j ∧ MovesPast j κ η

def UnboundedExtendibles (W : Z) : Prop :=
  ∀ α : Ord, α.toZFSet ∈ W → ∃ κ > α, ExtendibleIn W κ

/-- Brooke-Taylor Definition 6, with the predicate on ambient ranks. -/
def PredicateExtendible (Ω : Ord) (S : Z → Prop) (κ : Ord) : Prop :=
  κ < Ω ∧ κ.card.ord = κ ∧
  ∀ η > κ, η < Ω → ∃ ζ < Ω, ∃ j : Z → Z,
    Elementary S (ZFSet.vonNeumann η) (ZFSet.vonNeumann ζ) j ∧ MovesPast j κ η

/-- Brooke-Taylor Proposition 7, the predicate-extendibility formulation
of one Vopěnka cardinal. Predicates are restricted by the domain of sat. -/
def Vopenka (Ω : Cardinal.{0}) : Prop :=
  Ω.IsInaccessible ∧ ∀ S : Z → Prop, ∃ κ, PredicateExtendible Ω.ord S κ

end
end UniversalDet
