/- Reading edition
Defines free lattice expressions with evaluation, substitution and atom predicates, then
seven-slot stage data, constraints and scaling families whose expressions encode tight and
cut-out conditions on Witt coordinates.
-/

module

public import P.Auxiliary.P.PrimePowerFiltrationCombinationLawsPart3

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace AuxiliaryTheory.CoordinateModels

inductive LatticeExpression (α : Type)
  | atom (a : α)
  | sup (x y : LatticeExpression α)
  | inf (x y : LatticeExpression α)

namespace LatticeExpression
variable {α β γ : Type}
instance : Max (LatticeExpression α) := ⟨sup⟩
instance : Min (LatticeExpression α) := ⟨inf⟩
def eval {L : Type*} [Lattice L] (f : α → L) : LatticeExpression α → L
  | atom a => f a
  | sup x y => x.eval f ⊔ y.eval f
  | inf x y => x.eval f ⊓ y.eval f
def compose_sum (f : α → LatticeExpression β) : LatticeExpression α → LatticeExpression β
  | atom a => f a
  | sup x y => sup (x.compose_sum f) (y.compose_sum f)
  | inf x y => inf (x.compose_sum f) (y.compose_sum f)
def map (f : α → β) (x : LatticeExpression α) : LatticeExpression β := x.compose_sum fun a => atom (f a)
def everyAtom (q : α → Prop) : LatticeExpression α → Prop
  | atom a => q a
  | sup x y => x.everyAtom q ∧ y.everyAtom q
  | inf x y => x.everyAtom q ∧ y.everyAtom q
def joinExpressions (x₀ : LatticeExpression α) (l : List (LatticeExpression α)) : LatticeExpression α := l.foldr sup x₀
def infList (x₀ : LatticeExpression α) (l : List (LatticeExpression α)) : LatticeExpression α := l.foldr inf x₀

section Evaluation4
variable {L : Type*} [Lattice L] (f : α → L)
@[simp] theorem eval_atom (a : α) : (atom a).eval f = f a := rfl
@[simp] theorem eval_sup (x y : LatticeExpression α) : (x ⊔ y).eval f = x.eval f ⊔ y.eval f := rfl
@[simp] theorem eval_inf (x y : LatticeExpression α) : (x ⊓ y).eval f = x.eval f ⊓ y.eval f := rfl
@[simp] theorem everyAtom_atom (q : α → Prop) (a : α) : (atom a).everyAtom q ↔ q a := Iff.rfl
@[simp] theorem compose_atom (g : α → LatticeExpression β) (a : α) : (atom a).compose_sum g = g a := rfl
@[simp] theorem compose_sup (g : α → LatticeExpression β) (x y : LatticeExpression α) : (x ⊔ y).compose_sum g = x.compose_sum g ⊔ y.compose_sum g := rfl
@[simp] theorem compose_inf (g : α → LatticeExpression β) (x y : LatticeExpression α) : (x ⊓ y).compose_sum g = x.compose_sum g ⊓ y.compose_sum g := rfl
theorem eval_compose (h : β → L) (g : α → LatticeExpression β) (x : LatticeExpression α) :
    (x.compose_sum g).eval h = x.eval fun a => (g a).eval h := by
  induction x <;> simp [compose_sum, eval, *]
theorem eval_map2 (h : β → L) (g : α → β) (x : LatticeExpression α) : (x.map g).eval h = x.eval (h ∘ g) :=
  eval_compose h (fun a => atom (g a)) x
theorem compose_compose (g : α → LatticeExpression β) (h : β → LatticeExpression γ) (x : LatticeExpression α) :
    (x.compose_sum g).compose_sum h = x.compose_sum fun a => (g a).compose_sum h := by
  induction x <;> simp [compose_sum, *]
theorem everyAtom.mono {q q' : α → Prop} (h : ∀ a, q a → q' a) {x : LatticeExpression α} (hx : x.everyAtom q) : x.everyAtom q' := by
  induction x <;> simp_all [everyAtom]
theorem everyAtom.compose_sum {q : α → Prop} {q' : β → Prop} {g : α → LatticeExpression β} (h : ∀ a, q a → (g a).everyAtom q')
    {x : LatticeExpression α}
    (hx : x.everyAtom q) : (x.compose_sum g).everyAtom q' := by
  induction x <;> simp_all [everyAtom, LatticeExpression.compose_sum]
theorem everyAtom.eval_mem2 {S : Set L} (hs : ∀ x ∈ S, ∀ y ∈ S, x ⊔ y ∈ S)
    (hi : ∀ x ∈ S, ∀ y ∈ S, x ⊓ y ∈ S) {x : LatticeExpression α}
    (hx : x.everyAtom fun a => f a ∈ S) : x.eval f ∈ S := by
  induction x with
  | atom => exact hx
  | sup _ _ i j => exact hs _ (i hx.1) _ (j hx.2)
  | inf _ _ i j => exact hi _ (i hx.1) _ (j hx.2)
theorem everyAtom_supList (q : α → Prop) (x₀ : LatticeExpression α) (l : List (LatticeExpression α)) :
    (joinExpressions x₀ l).everyAtom q ↔ x₀.everyAtom q ∧ ∀ x ∈ l, x.everyAtom q := by
  induction l <;> simp_all [joinExpressions, everyAtom, and_left_comm]
theorem everyAtom_infList (q : α → Prop) (x₀ : LatticeExpression α) (l : List (LatticeExpression α)) :
    (infList x₀ l).everyAtom q ↔ x₀.everyAtom q ∧ ∀ x ∈ l, x.everyAtom q := by
  induction l <;> simp_all [infList, everyAtom, and_left_comm]
theorem supList_eval_le_iff {x₀ : LatticeExpression α} {l : List (LatticeExpression α)} {b : L} :
    (joinExpressions x₀ l).eval f ≤ b ↔ x₀.eval f ≤ b ∧ ∀ x ∈ l, x.eval f ≤ b := by
  induction l <;> simp_all [joinExpressions, eval, and_left_comm]
theorem le_infList_eval_iff {x₀ : LatticeExpression α} {l : List (LatticeExpression α)} {b : L} :
    b ≤ (infList x₀ l).eval f ↔ b ≤ x₀.eval f ∧ ∀ x ∈ l, b ≤ x.eval f := by
  induction l <;> simp_all [infList, eval, and_left_comm]
theorem supList_compose (g : α → LatticeExpression β) (x₀ : LatticeExpression α) (l : List (LatticeExpression α)) :
    (joinExpressions x₀ l).compose_sum g = joinExpressions (x₀.compose_sum g) (l.map (compose_sum g)) := by
  induction l <;> simp_all [joinExpressions, compose_sum]
theorem infList_compose (g : α → LatticeExpression β) (x₀ : LatticeExpression α) (l : List (LatticeExpression α)) :
    (infList x₀ l).compose_sum g = infList (x₀.compose_sum g) (l.map (compose_sum g)) := by
  induction l <;> simp_all [infList, compose_sum]
end Evaluation4
end LatticeExpression

abbrev CoordinateFamily (A : Type) := Fin 7 → A
abbrev SignedDigitExpansion (n : ℕ) := Option (Fin 6 × Fin n)
def SignedDigitExpansion.slot {n : ℕ} : SignedDigitExpansion n → Fin 7
  | none => 6
  | some q => q.1.castSucc
def SignedDigitExpansion.depth3 {n : ℕ} : SignedDigitExpansion n → ℕ
  | none => 0
  | some q => q.2
abbrev IsPlaneNorm (n : ℕ) := SignedDigitExpansion n × Bool
abbrev LaurentPoly (n : ℕ) := IsPlaneNorm n × Fin n → ℝ≥0

def survives {A M : Type} [SMul A M] [Add M] {n : ℕ} (y : CoordinateFamily A) (E : IsPlaneNorm n → M) : IsPlaneNorm n → M
  | (β, false) => E (β, false) + y β.slot • E (β, true)
  | (β, true) => E (β, true)

def wt {n : ℕ} (s t : SignedDigitExpansion n → ℝ≥0) : LaurentPoly n := fun q =>
  if (q.2 : ℕ) = q.1.1.depth3 then (if q.1.2 then t q.1.1 else s q.1.1) else 0
def sevenSlotCoordinateCount (n : ℕ) (T : Finset (Fin 7)) : ℕ := (Finset.univ.filter fun β : SignedDigitExpansion n => β.slot ∈ T).card

structure StageDatum (V : Type) (n : ℕ) where
  y : V
  s : SignedDigitExpansion n → ℝ≥0
  t : SignedDigitExpansion n → ℝ≥0
  β : ℝ
def StageDatum.map {V V' : Type} {n : ℕ} (f : V → V') (x : StageDatum V n) : StageDatum V' n := ⟨f x.y, x.s, x.t, x.β⟩
def StageDatum.SlotIndex {V : Type} {n : ℕ} (x : StageDatum V n) : Prop := x.s ≠ 0 ∨ x.t ≠ 0

def stageSubspace {p : ℕ} [Fact p.Prime] [NeZero p] {W : PrimeCoordinates.ResidueClosureModel p} {n : ℕ} (ζ : GrowthScaleModels.PrimePowerCombination W n)
    (E : IsPlaneNorm n → GrowthScaleModels.SampleDomain → ZMod (p ^ n)) (σ : ℝ) (x : StageDatum (CoordinateFamily (ZMod (p ^ n))) n) :
    W.M.Sub Unit :=
  (ζ (survives x.y E) (wt x.s x.t)).step (x.β * σ)

inductive Constraint (V : Type)
  | t (z : V) (T : Finset (Fin 7)) (θ : ℝ)
  | c (ω : Fin 7 → ℝ≥0) (γ : ℝ)
def Constraint.map {V V' : Type} (f : V → V') : Constraint V → Constraint V'
  | .t z T θ => .t (f z) T θ
  | .c ω γ => .c ω γ
def Constraint.withinBounds {V : Type} : Constraint V → Prop
  | .t _ T θ => T.Nonempty ∧ 0 ≤ θ
  | .c ω γ => (∀ l, ω l ≤ 1) ∧ (∃ l, 1 / 2 ≤ ω l) ∧ 0 ≤ γ

structure InfiniteDepthScaling where
  A : ℝ
  ε : ℝ
  A_pos : 0 < A
  ε_pos : 0 < ε

namespace InfiniteDepthScaling
variable (s : InfiniteDepthScaling) (n : ℕ) {V : Type} [Zero V]
def N : ℝ := s.ε / s.A
theorem N_pos : 0 < s.N := div_pos s.ε_pos s.A_pos
def volume3 (β : SignedDigitExpansion n) (α : ℝ) : StageDatum V n := ⟨0, Pi.single β 1, Pi.single β 1, α⟩
def cut2 (ω : Fin 7 → ℝ≥0) (γ : ℝ) : StageDatum V n := ⟨0, 0, fun β => ω β.slot, γ * s.N⟩
def slotSubsetStageDatum (z : V) (T : Finset (Fin 7)) (θ : ℝ) : StageDatum V n :=
  ⟨z, fun β => if β.slot ∈ T then 1 else 0, 0, sevenSlotCoordinateCount n T * s.A - θ * s.N⟩
def M : LatticeExpression (StageDatum V n) :=
  .infList (.atom (volume3 n none s.A)) ((Finset.univ : Finset (SignedDigitExpansion n)).toList.map fun β =>
    .atom (volume3 n β s.A) ⊓ .atom ⟨0, 0, Pi.single β 1, 0⟩)
def CoordPolynomial : LatticeExpression (StageDatum V n) :=
  s.M n ⊓ .joinExpressions (.atom (s.cut2 n 1 1)) ((Finset.univ : Finset (SignedDigitExpansion n)).toList.map fun β =>
    .atom (volume3 n β (s.A + s.ε * s.N)))
def S : Constraint V → LatticeExpression (StageDatum V n)
  | .t z T θ => (s.M n ⊓ .atom (s.slotSubsetStageDatum n z T θ)) ⊔ s.CoordPolynomial n
  | .c ω γ => (s.M n ⊓ .atom (s.cut2 n ω γ)) ⊔ s.CoordPolynomial n
end InfiniteDepthScaling

end AuxiliaryTheory.CoordinateModels
