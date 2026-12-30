module

public import AbcConjecture.Foundations.Tiling.WeightedPlaced
public import AbcConjecture.Foundations.Tiling.Plane
public import AbcConjecture.Foundations.Tiling.TwoSidedRank

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace AbcFoundations.Tiling
open Flat (V1)

structure WeightedPlacedTensor : Type 1 where
  V : Type
  X : V → Type
  [finV : Fintype V]
  [decV : DecidableEq V]
  [finX : ∀ v, Fintype (X v)]
  T : (∀ v, X v) → ℚ
  y : V → E2
  wt : ∀ v, X v → ℝ
  w0 : ℝ

attribute [instance] WeightedPlacedTensor.finV WeightedPlacedTensor.decV WeightedPlacedTensor.finX

def refl2 (p : E2) : E2 := !₂[p 0, -p 1]

namespace WeightedPlacedTensor
def rv (F : Flat) (a : WeightedPlacedTensor) : ℝ := (toIntegralFunctional F.toPFun a.y).letterWeightedValue a.T a.wt + a.w0
open Classical in
def ex (F : Flat) (G : ℝ) (a : WeightedPlacedTensor) : ℝ := if a.T = 0 then 0 else Real.exp (a.rv F / G)
def tot (a : WeightedPlacedTensor) (x : ∀ v, a.X v) : ℝ := ∑ v, a.wt v (x v) + a.w0

def up (a : WeightedPlacedTensor) (c : ℝ) : WeightedPlacedTensor := { a with w0 := a.w0 + c }
def withTensor (a : WeightedPlacedTensor) (T : (∀ v, a.X v) → ℚ) : WeightedPlacedTensor := { a with T := T }
def at_ (a : WeightedPlacedTensor) (y : a.V → E2) (wt : ∀ v, a.X v → ℝ) (w0 : ℝ) : WeightedPlacedTensor := { a with y := y, wt := wt, w0 := w0 }
def scale (a : WeightedPlacedTensor) (t : ℝ) : WeightedPlacedTensor := a.at_ (fun v => t • a.y v) (fun v x => t * a.wt v x) (t * a.w0)
def shift (a : WeightedPlacedTensor) (c : E2) : WeightedPlacedTensor := a.at_ (fun v => a.y v + c) a.wt a.w0
def flip (a : WeightedPlacedTensor) : WeightedPlacedTensor := a.at_ (fun v => refl2 (a.y v)) a.wt a.w0

def mul (a b : WeightedPlacedTensor) : WeightedPlacedTensor where
  V := a.V ⊕ b.V
  X := Sum.rec a.X b.X
  finX := Sum.rec a.finX b.finX
  T z := a.T (fun v => z (.inl v)) * b.T fun v => z (.inr v)
  y := Sum.elim a.y b.y
  wt := Sum.rec a.wt b.wt
  w0 := a.w0 + b.w0

open Classical in
def unit {V : Type} [Fintype V] [DecidableEq V] (M : Type) [Fintype M] (y : V → E2) : WeightedPlacedTensor where
  V := V
  X _ := M
  T z := if ∀ u v, z u = z v then 1 else 0
  y := y
  wt _ _ := 0
  w0 := 0

open Classical in
def addLabelLegs (a : WeightedPlacedTensor) {M Q : Type} [Fintype M] [Fintype Q] [DecidableEq Q] (v₀ : a.V) (c : a.X v₀ → M) (q : Q → E2) :
    WeightedPlacedTensor where
  V := a.V ⊕ Q
  X := Sum.rec a.X fun _ => M
  finX := Sum.rec a.finX fun _ => inferInstance
  T z := if ∀ p, z (.inr p) = c (z (.inl v₀)) then a.T fun v => z (.inl v) else 0
  y := Sum.elim a.y q
  wt := Sum.rec a.wt fun _ _ => 0
  w0 := a.w0

open Classical in
def active {ι : Type} {L : ι → Type} {X : ∀ i, L i → Type} [∀ i, Fintype (L i)] [∀ i, DecidableEq (L i)]
    [∀ i l, Fintype (X i l)] (i : ι) (T : (∀ l, X i l) → ℚ) (z : ∀ p : Σ i, L i, Option (X p.1 p.2)) : ℚ :=
  if ∀ j l, j ≠ i → z ⟨j, l⟩ = none then ∑ x, if ∀ l, z ⟨i, l⟩ = some (x l) then T x else 0 else 0

open Classical in
def attach (a : WeightedPlacedTensor) {M : Type} [Fintype M] (v₀ : a.V) (c : a.X v₀ → M) (Y : M → WeightedPlacedTensor) : WeightedPlacedTensor where
  V := a.V ⊕ Σ m, (Y m).V
  X := Sum.rec a.X fun p => Option ((Y p.1).X p.2)
  finX := Sum.rec a.finX fun _ => inferInstance
  T z := a.T (fun v => z (.inl v)) *
    active (X := fun m => (Y m).X) (c (z (.inl v₀))) (Y _).T fun p => z (.inr p)
  y := Sum.elim a.y fun p => (Y p.1).y p.2
  wt := Sum.rec (fun v x => a.wt v x + if h : v = v₀ then (Y (c (h ▸ x))).w0 else 0)
    fun p o => o.elim 0 ((Y p.1).wt p.2)
  w0 := a.w0

open Classical in
def addWt (a : WeightedPlacedTensor) (v₀ : a.V) (g : a.X v₀ → ℝ) : WeightedPlacedTensor :=
  a.at_ a.y (fun v x => a.wt v x + if h : v = v₀ then g (h ▸ x) else 0) a.w0
end WeightedPlacedTensor

structure Sites (𝕜 : Type) {V V' : Type} (X : V → Type) (X' : V' → Type) (y : V → E2) (y' : V' → E2) : Type 1 where
  Z : Type
  [finZ : Fintype Z]
  place : Z → E2
  p : V → Z
  p' : V' → Z
  hp : ∀ v, y v = place (p v)
  hp' : ∀ v, y' v = place (p' v)
  A : Z → (∀ v, X v) → (∀ v, X' v) → 𝕜
  loc : ∀ z x₁ x₂ x₁' x₂', (∀ v, p v = z → x₁ v = x₂ v) → (∀ v, p' v = z → x₁' v = x₂' v) → A z x₁ x₁' = A z x₂ x₂'

attribute [instance] Sites.finZ

def WeightedPlacedTensor.Step (a b : WeightedPlacedTensor) : Prop :=
  ∃ S : Sites ℚ a.X b.X a.y b.y, (∀ x, a.T x = ∑ x', (∏ z, S.A z x x') * b.T x') ∧
    ∀ x x', b.T x' ≠ 0 → (∀ z, S.A z x x' ≠ 0) → a.tot x ≤ b.tot x'

def WeightedPlacedTensor.Img : WeightedPlacedTensor → WeightedPlacedTensor → Prop := Relation.ReflTransGen WeightedPlacedTensor.Step

def WeightedPlacedTensor.Deg (a b : WeightedPlacedTensor) : Prop :=
  ∃ (S : Sites (Polynomial ℚ) a.X b.X a.y b.y) (e : ℕ),
    (∀ x, ∀ i ≤ e, (∑ x', (∏ z, S.A z x x') * Polynomial.C (b.T x')).coeff i = if i = e then a.T x else 0) ∧
    ∀ x x', b.T x' ≠ 0 → (∀ z, S.A z x x' ≠ 0) → a.tot x ≤ b.tot x'

structure End (A : Type) : Type 1 where
  L : Type
  X : L → Type
  [finL : Fintype L]
  [decL : DecidableEq L]
  [finX : ∀ l, Fintype (X l)]
  T : A → (∀ l, X l) → ℚ
  d : L → E2
  wt : ∀ l, X l → ℝ
  w0 : ℝ

attribute [instance] End.finL End.decL End.finX

namespace End
variable {A B : Type}
def rad (e : End A) : ℝ := ⨆ l, ‖e.d l‖
def tot (e : End A) (x : ∀ l, e.X l) : ℝ := ∑ l, e.wt l (x l) + e.w0
def up (e : End A) (c : ℝ) : End A := { e with w0 := e.w0 + c }
def scale (e : End A) (t : ℝ) : End A :=
  { e with d := fun l => t • e.d l, wt := fun l x => t * e.wt l x, w0 := t * e.w0 }
def flip (e : End A) : End A := { e with d := fun l => refl2 (e.d l) }
def comap (e : End A) (f : B → A) : End B := { e with T := fun b => e.T (f b) }

open Classical in
def plain (A : Type) [Fintype A] : End A where
  L := Unit
  X _ := A
  T ω z := if z () = ω then 1 else 0
  d _ := 0
  wt _ _ := 0
  w0 := 0

def mul (e : End A) (e' : End B) : End (A × B) where
  L := e.L ⊕ e'.L
  X := Sum.rec e.X e'.X
  finX := Sum.rec e.finX e'.finX
  T ω z := e.T ω.1 (fun l => z (.inl l)) * e'.T ω.2 fun l => z (.inr l)
  d := Sum.elim e.d e'.d
  wt := Sum.rec e.wt e'.wt
  w0 := e.w0 + e'.w0

open Classical in
def pi {P : Type} [Fintype P] {A : P → Type} (e : ∀ p, End (A p)) : End (∀ p, A p) where
  L := Σ p, (e p).L
  X l := (e l.1).X l.2
  T ω z := ∏ p, (e p).T (ω p) fun l => z ⟨p, l⟩
  d l := (e l.1).d l.2
  wt l := (e l.1).wt l.2
  w0 := ∑ p, (e p).w0

open Classical in
def blk {ι : Type} [Fintype ι] (a : ι → End A) : End (ι × A) where
  L := Option (Σ i, (a i).L)
  X := Option.rec ι fun p => Option ((a p.1).X p.2)
  finX := Option.rec inferInstance fun _ => inferInstance
  T ω z := if z none = ω.1 then WeightedPlacedTensor.active (X := fun i => (a i).X) ω.1 ((a ω.1).T ω.2) fun p => z (some p) else 0
  d := fun o => o.elim 0 fun p => (a p.1).d p.2
  wt := Option.rec (fun i => (a i).w0) fun p o => o.elim 0 ((a p.1).wt p.2)
  w0 := 0

def Step (e e' : End A) : Prop :=
  (∀ l, e.d l = 0 ∨ ∃ l', e'.d l' = e.d l) ∧ ∃ S : Sites ℚ e.X e'.X e.d e'.d, (∀ ω x, e.T ω x = ∑ x', (∏ z, S.A z x x') * e'.T ω x') ∧
    ∀ ω x x', e'.T ω x' ≠ 0 → (∀ z, S.A z x x' ≠ 0) → e.tot x ≤ e'.tot x'

def Img : End A → End A → Prop := Relation.ReflTransGen Step
def Eqv (e e' : End A) : Prop := e.Img e' ∧ e'.Img e
def Plain [Fintype A] (e : End A) : Prop := e.Eqv (plain A)
end End

def link {A B : Type} [Fintype A] [Fintype B] (s : ℝ) (t : End B) (u : End A) (k : B → A → ℚ) : WeightedPlacedTensor where
  V := t.L ⊕ u.L
  X := Sum.rec t.X u.X
  finX := Sum.rec t.finX u.finX
  T z := ∑ β, ∑ α, k β α * t.T β (fun l => z (.inl l)) * u.T α fun l => z (.inr l)
  y := Sum.elim (fun l => t.d l + !₂[0, s]) u.d
  wt := Sum.rec t.wt u.wt
  w0 := t.w0 + u.w0

open Classical in
def pair {A : Type} [Fintype A] (s : ℝ) (t u : End A) : WeightedPlacedTensor :=
  (link s t u fun β α => if β = α then 1 else 0).up (-(s * Real.log (Fintype.card A)))

open Classical in
def pencil {A ι κ : Type} [Fintype A] [Fintype ι] [Fintype κ] (s : ℝ) (b : κ → End A) (a : ι → End A)
    (m : Matrix κ ι ℚ) : WeightedPlacedTensor :=
  (link s (End.blk b) (End.blk a) fun β α => if β.2 = α.2 then m β.1 α.1 else 0).up
    (-(s * Real.log (Fintype.card A)))

def End.gain (F : Flat) {A : Type} [Fintype A] (τ : End A) : ℝ := (pair 0 τ (End.plain A)).rv F

def IsRk (F : Flat) {S C R : Type} (𝒰 : Filter S) {A : S → Type} [∀ σ, Fintype (A σ)] (s : ℝ)
    (u : C → ∀ σ, End (A σ)) (t : R → ∀ σ, End (A σ)) (r : HeightedRankFunction C R) : Prop :=
  ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag R) (a : ι → Tag C) (m : Matrix κ ι ℚ),
    Tendsto (fun σ => (pencil s (fun k => (t (b k).c σ).up (-(s * (b k).h)))
      (fun i => (u (a i).c σ).up (s * (a i).h)) m).ex F s) 𝒰 (𝓝 (r.N b a m))

def Shrinks {S C : Type} (𝒰 : Filter S) {A : S → Type} (u : C → ∀ σ, End (A σ)) : Prop :=
  ∀ c, Tendsto (fun σ => (u c σ).rad) 𝒰 (𝓝 0)

end AbcFoundations.Tiling
