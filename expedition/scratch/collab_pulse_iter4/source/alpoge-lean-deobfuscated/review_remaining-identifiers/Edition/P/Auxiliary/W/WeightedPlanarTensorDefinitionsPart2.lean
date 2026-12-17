/- Reading edition
Defines weighted tensors placed in the Euclidean plane with operations such as scaling,
reflection, products and substitution, local kernels, forward-step reachability, and
matrix contractions with valuation limit conditions.
-/

module

public import P.Auxiliary.W.WeightedTensorValuationLawsPart3
public import P.Auxiliary.H.HalfPerimeterSupportIntegralsPart2
public import P.Auxiliary.O.OrderedMatrixRankRealizations

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace AuxiliaryTheory.PlanarValuation
open Flat (halfSupportIntegral)

structure WeightedTensor : Type 1 where
  V : Type
  X : V → Type
  [fintypeVertex : Fintype V]
  [decEqVertex : DecidableEq V]
  [coordinateInstance : ∀ v, Fintype (X v)]
  T : (∀ v, X v) → ℚ
  y : V → EuclideanPlane
  wt : ∀ v, X v → ℝ
  w0 : ℝ

attribute [instance] WeightedTensor.fintypeVertex WeightedTensor.decEqVertex WeightedTensor.coordinateInstance

def reflectY (p : EuclideanPlane) : EuclideanPlane := !₂[p 0, -p 1]

namespace WeightedTensor
def eval3 (F : Flat) (a : WeightedTensor) : ℝ := (ofFlat F.toTensorValuation a.y).weightedValue a.T a.wt + a.w0
open Classical in
def ex (F : Flat) (G : ℝ) (a : WeightedTensor) : ℝ := if a.T = 0 then 0 else Real.exp (a.eval3 F / G)
def UpperStack (a : WeightedTensor) (x : ∀ v, a.X v) : ℝ := ∑ v, a.wt v (x v) + a.w0

def up (a : WeightedTensor) (c : ℝ) : WeightedTensor := { a with w0 := a.w0 + c }
def withTensor2 (a : WeightedTensor) (T : (∀ v, a.X v) → ℚ) : WeightedTensor := { a with T := T }
def withGeometry (a : WeightedTensor) (y : a.V → EuclideanPlane) (wt : ∀ v, a.X v → ℝ) (w0 : ℝ) : WeightedTensor :=
  { a with y := y, wt := wt, w0 := w0 }
def scale_transfer_props (a : WeightedTensor) (t : ℝ) : WeightedTensor := a.withGeometry (fun v => t • a.y v) (fun v x => t * a.wt v x) (t * a.w0)
def shift (a : WeightedTensor) (c : EuclideanPlane) : WeightedTensor := a.withGeometry (fun v => a.y v + c) a.wt a.w0
def reflect2 (a : WeightedTensor) : WeightedTensor := a.withGeometry (fun v => reflectY (a.y v)) a.wt a.w0

def mul (a b : WeightedTensor) : WeightedTensor where
  V := a.V ⊕ b.V
  X := Sum.rec a.X b.X
  coordinateInstance := Sum.rec a.coordinateInstance b.coordinateInstance
  T z := a.T (fun v => z (.inl v)) * b.T fun v => z (.inr v)
  y := Sum.elim a.y b.y
  wt := Sum.rec a.wt b.wt
  w0 := a.w0 + b.w0

open Classical in
def scaleParameter {V : Type} [Fintype V] [DecidableEq V] (M : Type) [Fintype M] (y : V → EuclideanPlane) : WeightedTensor where
  V := V
  X _ := M
  T z := if ∀ u v, z u = z v then 1 else 0
  y := y
  wt _ _ := 0
  w0 := 0

open Classical in
def diagonalColorTensor (a : WeightedTensor) {M Q : Type} [Fintype M] [Fintype Q] [DecidableEq Q] (v₀ : a.V)
    (c : a.X v₀ → M) (q : Q → EuclideanPlane) : WeightedTensor where
  V := a.V ⊕ Q
  X := Sum.rec a.X fun _ => M
  coordinateInstance := Sum.rec a.coordinateInstance fun _ => inferInstance
  T z := if ∀ p, z (.inr p) = c (z (.inl v₀)) then a.T fun v => z (.inl v) else 0
  y := Sum.elim a.y q
  wt := Sum.rec a.wt fun _ _ => 0
  w0 := a.w0

open Classical in
def embedBranch {ι : Type} {L : ι → Type} {X : ∀ i, L i → Type} [∀ i, Fintype (L i)]
    [∀ i, DecidableEq (L i)] [∀ i l, Fintype (X i l)] (i : ι) (T : (∀ l, X i l) → ℚ)
    (z : ∀ p : Σ i, L i, Option (X p.1 p.2)) : ℚ :=
  if ∀ j l, j ≠ i → z ⟨j, l⟩ = none then ∑ x, if ∀ l, z ⟨i, l⟩ = some (x l) then T x else 0 else 0

open Classical in
def attachFamily (a : WeightedTensor) {M : Type} [Fintype M] (v₀ : a.V) (c : a.X v₀ → M) (Y : M → WeightedTensor) : WeightedTensor where
  V := a.V ⊕ Σ m, (Y m).V
  X := Sum.rec a.X fun p => Option ((Y p.1).X p.2)
  coordinateInstance := Sum.rec a.coordinateInstance fun _ => inferInstance
  T z := a.T (fun v => z (.inl v)) *
    embedBranch (X := fun m => (Y m).X) (c (z (.inl v₀))) (Y _).T fun p => z (.inr p)
  y := Sum.elim a.y fun p => (Y p.1).y p.2
  wt := Sum.rec (fun v x => a.wt v x + if h : v = v₀ then (Y (c (h ▸ x))).w0 else 0)
    fun p o => o.elim 0 ((Y p.1).wt p.2)
  w0 := a.w0

open Classical in
def addWeightAt (a : WeightedTensor) (v₀ : a.V) (g : a.X v₀ → ℝ) : WeightedTensor :=
  a.withGeometry a.y (fun v x => a.wt v x + if h : v = v₀ then g (h ▸ x) else 0) a.w0
end WeightedTensor

structure LocalKernel (𝕜 : Type) {V V' : Type} (X : V → Type) (X' : V' → Type) (y : V → EuclideanPlane)
    (y' : V' → EuclideanPlane) : Type 1 where
  Z : Type
  [instFintypeZ : Fintype Z]
  place : Z → EuclideanPlane
  p : V → Z
  p' : V' → Z
  hp : ∀ v, y v = place (p v)
  hp' : ∀ v, y' v = place (p' v)
  A : Z → (∀ v, X v) → (∀ v, X' v) → 𝕜
  loc : ∀ z x₁ x₂ x₁' x₂', (∀ v, p v = z → x₁ v = x₂ v) → (∀ v, p' v = z → x₁' v = x₂' v) →
    A z x₁ x₁' = A z x₂ x₂'

attribute [instance] LocalKernel.instFintypeZ

def WeightedTensor.ForwardStep (a b : WeightedTensor) : Prop :=
  ∃ S : LocalKernel ℚ a.X b.X a.y b.y, (∀ x, a.T x = ∑ x', (∏ z, S.A z x x') * b.T x') ∧
    ∀ x x', b.T x' ≠ 0 → (∀ z, S.A z x x' ≠ 0) → a.UpperStack x ≤ b.UpperStack x'

def WeightedTensor.Reaches : WeightedTensor → WeightedTensor → Prop := Relation.ReflTransGen WeightedTensor.ForwardStep

def WeightedTensor.filtrationScore (a b : WeightedTensor) : Prop :=
  ∃ (S : LocalKernel (Polynomial ℚ) a.X b.X a.y b.y) (e : ℕ),
    (∀ x, ∀ i ≤ e, (∑ x', (∏ z, S.A z x x') * Polynomial.C (b.T x')).coeff i =
      if i = e then a.T x else 0) ∧
    ∀ x x', b.T x' ≠ 0 → (∀ z, S.A z x x' ≠ 0) → a.UpperStack x ≤ b.UpperStack x'

structure Compatibility (A : Type) : Type 1 where
  L : Type
  X : L → Type
  [instFintypeL : Fintype L]
  [instDecidableEqL : DecidableEq L]
  [coordinateInstance : ∀ l, Fintype (X l)]
  T : A → (∀ l, X l) → ℚ
  d : L → EuclideanPlane
  wt : ∀ l, X l → ℝ
  w0 : ℝ

attribute [instance] Compatibility.instFintypeL Compatibility.instDecidableEqL Compatibility.coordinateInstance

namespace Compatibility
variable {A B : Type}
def radius2 (e : Compatibility A) : ℝ := ⨆ l, ‖e.d l‖
def UpperStack (e : Compatibility A) (x : ∀ l, e.X l) : ℝ := ∑ l, e.wt l (x l) + e.w0
def up (e : Compatibility A) (c : ℝ) : Compatibility A := { e with w0 := e.w0 + c }
def scale_transfer_props (e : Compatibility A) (t : ℝ) : Compatibility A :=
  { e with d := fun l => t • e.d l, wt := fun l x => t * e.wt l x, w0 := t * e.w0 }
def reflect2 (e : Compatibility A) : Compatibility A := { e with d := fun l => reflectY (e.d l) }
def comap2 (e : Compatibility A) (f : B → A) : Compatibility B := { e with T := fun b => e.T (f b) }

open Classical in
def basis2 (A : Type) [Fintype A] : Compatibility A where
  L := Unit
  X _ := A
  T ω z := if z () = ω then 1 else 0
  d _ := 0
  wt _ _ := 0
  w0 := 0

def mul (e : Compatibility A) (e' : Compatibility B) : Compatibility (A × B) where
  L := e.L ⊕ e'.L
  X := Sum.rec e.X e'.X
  coordinateInstance := Sum.rec e.coordinateInstance e'.coordinateInstance
  T ω z := e.T ω.1 (fun l => z (.inl l)) * e'.T ω.2 fun l => z (.inr l)
  d := Sum.elim e.d e'.d
  wt := Sum.rec e.wt e'.wt
  w0 := e.w0 + e'.w0

open Classical in
def stack {P : Type} [Fintype P] {A : P → Type} (e : ∀ p, Compatibility (A p)) : Compatibility (∀ p, A p) where
  L := Σ p, (e p).L
  X l := (e l.1).X l.2
  T ω z := ∏ p, (e p).T (ω p) fun l => z ⟨p, l⟩
  d l := (e l.1).d l.2
  wt l := (e l.1).wt l.2
  w0 := ∑ p, (e p).w0

open Classical in
def matrixBlock {ι : Type} [Fintype ι] (a : ι → Compatibility A) : Compatibility (ι × A) where
  L := Option (Σ i, (a i).L)
  X := Option.rec ι fun p => Option ((a p.1).X p.2)
  coordinateInstance := Option.rec inferInstance fun _ => inferInstance
  T ω z := if z none = ω.1 then
    WeightedTensor.embedBranch (X := fun i => (a i).X) ω.1 ((a ω.1).T ω.2) fun p => z (some p) else 0
  d := fun o => o.elim 0 fun p => (a p.1).d p.2
  wt := Option.rec (fun i => (a i).w0) fun p o => o.elim 0 ((a p.1).wt p.2)
  w0 := 0

def ForwardStep (e e' : Compatibility A) : Prop :=
  (∀ l, e.d l = 0 ∨ ∃ l', e'.d l' = e.d l) ∧ ∃ S : LocalKernel ℚ e.X e'.X e.d e'.d,
    (∀ ω x, e.T ω x = ∑ x', (∏ z, S.A z x x') * e'.T ω x') ∧
    ∀ ω x x', e'.T ω x' ≠ 0 → (∀ z, S.A z x x' ≠ 0) → e.UpperStack x ≤ e'.UpperStack x'

def Reaches : Compatibility A → Compatibility A → Prop := Relation.ReflTransGen ForwardStep
def Eqv (e e' : Compatibility A) : Prop := e.Reaches e' ∧ e'.Reaches e
def IsBasis2 [Fintype A] (e : Compatibility A) : Prop := e.Eqv (basis2 A)
end Compatibility

def contract2 {A B : Type} [Fintype A] [Fintype B] (s : ℝ) (t : Compatibility B) (u : Compatibility A) (k : B → A → ℚ) :
    WeightedTensor where
  V := t.L ⊕ u.L
  X := Sum.rec t.X u.X
  coordinateInstance := Sum.rec t.coordinateInstance u.coordinateInstance
  T z := ∑ β, ∑ α, k β α * t.T β (fun l => z (.inl l)) * u.T α fun l => z (.inr l)
  y := Sum.elim (fun l => t.d l + !₂[0, s]) u.d
  wt := Sum.rec t.wt u.wt
  w0 := t.w0 + u.w0

open Classical in
def pair2 {A : Type} [Fintype A] (s : ℝ) (t u : Compatibility A) : WeightedTensor :=
  (contract2 s t u fun β α => if β = α then 1 else 0).up (-(s * Real.log (Fintype.card A)))

open Classical in
def matrixPair {A ι κ : Type} [Fintype A] [Fintype ι] [Fintype κ] (s : ℝ) (b : κ → Compatibility A)
    (a : ι → Compatibility A) (m : Matrix κ ι ℚ) : WeightedTensor :=
  (contract2 s (Compatibility.matrixBlock b) (Compatibility.matrixBlock a) fun β α => if β.2 = α.2 then m β.1 α.1 else 0).up
    (-(s * Real.log (Fintype.card A)))

def Compatibility.basisPairingEval (F : Flat) {A : Type} [Fintype A] (τ : Compatibility A) : ℝ := (pair2 0 τ (Compatibility.basis2 A)).eval3 F

def ConvergesToForm (F : Flat) {S C R : Type} (𝒰 : Filter S) {A : S → Type} [∀ σ, Fintype (A σ)] (s : ℝ)
    (u : C → ∀ σ, Compatibility (A σ)) (t : R → ∀ σ, Compatibility (A σ)) (r : TaggedMatrixRank C R) : Prop :=
  ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag R) (a : ι → Tag C) (m : Matrix κ ι ℚ),
    Tendsto (fun σ => (matrixPair s (fun k => (t (b k).c σ).up (-(s * (b k).h)))
      (fun i => (u (a i).c σ).up (s * (a i).h)) m).ex F s) 𝒰 (𝓝 (r.N b a m))

def VanishingRadius {S C : Type} (𝒰 : Filter S) {A : S → Type} (u : C → ∀ σ, Compatibility (A σ)) : Prop :=
  ∀ c, Tendsto (fun σ => (u c σ).radius2) 𝒰 (𝓝 0)

end AuxiliaryTheory.PlanarValuation
