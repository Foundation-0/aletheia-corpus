/- Reading edition
Defines paired torsion evaluation data, stage sizes and scaling factors, then constructs
matrix factorizations, stage representatives and place classifications using selected row
orders.
-/

import P.Arithmetic.S.SmallTangentAndLogSumStatements

noncomputable section
namespace ArithmeticCore.FixedDegree2
open MvPolynomial NumberField Module ArithmeticCore.V ArithmeticCore.V.FourPointHypotheses ArithmeticCore.V.Vojta HeightElimination
open ArithmeticCore.NumberFields ArithmeticCore.UniformExplicitBoundsForm
open ArithmeticCore.One (lead updatedLeadingMinor)
open StatementData (ht)
open Fintype (card)

structure HeightSetup (F : Type) [Field F] [NumberField F] (s r : ℕ) where
  K : ℕ
  D : ℕ
  W : ℕ
  T : ℕ
  y : ℕ
  t : ℕ
  J : ℝ
  x : Fin s ⊕ Fin r → F
  ν : Matrix (Fin s ⊕ Fin r) (Fin s) F
  L : Fin s → ℝ
  u : Bool → F
  integerShift : InfinitePlace F → RectangleRepresentation (Fin s ⊕ Fin r)
  κ₁ : FinitePlace F → RectangleRepresentation (Fin s ⊕ Fin r)

structure StageChoices (s r : ℕ) (φ : Type) where
  π : ℕ → Fin (s + r) → Fin s ⊕ Fin r
  l₁ : Fin s ⊕ Fin r
  shape : φ → RectangleRepresentation (Fin s ⊕ Fin r)
  order : φ → Fin (s + 1) → (Fin (s + r) ≃ Fin s ⊕ Fin r)
  cls : RectangleRepresentation (Fin s ⊕ Fin r) → (Fin (s + 1) → (Fin (s + r) ≃ Fin s ⊕ Fin r)) → φ

namespace HeightSetup
variable {F : Type} [Field F] [NumberField F] {s r : ℕ} (d : HeightSetup F s r)

def scale_transfer_props : ℕ := ⌈Real.exp (d.J / (10 * d.K * d.T))⌉₊

def logScale5 : ℝ := Real.log d.scale_transfer_props

def size (j : ℕ) (k : Fin (s + r)) : ℕ :=
  if h : (k : ℕ) < j ∧ (k : ℕ) < s then
    ⌈(max (d.L ⟨k, h.2⟩) 0 + ((s + r) ^ 2 : ℕ) * Real.log 2) / d.logScale5⌉₊
  else ⌈((s + r) ^ 2 : ℕ) * Real.log 2 / d.logScale5⌉₊

def sectionMassDefect (j : ℕ) : ℕ :=
  if s ≤ j then d.y else
    sectionMassDefect (j + 1) + (2 * sectionMassDefect (j + 1) + 1) * (j + 2) + 1 + 11 * (d.K + 1)
termination_by s - j

def first : ℕ := max 1 (Finset.univ.filter fun k : Fin s => d.L k < 2 * d.K * d.J).card

def firstColumnSize (j : ℕ) : ℕ := if h : 0 < s + r then d.size j ⟨0, h⟩ else 0

def previousColumnSize (j : ℕ) : ℕ := if h : j - 1 < s + r then d.size j ⟨j - 1, h⟩ else 0

def power2 (j : ℕ) : ℕ :=
  if j = d.first then
    d.T * ∑ i, d.size j i + Finset.univ.sup (d.size j) + (d.sectionMassDefect j + 3) * d.firstColumnSize j -
      d.T * d.firstColumnSize j
  else
    d.T * ∑ i, d.size j i + Finset.univ.sup (d.size j) + d.sectionMassDefect j * d.previousColumnSize j -
      d.sectionMassDefect (j - 1) * d.previousColumnSize j

end HeightSetup

namespace HeightSetup
variable {F : Type} [Field F] [NumberField F] {s r : ℕ} (d : HeightSetup F s r) {φ : Type}

def eventual_base_mem (π : Fin (s + r) → Fin s ⊕ Fin r) (j : ℕ) : Matrix (Fin s ⊕ Fin r) (Fin (s + r)) F :=
  fun l k => if h : (k : ℕ) < j ∧ (k : ℕ) < s then d.ν l ⟨k, h.2⟩ else if l = π k then 1 else 0

def inverseScale2 (b : Bool) : F := if b then ((d.scale_transfer_props : ℕ) : F)⁻¹ else 1

def scaledStageMatrix (ch : StageChoices s r φ) (κ : RectangleRepresentation (Fin s ⊕ Fin r)) (j : ℕ) :
    Matrix (Fin s ⊕ Fin r) (Fin (s + r)) F :=
  rectanglePlaceMatrix κ (d.u κ.real) * d.eventual_base_mem (ch.π j) j *
    Matrix.diagonal fun k => d.inverseScale2 κ.real ^ d.size j k
end HeightSetup

section Factors
variable {F ι : Type} [Field F] {n : ℕ}

def PivotedFactorizationConditions (M : Matrix ι (Fin n) F) (τ : Fin n ≃ ι) (Y : Matrix ι (Fin n) F)
    (B : Matrix (Fin n) (Fin n) F) : Prop :=
  M = Y * B ∧ (∀ i k, k < i → B i k = 0) ∧ (∀ i, B i i * lead M τ i.castSucc = lead M τ i.succ) ∧
    (∀ l i, QuotOfSize2 ((n + 1) ^ 2) (fun q : ι × Fin n => M q.1 q.2) (Y l i)) ∧
    (∀ i k, QuotOfSize2 ((n + 1) ^ 2) (fun q : ι × Fin n => M q.1 q.2) (B i k)) ∧
    ∀ w : AbsoluteValue F ℝ, (∀ i l, w (One.updatedLeadingMinor M τ i l) ≤ w (lead M τ i.succ)) → ∀ c : ℝ,
      ((2 : ℝ) ^ n ^ 2 ≤ c ∨ 1 ≤ c ∧ IsNonarchimedean w) → (∀ l i, w (Y l i) ≤ 1) ∧
      (∀ k (X : ℝ), (∀ l, w (M l k) ≤ X) → ∀ i, w (B i k) ≤ c * X) ∧
      ∀ τ' j, w (lead M τ' j) ≤ c * w (lead M τ j)

open Classical in
def reductionPair (M : Matrix ι (Fin n) F) (τ : Fin n ≃ ι) :
    Matrix ι (Fin n) F × Matrix (Fin n) (Fin n) F :=
  if ∀ i, lead M τ i ≠ 0 then Classical.epsilon fun p => PivotedFactorizationConditions M τ p.1 p.2 else (M, 1)

def choosePivotOrder {s r : ℕ} (w : AbsoluteValue F ℝ) (M : Matrix (Fin s ⊕ Fin r) (Fin (s + r)) F) :
    Fin (s + r) ≃ Fin s ⊕ Fin r :=
  @Classical.epsilon _ ⟨finSumFinEquiv.symm⟩ fun τ =>
    (∀ i, lead M τ i ≠ 0) ∧ ∀ i l, w (One.updatedLeadingMinor M τ i l) ≤ w (lead M τ i.succ)
end Factors

namespace HeightSetup
variable {F : Type} [Field F] [NumberField F] {s r : ℕ} (d : HeightSetup F s r) {φ : Type}

def stageFactorization (ch : StageChoices s r φ) (f : φ) (j : ℕ) :
    Matrix (Fin s ⊕ Fin r) (Fin (s + r)) F × Matrix (Fin (s + r)) (Fin (s + r)) F :=
  reductionPair (d.scaledStageMatrix ch (ch.shape f) j) (ch.order f (Fin.ofNat _ j))

def exists_routing (ch : StageChoices s r φ) : Wiring s r φ :=
  ⟨d.first, ch.π, d.size, d.sectionMassDefect, d.power2, ch.shape, ch.l₁⟩

def stageRepresentatives (ch : StageChoices s r φ) (e : ℕ) : SystemData2 s r φ F where
  x := d.x
  ν := d.ν
  u := d.u
  v := d.inverseScale2
  u' f l := d.x l * d.u (ch.shape f).real ^ (-(ch.shape f).e l)
  t f l := d.u (ch.shape f).real ^ (if (ch.shape f).kind = 2 then 1 else 0) /
    (d.x l * d.u (ch.shape f).real ^ (-(ch.shape f).e l))
  y j f q := match q.1 with
    | some l => if (ch.shape f).kind = 1 ∧ l = (ch.shape f).i₀ then 0
        else (d.stageFactorization ch f j).1 l q.2
    | none => if (ch.shape f).kind = 1 then (d.stageFactorization ch f j).1 (ch.shape f).i₀ q.2 else 0
  b j f q := (d.stageFactorization ch f j).2 q.1 q.2
  β o f := match o with
    | none => d.x ch.l₁ ^ (if 0 ≤ (ch.shape f).e ch.l₁ then e + d.t else e)
    | some j => (∏ l, d.x l) ^ d.D *
        (∏ i : Fin (s + r) with j.val ≤ i.val, (d.stageFactorization ch f j).2 i i) ^
          (d.T - 2 * d.sectionMassDefect j - 1) /
        (d.u (ch.shape f).real ^ (ch.shape f).kindExponent d.D d.W *
          d.inverseScale2 (ch.shape f).real ^ d.power2 j)

def infinitePlaceClass (ch : StageChoices s r φ) (w : InfinitePlace F) : φ :=
  ch.cls (d.integerShift w) fun j => choosePivotOrder w.1 (d.scaledStageMatrix ch (d.integerShift w) j)

def finitePlaceClass (ch : StageChoices s r φ) (w : FinitePlace F) : φ :=
  ch.cls (d.κ₁ w) fun j => choosePivotOrder w.1 (d.scaledStageMatrix ch (d.κ₁ w) j)
end HeightSetup
end ArithmeticCore.FixedDegree2
