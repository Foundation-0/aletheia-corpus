/- Reading edition
Sets up parameters, height approximations, prime place data and auxiliary bivariate
polynomials for an interpolation argument comparing two embeddings, including recursive
splitting conditions and orbit closures under correspondences.
-/

import P.AdditionalResults.B.BidegreeBoxesAndPlaneCurves
import P.AdditionalResults.C.ChordalDistanceAtFinitePlaces

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace TwoEmbeddingInterpolation
open Polynomial NumberField Height Module
open Polynomial.Bivariate (swap)

abbrev AlgNumbers : Type := AlgebraicClosure ℚ

section FieldAux2
variable {L : Type} [Field L]

def ev (G : L[X][X]) (z : L × L) : L := evalEval z.1 z.2 G

def boxEvalSpan (L : Type) [Field L] (p q : ℕ) : Submodule L (L × L → L) :=
  Submodule.span L (ev '' (box p q : Set L[X][X]))

def growthRate {CoordinateFamily : Type} (V : Submodule L (CoordinateFamily → L)) (Z : Finset CoordinateFamily) : ℕ :=
  finrank L (V.map (LinearMap.funLeft L L (Subtype.val : Z → CoordinateFamily)))

def eval2 (G : L[X][X]) (x : L) : L[X] := G.map (evalRingHom x)

open Classical in
def periodPoints2 (G : L[X][X]) (x : L) : Finset L := (eval2 G x).roots.toFinset

def SharesFiber (O₁ O₂ : L[X][X]) (x x' : L) : Prop := ∃ y ∈ periodPoints2 O₁ x, x' ∈ periodPoints2 (swap O₂) y

def Full2 (O₁ O₂ : L[X][X]) (x : L) : Prop :=
  (periodPoints2 O₁ x).card = yDegree O₁ ∧ ∀ y ∈ periodPoints2 O₁ x, (periodPoints2 (swap O₂) y).card = degreeInX O₂

def fiberDiscrepancy (O₁ O₂ : L[X][X]) (x : L) : L :=
  ((yDegree O₁ * degreeInX O₂ : ℕ) : L) * x - ∑ y ∈ periodPoints2 O₁ x, ∑ x' ∈ periodPoints2 (swap O₂) y, x'

def SplitsToDepth (G : L[X][X]) (n : ℕ) : L → Prop :=
  Nat.rec (motive := fun _ => L → Prop) (fun _ => True)
    (fun _ ih v => (eval2 G v).Splits ∧ (eval2 (swap G) v).Splits ∧ (∀ r ∈ periodPoints2 G v, ih r) ∧ ∀ r ∈ periodPoints2 (swap G) v, ih r) n

theorem admissibleSpec_zero (G : L[X][X]) (v : L) : SplitsToDepth G 0 v := trivial

theorem admissibleSpec_succ_iff (G : L[X][X]) (n : ℕ) (v : L) : SplitsToDepth G (n + 1) v ↔ (eval2 G v).Splits ∧ (eval2 (swap G) v).Splits ∧
    (∀ r ∈ periodPoints2 G v, SplitsToDepth G n r) ∧ ∀ r ∈ periodPoints2 (swap G) v, SplitsToDepth G n r := Iff.rfl

def logDetDefect2 {r : ℕ} (v : AbsoluteValue L ℝ) (M : Matrix (Fin r) (Fin r) L) : ℝ :=
  ∑ i, Real.log (⨆ l, v (M i l)) - Real.log (v M.det)

end FieldAux2

section NumberFieldPlaces2
variable {K L : Type} [Field K] [Field L] [NumberField L]

structure CongruencePlaces (s s' : K →+* L) (p₀ : ℕ) where
  S : Finset (FinitePlace L)
  p : FinitePlace L → ℕ
  prime : ∀ w ∈ S, (p w).Prime
  hundred_le_lam : ∀ w ∈ S, p₀ < p w
  small : ∀ w ∈ S, w ((p w : ℕ) : L) < 1
  law : ∀ w ∈ S, ∀ a : K, w (s a) ≤ 1 → w (s' a - s a) < 1

variable {s s' : K →+* L} {p₀ : ℕ}

def CongruencePlaces.primeWeight (Λ : CongruencePlaces s s' p₀) (w : FinitePlace L) : ℝ := -Real.log (w ((Λ.p w : ℕ) : L))

def CongruencePlaces.wt (Λ : CongruencePlaces s s' p₀) : ℝ := ∑ w ∈ Λ.S, Λ.primeWeight w

def CongruencePlaces.averageDistance (Λ : CongruencePlaces s s' p₀) (D : ℕ) (c c' : FinitePlace L → L) : ℝ :=
  ∑ w ∈ Λ.S, logChordalDist D w (Λ.p w) ![c w, 1] ![c' w, 1]

structure AffineShift (K L : Type) [Field K] [Field L] [NumberField L] where
  a : FinitePlace L → K
  c : FinitePlace L → K
  ne : ∀ w, c w ≠ 0

def AffineShift.u (τ : AffineShift K L) (s : K →+* L) (x : L) : FinitePlace L → L := fun w => (x - s (τ.a w)) / s (τ.c w)

def AdelicallyClose (σ σ' : K →+* AlgNumbers) (p₀ : ℕ) (θ : ℝ) : Prop :=
  ∀ Y : Finset AlgNumbers, ∃ (L : Type) (_ : Field L) (_ : NumberField L) (j : L →+* AlgNumbers) (s s' : K →+* L),
    j.comp s = σ ∧ j.comp s' = σ' ∧ (∀ y ∈ Y, y ∈ j.range) ∧ ∃ Λ : CongruencePlaces s s' p₀, θ * finrank ℚ L ≤ Λ.wt

def HasSmallEvaluationBasis (U : ℝ) (n : ℕ) (A : Set L) : Prop :=
  ∃ g : Fin (n ^ 2) → L[X], Submodule.span L (Set.range g) = degreeLT L (n ^ 2) ∧
    ∀ x ∈ A, logHeight (fun a => (g a).eval x) ≤ 2 * n * U

end NumberFieldPlaces2

structure InterpolationParams where
  (D Q s₀ m j₀ M M' T s₁ j₁ E N p₀ : ℕ)
  hD : 1 ≤ D
  hQ : 1 ≤ Q
  hm : s₀ ^ 2 = m + 1
  m_ge_three : 3 ≤ m
  j_bound : 8 * j₀ * D ≤ m + 1
  hJMap : 64 * Q * s₀ < j₀
  hM : 6 * (m + 1) + 1 ≤ M
  hM' : 5760 * m ^ 2 * Q * D ≤ M'
  hT : 3456 * M' * m ^ 4 ≤ T
  hj₁ : 4 * T * j₁ * D ≤ s₁ ^ 2
  hJOneLower : 32 * T * Q * s₁ < j₁
  hs₁ : 2 * (m + 1) ≤ s₁
  hE : 60 * m ^ 3 * (44 * m ^ 4 * M ^ 2) * s₁ ≤ E
  hN : 4096 * m ^ 2 * M' * (3 * m ^ 2 * (16 * m ^ 4 * M * E + 8 * m ^ 2 * s₁ ^ 2 + 8 * m ^ 3)) ≤ N
  hp : 4 * m * s₁ ^ 2 + 2 ≤ p₀

namespace InterpolationParams
variable (P : InterpolationParams)
def quarticScaleBound : ℕ := 44 * P.m ^ 4 * P.M ^ 2
def quarticErrorBound : ℕ := 16 * P.m ^ 4 * P.M * P.E + 8 * P.m ^ 2 * P.s₁ ^ 2 + 8 * P.m ^ 3
def fail : ℕ := 3 * P.m ^ 2 * P.quarticErrorBound
def conjugateExponent : ℝ := P.M / (P.M - 1)
end InterpolationParams

section Setup
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]

structure HeightApproximation (L : Type) [Field L] [NumberField L] (P : InterpolationParams) (U : ℝ) where
  hh : L → ℝ
  nonneg : ∀ x, 0 ≤ hh x
  close : ∀ x, |hh x - logHeight₁ x| ≤ U
  B₀ : L[X]
  B₁ : L[X]
  natDegree_B0_le : B₀.natDegree ≤ P.E
  natDegree_B1_le : B₁.natDegree ≤ P.E
  B1_ne_zero : B₁ ≠ 0
  hNonzero7 : ∀ c : L, B₀ - C c * B₁ ≠ 0
  mul : ∀ x, B₁.eval x ≠ 0 → hh (B₀.eval x / B₁.eval x) = P.E * hh x
  jetIndexZero : HasSmallEvaluationBasis U P.s₀ {x | P.s₀ * hh x ≤ U}
  jetIndexOne : HasSmallEvaluationBasis U P.s₁ {x | P.s₁ * hh x ≤ U}

def HeightApproximation.Fits {P : InterpolationParams} {U : ℝ} (A : HeightApproximation L P U) (s : K →+* L) (X : Finset K) (t : K → K) : Prop :=
  ∀ x ∈ X, A.B₁.eval (s x) ≠ 0 ∧ s (t x) = A.B₀.eval (s x) / A.B₁.eval (s x) ∧ P.E * P.s₀ * A.hh (s x) ≤ U

structure PairedEmbeddingData (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] where
  P : InterpolationParams
  U : ℝ
  s : K →+* L
  s' : K →+* L
  Λ : CongruencePlaces s s' P.p₀
  A : HeightApproximation L P U
  A' : HeightApproximation L P U
  X : Finset K
  t : K → K
  hD : finrank ℚ K ^ 2 ≤ P.D
  hU : (finrank ℚ L : ℝ) ≤ U
  hwt : U ≤ P.Q * Λ.wt
  hX : P.m + 1 ≤ X.card
  fits2 : A.Fits s X t
  fits' : A'.Fits s' X t

namespace PairedEmbeddingData
variable (S : PairedEmbeddingData K L)

def pairedImage (x : K) : L × L := (S.s x, S.s' x)

def pairDistance (τ : AffineShift K L) (z : L × L) : ℝ := S.Λ.averageDistance S.P.D (τ.u S.s z.1) (τ.u S.s' z.2)

def shiftDist (τ : AffineShift K L) (x x' : L) : ℝ := S.Λ.averageDistance S.P.D (τ.u S.s x) (τ.u S.s x')

open Classical in
def on (G : L[X][X]) : Finset K := S.X.filter fun x => ev G (S.pairedImage x) = 0

open Classical in
def IsBalancedSubset (τ : AffineShift K L) (A : Finset K) : Prop :=
  A ⊆ S.X ∧ A.card = S.P.m + 1 ∧
    ∀ w ∈ S.Λ.S, ∀ c : L, 2 * (A.filter fun a => projectiveDistance w ![τ.u S.s (S.s a) w, 1] ![c, 1] < 1).card ≤ A.card

def hasFewClosePoints (τ : AffineShift K L) : Prop :=
  ∀ (c : FinitePlace L → L) (T : Finset L),
    (∀ x ∈ T, S.P.s₀ * S.A.hh x ≤ S.U ∧ 8 * S.Λ.averageDistance S.P.D (τ.u S.s x) c ≤ S.Λ.wt) → T.card ≤ S.P.m

def IsVanishingRelation (thetaChar : L[X][X]) : Prop :=
  thetaChar ≠ 0 ∧ thetaChar ∈ box S.P.m S.P.m ∧ ∀ x ∈ S.X, ev thetaChar (S.pairedImage x) = 0 ∧ ev thetaChar (S.pairedImage (S.t x)) = 0

def IsSplittingRelation (thetaChar : L[X][X]) : Prop :=
  S.IsVanishingRelation thetaChar ∧ ∀ x ∈ S.X, SplitsToDepth thetaChar (2 * S.P.m + 2) (S.s x) ∧ SplitsToDepth thetaChar (2 * S.P.m + 2) (S.s' x)

def IsLargeComponent (thetaChar SampleDomain : L[X][X]) : Prop := IsAdmissibleCurve S.P.m SampleDomain ∧ SampleDomain ∣ thetaChar ∧ S.P.N < (S.on SampleDomain).card

def SatisfiesHeightComparison (ρ : ℝ) (z : L × L) : Prop :=
  S.P.E * S.A'.hh z.2 ≤ ρ * S.P.conjugateExponent * (S.P.E * S.A.hh z.1) + 2 * S.P.quarticScaleBound * S.U ∧
    S.P.E * S.A.hh z.1 ≤ ρ⁻¹ * S.P.conjugateExponent * (S.P.E * S.A'.hh z.2) + 2 * S.P.quarticScaleBound * S.U

def HasGenericHeightRatio (SampleDomain : L[X][X]) (ρ : ℝ) : Prop :=
  1 ≤ S.P.m * ρ ∧ ρ ≤ S.P.m ∧ ∃ ExponentVector : Finset (L × L), ExponentVector.card ≤ 8 * S.P.m ^ 4 * S.P.M * S.P.E ∧
    ∀ z, ev SampleDomain z = 0 → z ∉ ExponentVector → S.SatisfiesHeightComparison ρ z

def IsOrderedComponentPair (thetaChar O₁ O₂ : L[X][X]) (ρ₁ ρ₂ : ℝ) : Prop :=
  S.IsSplittingRelation thetaChar ∧ S.IsLargeComponent thetaChar O₁ ∧ S.IsLargeComponent thetaChar O₂ ∧ S.HasGenericHeightRatio O₁ ρ₁ ∧ S.HasGenericHeightRatio O₂ ρ₂ ∧ ρ₁ ≤ ρ₂ ∧
    degreeInX O₁ * yDegree O₂ ≤ yDegree O₁ * degreeInX O₂ ∧ ¬ (degreeInX O₂ = 1 ∧ Associated O₁ O₂)

def IsGoodPoint2 (τ₁ τ₂ : AffineShift K L) (ρ : ℝ) (z : L × L) : Prop :=
  S.SatisfiesHeightComparison ρ z ∧ (S.P.s₁ * S.A.hh z.1 ≤ S.U → S.P.s₁ * S.A'.hh z.2 ≤ S.U →
    S.P.T * S.pairDistance τ₁ z ≤ S.Λ.wt ∧ S.P.T * S.pairDistance τ₂ z ≤ S.Λ.wt)

def IsOrbitClosure (O₁ O₂ : L[X][X]) (τ : AffineShift K L) (x : L) (IsRelativelyClose : Finset L) : Prop :=
  (∀ v, v ∈ IsRelativelyClose ↔ Relation.ReflTransGen (SharesFiber O₁ O₂) x v) ∧ IsRelativelyClose.card ≤ S.P.m ∧
    ∀ v ∈ IsRelativelyClose, Full2 O₁ O₂ v ∧ (∃ v', SharesFiber O₁ O₂ v v' ∧ v' ≠ v) ∧ S.P.T * S.shiftDist τ x v ≤ 2 * S.P.m * S.Λ.wt

end PairedEmbeddingData
end Setup
end TwoEmbeddingInterpolation
