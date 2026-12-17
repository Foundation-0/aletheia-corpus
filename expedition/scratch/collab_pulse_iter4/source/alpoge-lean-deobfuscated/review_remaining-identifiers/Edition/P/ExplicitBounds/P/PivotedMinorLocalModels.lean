/- Reading edition
Defines leading minors under row orderings, column data packages and ray-agreement kinds
with associated local factors, then states pivoting bounds, Cramer expansions and the
reduction statements linking local models to auxiliary polynomial existence.
-/

import P.ExplicitBounds.R.RationalTangentSystemsAndHeightRelations

section

open scoped BigOperators
noncomputable section
namespace ArithBounds.ProjectiveEstimates.LevelBounds
open ArithmeticCore MvPolynomial NumberField AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials ArithmeticCore.V
    ProjectiveEstimates.OrderedLevels
  ArithmeticCore.V.Vojta
open Fintype (card)

section MatrixRowSelection
variable {ι S : Type} [CommRing S] {n : ℕ} (M : Matrix ι (Fin n) S) (τ : Fin n → ι)

def lead (i : Fin (n + 1)) : S := (M.submatrix (τ ∘ Fin.castLE i.is_le) (Fin.castLE i.is_le)).det

def updatedLeadEntry (i : Fin n) (l : ι) : S := lead M (Function.update τ i l) i.succ
end MatrixRowSelection

def pivotedMinorBound : Prop := ∀ (L ι : Type) [Field L] (w : AbsoluteValue L ℝ) (n : ℕ)
  (M : Matrix ι (Fin n) L) (τ₀ : Fin n ≃ ι), lead M τ₀ (Fin.last n) ≠ 0 → ∃ τ : Fin n ≃ ι,
    (∀ i, lead M τ i ≠ 0) ∧ ∀ i : Fin n, (∀ l, w (updatedLeadEntry M τ i l) ≤ w (lead M τ i.succ)) ∧ ∀ B : ℝ,
      (∀ l, w (M l i) ≤ B) → w (lead M τ i.succ) ≤ 2 ^ n * B * w (lead M τ i.castSucc) ∧
        (IsNonarchimedean w → w (lead M τ i.succ) ≤ B * w (lead M τ i.castSucc))

def minorCramerExpansion : Prop := ∀ (L ι : Type) [Field L] (n : ℕ) (M : Matrix ι (Fin n) L) (τ : Fin n → ι)
  (i : Fin n), lead M τ i.castSucc ≠ 0 → ∃ c : Fin n → L, c i = 1 ∧ (∀ j, i < j → c j = 0) ∧
    ∀ l, updatedLeadEntry M τ i l = lead M τ i.castSucc * ∑ j, M l j * c j

structure ColumnExchange (ι : Type) (s s' r' : ℕ) (S : Type) where
  x : ι → S
  V : ι → Fin s → S
  A : ι → Fin s' → S
  ν : ι → Fin r' → S

def ColumnExchange.map {ι S S' : Type} {s s' r' : ℕ} (f : S → S') (z : ColumnExchange ι s s' r' S) :
    ColumnExchange ι s s' r' S' :=
  ⟨fun l => f (z.x l), fun l a => f (z.V l a), fun l a => f (z.A l a), fun l a => f (z.ν l a)⟩

def normalizedColumns {σ ι : Type} {s s' r' : ℕ} (ε : Fin s → σ) (x : ι → ℚ) (V : Matrix σ ι ℚ)
    (A : Matrix (Fin s') ι ℚ)
    (ν : Matrix (Fin r') ι ℚ) : ColumnExchange ι s s' r' ℚ :=
  ⟨x, fun l a => V (ε a) l / x l, fun l a => A a l / x l, fun l a => ν a l / x l⟩

structure GaussianRayAgreement (σ : Type) (s s' r : ℕ) where
  kind : Fin 3
  real : Bool
  e : σ ⊕ Fin r → ℤ
  i₀ : σ ⊕ Fin r
  τ : Fin (s + r) ≃ σ ⊕ Fin r
  B : Fin s' → σ ⊕ Fin r

namespace GaussianRayAgreement
variable {σ : Type} [Fintype σ] [DecidableEq σ] {s s' r r' : ℕ} (κ : GaussianRayAgreement σ s s' r) {S : Type}
  [CommRing S]
  (z : ColumnExchange (σ ⊕ Fin r) s s' r' S)

def isAdmissibleKind (W : ℕ) : Prop := (∀ l, (κ.e l).natAbs ≤ W) ∧ (κ.kind = 0 → κ.e = 0) ∧
    (κ.kind = 1 → κ.e κ.i₀ ≠ 0)

def chartDegree (D W : ℕ) : ℕ := ![0, D + 2 * ∑ l, (κ.e l).natAbs, W + ∑ l, (κ.e l).natAbs] κ.kind

def forms2 : Matrix (σ ⊕ Fin r) (Fin (s + r)) S := fun l c =>
  let col := fun l => Fin.append (z.V l) (fun j => if l = .inr j then (1 : S) else 0) c
  if κ.kind = 1 ∧ l ≠ κ.i₀ then κ.e κ.i₀ * col l - κ.e l * col κ.i₀ else col l

def leadCoordinate (i : Fin (s + r + 1)) : S := lead (κ.forms2 z) κ.τ i

def base_proof : S := (Matrix.of fun i j => z.A (κ.B i) j).det

def radial2 (i : ℕ) : ℤ := if κ.kind = 1 ∧ (κ.τ.symm κ.i₀ : ℕ) < i then 1 else 0

def chartCoordinate : AdaptedRescalingIndex (σ ⊕ Fin r) r' r → S × S × ℤ × ℤ
  | .inl (.inl (.inl none)) => (1, 1, 1, 0)
  | .inl (.inl (.inl (some l))) => (z.x l, 1, -κ.e l, 0)
  | .inl (.inl (.inr l)) => (1, z.x l, κ.e l + if κ.kind = 2 then 1 else 0, 0)
  | .inl (.inr (none, .inl _)) => (0, 1, 0, 0)
  | .inl (.inr (some l, .inl a)) => ((if κ.kind = 1 then (κ.e κ.i₀ : S) else 1) *
      lead (Matrix.of fun l' => Fin.snoc (α := fun _ => S) (z.A l') (z.ν l' a))
        (Fin.snoc (α := fun _ => σ ⊕ Fin r) κ.B l) (Fin.last _), κ.base_proof z, 0, 1)
  | .inl (.inr (none, .inr j)) => (if κ.kind =
                                    1 then updatedLeadEntry (κ.forms2 z) κ.τ (j.natAdd s) κ.i₀ else 0,
      κ.leadCoordinate z (j.natAdd s).succ, 1 - κ.radial2 (s + j + 1), 0)
  | .inl (.inr (some l, .inr j)) => (if κ.kind = 1 ∧ l =
                                      κ.i₀ then 0 else updatedLeadEntry (κ.forms2 z) κ.τ (j.natAdd s) l,
      κ.leadCoordinate z (j.natAdd s).succ, κ.radial2 (s + j) - κ.radial2 (s + j + 1), 0)
  | .inr none => (1, 1, 0, 1)
  | .inr (some j) => (κ.leadCoordinate z (j.natAdd s).succ,
                       (if κ.real then 2 ^ (s + r) else 1) * κ.leadCoordinate z (j.natAdd s).castSucc,
      κ.radial2 (s + j + 1) - κ.radial2 (s + j), 0)

def scaledQuotientTuple (D W l' : ℕ) : S × S × ℤ × ℤ :=
  ((∏ l, z.x l) ^ D * κ.leadCoordinate z (Fin.last _) ^ l', κ.leadCoordinate z ⟨s, by omega⟩ ^ l',
    l' * (κ.radial2 (s + r) - κ.radial2 s) - κ.chartDegree D W, -(card (σ ⊕ Fin r) * (D + 1) : ℕ))

def Regular2 (W : ℕ) : Prop := κ.isAdmissibleKind W ∧ IsUnit (κ.base_proof z) ∧ ∀ i, IsUnit (κ.leadCoordinate z i)
end GaussianRayAgreement

def differenceQuotient (u : Bool × Bool → ℚˣ) (b : Bool) (y : ℚ × ℚ × ℤ × ℤ) : ℚ :=
  y.1 / y.2.1 * (u (false, b) : ℚ) ^ y.2.2.1 * (u (true, b) : ℚ) ^ y.2.2.2

def ChartSelectionStatement : Prop := ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (r r' s K k D W l' : ℕ)
    (𝓛 : RationalTangentSystem σ r) (ε : Fin s ≃ σ)
  (x : σ ⊕ Fin r → ℚ) (V : Matrix σ (σ ⊕ Fin r) ℚ) (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) ℚ)
  (ν : Matrix (Fin r') (σ ⊕ Fin r) ℚ)
  (J Λ : ℝ), 0 < r → s + r ≤ K → 0 < k → l' ≤ D → D ≤ W → 2 * k * (K * (D - l') + 4 * (K + 1) ^ 2) ≤
      l' → 𝓛.FieldInequalityAt x V A →
  𝓛.MatchedGenerated x A ν Λ → (8 * (K + 1) * (W + 1) ^ 2 : ℕ) * (1 + Λ) ≤ J → ∑ l,
      Height.logHeight₁ (x l) ≤ K * J →
  DeterminantValuationBound x V (J / k) → let z := normalizedColumns ε x V A ν
  ∃ (u : Bool × Bool → ℚˣ) (integerShift : InfinitePlace ℚ → GaussianRayAgreement σ s 𝓛.s r)
    (κ₁ : FinitePlace ℚ → GaussianRayAgreement σ s 𝓛.s r), (∀ b, StatementData.ht (u b : ℚ) ≤ (4 * K + 1) * J) ∧
        (∀ κ ∈ Set.range integerShift ∪ Set.range κ₁, κ.Regular2 z W) ∧
    (∀ (w : InfinitePlace ℚ) i, w (differenceQuotient u (integerShift w).real ((integerShift w).chartCoordinate z i)) ≤ 1) ∧
    (∀ (w : FinitePlace ℚ) i, w (differenceQuotient u (κ₁ w).real ((κ₁ w).chartCoordinate z i)) ≤ 1) ∧
    J ≤ ArithBounds.negativeLocalLogSum (fun κ : GaussianRayAgreement σ s 𝓛.s r =>
        differenceQuotient u κ.real (κ.scaledQuotientTuple z D W l')) integerShift κ₁

structure EncodesPermutation (σ : Type) (s s' r r' : ℕ) (Φ ψ : Type) where
  ε : Fin s ≃ σ
  name : ColumnExchange (σ ⊕ Fin r) s s' r' (Option Φ)
  span : σ → Fin s' ⊕ Fin r'
  chart2 : ψ → GaussianRayAgreement σ s s' r
  classes : LaurentFrameData Φ (Bool × Bool) ψ (AdaptedRescalingIndex (σ ⊕ Fin r) r' r)

def matchesClassValue {Φ S : Type} [CommRing S] (v : Φ → S) (b : Bool) (μ : Option (Φ × (Bool × Bool → ℤ)))
    (y : S × S × ℤ × ℤ) :
    Prop := μ.elim (y.1 = 0) fun μ =>
  y.2.1 * v μ.1 = y.1 ∧ μ.2 = Pi.single (false, b) y.2.2.1 + Pi.single (true, b) y.2.2.2

def EncodesPermutation.RealizesAtPoint {σ Φ ψ S : Type} [Fintype σ] [DecidableEq σ] [CommRing S] {s r r' :
    ℕ} (𝓛 : RationalTangentSystem σ r)
    (𝒩 : EncodesPermutation σ s 𝓛.s r r' Φ ψ) (δ D W l' : ℕ) (c : 𝓛.γ → S) (T : Fin 𝓛.s → S)
    (v : Φ → S) : Prop :=
  let z := 𝒩.name.map fun o => o.elim 0 v
  let tangent := fun y : σ ⊕ Fin r → S => ∀ i, ∑ l,
      evalParamsAndVars c z.x (pderiv (.inr l) (𝓛.ρ i)) * (z.x l * y l) = 0
  ((∀ l, IsUnit (z.x l)) ∧ (∀ i, z.x (.inl (𝓛.e i)) = T i) ∧
    (∀ i, evalParamsAndVars c z.x (𝓛.ρ i) = 0 ∧ (DifferentialSpecialization.RationalExtensions.subst c (𝓛.ρ i)).totalDegree ≤
        2 ^ δ) ∧
    IsUnit (eval z.x (dependentJacobianDet fun i => DifferentialSpecialization.RationalExtensions.subst c (𝓛.ρ i))) ∧
    (∀ i ∉ Finset.univ.map 𝓛.e, evalParamsAndVars c (z.x ∘ .inl) (𝓛.R i) = 0) ∧
    IsUnit (Matrix.of fun i j => if i ∈ Finset.univ.map 𝓛.e then (if i = j then 1 else 0)
      else evalParamsAndVars c (z.x ∘ .inl) (pderiv (.inr j) (𝓛.R i))).det) ∧
  ((∀ a b, z.x (.inl (𝒩.ε b)) * z.V (.inl (𝒩.ε b)) a = if a = b then 1 else 0) ∧
    (∀ a, tangent (z.V · a)) ∧ (∀ a, tangent (z.A · a)) ∧ (∀ a, tangent (z.ν · a)) ∧
      (∀ a, ∀ i ∉ Finset.univ.map 𝓛.e, ∑ l,
        evalParamsAndVars c (z.x ∘ .inl) (pderiv (.inr l) (𝓛.R i)) * (z.x (.inl l) * z.A (.inl l) a) =
            0) ∧
    IsUnit (Matrix.of fun i j => Sum.elim (z.A (.inl i)) (z.ν (.inl i)) (𝒩.span j)).det) ∧
  ∀ f, (𝒩.chart2 f).Regular2 z W ∧ matchesClassValue v (𝒩.chart2 f).real (some (𝒩.classes.β f))
    ((𝒩.chart2 f).scaledQuotientTuple z D W l') ∧ ∀ i, matchesClassValue v (𝒩.chart2 f).real (𝒩.classes.z f i)
        ((𝒩.chart2 f).chartCoordinate z i)

def auxiliaryPolynomialLifting : Prop := ∀ (σ γ Φ ψ : Type) [Fintype σ] [DecidableEq σ] (s r r' K δ l y l' : ℕ)
    (𝓛 : RationalTangentSystem σ r)
  (𝓜 : Construction6.FrameSpecialization γ 𝓛.s Φ Unit) (𝒩 : EncodesPermutation σ s 𝓛.s r r' Φ ψ) (j : 𝓛.γ → γ)
  (I : Ideal (MvPolynomial γ ℤ)),
  let D := l + 10 * K + 10
  let W := K * 2 ^ l * D
  0 < r → s + r ≤ K → (K + 1) * (2 * l + δ + 10 * K + 20) ≤ 2 ^ y → l' + (r - 1) * (D + 1) =
      r * (l - y - 4) →
  (∀ (S : Type) [CommRing S] (c : γ → S) T Θ (v : Φ → S), vanishesOnIdeal I c →
      WittPerturbations.IsFrameSolution 𝓜 c T Θ v →
    𝒩.RealizesAtPoint 𝓛 δ D W l' (c ∘ j) T v) →
  ∀ (p : ℕ) [Fact p.Prime], W < p → ∀ c, vanishesOnIdeal I c →
      genericAuxiliaryExistence 𝓜 𝒩.classes p (2 ^ l + 1) c (20 * K * W)

def encodingExistence (a : ℕ) (G : ℕ → ℕ) : Prop :=
  ∀ (σ γ' : Type) [Fintype σ] [DecidableEq σ] [Fintype γ'] (s r r' δ g D W l' : ℕ)
  (𝓛 : RationalTangentSystem σ r) (ε : Fin s ≃ σ) (c' : γ' → ℚ) (x : σ ⊕ Fin r → ℚ) V A
  (ν : Matrix (Fin r') (σ ⊕ Fin r) ℚ) (Λ : ℝ),
  0 < 𝓛.s → s + r ≤ a → r' ≤ s → l' ≤ D → D ≤ W → W ≤ a ^ 3 → 𝓛.IsBounded3 g → card γ' ≤ g →
      (∀ k, StatementData.ht (c' k) ≤ Λ) →
  (∀ i, (DifferentialSpecialization.RationalExtensions.subst 𝓛.c (𝓛.ρ i)).totalDegree ≤ 2 ^ δ) →
      𝓛.FieldInequalityAt x V A → 𝓛.MatchedGenerated x A
      ν Λ →
  (∀ b l, QuotOfSize2 g (Sum.elim c' x) (ν b l)) →
  (hasSmallHeightRelation (G g) (G g * (𝓛.oneAddSumHeights + Λ)) fun i => x (.inl (𝓛.e i))) ∨
  ∃ (γ Φ ψ : Type) (_ : Fintype γ) (_ : Fintype Φ) (_ : Fintype ψ) (𝓜 : Construction6.FrameSpecialization γ 𝓛.s Φ
      Unit)
      (I : Ideal (MvPolynomial γ ℤ))
    (c : γ → ℚ) (j : 𝓛.γ → γ) (𝒩 : EncodesPermutation σ s 𝓛.s r r' Φ ψ) (ϑ : ℚ) (v : Φ → ℚ), IsStandard (G g) 𝓜 I ∧
        𝒩.classes.IsBounded3 (G g) ∧
    vanishesOnIdeal I c ∧ (∀ k, StatementData.ht (c k) ≤ G g * (𝓛.oneAddSumHeights + Λ)) ∧
    (∀ (S : Type) [CommRing S] (c'' : γ → S) T Θ (v' : Φ → S), vanishesOnIdeal I c'' →
      WittPerturbations.IsFrameSolution 𝓜 c'' T Θ v' → 𝒩.RealizesAtPoint 𝓛 δ D W l' (c'' ∘ j) T v') ∧
    WittPerturbations.IsFrameSolution 𝓜 c (fun i => x (.inl (𝓛.e i))) ϑ v ∧
        (∀ f, StatementData.ht (v f) ≤ G g * (𝓛.oneAddSumHeights + Λ + ∑ l, StatementData.ht (x l))) ∧
    (𝒩.name.map fun o => o.elim 0 v) = normalizedColumns ε x V A ν ∧
    ∀ κ : GaussianRayAgreement σ s 𝓛.s r, κ.Regular2 (normalizedColumns ε x V A ν) W → κ ∈ Set.range 𝒩.chart2

def heightRescalingRelation : Prop := ∀ (s e m : ℕ) (J : ℝ) (t : Fin s → ℚ), 0 ≤ J →
  hasSmallHeightRelation e (J / ((m * (e + 1) ^ s : ℕ) + 1)) t → Construction6.hasSmallHeightRelation e m J t

def localModelReduction : Prop := pivotedMinorBound → minorCramerExpansion → ChartSelectionStatement
def auxiliaryLiftReduction : Prop :=
  WittChartReduction.filtrationLawsStatement → minorCramerExpansion → weightedAuxiliaryPolynomialExistence →
      genericRelationPerturbationLifting → adaptedBasisAuxiliaryFormula →
      auxiliaryPolynomialLifting
def encodingReduction : Prop := PolynomialBoundProperties → GrowthProperties → ∀ a G G',
    ProjectiveEstimates.OrderedLevels.ForwardStep a G G' →
    EffectivePointModel a G → encodingExistence a G'
def tangentHeightReduction : Prop := GrowthProperties → ChartSelectionStatement → auxiliaryPolynomialLifting → ∀ a G G',
  ProjectiveEstimates.OrderedLevels.ForwardStep a G G' → encodingExistence a G → laurentFrameHeightRelation a G →
      tangentSystemHeightRelation a G'
def finalHeightReduction : Prop := GrowthProperties → heightRescalingRelation → (∀ a,
    tangentSystemHeightRelation a (baseGrowth a)^[9 ^ 8]) → LevelBoundsAllLevels

end ArithBounds.ProjectiveEstimates.LevelBounds
