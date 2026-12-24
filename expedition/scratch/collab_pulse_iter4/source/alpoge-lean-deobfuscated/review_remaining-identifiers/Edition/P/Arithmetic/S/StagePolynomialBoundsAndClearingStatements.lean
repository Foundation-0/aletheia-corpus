/- Reading edition
Defines parameter hypotheses, polynomial size bounds, denominator cancellation laws, and
specialization statements connecting cleared polynomial evaluations with stage
representatives.
-/

import P.Arithmetic.P.PolynomialSectionRepresentatives

noncomputable section
namespace ArithmeticCore.FixedDegree2
open MvPolynomial ArithmeticCore.V ArithmeticCore.V.FourPointHypotheses ArithmeticCore.V.Vojta Indices2
open ArithmeticCore.V.Main7.SubstMap (subst)
open Fintype (card)

def StageParameterHypotheses {s r : ℕ} {φ : Type} [Fintype φ] (D W T θ e t g : ℕ) (P : Wiring s r φ)
    (𝓛 : RationalPolynomialData (Fin s) r) : Prop :=
  P.CutParameters W T θ g ∧ 𝓛.Size2 g ∧ s + r + D + W + T + e + t + card φ ≤ g

def SectionInputCardBound : Prop := ∀ (s r : ℕ) (φ : Type) [Fintype φ],
  card (SectionInputIndex s r φ) ≤ (card φ + 1) * (s + r + 2) ^ 3

def ComplementaryPowerProductBound : Prop := PolynomialBoundProperties → ∀ (σ ι : Type) [Fintype ι] (F : ι → MvPolynomial σ ℤ)
  (a : MvPolynomial σ ℤ) (N B b : ℕ) (k : ι → ℕ), Bounded2 b a → (∀ i, Bounded2 B (F i)) →
    Bounded2 (b + card ι * (N * B)) (a * ∏ i, F i ^ (N - k i))

def StageFactorPolynomialBound : Prop := PolynomialBoundProperties → ∀ (s r D W T θ e t g : ℕ) (φ : Type) [Fintype φ]
  (P : Wiring s r φ) (𝓛 : RationalPolynomialData (Fin s) r), StageParameterHypotheses D W T θ e t g P 𝓛 →
    ∀ i, Bounded2 (3 * (g + 2) ^ 2) (stageFactorPoly P 𝓛 i)

def ClearedNumeratorBound : Prop := PolynomialBoundProperties → ComplementaryPowerProductBound → StageFactorPolynomialBound →
  ∀ (s r D W T θ e t g : ℕ) (φ : Type) [Fintype φ] (P : Wiring s r φ) (𝓛 : RationalPolynomialData (Fin s) r),
    StageParameterHypotheses D W T θ e t g P 𝓛 → Bounded2 ((g + 2) ^ 20) (exists_shift_large_norm_denominator P 𝓛 g) ∧
      ∀ k a, Bounded2 ((g + 2) ^ 4) a → Bounded2 ((g + 2) ^ 20) (scaledPoly P 𝓛 g k a)

def ShapeMonomialBound : Prop := PolynomialBoundProperties → ∀ (s r D W T θ e t g : ℕ) (φ : Type) [Fintype φ]
  [DecidableEq φ] (P : Wiring s r φ) (𝓛 : RationalPolynomialData (Fin s) r), StageParameterHypotheses D W T θ e t g P 𝓛 →
    (∀ l : Fin s ⊕ Fin r, Bounded2 ((g + 2) ^ 4) (coord2 (γ := 𝓛.γ) (φ := φ) l)) ∧
    (∀ (l : Fin s ⊕ Fin r) (k : Fin s), Bounded2 ((g + 2) ^ 4) (tangentVariable (γ := 𝓛.γ) (φ := φ) l k)) ∧
    (∀ a, Bounded2 ((g + 2) ^ 4) (unitFactorVariable (γ := 𝓛.γ) (s := s) (r := r) (φ := φ) a)) ∧
    (∀ a, Bounded2 ((g + 2) ^ 4) (size (γ := 𝓛.γ) (s := s) (r := r) (φ := φ) a)) ∧
    (∀ (j : Fin (s + 1)) (f : φ) (q : Fin (s + r) × Fin (s + r)), Bounded2 ((g + 2) ^ 4) (triangular (γ := 𝓛.γ) j f q)) ∧
    (∀ j f i, Bounded2 ((g + 2) ^ 4) (kindOneTerm (γ := 𝓛.γ) P j f i)) ∧
    (∀ f l, Bounded2 ((g + 2) ^ 4) (shiftedCoordPoly P 𝓛 f l)) ∧
    (∀ f l, Bounded2 ((g + 2) ^ 4) (inverseUnitPoly P 𝓛 f l)) ∧ ∀ f, Bounded2 ((g + 2) ^ 4) (leadingCoordPowerPoly P 𝓛 e t f)

def ShapeCoordinateNumeratorBound : Prop := PolynomialBoundProperties → ∀ (s r D W T θ e t g : ℕ) (φ : Type) [Fintype φ]
  [DecidableEq φ] (P : Wiring s r φ) (𝓛 : RationalPolynomialData (Fin s) r), StageParameterHypotheses D W T θ e t g P 𝓛 →
    ∀ j f l i, Bounded2 ((g + 2) ^ 4) (shapeNumeratorPoly P 𝓛 j f l i)

def StageCoordinateProductBound : Prop := PolynomialBoundProperties → ∀ (s r D W T θ e t g : ℕ) (φ : Type) [Fintype φ]
  [DecidableEq φ] (P : Wiring s r φ) (𝓛 : RationalPolynomialData (Fin s) r), StageParameterHypotheses D W T θ e t g P 𝓛 →
    ∀ j f, Bounded2 ((g + 2) ^ 4) (stageProductPoly P 𝓛 D T j f)

def UnivariateRelationBound : Prop := PolynomialBoundProperties → ∀ (s r D W T θ e t g : ℕ) (φ : Type) [Fintype φ]
  [DecidableEq φ] (P : Wiring s r φ) (𝓛 : RationalPolynomialData (Fin s) r), StageParameterHypotheses D W T θ e t g P 𝓛 →
    ∀ i, Bounded2 ((g + 2) ^ 20) (tangentEquation (φ := φ) 𝓛 i)

def ClearedStageNumeratorBounds : Prop := ∀ (s r D W T θ e t g : ℕ) (φ : Type) [Fintype φ] [DecidableEq φ]
  (P : Wiring s r φ) (𝓛 : RationalPolynomialData (Fin s) r),
    (∀ k a, Bounded2 ((g + 2) ^ 4) a → Bounded2 ((g + 2) ^ 20) (scaledPoly P 𝓛 g k a)) →
    (∀ a, Bounded2 ((g + 2) ^ 4) (unitFactorVariable (γ := 𝓛.γ) (s := s) (r := r) (φ := φ) a)) →
    (∀ a, Bounded2 ((g + 2) ^ 4) (size (γ := 𝓛.γ) (s := s) (r := r) (φ := φ) a)) →
    (∀ (j : Fin (s + 1)) (f : φ) (q : Fin (s + r) × Fin (s + r)), Bounded2 ((g + 2) ^ 4) (triangular (γ := 𝓛.γ) j f q)) →
    (∀ j f i, Bounded2 ((g + 2) ^ 4) (kindOneTerm (γ := 𝓛.γ) P j f i)) →
    (∀ f l, Bounded2 ((g + 2) ^ 4) (shiftedCoordPoly P 𝓛 f l)) →
    (∀ f l, Bounded2 ((g + 2) ^ 4) (inverseUnitPoly P 𝓛 f l)) → (∀ f, Bounded2 ((g + 2) ^ 4) (leadingCoordPowerPoly P 𝓛 e t f)) →
    (∀ j f l i, Bounded2 ((g + 2) ^ 4) (shapeNumeratorPoly P 𝓛 j f l i)) →
    (∀ j f, Bounded2 ((g + 2) ^ 4) (stageProductPoly P 𝓛 D T j f)) →
    (∀ j f i, Bounded2 ((g + 2) ^ 20) (entryNumeratorPoly P 𝓛 g j f i)) ∧
      ∀ o f, Bounded2 ((g + 2) ^ 20) (betaNumeratorPoly P 𝓛 D W T e t g o f)

def ComplementaryPowerCancellation : Prop := ∀ (R : Type) [CommRing R] (ι : Type) [Fintype ι] (F : ι → R) (N : ℕ)
  (k : ι → ℕ) (E a : R), (∀ i, k i ≤ N) → E * ∏ i, F i ^ N = 1 →
    E * (a * ∏ i, F i ^ (N - k i)) * ∏ i, F i ^ k i = a

def StageFactorEvaluation : Prop := ∀ (s r : ℕ) (φ γ R : Type) [CommRing R] (P : Wiring s r φ) (c : γ → R)
  (x : SectionInputIndex s r φ → R) (z : SystemData2 s r φ R), (∀ l k, z.ν l k = evaluationHom2 c x (tangentVariable l k)) →
    (∀ j l k, evaluationHom2 c x (P.eventual_base_mem (genericRepresentatives (γ := γ)) j l k) = P.eventual_base_mem z j l k) ∧
      ∀ j, evaluationHom2 c x (stageMinorDet (γ := γ) P j) = ((P.eventual_base_mem z j).submatrix finSumFinEquiv.symm id).det

def DependentJacobianSpecialization : Prop := ∀ (s r : ℕ) (φ R : Type) [CommRing R] (𝓛 : RationalPolynomialData (Fin s) r)
  (c : 𝓛.γ → R) (x : SectionInputIndex s r φ → R),
    eval (fun l => evaluationHom2 c x (coord2 l)) (jacobian5 fun i => subst c (𝓛.ρ i)) =
      evaluationHom2 c x (jacobianDetPoly (φ := φ) 𝓛)

def DifferenceChartEquationEvaluation : Prop := ∀ (s r : ℕ) (φ R : Type) [CommRing R] (𝓛 : RationalPolynomialData (Fin s) r)
  (c : 𝓛.γ → R) (x : SectionInputIndex s r φ → R) (z : SystemData2 s r φ R), (∀ l, z.x l = evaluationHom2 c x (coord2 l)) →
    (∀ l k, z.ν l k = evaluationHom2 c x (tangentVariable l k)) →
      ∀ i, differenceChartEquations (fun i => subst c (𝓛.ρ i)) z i = evaluationHom2 c x (tangentEquation (φ := φ) 𝓛 i)

def StageRescalingIdentities : Prop := ComplementaryPowerCancellation → ∀ (s r D W T θ e t g : ℕ) (φ : Type) [Fintype φ]
  [DecidableEq φ] (P : Wiring s r φ) (𝓛 : RationalPolynomialData (Fin s) r), StageParameterHypotheses D W T θ e t g P 𝓛 →
  ∀ (R : Type) [CommRing R] (c : 𝓛.γ → R) (x : SectionInputIndex s r φ → R) (E : R),
    evaluationHom2 c x (exists_shift_large_norm_denominator P 𝓛 g) * E = 1 → let z := clearedRepresentatives P 𝓛 D W T e t g c x E
    z.v false = 1 ∧ ∀ f, let κ := P.shape f; let u := z.u κ.real
      (∀ l, z.x l * u ^ (-κ.e l).toNat = u ^ (κ.e l).toNat * z.u' f l ∧
        z.t f l * z.u' f l = u ^ if κ.kind = 2 then 1 else 0) ∧
      z.β none f = z.x P.l₁ ^ (if 0 ≤ κ.e P.l₁ then e + t else e)

def ShapeDenominatorClearing : Prop := ComplementaryPowerCancellation → StageFactorEvaluation → ∀ (s r D W T θ e t g : ℕ) (φ : Type)
  [Fintype φ] [DecidableEq φ] (P : Wiring s r φ) (𝓛 : RationalPolynomialData (Fin s) r), StageParameterHypotheses D W T θ e t g P 𝓛 →
  ∀ (R : Type) [CommRing R] (c : 𝓛.γ → R) (x : SectionInputIndex s r φ → R) (E : R),
    evaluationHom2 c x (exists_shift_large_norm_denominator P 𝓛 g) * E = 1 → let z := clearedRepresentatives P 𝓛 D W T e t g c x E
    ∀ f (j : Fin (s + 1)), let κ := P.shape f; let u := z.u κ.real; let v := z.v κ.real
      (κ.kind ≠ 1 → ∀ i, z.y j f (none, i) = 0) ∧ (∀ q, q.2 < q.1 → z.b j f q = 0) ∧
      ∀ l k, u * v ^ P.σ j k * P.eventual_base_mem z j l k =
        ∑ i, (u * z.y j f (some l, i) + κ.e l * z.y j f (none, i)) * z.b j f (i, k)

def StageDenominatorCancellation : Prop := ComplementaryPowerCancellation → ∀ (s r D W T θ e t g : ℕ) (φ : Type) [Fintype φ]
  [DecidableEq φ] (P : Wiring s r φ) (𝓛 : RationalPolynomialData (Fin s) r), StageParameterHypotheses D W T θ e t g P 𝓛 →
  ∀ (R : Type) [CommRing R] (c : 𝓛.γ → R) (x : SectionInputIndex s r φ → R) (E : R),
    evaluationHom2 c x (exists_shift_large_norm_denominator P 𝓛 g) * E = 1 → let z := clearedRepresentatives P 𝓛 D W T e t g c x E
    ∀ f (j : Fin (s + 1)), let κ := P.shape f; let u := z.u κ.real; let v := z.v κ.real
      z.β (some j) f * u ^ κ.kindExponent D W * v ^ P.G j =
        (∏ l, z.x l) ^ D * (∏ i : Fin (s + r) with j.val ≤ i.val, z.b j f (i, i)) ^ (T - 2 * P.y j - 1)

def StageFactorBoundsTransfer : Prop := ComplementaryPowerCancellation → StageFactorEvaluation → DependentJacobianSpecialization → ∀ (s r D W T θ e t g : ℕ)
  (φ : Type) [Fintype φ] [DecidableEq φ] (P : Wiring s r φ) (𝓛 : RationalPolynomialData (Fin s) r),
  StageParameterHypotheses D W T θ e t g P 𝓛 →
  (∀ k a, Bounded2 ((g + 2) ^ 4) a → Bounded2 ((g + 2) ^ 20) (scaledPoly P 𝓛 g k a)) →
  ∀ (R : Type) [CommRing R] (c : 𝓛.γ → R) (x : SectionInputIndex s r φ → R) (E : R),
    evaluationHom2 c x (exists_shift_large_norm_denominator P 𝓛 g) * E = 1 →
    let q := fun a : R => ∃ A : MvPolynomial (𝓛.γ ⊕ SectionInputIndex s r φ) ℤ,
      A.totalDegree ≤ (g + 2) ^ 20 ∧ a = E * evaluationHom2 c x A
    let q' := fun a : R => q a ∧ ∃ a', a * a' = 1 ∧ q a'
    let z := clearedRepresentatives P 𝓛 D W T e t g c x E
    P.HoldsOnWiringData z q' ∧ q' (eval z.x (jacobian5 fun i => subst c (𝓛.ρ i)))

def StageEntryPolynomialRepresentation : Prop := ComplementaryPowerCancellation → ∀ (s r D W T θ e t g : ℕ) (φ : Type) [Fintype φ]
  [DecidableEq φ] (P : Wiring s r φ) (𝓛 : RationalPolynomialData (Fin s) r), StageParameterHypotheses D W T θ e t g P 𝓛 →
  (∀ k a, Bounded2 ((g + 2) ^ 4) a → Bounded2 ((g + 2) ^ 20) (scaledPoly P 𝓛 g k a)) →
  (∀ j f i, Bounded2 ((g + 2) ^ 20) (entryNumeratorPoly P 𝓛 g j f i)) →
  ∀ (R : Type) [CommRing R] (c : 𝓛.γ → R) (x : SectionInputIndex s r φ → R) (E : R),
    evaluationHom2 c x (exists_shift_large_norm_denominator P 𝓛 g) * E = 1 →
    let q := fun a : R => ∃ A : MvPolynomial (𝓛.γ ⊕ SectionInputIndex s r φ) ℤ,
      A.totalDegree ≤ (g + 2) ^ 20 ∧ a = E * evaluationHom2 c x A
    P.allEntriesSatisfy (clearedRepresentatives P 𝓛 D W T e t g c x E) q

def StageInputReconstruction : Prop := ComplementaryPowerCancellation → ∀ (s r D W T θ e t g : ℕ) (φ : Type) [Fintype φ]
  [DecidableEq φ] (P : Wiring s r φ) (𝓛 : RationalPolynomialData (Fin s) r), StageParameterHypotheses D W T θ e t g P 𝓛 →
  ∀ (R : Type) [CommRing R] (c : 𝓛.γ → R) (x : SectionInputIndex s r φ → R) (E : R),
    evaluationHom2 c x (exists_shift_large_norm_denominator P 𝓛 g) * E = 1 → let z := clearedRepresentatives P 𝓛 D W T e t g c x E
    ∀ (j : Option (Fin (s + 1))) f, z.β j f = E * evaluationHom2 c x (betaNumeratorPoly P 𝓛 D W T e t g j f) ∧
      ∀ i, P.variableAssignment z j f i = E * evaluationHom2 c x (entryNumeratorPoly P 𝓛 g (j.getD 0) f i)

def SectionInputsOfAllEntries : Prop := ∀ (s r : ℕ) (φ F : Type) [Field F] (P : Wiring s r φ) (z : SystemData2 s r φ F)
  (q : F → Prop), P.allEntriesSatisfy z q → ∀ l, q (tailCoords z l)

def StageDenominatorNonvanishing : Prop := StageFactorEvaluation → DependentJacobianSpecialization → ∀ (s r D W T θ e t g : ℕ) (φ : Type)
  [Fintype φ] [DecidableEq φ] (P : Wiring s r φ) (𝓛 : RationalPolynomialData (Fin s) r), StageParameterHypotheses D W T θ e t g P 𝓛 →
  ∀ (F : Type) [Field F] (c : 𝓛.γ → F) (z : SystemData2 s r φ F), P.HoldsOnWiringData z (· ≠ 0) →
    eval z.x (jacobian5 fun i => subst c (𝓛.ρ i)) ≠ 0 → evaluationHom2 c (tailCoords z) (exists_shift_large_norm_denominator P 𝓛 g) ≠ 0

def ClearedEvaluationBound : Prop := ComplementaryPowerCancellation → StageFactorEvaluation → DependentJacobianSpecialization → StageDenominatorNonvanishing → ∀ (s r D W T θ e t g : ℕ)
  (φ : Type) [Fintype φ] [DecidableEq φ] (P : Wiring s r φ) (𝓛 : RationalPolynomialData (Fin s) r),
  StageParameterHypotheses D W T θ e t g P 𝓛 →
  ∀ (F : Type) [Field F] (c : 𝓛.γ → F) (z : SystemData2 s r φ F), P.AdmissibleScale z D W T e t → P.HoldsOnWiringData z (· ≠ 0) →
    eval z.x (jacobian5 fun i => subst c (𝓛.ρ i)) ≠ 0 →
    let ev := evaluationHom2 c (tailCoords z); let δ := ev (exists_shift_large_norm_denominator P 𝓛 g)
    ∀ (j : Fin (s + 1)) f,
      (∀ o, ev (entryNumeratorPoly P 𝓛 g j f (.inl (.inl (.inl o)))) / δ = P.variableAssignment z j f (.inl (.inl (.inl o)))) ∧
      (∀ l, ev (entryNumeratorPoly P 𝓛 g j f (.inl (.inl (.inr l)))) / δ = P.variableAssignment z j f (.inl (.inl (.inr l)))) ∧
      (∀ i, ev (entryNumeratorPoly P 𝓛 g j f (.inl (.inr (none, i)))) / δ = P.variableAssignment z j f (.inl (.inr (none, i)))) ∧
      (∀ o, ev (entryNumeratorPoly P 𝓛 g j f (.inr o)) / δ = P.variableAssignment z j f (.inr o)) ∧
      ∀ o, ev (betaNumeratorPoly P 𝓛 D W T e t g o f) / δ = z.β o f

def CoordinateQuotientBound : Prop := ComplementaryPowerCancellation → StageFactorEvaluation → DependentJacobianSpecialization → StageDenominatorNonvanishing → ∀ (s r D W T θ e t g : ℕ)
  (φ : Type) [Fintype φ] [DecidableEq φ] (P : Wiring s r φ) (𝓛 : RationalPolynomialData (Fin s) r),
  StageParameterHypotheses D W T θ e t g P 𝓛 →
  ∀ (F : Type) [Field F] (c : 𝓛.γ → F) (z : SystemData2 s r φ F), P.AdmissibleScale z D W T e t → P.HoldsOnWiringData z (· ≠ 0) →
    eval z.x (jacobian5 fun i => subst c (𝓛.ρ i)) ≠ 0 →
    let ev := evaluationHom2 c (tailCoords z); let δ := ev (exists_shift_large_norm_denominator P 𝓛 g)
    ∀ (j : Fin (s + 1)) f l i, ev (entryNumeratorPoly P 𝓛 g j f (.inl (.inr (some l, i)))) / δ =
      z.y j f (some l, i)

end ArithmeticCore.FixedDegree2
