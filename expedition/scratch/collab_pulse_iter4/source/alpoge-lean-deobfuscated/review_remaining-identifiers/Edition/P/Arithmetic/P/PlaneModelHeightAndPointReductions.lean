/- Reading edition
Defines plane model degree and height bounds, number field height facts and reductions to
point counts and discriminant dependent model bounds.
-/

module
public import P.Consequences.C.CurvePointCountingCorollaries

@[expose] public section

noncomputable section
namespace ArithmeticCore.HankelDeterminantsAndCurves.PlaneModels
open NumberField Module Polynomial IntermediateField StatementData ArithmeticResults.Curves2

def PlaneModelPointAndGenusBounds : Prop := ∀ n, ∃ c : ℕ, ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (G : k[X][X])
  (t y : K), importedIsModel G t y → DegreeLe2 G n →
    (points2 k K).encard ≤ c * ((Prod.fst '' {p : k × k | G.evalEval p.1 p.2 = 0}).encard + 1) ∧
      (G.IsPrimitive → {p : k × k | G.evalEval p.1 p.2 = 0}.encard ≤ (points2 k K).encard + c) ∧ genus2 k K ≤ c

def HasPlaneModelOfBoundedDegree (n : ℕ → ℕ) : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K], IsCurveFunctionField k K →
  2 ≤ genus2 k K → ∃ (G : k[X][X]) (t y : K), importedIsModel G t y ∧ DegreeLe2 G (n (genus2 k K))

def LargeHeightFirstCoordinateBound (𝒟 : Set ℕ) (err : ℝ → ℝ → ℝ) : Prop := ∀ n, ∃ (N : ℕ) (C₁ : ℝ), ∀ d ∈ 𝒟, ∃ C : ℝ,
  ∀ (F₀ F K : Type) [Field F₀] [NumberField F₀] [Field F] [Algebra F₀ F] [Field K] [Algebra F K] (G : F₀[X][X])
    (t y : K), finrank ℚ F₀ = d → IsCurveFunctionField F K → 2 ≤ genus2 F K → importedIsModel (G.map (mapRingHom (algebraMap F₀ F))) t y →
    DegreeLe2 G n → (Prod.fst '' {p : F₀ × F₀ | G.evalEval p.1 p.2 = 0 ∧
      C₁ * (1 + height2 G + max 0 (err C (Real.log |(discr F₀ : ℝ)|))) < ht p.1 + ht p.2}).encard ≤ N

def ModelAndPointHeightReduction (n : ℕ → ℕ) (𝒟 : Set ℕ) (err : ℝ → ℝ → ℝ) : Prop := ∀ g, 2 ≤ g → ∃ C₁ : ℝ, ∀ η > (0 : ℝ), ∃ N : ℕ,
  ∀ d ∈ 𝒟, ∃ C : ℝ, ∀ (F₀ F K : Type) [Field F₀] [NumberField F₀] [Field F] [Algebra F₀ F] [Field K] [Algebra F K]
    (G : F₀[X][X]) (t y : K) (T : Set (F₀ × F₀)) (H : ℝ), finrank ℚ F₀ = d → IsCurveFunctionField F K → genus2 F K = g →
    importedIsModel (G.map (mapRingHom (algebraMap F₀ F))) t y → DegreeLe2 G (n g) → height2 G ≤ H →
    (∀ p ∈ T, G.evalEval p.1 p.2 = 0 ∧ ht p.1 + ht p.2 ≤ H) → N < (Prod.fst '' T).encard →
      (∃ (G' : F₀[X][X]) (t' y' : K), importedIsModel (G'.map (mapRingHom (algebraMap F₀ F))) t' y' ∧ DegreeLe2 G' (n g) ∧
        height2 G' ≤ η * (H + max 0 (err C (Real.log |(discr F₀ : ℝ)|))) + C) ∧
      ∃ p ∈ T, ht p.1 + ht p.2 ≤ C₁ * height2 G + η * (H + max 0 (err C (Real.log |(discr F₀ : ℝ)|))) + C

def NumberFieldHeightFacts : Prop :=
  (∀ d, ∃ c : ℝ, ∀ (F : Type) [Field F] [NumberField F] (T : Set F) (H : ℝ), finrank ℚ F ≤ d → adjoin ℚ T = ⊤ →
    0 ≤ H → (∀ x ∈ T, ht x ≤ H) → Real.log |(discr F : ℝ)| ≤ c * (1 + H)) ∧
  (∀ (d : ℕ) (H : ℝ), ∃ B : ℕ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ d →
    {x : F | ht x ≤ H}.encard ≤ B) ∧
  ∀ (F₀ F : Type) [Field F₀] [NumberField F₀] [Field F] [NumberField F] (f : F₀ →+* F) (x : F₀), ht (f x) = ht x

def ScaleBoundsOfMonotoneErrorInput : Prop := ∀ 𝒟 err, (∀ L, 0 ≤ L → Monotone fun C => err C L) → ArithmeticCore.V.LogJacobianHeightBound3 𝒟 err → LargeHeightFirstCoordinateBound 𝒟 err

def HeightReductionOfMonotoneErrorInput (n : ℕ → ℕ) : Prop :=
  ∀ 𝒟 err, (∀ L, 0 ≤ L → Monotone fun C => err C L) → ArithmeticCore.V.LogJacobianHeightBound3 𝒟 err → ModelAndPointHeightReduction n 𝒟 err

def UniformPlaceCountBoundReduction : Prop := PlaneModelPointAndGenusBounds → NumberFieldHeightFacts → ∀ n, HasPlaneModelOfBoundedDegree n →
  (∀ d, LargeHeightFirstCoordinateBound {d} fun C L => C * (1 + L)) → (∀ d, ModelAndPointHeightReduction n {d} fun C L => C * (1 + L)) → UniformPlaceCountBound

def SmallHeightModelReduction2 : Prop := PlaneModelPointAndGenusBounds → ∀ n, HasPlaneModelOfBoundedDegree n →
  (LargeHeightFirstCoordinateBound Set.univ fun C L => C * (1 + L)) → (ModelAndPointHeightReduction n Set.univ fun C L => C * (1 + L)) → SmallHeightModelExists

def LargeCurvesFinitenessReduction : Prop := NumberFieldHeightFacts → SmallHeightModelExists → LargeCurvesFinitelyMany

def DegreeUniformPlaceBoundReduction : Prop := PlaneModelPointAndGenusBounds → NumberFieldHeightFacts → ∀ n, HasPlaneModelOfBoundedDegree n →
  (∀ d, LargeHeightFirstCoordinateBound {d} fun C L => L + C) → (∀ d, ModelAndPointHeightReduction n {d} fun C L => L + C) → DegreeUniformPlaceBound

def PlaneCorollaryOfDegreePointBound : Prop := PlaneModelPointAndGenusBounds → DegreeUniformPlaceBound → PlaneModelZeroCountBound

end ArithmeticCore.HankelDeterminantsAndCurves.PlaneModels
