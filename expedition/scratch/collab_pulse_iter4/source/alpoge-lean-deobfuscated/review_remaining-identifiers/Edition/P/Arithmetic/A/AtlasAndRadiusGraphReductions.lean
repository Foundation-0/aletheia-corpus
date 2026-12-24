/- Reading edition
Defines chart conditions and finite labeled graphs of valuation directions, then derives
ordinary atlas reductions from stronger reductions supplying additional chart data.
-/

import P.Arithmetic.C.CubicTransferAndDiagonalCurveReductions

noncomputable section
namespace ArithmeticCore.PadicCubicGrowth
open ArithmeticCore.ValuationComplexes

section
variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
  {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} (A : SquareStepRayCover l D)
local notation "K" => PadicAlgCl p
local notation "ι" => algebraMap (PadicAlgCl p) F

def SquareStepRayCover.HasAdmissibleFactorizations : Prop := ∀ i, ∃ η Φ, IsIntegralAnnulusPresentation (A.z i) (A.c i) η Φ ∧ (A.H i).toHypotheses2.IsAdapted3 η ∧ HasCoprimeRationalUnitFactorization (A.z i) (A.c i) η
def SquareStepRayCover.IsOddRayValuation (s : A.I × K) (w : Valuation F Γ) : Prop := (InOpenDiscOrAnnulus (A.c s.1) s.2 ∨ s.2 = 0) ∧
  Odd (secondaryOrder (w (A.z s.1 - ι s.2))) ∧
  ∀ g h, (∀ ρ, AdmissibleRadius (A.c s.1) s.2 ρ → (A.H s.1).v s.2 ρ g ≤ (A.H s.1).v s.2 ρ h) → w g ≤ w h
def SquareStepRayCover.drop (s : A.I × K) (w : Valuation F Γ) : ℤ := secondaryOrder (w (A.z s.1 - ι s.2)) - secondaryOrder (w (D (A.z s.1)))
def SquareStepRayCover.HasOrderControlAwayFromBase (base : Set F) (s : A.I × K) (w : Valuation F Γ) : Prop := ∃ P : Set K,
  (∀ b ∈ P, InOpenDiscOrAnnulus (A.c s.1) b ∧ ∀ g ∈ base, secondaryOrder ((A.H s.1).u b g) = 0) ∧
  ∀ g, (∀ b ∈ P, (A.H s.1).u b g ≤ 1) → 0 ≤ secondaryOrder (w g)
def SquareStepRayCover.agreesWithPlaceOn (T : Set F) (s : A.I × K) (w : Valuation F Γ) : Prop := InOpenDiscOrAnnulus (A.c s.1) s.2 ∧ ∀ g ∈ T,
  secondaryOrder (w g) = secondaryOrder ((A.H s.1).u s.2 g) ∧ (w g ≤ 1 → (A.H s.1).u s.2 g ≤ 1) ∧
  ∀ t : K, t ≠ 0 → (A.H s.1).u s.2 (g - ι t) < 1 → w g = w (ι t)

structure RootedSquareComplex (base : Set F) (T : A.I × K → Set F) where
  V : Type
  finite : Finite V
  root : V
  S : V → DirectionalValuationSystem p K F D
  src : (Σ x, (S x).Dir) → A.I × K
  edgeCompat : ∀ e, A.IsOddRayValuation (src e) ((S e.1).w e.2) ∧ (S e.1).δ e.2 = (A.H (src e).1).δ (src e).2 ∧
    A.drop (src e) ((S e.1).w e.2) ≤ 1
  Edge : (Σ x, (S x).Dir) → (Σ x, (S x).Dir) → Prop
  symm : ∀ e e', Edge e e' → Edge e' e
  kinds : ∀ e, (∃ e', Edge e e') ∨ A.HasOrderControlAwayFromBase base (src e) ((S e.1).w e.2) ∨
    A.agreesWithPlaceOn (T (src e)) (src e) ((S e.1).w e.2)
  edge : ∀ e e', Edge e e' → src e = src e' ∧ ∃ len : ℝ, 0 < len ∧
    ∀ g ∈ T (src e), secondaryOrder ((S e'.1).w e'.2 g) = -secondaryOrder ((S e.1).w e.2 g) ∧
      size2 ((S e'.1).w e'.2 g) = size2 ((S e.1).w e.2 g) - len * secondaryOrder ((S e.1).w e.2 g) ∧
      ((S e.1).w e.2 g ≤ 1 ↔ (S e'.1).w e'.2 g ≤ 1)
  conn : ∀ x, Relation.ReflTransGen (fun y z => ∃ d d', Edge ⟨y, d⟩ ⟨z, d'⟩) root x
  core : V → Prop
  up : ∀ x, (S x).Dir
  permutePairing : ∀ x, Bool → (S x).Dir
  height : V → ℕ
  side : ∀ e e', Edge e e' → (¬ core e'.1 ∧ e'.2 = up e'.1 ∧ height e'.1 < height e.1) ∨
    (¬ core e.1 ∧ e.2 = up e.1) ∨ (core e.1 ∧ core e'.1 ∧ IsLogDerivativeCompatible (S e.1) e.2 ∧
      A.drop (src e) ((S e.1).w e.2) ≤ 0 ∧ ∃ b, e.2 = permutePairing e.1 b)
  covers5 : ∀ x, ¬ core x → A.drop (src ⟨x, up x⟩) ((S x).w (up x)) ≤ 0
  full : ∀ g ∈ base, ∀ h ∈ base, D (g / h) ≠ 0 → ∃ x d, (S x).w d g < (S x).w d h
  marks : ∀ i a, InOpenDiscOrAnnulus (A.c i) a → (∃ g ∈ base, secondaryOrder ((A.H i).u a g) ≠ 0) →
    ∃ e, src e = (i, a) ∧ A.agreesWithPlaceOn (T (i, a)) (i, a) ((S e.1).w e.2)
end

def LabeledRadiusGraphExistence : Prop := Over fun _ _ _ _ _ D => ∀ l (A : SquareStepRayCover l D), RegularDerivationWithConstantKernel D → ∀ base T, base.Finite →
  (∀ s, (T s).Finite) → Nonempty (RootedSquareComplex A base T)
def UnitDiscriminantAtlasWithChartData : Prop := Over fun p _ _ _ _ D => ∀ l α x y, isApproxLog p l → NormalizedWeierstrassModel D α x y → ‖α‖ ≤ 1 →
  ‖α ^ 3 - 27‖ = 1 → ∃ A : SquareStepRayCover l D, A.HasAdmissibleFactorizations
def LargeParameterAtlasWithChartData : Prop := Over fun p _ _ _ _ D => ∀ l α x y, isApproxLog p l → NormalizedWeierstrassModel D α x y → 1 < ‖α‖ →
  ∃ A : SquareStepRayCover l D, A.HasAdmissibleFactorizations
def UnitDiscriminantChartDataReduction : Prop := AdaptedTransformationExistence → GaussianGermValuationExistence → GaussApproximationComparison → DerivationFlowFromSmoothCubic → UnitDiscriminantAtlasWithChartData
def LargeParameterChartDataReduction : Prop := AdaptedTransformationExistence → GaussianGermValuationExistence → GaussApproximationComparison → DerivationFlowFromSmoothCubic → LargeParameterAtlasWithChartData
def LabeledRadiusGraphReduction : Prop := LabeledRadiusGraphExistence → CoreExistenceOfFlowAndAtlas

theorem unit_atlas_reduction_of_chart_data (h : UnitDiscriminantChartDataReduction) : UnitDiscriminantAtlasReduction := fun h1 h2 h3 h4 p _ F _ _ D l α x y a b c d =>
  (h h1 h2 h3 h4 p F D l α x y a b c d).nonempty

theorem large_atlas_reduction_of_chart_data (h : LargeParameterChartDataReduction) : LargeParameterAtlasReduction := fun h1 h2 h3 h4 p _ F _ _ D l α x y a b c =>
  (h h1 h2 h3 h4 p F D l α x y a b c).nonempty

end ArithmeticCore.PadicCubicGrowth
