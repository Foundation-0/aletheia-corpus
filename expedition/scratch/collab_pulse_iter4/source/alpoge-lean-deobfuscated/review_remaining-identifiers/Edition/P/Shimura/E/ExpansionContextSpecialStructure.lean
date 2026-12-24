/- Reading edition
Defines points, special loci, complexity and orbit translates for an expansion context and
states axioms on special subvarieties, local parametrizations, finiteness, product models
and counting, with implications between them.
-/

import P.Shimura.H.HeightBoundsAndSpecialLociStatements
import P.Shimura.S.SpecialPointSystemAxioms

set_option autoImplicit false
noncomputable section
namespace MixedShimura3
open Matrix Complex PureShimura2 Filter Topology Metric MvPolynomial MixedDatum
open Siegel2 (CoordinateFamily NonzeroScalarProportional HasTranscendenceDegreeAtMost partitionEntropy)
open Siegel2.F (coordForm formsOver AlgNumbers)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace MixedDatum
variable {g r : ℕ} {B : MixedDatum g}
def modularAction (γ : Siegel2.SubFamily (g + r)) (δ : IntGL B.D.n) (x : B.P r) : B.P r := (Siegel2.act2 γ.1 x.1, act2 δ x.2)
def lexKey (x : B.P r) : MixedShimura2.EuclideanPlane (g + r) ⊕ Fin B.D.n → ℂ := Sum.elim (MixedShimura2.pairEntry x.1) (B.D.co B.D.y₀ x.2)
def tangent4 (W : Set (B.P r)) (x : B.P r) : Submodule ℂ (MixedShimura2.EuclideanPlane (g + r) ⊕ Fin B.D.n → ℂ) := Submodule.span ℂ
  {Δ | ∃ β : ℂ → B.P r, β 0 = x ∧ (∀ᶠ t in 𝓝 0, β t ∈ W) ∧ HasDerivAt (fun t => lexKey (β t)) Δ 0}
def IntegralChangeOfBasis (P : IntGL B.E.n) (a : B.D.NilpotentConeData) (c : ℝ) (x : B.P r) : Prop := MixedShimura2.IsReducedMixedPoint c x.1 ∧ x.2 ∈ a.set ∧ B.E.IntegralChangeOfBasis P c (B.flipFirstBlock x)
def up (B : MixedDatum g) {E' : Datum2} {e' : Fin B.IsDirectSumDecomposition.n ⊕ Fin B.E.n ≃ Fin E'.n} (h : LinearGroup.IsProductDatum e') : MixedDatum g := ⟨B.E, B.IsDirectSumDecomposition, E', B.ρ, B.π, e', B.sum_single_mul_eq, h⟩
def BoxRow (l : B.L r) (ambientLie : Siegel2.Lie (g + r)) (t : Vec2 B.E.n ℤ) (x : B.P r) (x' : CoordinateFamily (g + r) × Vec2 B.E.n ℝ) : Prop :=
  TorsionMatrixCompatibility l x ∧ x'.1 ∈ MixedShimura2.lieLocus l.1 x.1 ∧ MixedShimura2.IsAdmissibleExtension ambientLie x'.1 ∧ x'.2 ∈ B.E.subspaceSlice l.2 (B.flipFirstBlock x) ∧ LinearGroup.RationalSlTwoFrame B.E l.2 t x'.2
end MixedDatum
def ForAllBoundedTuples (Q : ∀ (g _r : ℕ), MixedDatum g → Prop) : Prop := ∀ g r B, Q g r B

def ExpansionContextExists : Prop := ∀ g (D : Datum2), ∃ B : MixedDatum g, B.D = D
def FormCharacterization : Prop := LinearGroup.ForAllPeriodSetups fun g D ρ π => (∀ U, D.Sub U → ∃ 𝔥 : Siegel2.Lie g, Siegel2.IsSymplecticLieSubalgebra 𝔥 ∧ U = 𝔥.toSubmodule.comap ρ) ∧
  ∀ τ ∈ Siegel2.siegelProof g, D.partner (π τ) = (Siegel2.partner τ).toSubmodule.comap ρ ∧ ∀ 𝔥 : Siegel2.Lie g, Siegel2.IsSymplecticLieSubalgebra 𝔥 →
    (Siegel2.TorsionMatrixCompatibility 𝔥 τ ↔ D.TorsionMatrixCompatibility (𝔥.toSubmodule.comap ρ) (π τ)) ∧ π '' Siegel2.lieLocus 𝔥 τ = D.subspaceSlice (𝔥.toSubmodule.comap ρ) (π τ) ∧
      Siegel2.hFinMod 𝔥 τ = D.hFinMod (𝔥.toSubmodule.comap ρ) (π τ)
def frameTransportUnderBasisChange : Prop := ForAllBoundedTuples fun g r B => (∀ γ, MixedShimura2.FixesLowVectors γ → ∀ δ ∈ B.D.level2 3, ∃ η, PureShimura2.IsAut2 B.E.L B.E.y₀ η ∧
    (Siegel2.CongruentMod 3 (MixedShimura2.castBlock γ.1) 1 ∨ Siegel2.CongruentMod 3 (MixedShimura2.castBlock γ.1) (-1) → η ∈ B.E.level2 3) ∧
    (∀ x ∈ B.X r, modularAction γ δ x ∈ B.X r ∧ B.flipFirstBlock (modularAction γ δ x) = act2 η (B.flipFirstBlock x)) ∧ ∀ l : B.L r, ∃ l' : B.L r, Siegel2.HasBoundedDuplicationModel (Siegel2.intToRat γ.1) l.1 l'.1 ∧
      l'.2 = l.2.map (castMap2 η).mulVecLin ∧ (∀ N, SizeAtMost2 l N → SizeAtMost2 l' N) ∧ ∀ x, TorsionMatrixCompatibility l x → TorsionMatrixCompatibility l' (modularAction γ δ x) ∧
        (IsAdmissibleExtension l x → IsAdmissibleExtension l' (modularAction γ δ x)) ∧ modularAction γ δ '' pairedLocus l x = pairedLocus l' (modularAction γ δ x) ∧ hFinMod l' (modularAction γ δ x) = hFinMod l x ∧
        ∀ 𝔲, l = specialHull 𝔲 x → l' = specialHull 𝔲 (modularAction γ δ x)) ∧
  ∀ η ∈ B.E.level2 3, ∃ γ : Siegel2.SubFamily (g + r), MixedShimura2.FixesLowVectors γ ∧ ∃ δ ∈ B.D.level2 3, ∀ x ∈ B.X r, B.flipFirstBlock (modularAction γ δ x) = act2 η (B.flipFirstBlock x)
def FundamentalSetCover : Prop := ForAllBoundedTuples fun _ r B => ∃ (c : ℝ) (F : Set (IntGL B.E.n × B.D.NilpotentConeData)), 0 < c ∧ F.Finite ∧
  ∀ x ∈ B.X r, ∃ γ, MixedShimura2.FixesLowVectors γ ∧ ∃ δ ∈ B.D.level2 3, ∃ p ∈ F, IntegralChangeOfBasis p.1 p.2 c (modularAction γ δ x)
def ClosedPullbackFromCombinedDomain : Prop := ForAllProductCoordinates fun _ r _ _ B _ _ θ => ∀ W, LinearGroup.approxClosure B.E 3 W → Siegel2.F.Closed2 (B.X r) (coordForm θ) {x ∈ B.X r | B.flipFirstBlock x ∈ W}
def SchemeConjugationCompatibility (S : Scheme2) : Prop := ForAllSchemeCoordinates S fun _ r _ _ B _ _ θ => ∃ ζ : ℂ, IsAlgebraic ℚ ζ ∧ ∀ σ : ℂ ≃+* ℂ, σ ζ = ζ → ∀ x ∈ B.X r,
  (∃ x', Siegel2.F.GaloisRelated (B.X r) θ σ x x') ∧ ∀ x', Siegel2.F.GaloisRelated (B.X r) θ σ x x' → ∃ u, (S.C B.E).GaloisCompatibleData σ (B.flipFirstBlock x) (B.flipFirstBlock x') u

def SpecialSubvarietyAxioms : Prop := ForAllBoundedTuples fun g r B => (∀ 𝔲, MixedShimura2.Special2.depth4 𝔲 → ∀ x ∈ B.X r, IsAdmissibleExtension (specialHull 𝔲 x) x ∧ TorsionMatrixCompatibility (MixedShimura2.modular_uniform_below_budget g 𝔲, ⊥) x ∧
    hFinMod (MixedShimura2.modular_uniform_below_budget g 𝔲, ⊥) x = Module.finrank ℚ 𝔲 ∧ hFinMod (specialHull 𝔲 x) x + Siegel2.sd (MixedShimura2.tau2 x.1) = MixedShimura2.hFinMod (MixedShimura2.specialHull 𝔲 x.1) x.1 + B.E.sd (B.flipFirstBlock x)) ∧
  ∀ (l : B.L r) x, (IsAdmissibleExtension l x → TorsionMatrixCompatibility l x ∧ ∀ z, z ∈ pairedLocus l x ↔ IsAdmissibleExtension l z) ∧ (TorsionMatrixCompatibility l x → x ∈ pairedLocus l x ∧ pairedLocus l x ⊆ B.X r ∧
    (∀ z ∈ pairedLocus l x, TorsionMatrixCompatibility l z ∧ pairedLocus l z = pairedLocus l x ∧ hFinMod l z = hFinMod l x ∧ ∀ 𝔲, MixedShimura2.modular_uniform_below_budget g 𝔲 ≤ l.1 →
      hFinMod (specialHull 𝔲 z) z + hFinMod (l ⊓ specialHull 𝔲 x) x ≤ hFinMod (specialHull 𝔲 x) x + hFinMod l x) ∧
    ∀ k, TorsionMatrixCompatibility k x → TorsionMatrixCompatibility (l ⊓ k) x ∧ pairedLocus (l ⊓ k) x = pairedLocus l x ∩ pairedLocus k x ∧ hFinMod (l ⊓ k) x ≤ hFinMod l x ∧
      (pairedLocus l x ⊆ pairedLocus k x ↔ hFinMod l x ≤ hFinMod (l ⊓ k) x))
def SpecialLocalParametrization : Prop := ForAllBoundedTuples fun g r B => ∀ (l : B.L r) x, TorsionMatrixCompatibility l x → (∃ (Ω : Set (Fin (hFinMod l x) → ℂ)) (Φ : (Fin (hFinMod l x) → ℂ) → B.P r),
    IsOpen Ω ∧ Convex ℝ Ω ∧ 0 ∈ Ω ∧ Φ 0 = x ∧ Φ '' Ω = pairedLocus l x ∧ AnalyticOnNhd ℂ (fun w => lexKey (Φ w)) Ω ∧
    (∀ w ∈ Ω, Function.Injective (fderiv ℂ (fun w => lexKey (Φ w)) w)) ∧
    ∃ (Ξ : Fin (hFinMod l x) → CoordinateFamily (g + r)) (b : Fin (hFinMod l x) → Vec2 B.D.n ℂ), ∀ w, ∀ z ∈ B.X r, (w ∈ Ω ∧ Φ w = z) ↔
      (∃ k : CoordinateFamily (g + r), k.det ≠ 0 ∧ Siegel2.periodGraphInclusion z.1 * k = MixedShimura2.periodBasisMatrix x.1 * fromRows 1 (∑ i, w i • Ξ i)) ∧ B.D.co x.2 z.2 = ∑ i, w i • b i) ∧
  Module.finrank ℂ (tangent4 (pairedLocus l x) x) = hFinMod l x ∧ (∀ k, TorsionMatrixCompatibility k x → tangent4 (pairedLocus (l ⊓ k) x) x = tangent4 (pairedLocus l x) x ⊓ tangent4 (pairedLocus k x) x) ∧
  ∃ 𝒬 : Set (MvPolynomial (MixedShimura2.EuclideanPlane (g + r) ⊕ Fin B.D.n) ℂ), (∀ P ∈ 𝒬, ∀ z ∈ pairedLocus l x, eval (lexKey z) P = 0) ∧
    ∀ Δ, (∀ P ∈ 𝒬, deriv (fun t : ℂ => eval (lexKey x + t • Δ) P) 0 = 0) → Δ ∈ tangent4 (pairedLocus l x) x
def AnalyticCountableUnionCriterion : Prop := ForAllBoundedTuples fun _ r B => ∀ (κ : Type) [Fintype κ] (Ω : Set (κ → ℂ)) (β : (κ → ℂ) → B.P r) (𝒳 : Set (Set (B.P r))),
  IsOpen Ω → IsConnected Ω → AnalyticOnNhd ℂ (fun w => lexKey (β w)) Ω → β '' Ω ⊆ B.X r → 𝒳.Countable →
  (∀ Z ∈ 𝒳, ∃ l x, TorsionMatrixCompatibility l x ∧ Z = pairedLocus l x) → (∃ w ∈ Ω, ∀ᶠ w' in 𝓝 w, β w' ∈ ⋃₀ 𝒳) → ∃ Z ∈ 𝒳, β '' Ω ⊆ Z
def BoundedComplexityFiniteness : Prop := ForAllBoundedTuples fun g r B => (∀ (l : B.L r) x, TorsionMatrixCompatibility l x → ∃ N, SizeAtMost2 l N) ∧ ∀ P a (c : ℝ) N, 0 < c → ∃ 𝒩 : Set (B.L r),
  𝒩.Finite ∧ ∀ l x, IntegralChangeOfBasis P a c x → SizeAtMost2 l N → (IsAdmissibleExtension l x → l ∈ 𝒩) ∧ (TorsionMatrixCompatibility l x → ∃ l' ∈ 𝒩, l'.1 ≤ l.1 ∧ l'.2 = l.2 ∧ TorsionMatrixCompatibility l' x ∧
    MixedShimura2.lieLocus l'.1 x.1 = MixedShimura2.lieLocus l.1 x.1 ∧ ∀ 𝔲, MixedShimura2.modular_uniform_below_budget g 𝔲 ≤ l.1 → MixedShimura2.modular_uniform_below_budget g 𝔲 ≤ l'.1)
def LiftDimensionFormula : Prop := ForAllBoundedTuples fun g r B => ∀ (E' : Datum2) e' (h : LinearGroup.IsProductDatum (E := E') e') (l : B.L r) 𝔮 ambientLie 𝔲 uPrime2 t (x : B.P r) (x' : (B.up h).P r),
  MixedShimura2.AdmissibleLieDecomposition 𝔮 l.1 ambientLie uPrime2 → MixedShimura2.modular_uniform_below_budget g 𝔲 ≤ l.1 → MixedShimura2.IsAdmissibleExtension 𝔮 x.1 → BoxRow l ambientLie t x x' →
    hFinMod (specialHull uPrime2 x') x' + hFinMod (l ⊓ specialHull 𝔲 x) x = hFinMod (specialHull 𝔲 x) x + Module.finrank ℚ uPrime2 ∧
    B.E.sd x'.2 + B.E.hFinMod (l.2 ⊓ B.E.partner (B.flipFirstBlock x)) (B.flipFirstBlock x) = B.E.sd (B.flipFirstBlock x) ∧ ∀ x'', BoxRow l ambientLie t x x'' → x''.2 = x'.2
def ProjectionDimensionBound : Prop := ForAllBoundedTuples fun _ r B => ∀ (l : B.L r) x (k : RationalSubspace B.D.n), TorsionMatrixCompatibility l x → (∀ a, a ∈ k ↔ LinearGroup.prob B.e 0 a ∈ l.2) →
  B.D.TorsionMatrixCompatibility k x.2 ∧ hFinMod l x ≤ MixedShimura2.hFinMod l.1 x.1 + B.D.hFinMod k x.2

def CurveCriterionForLift : Prop := ForAllProductCoordinates fun g r M 𝔲 B _ _ θ => ∀ V (Z : MixedShimura2.coefficientSpace g r M 𝔲) (x : ℂ → B.P r), Siegel2.F.Closed2 (B.X r) (coordForm θ) V → LocalModelGrowth x →
  (x 0).1 ∈ Z.CoordPolynomial → (∀ t ∈ ball (0 : ℂ) 1, x t ∈ V ∧ (x t).1 ∈ Z.Z) →
  (∀ l, TorsionMatrixCompatibility l (x 0) → (∀ t ∈ ball (0 : ℂ) 1, x t ∈ pairedLocus l (x 0)) → HasTranscendenceDegreeAtMost (1 + hFinMod (l ⊓ specialHull 𝔲 (x 0)) (x 0)) fun t => lexKey (x t)) →
    Siegel2.F.IsOptimalAt (B.X r) θ (toFamily2 M 𝔲) V (x 0)
def FiberConditionOfNoLift : Prop := ForAllProductCoordinates fun _ r M 𝔲 B _ _ θ => ∀ V, Siegel2.F.Closed2 (B.X r) (coordForm θ) V → ∀ p ∈ V,
  ¬ Siegel2.F.IsOptimalAt (B.X r) θ (toFamily2 M 𝔲) V p → MixedShimura2.Special2.analyticCurvesStayInSpecial 𝔲 {T | (T, p.2) ∈ V} p.1
def CountingGivesAnalyticCurve : Prop := ForAllBoundedTuples fun g r B => ∀ (M δ : ℕ) (κ β : Type) [Fintype κ] [Fintype β] (θ : Vec2 B.D.n ℝ → κ → ℂ) 𝒯 P a (c ε : ℝ),
  0 < M → 3 ∣ M → B.D.Base M θ 𝒯 → 0 < c → 0 < ε → ∃ C : ℝ, ∀ (N : ℕ) (F : Finset (B.P r)) (l : B.P r → B.L r)
    (f : β → MvPolynomial (MixedShimura2.PreservesUpper g r M × κ) ℂ), 1 ≤ N → (∀ k, ∃ e ≤ δ, (f k).IsHomogeneous e) →
    (∀ p ∈ F, IntegralChangeOfBasis P a c p ∧ IsAdmissibleExtension (l p) p ∧ SizeAtMost2 (l p) N ∧ ∀ k, eval (stateAt (MixedShimura2.co M) θ p) (f k) = 0) → C * (N : ℝ) ^ ε < F.card →
    ∃ p ∈ F, ∃ p' ∈ F, p ∈ pairedLocus (l p') p' ∧ ∃ x : ℂ → B.P r, LocalModelGrowth x ∧ x 0 = p ∧
      (∀ t ∈ ball (0 : ℂ) 1, ∀ k, eval (stateAt (MixedShimura2.co M) θ (x t)) (f k) = 0) ∧
      ∀ k, TorsionMatrixCompatibility k p → (∀ t ∈ ball (0 : ℂ) 1, x t ∈ pairedLocus k p) → HasTranscendenceDegreeAtMost (1 + hFinMod (k ⊓ l p') p) fun t => lexKey (x t)

def ForAllBaseCoordinates (Q : ∀ (g r M : ℕ) (𝔲 : MixedShimura2.Sub r) (_ : MixedShimura2.AsympMonotone g r M 𝔲) (B : MixedDatum g) (κ : Type) [Fintype κ], (Vec2 B.D.n ℝ → κ → ℂ) → Prop) : Prop :=
  MixedShimura2.consistentBlockSum fun g r M 𝔲 𝒟 => 3 ∣ M → ∀ (B : MixedDatum g) (κ : Type) [Fintype κ] (θ : Vec2 B.D.n ℝ → κ → ℂ) 𝒯, B.D.Base M θ 𝒯 → Q g r M 𝔲 𝒟 B κ θ
def ProductModelCriterion : Prop := ∀ (A A' κ κ' : Type) [Fintype κ] [Fintype κ'] (X : Set A) (X' : Set A') (θ : A → κ → ℂ) (θ' : A' → κ' → ℂ) 𝒯 blockFamily2,
  Siegel2.F.ImportedModel X θ 𝒯 → Siegel2.F.ImportedModel X' θ' blockFamily2 → (∃ prodFamily, Siegel2.F.ImportedModel (X ×ˢ X') (fun x (i : κ × κ') => θ x.1 i.1 * θ' x.2 i.2) prodFamily) ∧
    ∀ (K : Subfield ℂ) (W : Set (A × A')), W ⊆ X ×ˢ X' → (Siegel2.F.Closed2 (X ×ˢ X') (formsOver (fun x (i : κ × κ') => θ x.1 i.1 * θ' x.2 i.2) K) W ↔
      ∃ 𝓡 : Set (MvPolynomial (κ ⊕ κ') ℂ), (∀ f ∈ 𝓡, MixedShimura2.Over K f) ∧ ∀ p ∈ X, ∀ p' ∈ X', ∀ a b : ℂ, a ≠ 0 → b ≠ 0 →
        ((∀ f ∈ 𝓡, eval (Sum.elim (a • θ p) (b • θ' p')) f = 0) ↔ (p, p') ∈ W))
def CoordinateComparisonAndActionGraphs : Prop := ForAllBaseCoordinates fun g r M 𝔲 𝒟 B _ _ θ => (∃ 𝒯, Siegel2.F.ImportedModel (B.X r) (stateAt (MixedShimura2.co M) θ) 𝒯) ∧
  (∀ K : Subfield ℂ, (∀ W, Siegel2.F.Closed2 (B.X r) (formsOver (stateAt 𝒟.θ θ) K) W ↔
      Siegel2.F.Closed2 (B.X r) (formsOver (stateAt (MixedShimura2.co M) θ) K) W ∧ ∀ x ∈ W, pairedLocus (MixedShimura2.modular_uniform_below_budget g 𝔲, ⊥) x ⊆ W) ∧
    ∀ x ∈ B.X r, MixedShimura2.growthRate K (stateAt 𝒟.θ θ x) ≤ MixedShimura2.growthRate K (stateAt (MixedShimura2.co M) θ x) ∧
      MixedShimura2.growthRate K (stateAt (MixedShimura2.co M) θ x) ≤ MixedShimura2.growthRate K (stateAt 𝒟.θ θ x) + Module.finrank ℚ 𝔲 ∧
      (pairedLocus (MixedShimura2.modular_uniform_below_budget g 𝔲, ⊥) x ⊆ Siegel2.F.pointClosureOver (B.X r) (stateAt (MixedShimura2.co M) θ) K x →
        MixedShimura2.growthRate K (stateAt (MixedShimura2.co M) θ x) = MixedShimura2.growthRate K (stateAt 𝒟.θ θ x) + Module.finrank ℚ 𝔲)) ∧
  ∀ γ, MixedShimura2.FixesLowVectors γ → ∀ δ ∈ B.D.level2 3, Siegel2.F.IsZeroLocusCorrespondence (B.X r) (coordForm (stateAt 𝒟.θ θ)) fun x z => x ∈ B.X r ∧ z = modularAction γ δ x
def LevelSaturatedSlicesClosed : Prop := ∀ g, Siegel2.EventuallyOnPositiveMultiples fun M => ∀ r (𝔩 : Siegel2.Lie (g + r)) T, MixedShimura2.TorsionMatrixCompatibility 𝔩 T →
  Siegel2.F.Closed2 (MixedShimura2.siegelBlockMatrices g r) (coordForm (MixedShimura2.co M)) (Siegel2.orbitSet (MixedShimura2.degree_closure_realization g r M) (MixedShimura2.lieLocus 𝔩 T))
def LocalFinitenessOfTranslates : Prop := ForAllBoundedTuples fun _ r B => ∀ M (l : B.L r) x, 0 < M → TorsionMatrixCompatibility l x → ∀ K ⊆ B.X r, IsCompact K →
  {Z | (∃ γ ∈ MixedShimura2.degree_closure_realization _ r M, ∃ δ ∈ B.D.level2 M, Z = modularAction γ δ '' pairedLocus l x) ∧ (Z ∩ K).Nonempty}.Finite ∧ IsClosed (pairedLocus l x ∩ K)
def CountableFieldSliceGrowthBound : Prop := ForAllBaseCoordinates fun _ r M _ _ B _ _ θ => ∀ (l : B.L r) x, TorsionMatrixCompatibility l x → ∃ K : Subfield ℂ, Countable K ∧
  ∀ z ∈ pairedLocus l x, MixedShimura2.growthRate K (stateAt (MixedShimura2.co M) θ z) ≤ hFinMod l x
def SliceDimensionReduction : Prop := frameTransportUnderBasisChange → SpecialSubvarietyAxioms → SpecialLocalParametrization → CoordinateComparisonAndActionGraphs → LocalFinitenessOfTranslates → CountableFieldSliceGrowthBound → SliceSubvarietyAndDimension
def SpecialPointDensity : Prop := ForAllBoundedTuples fun g r B => ∀ M c 𝒯, MixedShimura2.Good g M c 𝒯 → ∀ (l : B.L r) x, IsAdmissibleExtension l x →
  x ∈ closure {z ∈ pairedLocus l x | (∀ c₀ k, MixedShimura2.co M z.1 k / MixedShimura2.co M z.1 c₀ ∈ AlgNumbers) ∧ B.D.IsSpecialPoint z.2}
def SpecialThetaRatiosAlgebraic : Prop := ∀ (D : Datum2) (C : D.ThetaFamilyData) M y, 0 < M → 3 ∣ M → D.IsSpecialPoint y → ∀ i j, C.θ M y i / C.θ M y j ∈ AlgNumbers
def SchemeSpecializationReduction : Prop := GaloisTransportOfLieDomains → frameTransportUnderBasisChange → FundamentalSetCover → SpecialSubvarietyAxioms → SpecialLocalParametrization → AnalyticCountableUnionCriterion → BoundedComplexityFiniteness → ProductModelAndOrbitCriterion → CoordinateComparisonAndActionGraphs → SliceSubvarietyAndDimension → SpecialPointDensity → SpecialThetaRatiosAlgebraic → ∀ S, SchemeConjugationCompatibility S → SchemeSpecializationData S

def ExplicitAbc {g r : ℕ} (B B' : MixedDatum g) {E₂ : Datum2} (e₂ : Fin B.E.n ⊕ Fin B'.E.n ≃ Fin E₂.n) (𝔥 : Siegel2.Lie ((g + g) + (r + r))) (G : RationalSubspace E₂.n)
    (x : B.P r) (x' : B'.P r) : Prop := MixedShimura2.IsAdmissibleExtension 𝔥 (MixedShimura2.reindexedBlockDiagonal x.1 x'.1) ∧ E₂.IsAdmissibleExtension G (LinearGroup.prob e₂ (B.flipFirstBlock x) (B'.flipFirstBlock x'))
def ProductCompatibility4 : Prop := ∀ g r (B B' : MixedDatum g) (B₂ : MixedDatum (g + g)) e (E₂ : Datum2) e₂, LinearGroup.IsProductDatum (E := B₂.D) e → LinearGroup.IsProductDatum (E := E₂) e₂ →
  (∀ x ∈ B.X r, ∀ (k : B'.L r) x', TorsionMatrixCompatibility k x' → ∃ k₂ : B₂.L (r + r), let j := fun z : B'.P r => (MixedShimura2.reindexedBlockDiagonal x.1 z.1, LinearGroup.prob e x.2 z.2)
    TorsionMatrixCompatibility k₂ (j x') ∧ pairedLocus k₂ (j x') = j '' pairedLocus k x' ∧ hFinMod k₂ (j x') = hFinMod k x') ∧ ∃ c : ℕ,
  ∀ G : RationalSubspace E₂.n, ∃ U : RationalSubspace B₂.E.n, (∀ N y, E₂.TorsionMatrixCompatibility G y → E₂.PrimePowerOrbitLocalSpec G N → ∃ N' ≤ (N + 2) ^ c, B₂.E.PrimePowerOrbitLocalSpec U N') ∧
    ∀ 𝔥 (x : B.P r) (x' : B'.P r), IsAdmissibleExtension (B := B₂) (𝔥, U) (MixedShimura2.reindexedBlockDiagonal x.1 x'.1, LinearGroup.prob e x.2 x'.2) ↔ ExplicitAbc B B' e₂ 𝔥 G x x'
def ProductCorrespondenceClosedOverField : Prop := ∀ g, Siegel2.EventuallyOnPositiveMultiples fun M => 3 ∣ M → ∀ r 𝔲 otherSub (𝒟 : MixedShimura2.AsympMonotone g r M 𝔲) (otherMono : MixedShimura2.AsympMonotone g r M otherSub) (B B' : MixedDatum g) (E₂ : Datum2) e₂ 𝔥 G
  (κ κ' : Type) [Fintype κ] [Fintype κ'] (θ : Vec2 B.D.n ℝ → κ → ℂ) (θ' : Vec2 B'.D.n ℝ → κ' → ℂ) 𝒯 blockFamily2 (K : Subfield ℂ),
  LinearGroup.IsProductDatum (E := E₂) e₂ → B.D.Base M θ 𝒯 → B'.D.Base M θ' blockFamily2 → AlgNumbers ≤ K → (∀ y, B.D.IsSpecialPoint y → ∀ i j, θ y i / θ y j ∈ K) →
  (∀ y, B'.D.IsSpecialPoint y → ∀ i j, θ' y i / θ' y j ∈ K) → (∀ Y, MixedShimura2.IsAdmissibleExtension 𝔥 Y → ∃ T T', Y = MixedShimura2.reindexedBlockDiagonal T T' ∧
    ∀ Z ∈ MixedShimura2.lieLocus (MixedShimura2.modular_uniform_below_budget g 𝔲) T, ∀ Z' ∈ MixedShimura2.lieLocus (MixedShimura2.modular_uniform_below_budget g otherSub) T', MixedShimura2.IsAdmissibleExtension 𝔥 (MixedShimura2.reindexedBlockDiagonal Z Z')) →
  Siegel2.F.Closed2 (B.X r ×ˢ B'.X r) (formsOver (fun x (i : _ × _) => stateAt 𝒟.θ θ x.1 i.1 * stateAt otherMono.θ θ' x.2 i.2) K)
    {p ∈ B.X r ×ˢ B'.X r | ∃ z ∈ levelOrbit M {p.1}, ∃ z' ∈ levelOrbit M {p.2}, ExplicitAbc B B' e₂ 𝔥 G z z'}
def CountingAndFamilyBoundReduction : Prop := ExpansionContextExists → frameTransportUnderBasisChange → FundamentalSetCover → SpecialSubvarietyAxioms → AnalyticCountableUnionCriterion → ProductModelAndOrbitCriterion → CoordinateComparisonAndActionGraphs → SliceSubvarietyAndDimension → ProductCompatibility4 → CurveCriterionForLift → CountingGivesAnalyticCurve → CountingImpliesPositiveDimensionalLift ∧ ProductFamilyBoundCriterion

structure LayeredIndex (g M : ℕ) where
  r : ℕ
  𝔲 : MixedShimura2.Sub r
  𝒟 : MixedShimura2.AsympMonotone g r M 𝔲
  B : MixedDatum g
section
variable (S : Scheme2) {g M : ℕ} (a : LayeredIndex g M)
abbrev LayeredIndex.θ := stateAt a.𝒟.θ ((S.C a.B.D).θ M)
def LayeredIndex.IsSpecial (c : ℕ) (p : a.B.P a.r) : Prop := MixedShimura2.Special2.hasSmallSubSpecial a.𝔲 c p.1 ∨ H.Small2 a.B.D p.2 c
structure QuasiperiodicLift where
  𝒯 : Finset (Finset (Fin a.𝒟.n × Fin ((S.C a.B.D).r M)))
  ζ : ℂ
  model : Siegel2.F.ImportedModel (a.B.X a.r) (a.θ S) 𝒯
  spec : Siegel2.F.Spec (a.B.X a.r) (a.θ S) (SpecialSet2 M a.𝔲) (toFamily2 M a.𝔲) (KernelTestBounds M) ζ
  alg : IsAlgebraic ℚ ζ
  orbit : Siegel2.F.largeCountForcesFamily (a.B.X a.r) (a.θ S) (toFamily2 M a.𝔲) (KernelTestBounds M)
  arith : ∀ (K : Subfield ℂ) V, FiniteDimensional ℚ K → Siegel2.F.Closed2 (a.B.X a.r) (formsOver (a.θ S) K) V → ∃ c k : ℕ, ∀ d, ∀ p ∈ V,
    Siegel2.F.BoundedAlgebraicDegree K d (a.θ S p) → ¬ Siegel2.F.IsOptimalAt (a.B.X a.r) (a.θ S) (toFamily2 M a.𝔲) V p → KernelTestBounds M (toFamily2 M a.𝔲 p) (c * d ^ k) ∨
      ∃ (σ : ℂ ≃+* ℂ) (p' : _), (∀ t ∈ K, σ t = t) ∧ Siegel2.F.GaloisRelated (a.B.X a.r) (a.θ S) σ p p' ∧ a.IsSpecial c p'
variable {S a}
def QuasiperiodicLift.toFamily2 (f : QuasiperiodicLift S a) : SpecialPointSystem := ⟨_, _, _, _, _, _, _, _, _, a.IsSpecial, f.model, f.spec, f.alg, f.orbit, f.arith⟩
end
def ForAllSchemeFamilies (Q : ∀ (S : Scheme2) (g M : ℕ), (∀ a : LayeredIndex g M, QuasiperiodicLift S a) → LayeredIndex g M → Prop) : Prop :=
  ∀ (S : Scheme2) g, Siegel2.EventuallyOnPositiveMultiples fun M => 3 ∣ M → ∀ f a, Q S g M f a
def SliceCorrespondenceWithDimension : Prop := ForAllSchemeFamilies fun _ g M f a => ∀ (l : a.B.L a.r) x₀, TorsionMatrixCompatibility l x₀ → MixedShimura2.modular_uniform_below_budget g a.𝔲 ≤ l.1 →
  ∃ 𝔮 ambientLie uPrime2 hAsymp t, ∃ (E' : Datum2), ∃ e', ∃ h : LinearGroup.IsProductDatum (E := E') e', MixedShimura2.AdmissibleLieDecomposition 𝔮 l.1 ambientLie uPrime2 ∧
    (∀ x, TorsionMatrixCompatibility l x → MixedShimura2.IsAdmissibleExtension 𝔮 x.1 ∧ hFinMod l x = hFinMod l x₀ ∧ ∃ x', BoxRow l ambientLie t x x') ∧
    ∃ R : (f a).toFamily2.IsTranslationBound (f ⟨a.r, uPrime2, hAsymp, a.B.up h⟩).toFamily2, R.lam + Module.finrank ℚ a.𝔲 = hFinMod l x₀ ∧ ∀ p ∈ a.B.X a.r, ∀ p' ∈ (a.B.up h).X a.r,
      R.R p p' ↔ ∃ x ∈ levelOrbit M {p}, ∃ x' ∈ levelOrbit (B := a.B.up h) M {p'}, BoxRow l ambientLie t x x'
def LiftFamilyComparison : Prop := ForAllSchemeFamilies fun _ _ _ f a => boundedThetaComparisonData (fun a => (f a).toFamily2) a
def LiftFamilySpecial : Prop := ForAllSchemeFamilies fun _ _ _ f a => Special2 (fun a => (f a).toFamily2) a
def LiftFamilyArithmetic : Prop := ForAllSchemeFamilies fun _ _ _ f a => limitExtension (fun a => (f a).toFamily2) a
def FamilyCriterionAndCountableCover : Prop := ForAllProductCoordinates fun _ r M 𝔲 B _ _ θ => Siegel2.F.hasSpecialClosure (B.X r) (coordForm θ) (uniformAuxiliaryCoordinateData M 𝔲) ∧ ∀ W (𝒞 : Set (Set (B.P r))),
  Siegel2.F.Subvariety2 (B.X r) (coordForm θ) W → 𝒞.Countable → (∀ Z ∈ 𝒞, Siegel2.F.Closed2 (B.X r) (coordForm θ) Z) → W ⊆ ⋃₀ 𝒞 → ∃ Z ∈ 𝒞, W ⊆ Z
def ComparisonAssembly : Prop := frameTransportUnderBasisChange → SpecialSubvarietyAxioms → LiftDimensionFormula → SliceSubvarietyAndDimension → FamilyCriterionAndCountableCover → OptimalFiniteness2 → SliceCorrespondenceWithDimension → LiftFamilyComparison
def SpecialLiftAssembly : Prop := GaloisTransportOfLieDomains → frameTransportUnderBasisChange → FundamentalSetCover → SpecialSubvarietyAxioms → BoundedComplexityFiniteness → LiftDimensionFormula → SliceSubvarietyAndDimension → (∀ S, SchemeConjugationCompatibility S) → SliceCorrespondenceWithDimension → LiftFamilySpecial
def ArithmeticLiftAssembly : Prop := SpecialSubvarietyAxioms → ProductModelCriterion → CoordinateComparisonAndActionGraphs → SliceSubvarietyAndDimension → LiftFamilyArithmetic
def FinalLiftAssembly : Prop := uniformLevelBound → optFiniteOfCoreAndLift → LiftFamilyComparison → LiftFamilySpecial → LiftFamilyArithmetic → SpecialConclusionAssembly
end MixedShimura3
