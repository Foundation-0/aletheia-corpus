/- Reading edition
Formulates the analytic, arithmetic, counting and dimension descent hypotheses used to
derive explicit tower bounds for optimal subvarieties.
-/

import P.AdditionalResults.E.ExplicitOptimalSubvarietyBounds
import P.AdditionalResults.T.TowerZeroBoundsForFunctionExtensions
import P.Siegel.S.SiegelThetaLevelConstants
import P.Siegel.D.DyadicThetaDependenceHypotheses

set_option autoImplicit false
noncomputable section
namespace GrowthBounds
open Siegel2 Matrix Complex MvPolynomial
open Siegel2.AnalyticUniformization (Point3 archimedeanSum sym upperTriangularCoords thetaGradient)
open Siegel2.N (isSiegelReduced reduce2)
open Siegel2.ThetaAndLieBounds (ComplexSubfield Support2 HasIntegralHeightBound intStep)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

def ScaleAtLeast65536 (R : ℕ) : Prop := 65536 ≤ R
def E : ℕ → ℕ → ℕ
  | 0, R => R
  | k + 1, R => slotDegree (E k R) (E k R)

def hRelation3 (M : ℕ) (c : Fin g → LayeredIndex g M) (τ : CoordinateFamily g) : ℂ :=
  (of fun j a => thetaGradient τ (fun i => ((c a i : ℕ) : ℂ) / M) j).det
structure Good (g M b : ℕ) : Prop where
  low : slotDegree 3 (g + 8) ≤ M
  le : M ≤ b ∧ M ^ (2 * g) ≤ b
  dvd : 64 ∣ M
  grading_rep : GradingRep g M (admissibleFamilies g M)
  is_galois_of_algebraic_alg_closed : NormalizedThetaGaloisAtLevel g M
  as : AnalyticUniformizationAtLevel g M
  red : (∀ τ ∈ siegelProof g, ∃ γ : SubFamily g, isSiegelReduced (act2 γ.1 τ)) ∧ (∀ τ : CoordinateFamily g, isSiegelReduced τ → IsReduced3 (1 / reduce2 g) τ) ∧ reduce2 g ≤ b
  base : Base g M (1 / N.reduce2 g) (admissibleFamilies g M)
  decay : ∀ τ : CoordinateFamily g, IsReduced3 (1 / N.reduce2 g) τ → (∃ i, 1 / (b : ℝ) ≤ ‖thetaConstantAtLevel M τ i‖) ∧ (∀ i, ‖thetaConstantAtLevel M τ i‖ ≤ b) ∧
    ∀ T ∈ admissibleFamilies g M, ‖∏ i ∈ T, thetaConstantAtLevel M τ i‖ ≤ b * Real.exp (-(1 / (b : ℝ) * ∑ i, (τ i i).im))
  sz : ∀ (τ : CoordinateFamily g) (k : ComplexSubfield) [NumberField k] (c₀ : LayeredIndex g M) (y : LayeredIndex g M → k), Support2 M k τ → thetaConstantAtLevel M τ c₀ ≠ 0 →
    (∀ c, (y c : ℂ) = valueRatio M c₀ τ c) →
    Height.logHeight y ≤ b * (Module.finrank ℚ k : ℝ) ^ b * (1 + Real.log |(NumberField.discr k : ℝ)|)
  vanishing_polynomial_linear_combination : ∀ c : Option (Option (archimedeanSum g)) → LayeredIndex g M, ∃ P : MvPolynomial (Option (Option (archimedeanSum g))) ℤ, P ≠ 0 ∧ FrobeniusProjectiveFiltration.HasPermutationExpansion P b (2 ^ b) ∧
    ∀ τ ∈ siegelProof g, ∀ s : ℂ, aeval (fun i => s * thetaConstantAtLevel M τ (c i)) P = 0
  identity_intertwines : ∀ (e : Fin g → LayeredIndex g M) (c : Option (archimedeanSum g) → LayeredIndex g M), ∃ P : MvPolynomial (Option (Option (archimedeanSum g))) ℂ,
    P ≠ 0 ∧ P.totalDegree ≤ b ∧ ∀ τ ∈ siegelProof g, ∀ s : ℂ,
      eval (fun o => o.elim (s ^ (g + 2) * hRelation3 M e τ) fun i => s * thetaConstantAtLevel M τ (c i)) P = 0
def unipotentGrowth : Prop := ∀ g M, 0 < M → level2 g ∣ M → Good g M (E 20 M)

def projectionEntryBound (g : ℕ) (c C : ℝ) : Prop := ∀ (𝔩 : Lie g) τ N, IsReduced3 c τ → TorsionMatrixCompatibility 𝔩 τ →
  PrimePowerOrbitLocalSpec (𝔩 : Set (MatrixFamily g ℚ)) N → ∃ v : TensorMatrix g ℤ, (∀ a b, |(v a b : ℝ)| ≤ C * N ^ 2) ∧
    ∀ A : MatrixFamily g ℤ, intToRat (map_mem2 v A) ∈ 𝔩 ∧ ∀ Y ∈ 𝔩, (((N : ℚ) • intToRat A - intToRat (map_mem2 v A)) * Y).trace = 0
def polyTorsionLevelBound (g M b : ℕ) : Prop := ∀ d : ℕ, ∀ τ ∈ siegelProof g, BoundedAlgebraicDegree ⊥ M d τ →
  ∃ (𝔥 : Lie g) (N : ℕ), IsAdmissibleExtension 𝔥 τ ∧ hFinMod 𝔥 τ = sd τ ∧ PrimePowerOrbitLocalSpec (𝔥 : Set (MatrixFamily g ℚ)) N ∧ N ≤ b * d ^ b
def countingYieldsCurve (g M : ℕ) (𝔉 : CoordinateFamily g → Prop) (C : ℕ → ℕ → ℕ) : Prop := ∀ (δ e : ℕ) (V : Set (CoordinateFamily g)), 0 < e →
  IsCutOutByThetaEquations Set.univ M δ V → ∀ (T : ℝ) (S : Finset (CoordinateFamily g)) (v : CoordinateFamily g → TensorMatrix g ℤ), 1 ≤ T →
    (∀ p ∈ S, p ∈ V ∧ 𝔉 p ∧ PreservesPeriodFlag ((v p).map (Int.cast : ℤ → ℂ)) p ∧ ∀ a b, |(v p a b : ℝ)| ≤ T) →
    C δ e * T ^ (1 / (e : ℝ)) < S.card → ∃ p ∈ S, ∃ p' ∈ S, ∃ (τ : ℂ → CoordinateFamily g) (w : ℂ → TensorMatrix g ℂ),
      LocalModelGrowth τ ∧ IsHolomorphicAtIdentity (partitionEntropy w) ∧ τ 0 = p ∧ w 0 = (v p').map (Int.cast : ℤ → ℂ) ∧ HasTranscendenceDegreeAtMost 1 (partitionEntropy w) ∧
        ∀ t ∈ Metric.ball (0 : ℂ) 1, τ t ∈ V ∧ PreservesPeriodFlag (w t) (τ t)
def frameExistence2 : Prop := ∀ g M 𝒯 (𝔉 : CoordinateFamily g → Prop) (c : ℝ) (b : ℕ) (C : ℕ → ℕ → ℕ), GradingRep g M 𝒯 → NormalizedThetaGaloisAtLevel g M → AnalyticUniformizationAtLevel g M →
  16 ≤ b → M ≤ b → M ^ (2 * g) ≤ b → 0 < c → (∀ τ ∈ siegelProof g, ∃ γ : SubFamily g, 𝔉 (act2 γ.1 τ)) → (∀ τ, 𝔉 τ → IsReduced3 c τ) →
  projectionEntryBound g c b → polyTorsionLevelBound g M b → countingYieldsCurve g M 𝔉 C →
    UniformCoordinateBounds g M (fun δ e => (slotDegree 3 b * (C (δ + 1) (16 * b * e) + 1)) ^ 8) (8 * b)
def ExplicitProjectionEntryBound : Prop := ∀ g (c : ℝ) R, ScaleAtLeast65536 R → g ≤ R → 0 < c → c⁻¹ ≤ R → projectionEntryBound g c (E 12 R)

def levelBoundConstant (g : ℕ) : ℕ := 2 ^ (g + 4) ^ 2
def coordFunction (v : Point3 g) (i j : Fin g) : ℝ := (sym v i j).im
def LevelFunction (g : ℕ) : Set (Point3 g) := {v | (∀ i, 1 < levelBoundConstant g * coordFunction v i i) ∧ (∀ i j, |coordFunction v i j| < levelBoundConstant g * coordFunction v i i) ∧
  (∀ m : Fin g → ℝ, m ≠ 0 → ∑ i, coordFunction v i i * m i ^ 2 < levelBoundConstant g * (m ⬝ᵥ (sym v).map im *ᵥ m)) ∧ ∀ p, |(v p).re| < 2}
def normalizedDeviationSum (v Δ : Point3 g) : ℝ := ∑ p : archimedeanSum g, ‖Δ p‖ / min (coordFunction v p.1.1 p.1.1) (coordFunction v p.1.2 p.1.2) ^ 2
def AdmissibleSubspaceSequence (w : Point3 g → ℝ) (f : Point3 g → ℂ) : Prop :=
  ∀ v ∈ LevelFunction g, AnalyticAt ℂ f v ∧ ‖f v‖ ≤ w v ∧ ∀ Δ, ‖fderiv ℂ f v Δ‖ ≤ w v * normalizedDeviationSum v Δ
def Place2 {ν : Type} (φ : ν → Point3 g → ℂ) (b : ℕ) (f : Point3 g → ℂ) : Prop :=
  ∃ P : MvPolynomial ν ℂ, P.totalDegree ≤ b ∧ ∀ v ∈ LevelFunction g, f v = eval (fun a => φ a v) P
structure BoundedThetaDifferentialSystem (M b : ℕ) {ν : Type} [Fintype ν] (φ : ν → Point3 g → ℂ) (ψ : Point3 g → Point3 g) (δ : archimedeanSum g → Point3 g → Point3 g)
    (G : Point3 g → MatrixFamily g ℂ) (s : Point3 g → ℂ) : Prop where
  card : Fintype.card ν ≤ b
  hAnalytic2 : ∀ a, AnalyticOnNhd ℂ (φ a) (LevelFunction g)
  small : ∀ p, AdmissibleSubspaceSequence (fun _ => 1 / (levelBoundConstant g : ℝ) ^ 4) fun v => ψ v p
  dual : ∀ k, ∀ v ∈ LevelFunction g, δ k v + fderiv ℂ ψ v (δ k v) = Pi.single k 1
  extended_group_law_consequences : ∀ a k, Place2 φ b fun v => fderiv ℂ (φ a) v (δ k v)
  lin : ∀ k, ∃ Ω : Point3 g → MatrixFamily g ℂ, (∀ i j, Place2 φ b fun v => Ω v i j) ∧
    ∀ v ∈ LevelFunction g, ∀ i j, fderiv ℂ (fun u => G u i j) v (δ k v) = (G v * Ω v) i j
  sp : ∀ v ∈ LevelFunction g, (G v)ᵀ * J (Fin g) ℂ * G v = J (Fin g) ℂ ∧
    (G v).toBlocks₁₂ = sym v * (G v).toBlocks₂₂ ∧ (G v).toBlocks₂₂.det ≠ 0
  rowSchedule : ∀ i j, AdmissibleSubspaceSequence (fun _ => b) fun v => (G v * (fromBlocks 1 (-sym (v + ψ v)) 0 1 : MatrixFamily g ℂ)) i j
  alg : ∀ a, ∃ P : MvPolynomial (Option (archimedeanSum g)) ℂ, P ≠ 0 ∧ P.totalDegree ≤ b ∧
    ∀ v ∈ LevelFunction g, eval (fun o => o.elim (φ a v) fun p => ex (v p + ψ v p)) P = 0
  bound_of_combined_polynomial_families : ∀ c, ∃ a, ∀ v ∈ LevelFunction g, s v ≠ 0 ∧ φ a v = s v * thetaConstantAtLevel M (sym v) c
def HasBoundedThetaDifferentialSystem (g M b : ℕ) : Prop := ∃ (ν : Type) (_ : Fintype ν) (φ : ν → Point3 g → ℂ), ∃ ψ δ G s, BoundedThetaDifferentialSystem M b φ ψ δ G s
def ThetaSystemFromGrowthBounds : Prop := ∀ g M b, Good g M b → HasBoundedThetaDifferentialSystem g M (E 2 b)
def HasBoundedGraphParametrization (g M b : ℕ) : Prop := ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I) (L : List (PfaffianCounting.hasGraphSizeBound I)) (K : PfaffianCounting.SchemeClass 14)
  (τ : (I → ℝ) → CoordinateFamily g) (s : ComplexFunction I), Fintype.card I ≤ b ∧
  (∀ (κ : Type) [Fintype κ] [DecidableEq κ] (e : I ↪ κ) (S : ℕ), b ≤ S → Fintype.card κ ≤ S →
    K.ok S (L.map (PfaffianCounting.pull e))) ∧ Continuous τ ∧ Function.Injective τ ∧ (∀ t, τ t ∈ siegelProof g ∧ s t ≠ 0) ∧
  (∀ p, isSiegelReduced p → p ∈ Set.range τ) ∧ (∀ i j, ComplexDegreeBound L b fun t => τ t i j) ∧ ∀ c, ComplexDegreeBound L b fun t => s t * thetaConstantAtLevel M (τ t) c
def ThreeCirclesBound : Prop := ∀ g M b, slotDegree 3 (g + 8) ≤ b → HasBoundedThetaDifferentialSystem g M b → HasBoundedGraphParametrization g M (E 1 b)
def AnalyticCurveSelection : Prop := ∀ (κ ι : Type) [Fintype κ] (f : ι → (κ → ℂ) → ℂ) (h : (κ → ℂ) → ℂ), (∀ i, AnalyticAt ℂ (f i) 0) →
  AnalyticAt ℂ h 0 → (∃ᶠ x in nhds 0, h x ≠ 0 ∧ ∀ i, f i x = 0) → ∃ γ : ℂ → κ → ℂ, AnalyticAt ℂ γ 0 ∧ γ 0 = 0 ∧
    (∀ i, ∀ᶠ s in nhds 0, f i (γ s) = 0) ∧ ¬ ∀ᶠ s in nhds 0, h (γ s) = 0
def SmallPointGapAndCounting : Prop := ∀ g M b, 0 < M → slotDegree 3 (g + 8) ≤ b → HasBoundedGraphParametrization g M b →
  countingYieldsCurve g M isSiegelReduced fun δ e => slotDegree (16 * g ^ 4 + 27) (δ + e + b)

def TracePairingDivisibilityBound : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (R : ℕ), ScaleAtLeast65536 R → Fintype.card ι ≤ R → ∃ c ≤ E 2 R,
  ∀ (𝔫 : LieSubalgebra ℚ (Matrix ι ι ℚ)) (q δ : ℕ) (𝒰 : Set (Matrix ι ι ℤ)), ThetaMatrixArithmetic.isPerfect (𝔫 : Set (Matrix ι ι ℚ)) →
  0 < q → 0 < δ → (∀ u ∈ 𝒰, IsCoprime u.det q ∧ ThetaMatrixArithmetic.normalizesModN (𝔫 : Set (Matrix ι ι ℚ)) q u) →
  (∀ q' : ℕ, q' ∣ q → ∀ x, ThetaMatrixArithmetic.queryKey x ∈ 𝔫 → (∀ u ∈ 𝒰, (q' : ℤ) ∣ (u * x).trace) → ∀ i j, (q' : ℤ) ∣ δ * x i j) →
  ∀ x, ThetaMatrixArithmetic.queryKey x ∈ 𝔫 → (∀ y, ThetaMatrixArithmetic.queryKey y ∈ 𝔫 → (q : ℤ) ∣ (x * y).trace) →
    ∀ i j, (q : ℤ) ∣ ((c.factorial * δ) ^ c : ℕ) * x i j
def BoundedThetaRatioEquations (g M b : ℕ) : Prop := ∀ c₀ : LayeredIndex g M, ∃ 𝓔 : Finset (MvPolynomial (Option (LayeredIndex g M)) ℤ),
  (∀ f ∈ 𝓔, FrobeniusProjectiveFiltration.HasPermutationExpansion f b (2 ^ b)) ∧ (∀ τ ∈ siegelProof g, thetaConstantAtLevel M τ c₀ ≠ 0 → ∀ f ∈ 𝓔,
    aeval (fun o : Option (LayeredIndex g M) => o.elim (ex (1 / (8 * M ^ 2))) (valueRatio M c₀ τ)) f = 0) ∧
  ∀ x : LayeredIndex g M → ℂ, (∀ f ∈ 𝓔, aeval (fun o : Option (LayeredIndex g M) => o.elim (ex (1 / (8 * M ^ 2))) x) f = 0) →
    (∃ T, uniformHeightOrSubspace.IsCharacteristicCover T ∧ ∀ c ∈ T, x c ≠ 0) → ∃ τ ∈ siegelProof g, thetaConstantAtLevel M τ c₀ ≠ 0 ∧ valueRatio M c₀ τ = x
def kernelLevelBound (g M c : ℕ) : Prop := ∀ (τ : CoordinateFamily g) k η, Support2 M k τ → HasIntegralHeightBound M k τ η →
  ∃ N, ThetaAndLieBounds.KernelTestBounds τ N ∧ (N : ℝ) ≤ (Module.finrank ℚ k + η + 2) ^ c
def dimensionDescentStep (g M c : ℕ) : Prop := ∀ (τ : CoordinateFamily g) k 𝔫 X, Support2 M k τ → IsMinimalLie 𝔫 τ → 𝔫 ≤ partner τ → 𝔫 ≠ ⊥ →
  PrimePowerOrbitLocalSpec (intStep 𝔫) X → ∃ (τ₁ : CoordinateFamily g) (k₁ : ComplexSubfield), Support2 M k₁ τ₁ ∧ Module.finrank ℚ k₁ ≤ Module.finrank ℚ k * (X + 2) ^ c ∧
    Module.finrank ℚ (partner τ₁) < Module.finrank ℚ (partner τ) ∧ ∀ N₁, ThetaAndLieBounds.KernelTestBounds τ₁ N₁ → ∃ N, ThetaAndLieBounds.KernelTestBounds τ N ∧ N ≤ (X + N₁ + 2) ^ c
def heightOrSubspaceAlt (g M c : ℕ) : Prop := ∀ (τ : CoordinateFamily g) k N, Support2 M k τ → ThetaAndLieBounds.KernelTestBounds τ N →
  HasIntegralHeightBound M k τ ((Module.finrank ℚ k * Real.log (3 * N) + 2) ^ c) ∨ ∃ (𝔫 : Lie g) (X : ℕ), 𝔫 ≠ ⊥ ∧
    ThetaMatrixArithmetic.isPerfect (intStep 𝔫) ∧ 𝔫 ≤ partner τ ∧ TorsionMatrixCompatibility 𝔫 τ ∧ PrimePowerOrbitLocalSpec (intStep 𝔫) X ∧
      (X : ℝ) ≤ (Module.finrank ℚ k * Real.log (3 * N) + 2) ^ c
def KernelAndDescentFromGrowthBounds : Prop := ∀ g M b, Good g M b → kernelLevelBound g M (E 30 b) ∧ dimensionDescentStep g M (E 30 b)
def ThetaRatioEquationsFromGrowthBounds : Prop := ∀ g M b, Good g M b → uniformHeightOrSubspace.logT g M → BoundedThetaRatioEquations g M (E 8 b)
def HeightAlternativeHypotheses (g M b : ℕ) : Prop := Good g M b ∧ kernelLevelBound g M b ∧ BoundedThetaRatioEquations g M b
def algebraicRelationHeightBound : Prop := ∀ g M b, uniformHeightOrSubspace.logT g M → HeightAlternativeHypotheses g M b → heightOrSubspaceAlt g M (E 40 b)
def ReducedEntryBoundFromIntegralSize : Prop := ∀ g M b, Good g M b → ∀ (τ : CoordinateFamily g) k η, IsReduced3 (1 / reduce2 g) τ → Support2 M k τ → HasIntegralHeightBound M k τ η →
  ∀ i j, |hcLe2 τ i j| ≤ E 4 b * ((Module.finrank ℚ k + 1) * η + 1)
def torsionLevelFromDescentBounds : Prop := ∀ g M b, ScaleAtLeast65536 b → g ≤ b → 0 < M → M ≤ b → kernelLevelBound g M b → dimensionDescentStep g M b → heightOrSubspaceAlt g M b → polyTorsionLevelBound g M (E 3 b)
def uniformFromCore : Prop := unipotentGrowth → frameExistence2 → ExplicitProjectionEntryBound → ThetaSystemFromGrowthBounds → ThreeCirclesBound → SmallPointGapAndCounting → KernelAndDescentFromGrowthBounds → ThetaRatioEquationsFromGrowthBounds → algebraicRelationHeightBound → torsionLevelFromDescentBounds → CombinedExplicitBoundsForm

end GrowthBounds
