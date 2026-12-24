/- Reading edition
Defines theta series with characteristics and the moments and corrections normalized by
them, the analytic and heat-equation axioms these satisfy, and implication statements
leading to growth, quotient and algebraic dependence results.
-/

import P.AdditionalResults.T.TowerBoundReductionHypotheses

set_option autoImplicit false
noncomputable section
namespace GrowthBounds.P
open Siegel2 Matrix Complex
open Siegel2.AnalyticUniformization (Point3 archimedeanSum sym upperTriangularCoords heightSubmodule thetaGradient thetaTerm7)
variable {g : ℕ}

abbrev sameValueAt (g : ℕ) := Fin g → ℂ
def HasExpGrowthOnReals (F : sameValueAt g → ℂ) : Prop := ∃ C : ℝ, ∀ u : Fin g → ℝ, ‖F fun i => u i‖ ≤ C * Real.exp (C * ‖u‖)
def scaleChain (Λ : ℕ) (a b : Fin g → ℝ) (F : sameValueAt g → ℂ) (v : Point3 g) : ℂ :=
  ∑' n : Fin g → ℤ, let u : sameValueAt g := fun j => a j + Λ * n j
    F u * ex (u ⬝ᵥ sym v *ᵥ u / 2 + u ⬝ᵥ fun j => (b j : ℂ))
def InputCodeIndex (M : ℕ) (c : LayeredIndex g M) (F : sameValueAt g → ℂ) (v : Point3 g) : ℂ :=
  ex ((∑ j, ((c (.inr j) : ℕ) : ℂ) * (c (.inl j) : ℕ)) / (2 * M ^ 2)) *
    scaleChain 1 (fun j => -((c (.inr j) : ℕ) : ℝ) / M) (fun j => ((c (.inl j) : ℕ) : ℝ) / M) F v
def thetaChar (M : ℕ) (k : Fin g → ℤ) (c : SymplecticIndex g → ℕ) (F : sameValueAt g → ℂ) (v : Point3 g) : ℂ :=
  scaleChain (M / 2) (fun j => k j - (c (.inr j) % 2 : ℕ) / M) (fun j => (c (.inl j) % 2 : ℕ) / M) F v
structure HeatEquationFunctional (μ : (sameValueAt g → ℂ) → Point3 g → ℂ) : Prop where
  add : ∀ F F', HasExpGrowthOnReals F → HasExpGrowthOnReals F' → ∀ v ∈ heightSubmodule g, μ (F + F') v = μ F v + μ F' v
  smul : ∀ (z : ℂ) F v, μ (z • F) v = z * μ F v
  hAnalytic2 : ∀ F, HasExpGrowthOnReals F → AnalyticOnNhd ℂ (μ F) (heightSubmodule g)
  fderivEq : ∀ F, HasExpGrowthOnReals F → ∀ v ∈ heightSubmodule g, ∀ Δ, fderiv ℂ (μ F) v Δ = Real.pi * I * μ (fun u => u ⬝ᵥ sym Δ *ᵥ u * F u) v
  gen : ∀ (w : sameValueAt g) (k : ℕ), ∀ v ∈ heightSubmodule g, ∀ x : ℂ, HasDerivAt (fun x => μ (fun u => (u ⬝ᵥ w) ^ k * exp (u ⬝ᵥ x • w)) v)
    (μ (fun u => (u ⬝ᵥ w) ^ (k + 1) * exp (u ⬝ᵥ x • w)) v) x
def hIdem4 (i : Option (Fin g)) : Fin g → ℤ := i.elim 0 fun i => Pi.single i 1
variable (M : ℕ)
def zeroCharTheta (v : Point3 g) : ℂ := thetaChar M 0 0 1 v
def firstMomentMatrix (v : Point3 g) : CoordinateFamily g := of fun i j => thetaChar M (hIdem4 (some i)) 0 (fun u => u j) v / thetaChar M (hIdem4 (some i)) 0 1 v
def mul_supported (v : Point3 g) : CoordinateFamily g := of fun i j => thetaChar M 0 0 (fun u => u i * u j) v / zeroCharTheta M v
def logHeight2 (v : Point3 g) : CoordinateFamily g := (firstMomentMatrix M v)⁻¹ᵀ * mul_supported M v * (firstMomentMatrix M v)⁻¹
def size2 (k : Fin g → ℤ) (v : Point3 g) : ℂ :=
  log (thetaChar M k 0 1 v / ex ((fun j => (k j : ℂ)) ⬝ᵥ sym v *ᵥ (fun j => (k j : ℂ)) / 2)) / (2 * Real.pi * I)
def energy (v : Point3 g) : Point3 g := fun p => size2 M (hIdem4 (some p.1.1) + hIdem4 (some p.1.2)) v - size2 M (hIdem4 (some p.1.1)) v -
  size2 M (hIdem4 (some p.1.2)) v + size2 M 0 v
def periodDeterminant (v : Point3 g) : MatrixFamily g ℂ := (fromBlocks 1 (sym v) 0 1 : MatrixFamily g ℂ) *
  (fromBlocks 1 0 ((2 * Real.pi * I : ℂ) • mul_supported M v) 1 : MatrixFamily g ℂ) *
  fromBlocks (firstMomentMatrix M v)⁻¹ 0 0 (firstMomentMatrix M v)ᵀ
def mul_apply4 (p : archimedeanSum g) (v : Point3 g) : Point3 g := upperTriangularCoords ((firstMomentMatrix M v)⁻¹ * sym (Pi.single p 1) * (firstMomentMatrix M v)⁻¹ᵀ)
def perturbedDerivativeMatrix (v : Point3 g) : Matrix (archimedeanSum g) (archimedeanSum g) ℂ := of fun p k => (mul_apply4 M p v + fderiv ℂ (energy M) v (mul_apply4 M p v)) k
def hLt2 (v : Point3 g) (i : Fin g) (u : sameValueAt g) : ℂ := (u ᵥ* (firstMomentMatrix M v)⁻¹) i
abbrev hPos13 (g M : ℕ) := LayeredIndex g M ⊕ LayeredIndex g M × Fin g ⊕ (Option (Fin g) × Option (Fin g)) × LayeredIndex g M
def twistedBlock : hPos13 g M → Point3 g → ℂ
  | .inl c => fun v => InputCodeIndex M c 1 v / zeroCharTheta M v
  | .inr (.inl (c, i)) => fun v => InputCodeIndex M c (hLt2 M v i) v / zeroCharTheta M v
  | .inr (.inr (k, c)) => fun v => zeroCharTheta M v / thetaChar M (hIdem4 k.1 + hIdem4 k.2) (fun i => c i) 1 v
def periodVector3 (v : Point3 g) (i j : Fin g) (u : sameValueAt g) : ℂ := hLt2 M v i u * hLt2 M v j u - logHeight2 M v i j
def correctedCubicProduct (v : Point3 g) (i j k : Fin g) (u : sameValueAt g) : ℂ := hLt2 M v i u * hLt2 M v j u * hLt2 M v k u -
  (logHeight2 M v i j * hLt2 M v k u + logHeight2 M v i k * hLt2 M v j u + logHeight2 M v j k * hLt2 M v i u)
def hScaleLe4 (v : Point3 g) (i j k l : Fin g) (u : sameValueAt g) : ℂ := periodVector3 M v i j u * periodVector3 M v k l u -
  (logHeight2 M v i k * periodVector3 M v j l u + logHeight2 M v i l * periodVector3 M v j k u + logHeight2 M v j k * periodVector3 M v i l u + logHeight2 M v j l * periodVector3 M v i k u) -
  (logHeight2 M v i k * logHeight2 M v j l + logHeight2 M v i l * logHeight2 M v j k)
def BoxInputIndex (g M : ℕ) : Prop := slotDegree 3 (g + 8) ≤ M ∧ 4 ∣ M

def ThetaAnalyticFoundations : Prop := ∀ g, (∀ z : ℂ, HasExpGrowthOnReals fun _ : sameValueAt g => z) ∧ (∀ w : sameValueAt g, HasExpGrowthOnReals (fun u => u ⬝ᵥ w) ∧ HasExpGrowthOnReals fun u => exp (u ⬝ᵥ w)) ∧
  (∀ F F' : sameValueAt g → ℂ, HasExpGrowthOnReals F → HasExpGrowthOnReals F' → HasExpGrowthOnReals (F + F') ∧ HasExpGrowthOnReals (F * F')) ∧ LevelFunction g ⊆ heightSubmodule g ∧ IsOpen (LevelFunction g) ∧ Convex ℝ (LevelFunction g) ∧
  (∀ Λ (a b : Fin g → ℝ), 0 < Λ → HeatEquationFunctional (scaleChain Λ a b)) ∧ ∀ M (c : LayeredIndex g M) (v : Point3 g), HeatEquationFunctional (InputCodeIndex M c) ∧
    InputCodeIndex M c 1 v = thetaConstantAtLevel M (sym v) c ∧ ∀ j, InputCodeIndex M c (fun u => u j) v = thetaGradient (sym v) (fun i => ((c i : ℕ) : ℂ) / M) j
def ThetaDecomposition2 : Prop := ∀ g M (k : Fin g → ℤ) (c : SymplecticIndex g → ℕ), 0 < M → 2 ∣ M → ∃ z : LayeredIndex g M → ℂ,
  (∀ d, z d ≠ 0 → ∀ i, (d i : ℕ) % 2 = c i % 2) ∧ ∀ F, HasExpGrowthOnReals F → ∀ v ∈ heightSubmodule g, thetaChar M k c F v = ∑ d, z d * InputCodeIndex M d F v
def expDot (z u : sameValueAt g) : ℂ := exp (u ⬝ᵥ z)
def ThetaQuarticAdditionFormula : Prop := ∀ g M (c : Fin 4 → LayeredIndex g M), 0 < M → 2 ∣ M → (∀ i, 2 ∣ ∑ r, (c r i : ℕ)) → ∃ z : (Fin 4 → LayeredIndex g M) → ℂ,
  ∀ v ∈ heightSubmodule g, ∀ s t : sameValueAt g, InputCodeIndex M (c 0) (expDot s) v * InputCodeIndex M (c 1) (expDot t) v * InputCodeIndex M (c 2) 1 v * InputCodeIndex M (c 3) 1 v =
    ∑ d, z d * (InputCodeIndex M (d 0) (expDot ((1 / 2 : ℂ) • (s + t))) v * InputCodeIndex M (d 1) (expDot ((1 / 2 : ℂ) • (s + t))) v *
      (InputCodeIndex M (d 2) (expDot ((1 / 2 : ℂ) • (s - t))) v * InputCodeIndex M (d 3) (expDot ((1 / 2 : ℂ) • (s - t))) v))
def TM : Prop := ∀ g (w w' : Point3 g → ℝ) (f f' : Point3 g → ℂ), (∀ z : ℂ, AdmissibleSubspaceSequence (fun _ : Point3 g => ‖z‖) fun _ => z) ∧
  (∀ i j, AdmissibleSubspaceSequence (fun v : Point3 g => 3 * levelBoundConstant g ^ 2 * coordFunction v j j ^ 2) fun v => sym v i j) ∧ (AdmissibleSubspaceSequence w f → ((∀ v ∈ LevelFunction g, w v ≤ w' v) → AdmissibleSubspaceSequence w' f) ∧
    (Set.EqOn f f' (LevelFunction g) → AdmissibleSubspaceSequence w f') ∧ (AdmissibleSubspaceSequence w' f' → AdmissibleSubspaceSequence (w + w') (f + f') ∧ AdmissibleSubspaceSequence (2 * (w * w')) (f * f')) ∧
    ((∀ v ∈ LevelFunction g, w v ≤ 1 / 2) → AdmissibleSubspaceSequence 2 (fun v => (1 + f v)⁻¹) ∧ AdmissibleSubspaceSequence (2 * w) fun v => log (1 + f v))) ∧
  ∀ D : Point3 g → CoordinateFamily g, (∀ i j, AdmissibleSubspaceSequence (fun _ => 1 / (levelBoundConstant g : ℝ)) fun v => D v i j) →
    (∀ v ∈ LevelFunction g, (1 + D v).det ≠ 0) ∧ ∀ i j, AdmissibleSubspaceSequence 2 fun v => (1 + D v)⁻¹ i j
def ThetaTruncationEstimates : Prop := ∀ g Λ (a b : Fin g → ℝ) (l : List (Fin g)), slotDegree 2 (g + 8) ≤ Λ → (∀ j, |a j| ≤ 3) → l.length ≤ 2 →
  AdmissibleSubspaceSequence (fun v => (l.map fun j => (coordFunction v j j ^ 2)⁻¹).prod / Λ) fun v => scaleChain Λ a b (fun u => (l.map fun j => u j - a j).prod) v /
    ex ((fun j => (a j : ℂ)) ⬝ᵥ sym v *ᵥ (fun j => (a j : ℂ)) / 2 + ∑ j, (a j : ℂ) * b j) - if l = [] then 1 else 0
def NormalizedThetaEstimates : Prop := ∀ g M, BoxInputIndex g M → (∀ p, AdmissibleSubspaceSequence (fun _ => 1 / (levelBoundConstant g : ℝ) ^ 4) fun v : Point3 g => energy M v p) ∧
  (∀ i j, AdmissibleSubspaceSequence (fun _ => 4) fun v : Point3 g => (periodDeterminant M v * (fromBlocks 1 (-sym (v + energy M v)) 0 1 : MatrixFamily g ℂ)) i j) ∧ ∀ v ∈ LevelFunction g,
    (∀ i j c, thetaChar M (hIdem4 i + hIdem4 j) c 1 v ≠ 0) ∧ (firstMomentMatrix M v).det ≠ 0 ∧ (perturbedDerivativeMatrix M v).det ≠ 0 ∧
    (∀ p, ex (v p + energy M v p) = thetaChar M (hIdem4 (some p.1.1) + hIdem4 (some p.1.2)) 0 1 v * zeroCharTheta M v /
      (thetaChar M (hIdem4 (some p.1.1)) 0 1 v * thetaChar M (hIdem4 (some p.1.2)) 0 1 v))
def NormalizedEstimatesFromInputs : Prop := ThetaAnalyticFoundations → TM → ThetaTruncationEstimates → NormalizedThetaEstimates
def GrowthStatement : Prop := ∀ g M, BoxInputIndex g M → ∀ (c : LayeredIndex g M) i j k l, Place2 (twistedBlock M) 90 (fun v => InputCodeIndex M c (periodVector3 M v i j) v / zeroCharTheta M v) ∧
  Place2 (twistedBlock M) 90 (fun v => InputCodeIndex M c (correctedCubicProduct M v i j k) v / zeroCharTheta M v) ∧ Place2 (twistedBlock M) 90 fun v => InputCodeIndex M c (hScaleLe4 M v i j k l) v / zeroCharTheta M v
def GrowthStatementFromInputs : Prop := ThetaAnalyticFoundations → ThetaDecomposition2 → ThetaQuarticAdditionFormula → NormalizedThetaEstimates → GrowthStatement
def existsWeightZeroQuotient : Prop := ∀ g M, BoxInputIndex g M → (∀ a, AnalyticOnNhd ℂ (twistedBlock M a) (LevelFunction g)) ∧ ∀ p : archimedeanSum g,
  (∀ a, Place2 (twistedBlock M) 200 fun v => fderiv ℂ (twistedBlock M a) v (mul_apply4 M p v)) ∧ (∀ k, Place2 (twistedBlock M) 200 fun v => perturbedDerivativeMatrix M v p k) ∧
  ∃ Ω : Point3 g → MatrixFamily g ℂ, (∀ i j, Place2 (twistedBlock M) 200 fun v => Ω v i j) ∧
    ∀ v ∈ LevelFunction g, ∀ i j, fderiv ℂ (fun u => periodDeterminant M u i j) v (mul_apply4 M p v) = (periodDeterminant M v * Ω v) i j
def WeightZeroQuotientFromInputs : Prop := ThetaAnalyticFoundations → ThetaDecomposition2 → NormalizedThetaEstimates → GrowthStatement → existsWeightZeroQuotient
def AnalyticAlgebraicDependence : Prop := ∀ g M b, Good g M b → ∀ f f' : Point3 g → ℂ, Place2 (twistedBlock M) b f → Place2 (twistedBlock M) b f' → (∀ v ∈ LevelFunction g, f' v ≠ 0) →
  ∃ P : MvPolynomial (Option (archimedeanSum g)) ℂ, P ≠ 0 ∧ P.totalDegree ≤ E 1 b ∧
    ∀ v ∈ LevelFunction g, MvPolynomial.eval (fun o => o.elim (f v / f' v) fun p => ex (v p + energy M v p)) P = 0
def AlgebraicDependenceFromInputs : Prop := ThetaAnalyticFoundations → ThetaDecomposition2 → NormalizedThetaEstimates → AnalyticAlgebraicDependence
def ThetaSystemFromInputs : Prop := ThetaAnalyticFoundations → NormalizedThetaEstimates → existsWeightZeroQuotient → AnalyticAlgebraicDependence → ThetaSystemFromGrowthBounds

end GrowthBounds.P
