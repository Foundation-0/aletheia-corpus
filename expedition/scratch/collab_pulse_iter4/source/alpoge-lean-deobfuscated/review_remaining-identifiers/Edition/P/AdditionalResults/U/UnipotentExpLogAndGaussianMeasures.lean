/- Reading edition
Develops truncated exponential and logarithm on weight-nilpotent real matrices, Gaussian
measures on matrix subspaces, unipotent Lie subalgebras, analytic LDU decomposition,
test-function families and weighted analytic decay criteria.
-/

import P.AdditionalResults.O.OseledetsLyapunovDecomposition

set_option autoImplicit false
noncomputable section
namespace Bound2.G
open MeasureTheory ProbabilityTheory Filter Topology Metric Set
open scoped Matrix.Norms.Elementwise
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def ex (X : RealSquareMatrix ι) : RealSquareMatrix ι := ∑ i ∈ Finset.range (Fintype.card ι + 1), ((i.factorial : ℝ)⁻¹) • X ^ i
def size2 (g : RealSquareMatrix ι) : RealSquareMatrix ι := ∑ i ∈ Finset.range (Fintype.card ι), ((-1) ^ i / (i + 1) : ℝ) • (g - 1) ^ (i + 1)
def IsAlgebraicallyClosedUnderAction (w : ι → ℝ) (l : Submodule ℝ (RealSquareMatrix ι)) : Prop :=
  ∀ X ∈ l, StrictlyRaisesWeight w X ∧ (∀ t, weightFlow w t * X * weightFlow w (-t) ∈ l) ∧ ∀ X' ∈ l, X * X' - X' * X ∈ l
def expImage (l : Submodule ℝ (RealSquareMatrix ι)) : Set (RealSquareMatrix ι) := ex '' l
def conjugateSubspace2 (A : RealSquareMatrix ι) (l : Submodule ℝ (RealSquareMatrix ι)) : Submodule ℝ (RealSquareMatrix ι) := l.map (LinearMap.mulLeftRight ℝ (A, A⁻¹))
def conjugateMatrix (A g : RealSquareMatrix ι) : RealSquareMatrix ι := A * g * A⁻¹
def euclideanToMatrix : EuclideanSpace ℝ (ι × ι) →ₗ[ℝ] RealSquareMatrix ι where
  toFun u := Matrix.of fun i j => u (i, j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
def subspaceVolume (l : Submodule ℝ (RealSquareMatrix ι)) : Measure (RealSquareMatrix ι) :=
  (volume.withDensity fun u => ENNReal.ofReal (Real.exp (-Real.pi * ‖u - (l.comap euclideanToMatrix).starProjection u‖ ^ 2))).map
    fun u => euclideanToMatrix ((l.comap euclideanToMatrix).starProjection u)
def cosetLIntegral (l : Submodule ℝ (RealSquareMatrix ι)) (φ : RealSquareMatrix ι → ENNReal) (g : RealSquareMatrix ι) : ENNReal := ∫⁻ X, φ (g * ex X) ∂subspaceVolume l
def relativeOrthogonalComplement (k h : Submodule ℝ (RealSquareMatrix ι)) : Submodule ℝ (RealSquareMatrix ι) := k ⊓ ((h.comap euclideanToMatrix)ᗮ).map euclideanToMatrix
def lo (w : ι → ℝ) : Submodule ℝ (RealSquareMatrix ι) := Submodule.span ℝ {X | StrictlyRaisesWeight w X}
def matrixOrthogonalProjection (l : Submodule ℝ (RealSquareMatrix ι)) (X : RealSquareMatrix ι) : RealSquareMatrix ι := euclideanToMatrix ((l.comap euclideanToMatrix).starProjection (WithLp.toLp 2 fun a => X a.1 a.2))
def transverseLog (w : ι → ℝ) (l : Submodule ℝ (RealSquareMatrix ι)) (g : RealSquareMatrix ι) : RealSquareMatrix ι := Classical.epsilon fun t => t ∈ relativeOrthogonalComplement (lo w) l ∧ ∃ X ∈ l, g = ex t * ex X
def IsPolynomialInMatrixEntries (f : RealSquareMatrix ι → ℝ) : Prop := ∃ p : MvPolynomial (ι × ι) ℝ, ∀ g, f g = MvPolynomial.eval (fun i => g i.1 i.2) p
def SubspacesConvergeByProjection (l : ℕ → Submodule ℝ (RealSquareMatrix ι)) (l' : Submodule ℝ (RealSquareMatrix ι)) : Prop := ∀ X, Tendsto (fun n => matrixOrthogonalProjection (l n) X) atTop (𝓝 (matrixOrthogonalProjection l' X))
def IsContinuousCompactlySupported (φ : RealSquareMatrix ι → ℝ) : Prop := Continuous φ ∧ HasCompactSupport φ
def WeaklyConverges2 (μ : ℕ → Measure (RealSquareMatrix ι)) (μ' : Measure (RealSquareMatrix ι)) : Prop := ∀ φ, IsContinuousCompactlySupported φ → Tendsto (fun n => ∫ g, φ g ∂μ n) atTop (𝓝 (∫ g, φ g ∂μ'))
def RaisesWeightByAtLeast (w : ι → ℝ) (a : ℝ) (X : RealSquareMatrix ι) : Prop := ∀ i j, X i j ≠ 0 → a ≤ w i - w j
def IsWeightFlowInvariant (w : ι → ℝ) (l : Submodule ℝ (RealSquareMatrix ι)) : Prop := ∀ X ∈ l, ∀ t, weightFlow w t * X * weightFlow w (-t) ∈ l
def IsAnalyticallyDeterminingOnExpImage (l : Submodule ℝ (RealSquareMatrix ι)) (m : Measure (RealSquareMatrix ι)) : Prop := m (expImage l)ᶜ = 0 ∧ ∀ φ : RealSquareMatrix ι → ℝ, AnalyticAt ℝ φ 1 →
  (∃ O ∈ 𝓝 (1 : RealSquareMatrix ι), ∀ᵐ g ∂m, g ∈ O → φ g = 0) → ∀ᶠ g in 𝓝[expImage l] 1, φ g = 0

def UnipotentExpLogFacts : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (w : ι → ℝ), (∀ X, X ∈ lo w ↔ StrictlyRaisesWeight w X) ∧ IsAlgebraicallyClosedUnderAction w (lo w) ∧
  (∀ X, StrictlyRaisesWeight w X → X ^ Fintype.card ι * X = 0 ∧ StrictlyRaisesWeight w (ex X - 1) ∧ size2 (ex X) = X ∧ (ex X)⁻¹ = ex (-X) ∧ (∀ s t : ℝ, ex ((s + t) • X) = ex (s • X) * ex (t • X)) ∧
    ∀ t : ℝ, HasDerivAt (fun s : ℝ => ex (s • X)) (ex (t • X) * X) t) ∧
  (∀ g, StrictlyRaisesWeight w (g - 1) → IsUnit g ∧ StrictlyRaisesWeight w (size2 g) ∧ ex (size2 g) = g ∧ ∀ g', StrictlyRaisesWeight w (g' - 1) → StrictlyRaisesWeight w (g * g' - 1)) ∧
  (∀ A X : RealSquareMatrix ι, IsUnit A → conjugateMatrix A (ex X) = ex (conjugateMatrix A X) ∧ conjugateMatrix A (size2 X) = size2 (conjugateMatrix A X)) ∧ (∀ i j : ι, IsPolynomialInMatrixEntries (ex · i j) ∧ IsPolynomialInMatrixEntries (size2 · i j)) ∧
  (∀ A l, IsWeightPreservingUnit w A → IsWeightPreservingUnit w A⁻¹ ∧ (∀ t, A * weightFlow w t = weightFlow w t * A) ∧ (IsAlgebraicallyClosedUnderAction w l → IsAlgebraicallyClosedUnderAction w (conjugateSubspace2 A l)))
def WeightFiltrationAndProjectionProperties : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (w : ι → ℝ), ∃ c > (0 : ℝ), (∀ X, StrictlyRaisesWeight w X ↔ RaisesWeightByAtLeast w c X) ∧
  (∀ a X X' Z Z', StrictlyRaisesWeight w X → StrictlyRaisesWeight w X' → StrictlyRaisesWeight w Z → StrictlyRaisesWeight w Z' → RaisesWeightByAtLeast w a (X - X') → RaisesWeightByAtLeast w a (Z - Z') →
    RaisesWeightByAtLeast w (a + c) (size2 (ex X * ex Z) - X - Z - (size2 (ex X' * ex Z') - X' - Z'))) ∧
  ∀ l, IsWeightFlowInvariant w l → (∀ X ∈ l, ∀ a, (Matrix.of fun i j => if w i - w j = a then X i j else 0) ∈ l) ∧ (∀ a X, RaisesWeightByAtLeast w a X → RaisesWeightByAtLeast w a (matrixOrthogonalProjection l X)) ∧
    (∀ X t, matrixOrthogonalProjection l (weightFlow w t * X * weightFlow w (-t)) = weightFlow w t * matrixOrthogonalProjection l X * weightFlow w (-t)) ∧ ∀ k, IsWeightFlowInvariant w k → IsWeightFlowInvariant w (relativeOrthogonalComplement k l)
def FiltrationRaisingPerturbationPreservesHaar : Prop := ∀ (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
  (μ : Measure F) [μ.IsAddHaarMeasure] (k : ℕ) (V : ℕ → Submodule ℝ F) (N : F → F), V 0 = ⊤ → V k = ⊥ → Antitone V →
    (∀ i x y, x - y ∈ V i → N x - N y ∈ V (i + 1)) → (∀ x y, x + N x = y ↔ x = (fun z => y - N z)^[k] 0) ∧
      (Measurable N → MeasurePreserving (fun x => x + N x) μ μ)
def GaussianSubspaceMeasureFacts : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι], (∀ l : Submodule ℝ (RealSquareMatrix ι), subspaceVolume l = (volume : Measure (l.comap euclideanToMatrix)).map fun u => euclideanToMatrix u.1) ∧
  (∀ h k : Submodule ℝ (RealSquareMatrix ι), h ≤ k → ((subspaceVolume (relativeOrthogonalComplement k h)).prod (subspaceVolume h)).map (fun z => z.1 + z.2) = subspaceVolume k ∧ ∀ X, matrixOrthogonalProjection (relativeOrthogonalComplement k h) X = matrixOrthogonalProjection k X - matrixOrthogonalProjection h X) ∧
  ∀ (Y : Type) [MeasurableSpace Y] (l : Y → Submodule ℝ (RealSquareMatrix ι)), (IsMeasurableSubspaceFamily l ↔ ∀ X, Measurable fun y => matrixOrthogonalProjection (l y) X) ∧
    (IsMeasurableSubspaceFamily l → (∃ K : Kernel Y (RealSquareMatrix ι), IsSFiniteKernel K ∧ ∀ y, K y = subspaceVolume (l y)) ∧ Measurable fun y => Module.finrank ℝ (l y))
def AlgebraicUnipotentIsExpOfLie : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (w : ι → ℝ) (S : Set (RealSquareMatrix ι → ℝ)) (V : Submonoid (RealSquareMatrix ι)), (∀ f ∈ S, IsPolynomialInMatrixEntries f) →
  (∀ g, g ∈ V ↔ StrictlyRaisesWeight w (g - 1) ∧ ∀ f ∈ S, f g = 0) → (∀ g ∈ V, ∀ t, weightFlow w t * g * weightFlow w (-t) ∈ V) → ∃ l, IsAlgebraicallyClosedUnderAction w l ∧ expImage l = V
def InvariantStructureCriterion : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (w : ι → ℝ) (l : Submodule ℝ (RealSquareMatrix ι)), IsAlgebraicallyClosedUnderAction w l →
  IsClosed (expImage l) ∧ ∀ g ∈ expImage l, conjugateSubspace2 g l = l ∧ ∀ g' ∈ expImage l, g * g' ∈ expImage l
def SubspaceVolumeAndExpBiInvariance : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (w : ι → ℝ) (l : Submodule ℝ (RealSquareMatrix ι)), IsAlgebraicallyClosedUnderAction w l → (subspaceVolume l).map Neg.neg = subspaceVolume l ∧
  ∀ g ∈ expImage l, ((subspaceVolume l).map ex).map (g * ·) = (subspaceVolume l).map ex ∧ ((subspaceVolume l).map ex).map (· * g) = (subspaceVolume l).map ex
def UnipotentGaussianSplitting : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (w : ι → ℝ) (h k : Submodule ℝ (RealSquareMatrix ι)), IsAlgebraicallyClosedUnderAction w h → IsAlgebraicallyClosedUnderAction w k → h ≤ k →
  ((subspaceVolume (relativeOrthogonalComplement k h)).prod (subspaceVolume h)).map (fun z => ex z.1 * ex z.2) = (subspaceVolume k).map ex ∧ ∀ c, IsWeightFlowInvariant w c → c ⊓ h = ⊥ → c ⊔ h = k →
    ∃ θ : RealSquareMatrix ι → RealSquareMatrix ι, (∀ i j, IsPolynomialInMatrixEntries (θ · i j)) ∧ (∀ g ∈ expImage k, θ g ∈ c ∧ ex (-θ g) * g ∈ expImage h) ∧ ∀ v ∈ c, ∀ g ∈ expImage h, θ (ex v * g) = v
def PolynomialTransverseLogProperties : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (w : ι → ℝ), ∃ θ : (RealSquareMatrix ι →L[ℝ] RealSquareMatrix ι) → RealSquareMatrix ι → RealSquareMatrix ι,
  Continuous (Function.uncurry θ) ∧ (∀ i j, ∃ D, ∀ P, ∃ p : MvPolynomial (ι × ι) ℝ, p.totalDegree ≤ D ∧ ∀ g, θ P g i j = MvPolynomial.eval (fun a => g a.1 a.2) p) ∧
  ∀ l (P : RealSquareMatrix ι →L[ℝ] RealSquareMatrix ι), IsAlgebraicallyClosedUnderAction w l → (∀ X, P X = matrixOrthogonalProjection l X) →
    ∀ g, StrictlyRaisesWeight w (g - 1) → transverseLog w l g = θ P g ∧ transverseLog w l g ∈ relativeOrthogonalComplement (lo w) l ∧ ex (-transverseLog w l g) * g ∈ expImage l ∧ (∀ k ∈ expImage l, transverseLog w l (g * k) = transverseLog w l g) ∧
      (∀ t, transverseLog w l (weightFlow w t * g * weightFlow w (-t)) = weightFlow w t * transverseLog w l g * weightFlow w (-t)) ∧ (size2 g ∈ relativeOrthogonalComplement (lo w) l → transverseLog w l g = size2 g) ∧
      ∀ m, IsAlgebraicallyClosedUnderAction w m → l ≤ m → g ∈ expImage m → transverseLog w l g ∈ m
def existsUnitJacobianMinor : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι], ∃ j : RealSquareMatrix ι → Submodule ℝ (RealSquareMatrix ι) → NNReal,
  (∀ B l, IsUnit B → 0 < j B l ∧ (subspaceVolume l).map (conjugateMatrix B) = j B l • subspaceVolume (conjugateSubspace2 B l)) ∧
  ∀ (Y : Type) [MeasurableSpace Y] (B : Y → RealSquareMatrix ι) l, Measurable B → (∀ y, IsUnit (B y)) → IsMeasurableSubspaceFamily l → IsMeasurableSubspaceFamily (fun y => conjugateSubspace2 (B y) (l y)) ∧ Measurable fun y => j (B y) (l y)
def CosetIntegrationProperties : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (w : ι → ℝ),
  (∀ R : ℝ, ∃ C : NNReal, ∀ l, IsAlgebraicallyClosedUnderAction w l → ∀ g, StrictlyRaisesWeight w (g - 1) → cosetLIntegral l ((ball 0 R).indicator 1) g ≤ C) ∧
  (∀ l l' φ, (∀ n, IsAlgebraicallyClosedUnderAction w (l n)) → IsAlgebraicallyClosedUnderAction w l' → SubspacesConvergeByProjection l l' → IsContinuousCompactlySupported φ → ContinuousOn (fun g => ∫ X, φ (g * ex X) ∂subspaceVolume l') (expImage (lo w)) ∧
    TendstoLocallyUniformlyOn (fun n g => ∫ X, φ (g * ex X) ∂subspaceVolume (l n)) (fun g => ∫ X, φ (g * ex X) ∂subspaceVolume l') atTop (expImage (lo w))) ∧
  ∀ l, IsAlgebraicallyClosedUnderAction w l → (∃ ρ : RealSquareMatrix ι → NNReal, Continuous ρ ∧ (∀ g, 0 < ρ g) ∧ ∀ g, StrictlyRaisesWeight w (g - 1) → cosetLIntegral l (ρ ·) g = 1) ∧
    ∀ (μ : Measure (RealSquareMatrix ι)) [SFinite μ] F φ, (∀ X ∈ l, μ.map (· * ex X) = μ) → Measurable F → Measurable φ →
      ∫⁻ g, F g * cosetLIntegral l φ g ∂μ = ∫⁻ g, cosetLIntegral l F g * φ g ∂μ
def AnalyticLduDecomposition : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (w : ι → ℝ), ∃ (O : Set (RealSquareMatrix ι)) (l d : RealSquareMatrix ι → RealSquareMatrix ι), IsOpen O ∧
  AnalyticOnNhd ℝ l O ∧ AnalyticOnNhd ℝ d O ∧ (∀ g : RealSquareMatrix ι, g.PosDef → g ∈ O) ∧
  (∀ g ∈ O, ∃ u, StrictlyRaisesWeight w (l g - 1) ∧ IsWeightPreservingUnit w (d g) ∧ StrictlyRaisesWeight (-w) (u - 1) ∧ g = l g * d g * u) ∧
  ∀ a b u, StrictlyRaisesWeight w (a - 1) → IsWeightPreservingUnit w b → StrictlyRaisesWeight (-w) (u - 1) → a * b * u ∈ O ∧ l (a * b * u) = a ∧ d (a * b * u) = b
def CountableTestFunctionFamily : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι], ∃ φ : ℕ → RealSquareMatrix ι → ℝ, (∀ i, IsContinuousCompactlySupported (φ i) ∧ 0 ≤ φ i) ∧
  (∀ ψ, IsContinuousCompactlySupported ψ → 0 ≤ ψ → ∃ j, ∀ ε > (0 : ℝ), ∃ i, ∀ g, |ψ g - φ i g| ≤ ε * φ j g) ∧
  (∀ (μ : ℕ → Measure (RealSquareMatrix ι)) μ', (∀ n, IsLocallyFiniteMeasure (μ n)) → IsLocallyFiniteMeasure μ' →
    (∀ i, Tendsto (fun n => ∫ g, φ i g ∂μ n) atTop (𝓝 (∫ g, φ i g ∂μ'))) → WeaklyConverges2 μ μ') ∧
  ∀ μ μ' : Measure (RealSquareMatrix ι), IsLocallyFiniteMeasure μ' → (∀ i, ∫⁻ g, ENNReal.ofReal (φ i g) ∂μ ≤ ∫⁻ g, ENNReal.ofReal (φ i g) ∂μ') → μ ≤ μ'
def CountableTestsForFlowInvariance : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι], ∃ φ : ℕ → RealSquareMatrix ι → ℝ, (∀ i, ContDiff ℝ 1 (φ i) ∧ HasCompactSupport (φ i)) ∧
  ∀ μ : Measure (RealSquareMatrix ι), IsLocallyFiniteMeasure μ → (∀ ξ : RealSquareMatrix ι → RealSquareMatrix ι, Continuous ξ → (∀ i, ∫ g, fderiv ℝ (φ i) g (ξ g) ∂μ = 0) →
      ∀ ψ : RealSquareMatrix ι → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ → ∫ g, fderiv ℝ ψ g (ξ g) ∂μ = 0) ∧
    ∀ (w : ι → ℝ) X, StrictlyRaisesWeight w X → ((∀ t : ℝ, μ.map (· * ex (t • X)) = μ) ↔ ∀ i, ∫ g, fderiv ℝ (φ i) g (g * X) ∂μ = 0)

def IsTaylorPolynomialAtZero {𝕜 κ : Type} [RCLike 𝕜] [Fintype κ] (f : (κ → 𝕜) → 𝕜) (D : ℕ) (p : MvPolynomial κ 𝕜) : Prop :=
  p.totalDegree ≤ D ∧ (fun x => f x - MvPolynomial.eval x p) =O[𝓝 0] fun x => ‖x‖ ^ (D + 1)
def TaylorPolynomialExistenceAndUniqueness : Prop := ∀ (𝕜 κ : Type) [RCLike 𝕜] [Fintype κ] (f : (κ → 𝕜) → 𝕜), (∀ D p q, IsTaylorPolynomialAtZero f D p → IsTaylorPolynomialAtZero f D q → p = q) ∧
  (AnalyticAt 𝕜 f 0 → (∀ D, ∃ p, IsTaylorPolynomialAtZero f D p) ∧ ((∀ D, IsTaylorPolynomialAtZero f D 0) → f =ᶠ[𝓝 0] 0)) ∧
  ∀ D D' p q m, IsTaylorPolynomialAtZero f D p → IsTaylorPolynomialAtZero f D' q → m.degree ≤ D → m.degree ≤ D' → p.coeff m = q.coeff m
def WeightedDecayIffJetExponents : Prop := ∀ (𝕜 κ : Type) [RCLike 𝕜] [Fintype κ] (u : κ → ℝ) (f : (κ → 𝕜) → 𝕜) (χ : ℝ), (∀ i, 0 < u i) → AnalyticAt 𝕜 f 0 →
  List.TFAE [∀ x : κ → 𝕜, Tendsto (fun t : ℝ => Real.exp (χ * t) • f fun i => Real.exp (-(u i * t)) • x i) atTop (𝓝 0),
    TendstoLocallyUniformly (fun (t : ℝ) (x : κ → 𝕜) => Real.exp (χ * t) • f fun i => Real.exp (-(u i * t)) • x i) 0 atTop,
    ∀ D p, IsTaylorPolynomialAtZero f D p → ∀ m ∈ p.support, χ < m.sum fun i k => k * u i]
def AnalyticDeterminationAndConjugation : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (w : ι → ℝ) (l : Submodule ℝ (RealSquareMatrix ι)) (m : Measure (RealSquareMatrix ι)), IsAlgebraicallyClosedUnderAction w l → IsAnalyticallyDeterminingOnExpImage l m →
  (∀ O ∈ 𝓝 (1 : RealSquareMatrix ι), m O ≠ 0) ∧ (∀ f, IsPolynomialInMatrixEntries f → (∀ᶠ g in 𝓝[expImage l] 1, f g = 0) → ∀ g ∈ expImage l, f g = 0) ∧
  (∀ O ∈ 𝓝 (1 : RealSquareMatrix ι), ∀ᶠ g in 𝓝[expImage l] 1, ∀ φ : RealSquareMatrix ι → ℝ, AnalyticOnNhd ℝ φ O → (∀ᵐ g ∂m, g ∈ O → φ g = 0) → φ g = 0) ∧
  ∀ A, IsWeightPreservingUnit w A → IsAnalyticallyDeterminingOnExpImage (conjugateSubspace2 A l) (m.map (conjugateMatrix A))

end Bound2.G
