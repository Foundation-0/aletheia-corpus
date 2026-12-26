/- Reading edition
Studies matrix cocycles over shift skew products with invariant measure families on
unipotent groups, showing maximal invariance forces coupling maps to preserve leaf groups
by ruling out tagged limits.
-/

import P.AdditionalResults.U.UnipotentExpLogAndGaussianMeasures

set_option autoImplicit false
noncomputable section
def Bound2.prepend {I : Type} (i : I) (α : ℕ → I) : ℕ → I := fun n => Nat.casesOn n i α
namespace Bound2.G
open MeasureTheory ProbabilityTheory Filter Topology Metric Set
open scoped Matrix.Norms.Elementwise

variable {ι : Type} [Fintype ι] [DecidableEq ι] {Y : Type} [MeasurableSpace Y]
def SkewProductSymbolIndependence : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (Y Z I : Type) [MeasurableSpace Y] [StandardBorelSpace Y] [MeasurableSpace Z]
  [StandardBorelSpace Z] [Countable I] (P : Measure Y) [IsProbabilityMeasure P] (T : Y ≃ᵐ Y) (x : Y → Z) (a : Z → I) (S : Z → Z) (p : I → ℝ)
  (A : Z → RealSquareMatrix ι) (v : Y → Submodule ℝ (ι → ℝ)), MeasurePreserving T P P → Measurable x → Measurable S → (∀ i, MeasurableSet {z | a z = i}) →
    Function.Injective (fun z => (a z, S z)) → (∀ᵐ y ∂P, x (T y) = S (x y)) →
    (∀ i D, MeasurableSet D → P.real {y | a (x y) = i ∧ x (T y) ∈ D} = p i * P.real (x ⁻¹' D)) → Summable (fun i => p i * Real.log (p i)) →
    Measurable A → HasSubexponentialNormalizedCocycleGrowth P T 0 (A ∘ x) → IsLogIntegrableWithInverse P (A ∘ x) → IsMeasurableSubspaceFamily v → (∀ᵐ y ∂P, (v y).map (A (x y)).mulVecLin = v (T y)) →
    ∀ i (c : ℕ → ι → ℝ) (D : Set (Z × (ℕ → ℝ))), MeasurableSet D →
      P.real {y | a (x y) = i ∧ (x (T y), fun k => infDist (c k) (v (T y) : Set (ι → ℝ))) ∈ D} =
        p i * P.real {y | (x y, fun k => infDist (c k) (v y : Set (ι → ℝ))) ∈ D}

structure WeightedSkewProduct (w : ι → ℝ) where
  Ξ : Type
  I : Type
  [instField5 : MeasurableSpace Ξ] [instAlgebra7 : StandardBorelSpace Ξ] [instMeasurableI : MeasurableSpace I] [instCountable : Countable I] [instDiscrete : DiscreteMeasurableSpace I]
  τ : Measure Ξ
  p : Measure I
  [hPiTau : IsProbabilityMeasure τ] [pp : IsProbabilityMeasure p]
  S : Ξ × I ≃ᵐ Ξ
  inv : MeasurePreserving S (τ.prod p) τ
  A : Ξ × I → RealSquareMatrix ι
  u : Ξ × I → RealSquareMatrix ι
  s : Ξ × (ℕ → I) → RealSquareMatrix ι
  measurable3 : Measurable A ∧ Measurable u ∧ Measurable s
  lo : (∀ z, IsWeightPreservingUnit w (A z) ∧ StrictlyRaisesWeight w (u z - 1)) ∧ ∀ y, StrictlyRaisesWeight w (s y - 1)
attribute [instance] WeightedSkewProduct.instField5 WeightedSkewProduct.instAlgebra7 WeightedSkewProduct.instMeasurableI WeightedSkewProduct.instCountable WeightedSkewProduct.instDiscrete WeightedSkewProduct.hPiTau WeightedSkewProduct.pp
variable {w : ι → ℝ} (L : WeightedSkewProduct w)
abbrev WeightedSkewProduct.CoordinateFamily := L.Ξ × (ℕ → L.I)
def WeightedSkewProduct.μ : Measure (ℕ → L.I) := Measure.infinitePi fun _ => L.p
def WeightedSkewProduct.P : Measure L.CoordinateFamily := L.τ.prod L.μ
def WeightedSkewProduct.T (y : L.CoordinateFamily) : L.CoordinateFamily := (L.S (y.1, y.2 0), fun n => y.2 (n + 1))
def WeightedSkewProduct.a (y : L.CoordinateFamily) : RealSquareMatrix ι := L.A (y.1, y.2 0)
def WeightedSkewProduct.Φ (z : L.Ξ × L.I) (g : RealSquareMatrix ι) : RealSquareMatrix ι := L.u z * L.A z * g * (L.A z)⁻¹
def WeightedSkewProduct.IsAdmissibleSkewProduct : Prop := HasSubexponentialNormalizedCocycleGrowth L.P L.T w L.a ∧ (∀ᵐ y ∂L.P, L.s (L.T y) = L.Φ (y.1, y.2 0) (L.s y)) ∧
  ∃ G, (∀ᵐ y ∂L.P, y ∈ G) ∧ InjOn (fun y : L.CoordinateFamily => (y.1, L.s y)) G
def WeightedSkewProduct.IsEquivariantLieSubspaceFamily (v : L.CoordinateFamily → Submodule ℝ (RealSquareMatrix ι)) : Prop := IsMeasurableSubspaceFamily v ∧ ∀ᵐ y ∂L.P, IsAlgebraicallyClosedUnderAction w (v y) ∧ v (L.T y) = conjugateSubspace2 (L.a y) (v y)

def ConditionalMeasuresDetermineLieSubspaces : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (w : ι → ℝ) (L : WeightedSkewProduct w) (π : L.CoordinateFamily → ℝ) (c : Kernel (L.Ξ × ℝ) (ℕ → L.I))
  [IsMarkovKernel c] (G : Set L.CoordinateFamily), L.IsAdmissibleSkewProduct → Measurable π → (L.P.map fun y => (y.1, π y)).compProd c = L.P.map (fun y => ((y.1, π y), y.2)) →
    (∀ᵐ y ∂L.P, y ∈ G) → (∀ y ∈ G, ∀ y' ∈ G, y.1 = y'.1 → y.2 0 = y'.2 0 → (π y = π y' ↔ π (L.T y) = π (L.T y'))) →
    ∃ v : L.Ξ × ℝ → Submodule ℝ (RealSquareMatrix ι), IsMeasurableSubspaceFamily v ∧ L.IsEquivariantLieSubspaceFamily (fun y => v (y.1, π y)) ∧
      ∀ᵐ y ∂L.P, IsAnalyticallyDeterminingOnExpImage (v (y.1, π y)) ((c (y.1, π y)).map fun x => (L.s y)⁻¹ * L.s (y.1, x))

structure LeafKernelData where
  l : L.Ξ → Submodule ℝ (RealSquareMatrix ι)
  n : L.Ξ → Submodule ℝ (RealSquareMatrix ι)
  m : L.Ξ → Submodule ℝ (RealSquareMatrix ι)
  σ : Kernel L.Ξ (RealSquareMatrix ι)
  lam : Kernel L.Ξ (RealSquareMatrix ι)
  κ : Kernel (L.Ξ × RealSquareMatrix ι) (RealSquareMatrix ι)
  e : L.Ξ × L.I → NNReal
  sf : IsSFiniteKernel σ ∧ IsSFiniteKernel lam ∧ IsSFiniteKernel κ ∧ Measurable e
  hSteps3 : L.IsEquivariantLieSubspaceFamily (l ·.1) ∧ L.IsEquivariantLieSubspaceFamily (n ·.1) ∧ L.IsEquivariantLieSubspaceFamily (m ·.1) ∧ ∀ ξ, l ξ ≤ n ξ ∧ n ξ ≤ m ξ
  eqv : ∀ᵐ z ∂L.τ.prod L.p, L.p {z.2} • σ (L.S z) = (σ z.1).map (L.Φ z) ∧ 0 < e z ∧
    ∀ g, κ (L.S z, L.Φ z g) = e z • (κ (z.1, g)).map (L.Φ z)
  pt : ∀ᵐ y ∂L.P, L.μ.map (fun x => L.s (y.1, x)) ≤ σ y.1 ∧ (∃ O ∈ 𝓝 (L.s y), σ y.1 O = L.μ.map (fun x => L.s (y.1, x)) O) ∧
    IsAnalyticallyDeterminingOnExpImage (m y.1) ((σ y.1).map ((L.s y)⁻¹ * ·)) ∧ IsAnalyticallyDeterminingOnExpImage (l y.1) ((κ (y.1, L.s y)).map ((L.s y)⁻¹ * ·))
  hLamInvariant : ∀ᵐ ξ ∂L.τ, IsLocallyFiniteMeasure (lam ξ) ∧ (∀ X ∈ l ξ, (lam ξ).map (· * ex X) = lam ξ ∧ ∀ g, κ (ξ, g * ex X) = κ (ξ, g)) ∧
    (∀ g, ∀ᵐ g' ∂κ (ξ, g), StrictlyRaisesWeight w (g - 1) ∧ ∃ X ∈ l ξ, g' = g * ex X) ∧ (∀ᵐ g ∂lam ξ, κ (ξ, g) ≠ 0) ∧ (∀ R, ∃ C : NNReal, ∀ g, κ (ξ, g) (ball 0 R) ≤ C) ∧
    ∀ F φ, Measurable F → Measurable φ → ∫⁻ g, F g * cosetLIntegral (l ξ) φ g ∂σ ξ = ∫⁻ g, φ g * ∫⁻ g', F g' ∂κ (ξ, g) ∂lam ξ
variable {L}
def LeafKernelData.IsInvarianceSaturated (H : LeafKernelData L) : Prop := ∀ᵐ ξ ∂L.τ, ∀ X ∈ H.n ξ, (∀ t : ℝ, (H.lam ξ).map (· * ex (t • X)) = H.lam ξ) → X ∈ H.l ξ
def LeafKernelData.Over (K H : LeafKernelData L) : Prop := K.n = H.n ∧ K.m = H.m ∧ K.σ = H.σ ∧ K.lam = H.lam ∧
  ∀ᵐ ξ ∂L.τ, H.l ξ ≤ K.l ξ ∧ ∀ g, K.κ (ξ, g) = (subspaceVolume (relativeOrthogonalComplement (K.l ξ) (H.l ξ))).bind fun v => H.κ (ξ, g * ex v)
def uniformFromCore : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (w : ι → ℝ) (L : WeightedSkewProduct w) (H : LeafKernelData L), L.IsAdmissibleSkewProduct → ∃ K : LeafKernelData L, K.Over H ∧ K.IsInvarianceSaturated
def UniformLeafKernelApproximation : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (w : ι → ℝ) (L : WeightedSkewProduct w) (K : LeafKernelData L), L.IsAdmissibleSkewProduct → ∀ η > (0 : ENNReal),
  ∃ G, MeasurableSet G ∧ L.P Gᶜ ≤ η ∧ ∀ (ψ : RealSquareMatrix ι → ℝ) (R : ℝ), Continuous ψ → HasCompactSupport ψ → ∀ ε > (0 : ENNReal), ∃ c₀, ∀ c ≥ c₀,
    ∀ y ∈ G, L.T^[c] y ∈ G → ∫⁻ g in ball 0 R, ‖∫ h, ψ ((L.s y)⁻¹ * h) ∂K.κ (y.1, L.s y * (natCocycle L.T L.a c y)⁻¹ * g * natCocycle L.T L.a c y) -
      ∫ h, ψ ((L.s y)⁻¹ * h) ∂K.κ (y.1, L.s y)‖ₑ ∂(K.lam (L.T^[c] y).1).map ((L.s (L.T^[c] y))⁻¹ * ·) ≤ ε

structure Pair (K : LeafKernelData L) where
  Q : Measure (L.CoordinateFamily × L.CoordinateFamily)
  b : L.CoordinateFamily → RealSquareMatrix ι
  D : L.CoordinateFamily → NNReal
  Γ : L.CoordinateFamily × L.CoordinateFamily → RealSquareMatrix ι → RealSquareMatrix ι
  inv : Measure.QuasiMeasurePreserving (Prod.map L.T L.T) Q Q ∧ Q.map Prod.fst = L.P ∧ Q.map Prod.swap = Q
  measurable3 : Measurable b ∧ Measurable D ∧ ∀ y, IsWeightPreservingUnit w (b y) ∧ 0 < D y
  hAsymm : ∀ F : L.CoordinateFamily → ℝ, Measurable F → TendstoInMeasure Q (fun n z => F (L.T^[n] z.1) - F (L.T^[n] z.2)) atTop 0
  hAeConj : ∀ᵐ z ∂Q, z.1.2 = z.2.2 ∧ (b (L.T z.1))⁻¹ * L.a z.1 * b z.1 = (b (L.T z.2))⁻¹ * L.a z.2 * b z.2 ∧
    (∀ v ∈ [K.l, K.n, K.m], conjugateSubspace2 (b z.1)⁻¹ (v z.1.1) = conjugateSubspace2 (b z.2)⁻¹ (v z.2.1)) ∧
    K.e (z.1.1, z.1.2 0) * D (L.T z.1) / D z.1 = K.e (z.2.1, z.2.2 0) * D (L.T z.2) / D z.2
  indicatorWeight : ∀ᵐ z ∂Q, let M := expImage (conjugateSubspace2 (b z.1)⁻¹ (K.m z.1.1))
    AnalyticAt ℝ (Γ z) 1 ∧ (∀ g ∈ M, Tendsto (fun t => weightFlow w t * Γ z (weightFlow w (-t) * g * weightFlow w t) * weightFlow w (-t)) atTop (𝓝 g)) ∧
    (∀ᶠ g in 𝓝[M] 1, g⁻¹ * Γ z g ∈ expImage (conjugateSubspace2 (b z.1)⁻¹ (K.n z.1.1)) ∧ Γ z.swap (Γ z g) = g) ∧
    ∃ O ∈ 𝓝 (1 : RealSquareMatrix ι), ∀ᵐ x ∂L.μ, (b z.2)⁻¹ * (L.s z.2)⁻¹ * L.s (z.2.1, x) * b z.2 ∈ O →
      Γ z ((b z.2)⁻¹ * (L.s z.2)⁻¹ * L.s (z.2.1, x) * b z.2) = (b z.1)⁻¹ * (L.s z.1)⁻¹ * L.s (z.1.1, x) * b z.1
def Pair.GridBoundary {K : LeafKernelData L} (Z : Pair K) : Prop :=
  ∀ᵐ z ∂Z.Q, ∀ᶠ g in 𝓝[expImage (conjugateSubspace2 (Z.b z.1)⁻¹ (K.l z.1.1))] 1, Z.Γ z g ∈ expImage (conjugateSubspace2 (Z.b z.1)⁻¹ (K.l z.1.1))
def PairPreservesLeafGroup : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (w : ι → ℝ) (L : WeightedSkewProduct w) (K : LeafKernelData L) (Z : Pair K), L.IsAdmissibleSkewProduct → K.IsInvarianceSaturated → Z.GridBoundary

def ExponentialGrowthPathSelection : Prop := ∀ (J : Type) [Fintype J] (ρ j : J → ℝ) (i₀ : J), (∀ i, 0 < ρ i ∧ ρ i < j i) → ∃ c > (0 : ℝ), ∃ k : ℕ, ∀ ε ∈ Ioo 0 c,
  ∀ (N : J → ℕ → ℕ → ℝ) (C : ℕ → ℝ), (∀ n, 1 ≤ C n) → (∀ i a b, 0 ≤ N i a b) → 0 < N i₀ 0 0 →
    (∀ i (a b a' b' : ℕ), N i a' b' ≤ C a * C b * C a' * C b' *
      Real.exp (ρ i * (b' - b) - j i * (a' - a) + ε * (|(a' : ℝ) - a| + |(b' : ℝ) - b|)) * N i a b) →
    ∃ b : ℕ → ℕ, ∀ᶠ a : ℕ in atTop, (1 + c) * a ≤ b a ∧ ρ i₀ * b a ≤ 2 * j i₀ * a ∧ b a ≤ b (a + 1) ∧ b a < b (a + k) ∧
      (∀ i, c * N i a (b a) ≤ C a * C (b a)) ∧ ∃ i, 1 ≤ C a * C (b a) * N i a (b a)
def InvariantDirectionRigidity : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (w : ι → ℝ) (L : WeightedSkewProduct w) (K : LeafKernelData L), L.IsAdmissibleSkewProduct → K.IsInvarianceSaturated → ∀ᵐ y ∂L.P,
  ∀ ξ : RealSquareMatrix ι → RealSquareMatrix ι, (∀ i j, IsPolynomialInMatrixEntries (ξ · i j)) → (∀ g ∈ expImage (K.m y.1), ξ g ∈ K.n y.1 ∧
      Tendsto (fun t => weightFlow w (-t) * ξ (weightFlow w t * g * weightFlow w (-t)) * weightFlow w t) atTop (𝓝 0)) →
    (∀ φ : RealSquareMatrix ι → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → ∫ g, fderiv ℝ φ g (g * ξ g) ∂(K.lam y.1).map ((L.s y)⁻¹ * ·) = 0) →
    ∀ g ∈ expImage (K.m y.1), ξ g ∈ K.l y.1
structure Preperiodic (L : WeightedSkewProduct w) where
  l : L.Ξ → Submodule ℝ (RealSquareMatrix ι)
  n : L.Ξ → Submodule ℝ (RealSquareMatrix ι)
  m : L.Ξ → Submodule ℝ (RealSquareMatrix ι)
  t : Kernel (L.Ξ × RealSquareMatrix ι) (ℕ → L.I)
  e : L.I → NNReal
  IsPrimrecBoundedIndex : Set (L.Ξ × RealSquareMatrix ι)
  O : L.Ξ → Set (RealSquareMatrix ι)
  r : L.CoordinateFamily → NNReal
  sf : IsSFiniteKernel t ∧ MeasurableSet IsPrimrecBoundedIndex ∧ Measurable r ∧ ∀ i, 0 < e i
  hSteps3 : L.IsEquivariantLieSubspaceFamily (l ·.1) ∧ L.IsEquivariantLieSubspaceFamily (n ·.1) ∧ L.IsEquivariantLieSubspaceFamily (m ·.1) ∧ ∀ ξ, l ξ ≤ n ξ ∧ n ξ ≤ m ξ
  eqv : ∀ᵐ z ∂L.τ.prod L.p, O (L.S z) ⊆ L.Φ z '' O z.1 ∧ (∀ᵐ x ∂L.μ, x 0 ≠ z.2 → L.Φ z (L.s (z.1, x)) ∉ O (L.S z)) ∧ ∀ g,
    ((L.S z, L.Φ z g) ∈ IsPrimrecBoundedIndex ↔ (z.1, g) ∈ IsPrimrecBoundedIndex) ∧ t (L.S z, L.Φ z g) = e z.2 • ((t (z.1, g)).restrict {x | x 0 = z.2}).map (fun x k => x (k + 1)) ∧
      ∀ᵐ x ∂t (z.1, g), (x 0 = z.2 → L.s (L.T (z.1, x)) = L.Φ z (L.s (z.1, x))) ∧ (x 0 ≠ z.2 → L.Φ z (L.s (z.1, x)) ∉ O (L.S z))
  cos : ∀ᵐ ξ ∂L.τ, ∀ g, t (ξ, g) univ < ⊤ ∧ (∀ X ∈ l ξ, t (ξ, g * ex X) = t (ξ, g) ∧ ((ξ, g) ∈ IsPrimrecBoundedIndex → (ξ, g * ex X) ∈ IsPrimrecBoundedIndex)) ∧
    ∀ᵐ x ∂t (ξ, g), (ξ, g) ∈ IsPrimrecBoundedIndex ∧ ∃ X ∈ l ξ, L.s (ξ, x) = g * ex X
  sym : ∀ F : L.CoordinateFamily × (ℕ → L.I) → ENNReal, Measurable F →
    ∫⁻ y, ∫⁻ x, F (y, x) ∂t (y.1, L.s y) ∂L.P = ∫⁻ y, ∫⁻ x, F ((y.1, x), y.2) ∂t (y.1, L.s y) ∂L.P
  pt : ∀ᵐ y ∂L.P, 0 < r y ∧ (y.1, L.s y) ∈ IsPrimrecBoundedIndex ∧ ball (L.s y) (r y) ⊆ O y.1 ∧
    (∀ g ∈ ball (L.s y) (r y), (y.1, g) ∈ IsPrimrecBoundedIndex → r y ≤ t (y.1, g) univ ∧ r y * t (y.1, g) {x | L.s (y.1, x) ∈ ball (L.s y) (r y)} ≤ 1) ∧
    IsAnalyticallyDeterminingOnExpImage (m y.1) (L.μ.map fun x => (L.s y)⁻¹ * L.s (y.1, x)) ∧ IsAnalyticallyDeterminingOnExpImage (l y.1) ((t (y.1, L.s y)).map fun x => (L.s y)⁻¹ * L.s (y.1, x))
def ExistsLeafKernelDataOfLocalKernels : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (w : ι → ℝ) (L : WeightedSkewProduct w) (Z : Preperiodic L), L.IsAdmissibleSkewProduct → ∃ H : LeafKernelData L,
  H.l = Z.l ∧ H.n = Z.n ∧ H.m = Z.m ∧ (∀ z, H.e z = Z.e z.2) ∧ ∀ᵐ y ∂L.P, (∀ᵐ g ∂H.lam y.1, (y.1, g) ∈ Z.IsPrimrecBoundedIndex) ∧ ∀ g,
    (H.κ (y.1, g)).restrict (ball (L.s y) (Z.r y)) = ((Z.t (y.1, g)).map fun x => L.s (y.1, x)).restrict (ball (L.s y) (Z.r y))
def LeafKernelData.HasTaggedLimit2 (K : LeafKernelData L) (y₁ y₂ : L.CoordinateFamily) : Prop := ∃ (c : Submodule ℝ (RealSquareMatrix ι)) (X Φ : RealSquareMatrix ι → RealSquareMatrix ι → RealSquareMatrix ι),
  c ⊓ K.l y₂.1 = ⊥ ∧ c ⊔ K.l y₂.1 = K.m y₂.1 ∧ (∀ v ∈ c, ∀ t, weightFlow w t * v * weightFlow w (-t) ∈ c) ∧
  (∀ i j, ∃ p : MvPolynomial (ι × ι ⊕ ι × ι) ℝ, ∀ h v, X h v i j = MvPolynomial.eval (Sum.elim (fun a => h a.1 a.2) fun a => v a.1 a.2) p) ∧
  (∀ v ∈ c, X 1 v = 0) ∧ (∃ h ∈ expImage (K.l y₁.1), ∃ v ∈ c, X h v ≠ 0) ∧
  (∀ h ∈ expImage (K.l y₁.1), Measurable (Φ h) ∧ ∀ v ∈ c, X h v ∈ c ∧ ex (-v) * ex (v + X h v) ∈ expImage (K.n y₂.1) ∧
    Tendsto (fun t => weightFlow w (-t) * X h (weightFlow w t * v * weightFlow w (-t)) * weightFlow w t) atTop (𝓝 0) ∧ ∀ k ∈ expImage (K.l y₂.1), Φ h (ex v * k) = ex (v + X h v) * k) ∧
  ∀ᵐ h ∂(K.κ (y₁.1, L.s y₁)).map ((L.s y₁)⁻¹ * ·),
    ((K.lam y₂.1).map ((L.s y₂)⁻¹ * ·)).map (Φ h) = (K.lam y₂.1).map ((L.s y₂)⁻¹ * ·)
def ExistsTaggedLimitPairOfFailure : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (w : ι → ℝ) (L : WeightedSkewProduct w) (K : LeafKernelData L) (Z : Pair K) (G : Set L.CoordinateFamily), L.IsAdmissibleSkewProduct → ¬ Z.GridBoundary →
  (∀ᵐ y ∂L.P, y ∈ G) → ∃ y₁ ∈ G, ∃ y₂ ∈ G, K.HasTaggedLimit2 y₁ y₂
def NoTaggedLimitsOnConullSet : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (w : ι → ℝ) (L : WeightedSkewProduct w) (K : LeafKernelData L), L.IsAdmissibleSkewProduct → K.IsInvarianceSaturated →
  ∃ G : Set L.CoordinateFamily, (∀ᵐ y ∂L.P, y ∈ G) ∧ ∀ y₁ ∈ G, ∀ y₂ ∈ G, ¬ K.HasTaggedLimit2 y₁ y₂
theorem pair_preserves_leaf_group_of_no_tagged_limits (a : ExistsTaggedLimitPairOfFailure) (b : NoTaggedLimitsOnConullSet) : PairPreservesLeafGroup := fun ι _ _ w L K Z hL hK => by
  by_contra hn
  obtain ⟨G, hG, h⟩ := b ι w L K hL hK
  obtain ⟨y₁, h₁, y₂, h₂, hl⟩ := a ι w L K Z G hL hn hG
  exact h y₁ h₁ y₂ h₂ hl

structure PairedData (H : LeafKernelData L) extends Pair H where
  realMeasure : Measure ℝ
  ρ : Measure ((ℕ → L.I) × ℝ)
  Θ : ℝ × (ℕ → L.I) × ℝ → L.CoordinateFamily
  pa : L.Ξ → ℝ
  pr : IsProbabilityMeasure realMeasure ∧ IsProbabilityMeasure ρ ∧ Measurable pa ∧ MeasurePreserving Θ (realMeasure.prod ρ) L.P ∧
    Q = ((realMeasure.prod realMeasure).prod ρ).map fun z => (Θ (z.1.1, z.2), Θ (z.1.2, z.2))
  dep : (∀ᵐ z ∂realMeasure.prod ρ, pa (Θ z).1 = z.1 ∧ (Θ z).2 = z.2.1) ∧ (∀ y, D y = 1) ∧
    ∀ ξ other3 x, pa ξ = pa other3 → L.s (ξ, x) = L.s (other3, x) ∧ b (ξ, x) = b (other3, x) ∧ H.m ξ = H.m other3
  all : ∀ v, L.IsEquivariantLieSubspaceFamily v → ∀ᵐ z ∂Q, conjugateSubspace2 (b z.1)⁻¹ (v z.1) = conjugateSubspace2 (b z.2)⁻¹ (v z.2)
def orthogonalComplementPairingDet {e : ℕ} (h : Submodule ℝ (RealSquareMatrix ι)) (X : Fin e × Bool → RealSquareMatrix ι) : ℝ := Matrix.det (Matrix.of fun i j =>
  inner ℝ ((h.comap euclideanToMatrix)ᗮ.starProjection (WithLp.toLp 2 fun a => X (i, true) a.1 a.2)) (WithLp.toLp 2 fun a => X (j, false) a.1 a.2))
def projectedMatrixUnit (l : Submodule ℝ (RealSquareMatrix ι)) (a : ι × ι) : RealSquareMatrix ι := matrixOrthogonalProjection l (Matrix.single a.1 a.2 1)
def PairLeafAndDeterminantInvariance : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (w : ι → ℝ) (L : WeightedSkewProduct w) (H K : LeafKernelData L) (Z : PairedData H), L.IsAdmissibleSkewProduct → K.Over H → K.IsInvarianceSaturated →
  (∀ᵐ z ∂Z.Q, ∀ᶠ g in 𝓝[expImage (conjugateSubspace2 (Z.b z.1)⁻¹ (K.l z.1.1))] 1, Z.Γ z g ∈ expImage (conjugateSubspace2 (Z.b z.1)⁻¹ (K.l z.1.1))) ∧
  ∃ (c : Kernel L.Ξ L.Ξ) (t : Kernel L.CoordinateFamily (ℕ → L.I)) (m : L.CoordinateFamily → ℝ), IsMarkovKernel c ∧ IsMarkovKernel t ∧ Measurable m ∧ (∀ y, 0 < m y) ∧
    (L.τ.compProd c).map Prod.swap = L.τ.compProd c ∧ (∀ᵐ ξ ∂L.τ, ∀ᵐ other3 ∂c ξ, Z.pa other3 = Z.pa ξ ∧ K.l other3 = K.l ξ ∧ c other3 = c ξ) ∧
    (L.P.compProd t).map (fun z => (z.1.1, z.2)) = L.P ∧ (∀ᵐ y ∂L.P, IsAnalyticallyDeterminingOnExpImage (K.l y.1) ((t y).map fun x => (L.s y)⁻¹ * L.s (y.1, x))) ∧
    ∀ᵐ z ∂Z.Q, ∃ O ∈ 𝓝 (L.s z.2), ∀ᵐ x ∂t z.2, L.s (z.2.1, x) ∈ O →
      let B := Z.b (z.1.1, x) * (Z.b (z.2.1, x))⁻¹ * Z.b z.2 * (Z.b z.1)⁻¹
      conjugateSubspace2 B (K.l z.1.1) = K.l z.1.1 ∧ ∀ e, let ν := (c z.1.1).restrict {ξ | Module.finrank ℝ (K.l ξ) = Module.finrank ℝ (H.l ξ) + e}
        ν.map (fun ξ (a : Fin e × Bool → ι × ι) => orthogonalComplementPairingDet (H.l ξ) (fun i => conjugateMatrix B (projectedMatrixUnit (K.l z.1.1) (a i))) / m (ξ, z.1.2) ^ 2) =
          ν.map fun ξ (a : Fin e × Bool → ι × ι) => orthogonalComplementPairingDet (H.l ξ) (fun i => projectedMatrixUnit (K.l z.1.1) (a i)) / m (ξ, z.1.2) ^ 2

end Bound2.G
