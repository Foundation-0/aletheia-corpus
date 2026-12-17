/- Reading edition
Defines theta coordinates, symplectic Lie domains, special points and Galois transport,
then formulates the geometric, arithmetic and counting hypotheses for Zilber–Pink.
-/

import P.Siegel.S.SiegelModularAtypicalSetting

noncomputable section
namespace Siegel2
open Matrix Complex MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

abbrev SymplecticIndex (g : ℕ) := Fin g ⊕ Fin g
abbrev Lie (g : ℕ) := LieSubalgebra ℚ (MatrixFamily g ℚ)
abbrev LayeredIndex (g M : ℕ) := SymplecticIndex g → Fin M
abbrev TensorMatrix (g : ℕ) (R : Type) := Matrix (SymplecticIndex g × SymplecticIndex g) (SymplecticIndex g × SymplecticIndex g) R
variable {g : ℕ}

def ex (z : ℂ) : ℂ := exp (2 * Real.pi * I * z)
def exceptionRateNNReal (τ : CoordinateFamily g) (y : SymplecticIndex g → ℚ) : ℂ :=
  ∑' n : Fin g → ℤ, let a : Fin g → ℂ := fun j => -(y (.inr j) : ℂ)
    let u : Fin g → ℂ := fun j => n j + a j
    let b : Fin g → ℂ := fun j => (y (.inl j) : ℂ)
    ex (u ⬝ᵥ τ *ᵥ u / 2 + u ⬝ᵥ b - a ⬝ᵥ b / 2)
def thetaConstantAtLevel (M : ℕ) (τ : CoordinateFamily g) (c : LayeredIndex g M) : ℂ := exceptionRateNNReal τ fun i => ((c i : ℕ) : ℚ) / M
def thetaFormsWithCoeffs (K : Set ℂ) (M : ℕ) : Set (CoordinateFamily g → ℂ) :=
  {f | ∃ (k : ℕ) (P : MvPolynomial (LayeredIndex g M) ℂ), P.IsHomogeneous k ∧ (∀ m, P.coeff m ∈ K) ∧
    f = fun τ => eval (thetaConstantAtLevel M τ) P}
def thetaForms (M : ℕ) : Set (CoordinateFamily g → ℂ) := thetaFormsWithCoeffs Set.univ M
def NonzeroScalarProportional {κ : Type} (x y : κ → ℂ) : Prop := ∃ s : ℂ, s ≠ 0 ∧ y = s • x
def diagonal_equalizer_stable (g M : ℕ) : Subgroup (SubFamily g) :=
  Subgroup.closure {γ | ∀ τ ∈ siegelProof g, NonzeroScalarProportional (thetaConstantAtLevel M τ) (thetaConstantAtLevel M (act2 γ.1 τ))}
def orbitSet (Γ : Subgroup (SubFamily g)) (X : Set (CoordinateFamily g)) : Set (CoordinateFamily g) := {τ | ∃ γ ∈ Γ, ∃ τ' ∈ X, τ = act2 γ.1 τ'}
def EventuallyOnPositiveMultiples (P : ℕ → Prop) : Prop := ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M, 0 < M → M₀ ∣ M → P M
def valueRatio (M : ℕ) (c₀ : LayeredIndex g M) (τ : CoordinateFamily g) (c : LayeredIndex g M) : ℂ := thetaConstantAtLevel M τ c / thetaConstantAtLevel M τ c₀
def BoundedAlgebraicDegree (F : Subfield ℂ) (M d : ℕ) (τ : CoordinateFamily g) : Prop :=
  ∃ L : IntermediateField F ℂ, FiniteDimensional F L ∧ Module.finrank F L ≤ d ∧
    ∀ c₀ c, valueRatio M c₀ τ c ∈ L
def rationalSymplecticAction (α : MatrixFamily g ℚ) (τ : CoordinateFamily g) : CoordinateFamily g :=
  ((α.map (Rat.cast : ℚ → ℂ)).toBlocks₁₁ * τ + (α.map (Rat.cast : ℚ → ℂ)).toBlocks₁₂) *
    ((α.map (Rat.cast : ℚ → ℂ)).toBlocks₂₁ * τ + (α.map (Rat.cast : ℚ → ℂ)).toBlocks₂₂)⁻¹
def IsReduced3 (c : ℝ) (τ : CoordinateFamily g) : Prop :=
  τ ∈ siegelProof g ∧ (∀ i, c ≤ (τ i i).im) ∧ (∀ i j, c * |(τ i j).im| ≤ (τ i i).im) ∧
    (∀ m : Fin g → ℝ, c * ∑ i, (τ i i).im * m i ^ 2 ≤ m ⬝ᵥ τ.map im *ᵥ m) ∧ ∀ i j, |(τ i j).re| ≤ 1 / 2

def hcLe2 (τ : CoordinateFamily g) : MatrixFamily g ℝ :=
  fromBlocks (τ.map re * (τ.map im)⁻¹) (-(τ.map im + τ.map re * (τ.map im)⁻¹ * τ.map re))
    (τ.map im)⁻¹ (-((τ.map im)⁻¹ * τ.map re))
def toR (A : MatrixFamily g ℚ) : MatrixFamily g ℝ := A.map (Rat.cast : ℚ → ℝ)
def intToRat (A : MatrixFamily g ℤ) : MatrixFamily g ℚ := A.map (Int.cast : ℤ → ℚ)
def IsInfinitesimallySymplectic {R : Type} [CommRing R] (A : MatrixFamily g R) : Prop := Aᵀ * J (Fin g) R + J (Fin g) R * A = 0
def IsSymplecticLieSubalgebra (𝔩 : Lie g) : Prop := ∀ A ∈ 𝔩, IsInfinitesimallySymplectic A
abbrev project2 (𝔩 : Lie g) : Submodule ℝ (MatrixFamily g ℝ) := realSpan2 (𝔩 : Set (MatrixFamily g ℚ))
def TorsionMatrixCompatibility (𝔩 : Lie g) (τ : CoordinateFamily g) : Prop :=
  τ ∈ siegelProof g ∧ IsSymplecticLieSubalgebra 𝔩 ∧ ∀ A ∈ 𝔩, hcLe2 τ * toR A - toR A * hcLe2 τ ∈ project2 𝔩
def anticommutingSubmodule (τ : CoordinateFamily g) : Submodule ℝ (MatrixFamily g ℝ) :=
  LinearMap.ker (LinearMap.mulLeft ℝ (hcLe2 τ) + LinearMap.mulRight ℝ (hcLe2 τ))
def lieLocus (𝔩 : Lie g) (τ₀ : CoordinateFamily g) : Set (CoordinateFamily g) := {τ ∈ siegelProof g | hcLe2 τ - hcLe2 τ₀ ∈ project2 𝔩}
def hFinMod (𝔩 : Lie g) (τ : CoordinateFamily g) : ℕ := Module.finrank ℝ ↥(project2 𝔩 ⊓ anticommutingSubmodule τ) / 2
def IsMinimalLie (𝔩 : Lie g) (τ : CoordinateFamily g) : Prop := TorsionMatrixCompatibility 𝔩 τ ∧ ∀ liePrime : Lie g, project2 𝔩 ⊓ anticommutingSubmodule τ ≤ project2 liePrime → 𝔩 ≤ liePrime
def IsAdmissibleExtension (𝔥 : Lie g) (τ : CoordinateFamily g) : Prop := τ ∈ siegelProof g ∧ IsSymplecticLieSubalgebra 𝔥 ∧ hcLe2 τ ∈ project2 𝔥
def partner (τ : CoordinateFamily g) : Lie g := sInf {𝔥 | hcLe2 τ ∈ project2 𝔥}
def sd (τ : CoordinateFamily g) : ℕ := hFinMod (partner τ) τ
def PrimePowerOrbitLocalSpec (U : Set (MatrixFamily g ℚ)) (N : ℕ) : Prop :=
  0 < N ∧ ∀ A : MatrixFamily g ℤ, ∃ B : MatrixFamily g ℤ, intToRat B ∈ U ∧ ∀ Y ∈ U, (((N : ℚ) • intToRat A - intToRat B) * Y).trace = 0
def IsSpecialPoint (τ : CoordinateFamily g) : Prop := τ ∈ siegelProof g ∧ ∃ t : MatrixFamily g ℚ, IsInfinitesimallySymplectic t ∧
  ∀ A : MatrixFamily g ℚ, IsInfinitesimallySymplectic A → A * t = t * A → hcLe2 τ * toR A = toR A * hcLe2 τ

def CongruentMod (N : ℕ) (A B : MatrixFamily g ℤ) : Prop := ∀ i j, (N : ℤ) ∣ (A - B) i j
structure GaloisCompatibleData (σ : ℂ ≃+* ℂ) (τ τ' : CoordinateFamily g) (u : ℕ → MatrixFamily g ℤ) : Prop where
  src : τ ∈ siegelProof g
  tgt : τ' ∈ siegelProof g
  action_entry_compatible : ∀ N N', 0 < N' → N ∣ N' → CongruentMod N (u N) (u N')
  mul : ∀ N : ℕ, 0 < N → ∃ k : ℤ, σ (ex (1 / N)) = ex (k / N) ∧
    CongruentMod N ((u N)ᵀ * J (Fin g) ℤ * u N) (k • J (Fin g) ℤ)
  val : ∃ κ : ℂ, κ ≠ 0 ∧ ∀ N N' : ℕ, 0 < N' → 2 * N ^ 2 ∣ N' → ∀ y : SymplecticIndex g → ℤ,
    σ (exceptionRateNNReal τ fun i => (y i : ℚ) / N) = κ * exceptionRateNNReal τ' fun i => ((u N' *ᵥ y) i : ℚ) / N
def IsRationallyIntertwined (u₁ secondSeq : ℕ → MatrixFamily g ℤ) (α β : MatrixFamily g ℚ) : Prop :=
  ∃ (D : ℕ) (A B : MatrixFamily g ℤ), 0 < D ∧ intToRat A = (D : ℚ) • α ∧ intToRat B = (D : ℚ) • β ∧
    ∀ N, 0 < N → CongruentMod N (secondSeq N * A) (B * u₁ N)
def IsModularlyIntertwined (u : ℕ → MatrixFamily g ℤ) (U U' : Set (MatrixFamily g ℚ)) : Prop :=
  ∀ N, 0 < N → ∀ A : MatrixFamily g ℤ, intToRat A ∈ U → ∃ B : MatrixFamily g ℤ, intToRat B ∈ U' ∧ CongruentMod N (u N * A) (B * u N)

def IsHolomorphicAtIdentity {κ : Type} (f : ℂ → κ → ℂ) : Prop := ∀ i, DifferentiableOn ℂ (fun t => f t i) (Metric.ball 0 1)
def HasTranscendenceDegreeAtMost {κ : Type} (r : ℕ) (f : ℂ → κ → ℂ) : Prop :=
  ∀ j : Fin (r + 1) → κ, ∃ P : MvPolynomial (Fin (r + 1)) ℂ, P ≠ 0 ∧
    ∀ t ∈ Metric.ball (0 : ℂ) 1, eval (fun i => f t (j i)) P = 0
def partitionEntropy {κ : Type} (A : ℂ → Matrix κ κ ℂ) (t : ℂ) (p : κ × κ) : ℂ := A t p.1 p.2
def LocalModelGrowth (τ : ℂ → CoordinateFamily g) : Prop :=
  IsHolomorphicAtIdentity (partitionEntropy τ) ∧ (∀ t ∈ Metric.ball (0 : ℂ) 1, τ t ∈ siegelProof g) ∧ ∃ t ∈ Metric.ball (0 : ℂ) 1, τ t ≠ τ 0
def map_mem2 {R : Type} [CommRing R] (v : TensorMatrix g R) (Y : MatrixFamily g R) : MatrixFamily g R :=
  Matrix.of fun i j => ∑ q : SymplecticIndex g × SymplecticIndex g, v (i, j) q * Y q.1 q.2
def periodGraphQuotient (τ : CoordinateFamily g) : Matrix (Fin g) (SymplecticIndex g) ℂ := fromCols (1 : CoordinateFamily g) (-τ)
def periodGraphInclusion (τ : CoordinateFamily g) : Matrix (SymplecticIndex g) (Fin g) ℂ := fromRows τ (1 : CoordinateFamily g)
def PreservesPeriodFlag (v : TensorMatrix g ℂ) (τ : CoordinateFamily g) : Prop := ∀ Y : MatrixFamily g ℂ,
  (periodGraphQuotient τ * Y * periodGraphInclusion τ = 0 → periodGraphQuotient τ * map_mem2 v Y * periodGraphInclusion τ = 0) ∧
  (periodGraphQuotient τ * Y = 0 ∧ Y * periodGraphInclusion τ = 0 → periodGraphQuotient τ * map_mem2 v Y = 0 ∧ map_mem2 v Y * periodGraphInclusion τ = 0)

structure Base (g M : ℕ) (c : ℝ) (𝒯 : Finset (Finset (LayeredIndex g M))) : Prop where
  holomorphic : ∀ i, DifferentiableOn ℂ (fun τ : Fin g → Fin g → ℂ => thetaConstantAtLevel M (Matrix.of τ) i)
    {τ | Matrix.of τ ∈ siegelProof g}
  card : ∀ T ∈ 𝒯, T.card = 4 ^ g
  mono : ∀ γ : SubFamily g, ∃ (π : LayeredIndex g M ≃ LayeredIndex g M) (ζ : LayeredIndex g M → ℂ), (∀ i, ζ i ^ (8 * M ^ 2) = 1) ∧
    (∀ T ∈ 𝒯, T.map π.toEmbedding ∈ 𝒯) ∧ ∀ τ ∈ siegelProof g, ∃ s : ℂ, s ^ (16 * M ^ 2) = (den γ.1 τ).det ^ (8 * M ^ 2) ∧
      ∀ i, thetaConstantAtLevel M (act2 γ.1 τ) (π i) = s * ζ i * thetaConstantAtLevel M τ i
  ratIndicator : ∀ τ ∈ siegelProof g, ∃ T ∈ 𝒯, ∏ i ∈ T, thetaConstantAtLevel M τ i ≠ 0
  decay : ∃ C δ : ℝ, 0 < δ ∧ ∀ τ, IsReduced3 c τ → (∃ i, δ ≤ ‖thetaConstantAtLevel M τ i‖) ∧ (∀ i, ‖thetaConstantAtLevel M τ i‖ ≤ C) ∧
    ∀ T ∈ 𝒯, ‖∏ i ∈ T, thetaConstantAtLevel M τ i‖ ≤ C * Real.exp (-(δ * ∑ i, (τ i i).im))
  image : ∀ x : LayeredIndex g M → ℂ, (∃ T ∈ 𝒯, ∏ i ∈ T, x i ≠ 0) →
    (∀ (k : ℕ) (P : MvPolynomial (LayeredIndex g M) ℂ), P.IsHomogeneous k →
      (∀ τ ∈ siegelProof g, eval (thetaConstantAtLevel M τ) P = 0) → eval x P = 0) → ∃ τ ∈ siegelProof g, NonzeroScalarProportional (thetaConstantAtLevel M τ) x
  sep : ∀ τ ∈ siegelProof g, ∀ τ' ∈ siegelProof g, NonzeroScalarProportional (thetaConstantAtLevel M τ) (thetaConstantAtLevel M τ') → ∃ γ ∈ diagonal_equalizer_stable g M, τ' = act2 γ.1 τ
  hLiftCongr : ∀ γ ∈ diagonal_equalizer_stable g M, CongruentMod (2 * M) γ.1 1 ∨ CongruentMod (2 * M) γ.1 (-1)
  theta_tangent_eq_zero_of_proportional : ∀ τ ∈ siegelProof g, ∀ (Δ : CoordinateFamily g) (s : ℂ), Δ.IsSymm →
    (∀ i, deriv (fun t : ℂ => thetaConstantAtLevel M (τ + t • Δ) i) 0 = s * thetaConstantAtLevel M τ i) → Δ = 0
def ThetaBaseExistence : Prop := ∀ g (c : ℝ), 0 < c → EventuallyOnPositiveMultiples fun M => 4 ∣ M ∧ ∃ 𝒯, Base g M c 𝒯
def AdaptedPolynomialBasis : Prop := ∀ g, ∃ c : ℝ, 0 < c ∧ ∀ τ ∈ siegelProof g, ∃ γ : SubFamily g, IsReduced3 c (act2 γ.1 τ)
def AlgebraicLocusFromLocalCharts : Prop := ∀ (κ : Type) [Fintype κ] (P : Ideal (MvPolynomial κ ℂ)) (h : MvPolynomial κ ℂ)
  (n : ℕ) (A : Set (κ → ℂ)), P.IsPrime → vanishingIdeal ℂ A = P →
  (∀ q : Fin (n + 1) → MvPolynomial κ ℂ, ∃ R : MvPolynomial (Fin (n + 1)) ℂ, R ≠ 0 ∧ aeval q R ∈ P) →
  (∀ x ∈ closure A, eval x h ≠ 0 → x ∈ A) →
  (∀ x ∈ A, eval x h ≠ 0 → ∃ (Φ : (Fin n → ℂ) → κ → ℂ) (r : ℝ), 0 < r ∧ Φ 0 = x ∧
    DifferentiableOn ℂ Φ (Metric.ball 0 r) ∧ Function.Injective (fderiv ℂ Φ 0) ∧
    ∀ w ∈ Metric.ball (0 : Fin n → ℂ) r, Φ w ∈ A) →
  ∀ x ∈ zeroLocus ℂ P, eval x h ≠ 0 → x ∈ A

def AnalyticUniformization : Prop := ∀ g, EventuallyOnPositiveMultiples fun M => ∀ (τ : ℂ → CoordinateFamily g) (c₀ : LayeredIndex g M), LocalModelGrowth τ →
  (∀ t ∈ Metric.ball (0 : ℂ) 1, thetaConstantAtLevel M (τ t) c₀ ≠ 0) → ∃ 𝔩 : Lie g, TorsionMatrixCompatibility 𝔩 (τ 0) ∧
    (∀ t ∈ Metric.ball (0 : ℂ) 1, τ t ∈ lieLocus 𝔩 (τ 0)) ∧
    ∀ a b, HasTranscendenceDegreeAtMost a (partitionEntropy τ) → HasTranscendenceDegreeAtMost b (fun t => valueRatio M c₀ (τ t)) → hFinMod 𝔩 (τ 0) + 1 ≤ a + b
def PrimeFiltrationFamily : Prop := ∀ g, EventuallyOnPositiveMultiples fun M => ∀ W : Set (CoordinateFamily g), Subvariety2 (thetaForms M) W →
  ∃ (B : Set (CoordinateFamily g)) (h : CoordinateFamily g → ℂ) (𝔩 : Lie g), B ⊆ W ∧ h ∈ thetaForms M ∧ (∃ τ ∈ W, h τ ≠ 0) ∧
    (∀ τ ∈ W, h τ ≠ 0 → τ ∈ orbitSet (diagonal_equalizer_stable g M) B) ∧
    (∀ M', ∀ f ∈ thetaForms M', ∀ f' ∈ thetaForms M', (∀ τ ∈ B, f τ * f' τ = 0) →
      (∀ τ ∈ B, f τ = 0) ∨ ∀ τ ∈ B, f' τ = 0) ∧
    (∀ τ ∈ B, IsMinimalLie 𝔩 τ ∧ B ⊆ lieLocus 𝔩 τ) ∧
    ∀ A ∈ 𝔩, ∃ (n : ℕ) (c : Fin n → ℚ) (γ : Fin n → SubFamily g),
      (∀ i, γ i ∈ diagonal_equalizer_stable g M ∧ ∀ τ ∈ B, act2 (γ i).1 τ ∈ B) ∧ ∀ Y : MatrixFamily g ℚ, IsInfinitesimallySymplectic Y →
        A * Y - Y * A = ∑ i, c i • (intToRat (γ i).1 * Y * intToRat (γ i)⁻¹.1 - Y)
def CountingImpliesAnalyticArc : Prop := ∀ g, EventuallyOnPositiveMultiples fun M => ∀ (V : Set (CoordinateFamily g)) (c ε : ℝ), Closed2 (thetaForms M) V → 0 < c → 0 < ε →
  ∃ C : ℝ, ∀ (T : ℝ) (S : Finset (CoordinateFamily g)) (v : CoordinateFamily g → TensorMatrix g ℤ), 1 ≤ T →
    (∀ p ∈ S, p ∈ V ∧ IsReduced3 c p ∧ PreservesPeriodFlag ((v p).map (Int.cast : ℤ → ℂ)) p ∧ ∀ a b, |(v p a b : ℝ)| ≤ T) →
    C * T ^ ε < S.card → ∃ p ∈ S, ∃ p' ∈ S, ∃ (τ : ℂ → CoordinateFamily g) (w : ℂ → TensorMatrix g ℂ),
      LocalModelGrowth τ ∧ IsHolomorphicAtIdentity (partitionEntropy w) ∧ τ 0 = p ∧ w 0 = (v p').map (Int.cast : ℤ → ℂ) ∧ HasTranscendenceDegreeAtMost 1 (partitionEntropy w) ∧
        ∀ t ∈ Metric.ball (0 : ℂ) 1, τ t ∈ V ∧ PreservesPeriodFlag (w t) (τ t)
def PolynomialSpecialLevelBound (F : Subfield ℂ) (M : ℕ) (V : Set (CoordinateFamily g)) : Prop := ∃ c κ : ℕ, ∀ d : ℕ, ∀ τ ∈ V, BoundedAlgebraicDegree F M d τ →
  ∃ (𝔥 : Lie g) (N : ℕ), IsAdmissibleExtension 𝔥 τ ∧ hFinMod 𝔥 τ = sd τ ∧ PrimePowerOrbitLocalSpec (𝔥 : Set (MatrixFamily g ℚ)) N ∧ N ≤ c * d ^ κ
def torsionLevelFromThreeBounds : Prop := ∀ g, EventuallyOnPositiveMultiples fun M => PolynomialSpecialLevelBound ⊥ M (siegelProof g)

def NormalizedThetaGaloisExistence : Prop := ∀ g, EventuallyOnPositiveMultiples fun M => ∀ (σ : ℂ ≃+* ℂ), ∀ τ ∈ siegelProof g, ∃ τ' u, GaloisCompatibleData σ τ τ' u ∧
  ∃ k : ℤ, u (2 * M ^ 2) = fromBlocks (k • 1) 0 0 1 ∧ σ (ex (1 / (2 * M ^ 2))) = ex (k / (2 * M ^ 2))
def GaloisSymplecticActionTransport : Prop := ∀ g σ (τ τ' τ'' : CoordinateFamily g) u u'' (α : MatrixFamily g ℚ), α ∈ symplecticGroup (Fin g) ℚ →
  GaloisCompatibleData σ τ τ' u → GaloisCompatibleData σ (rationalSymplecticAction α τ) τ'' u'' →
    ∃ β ∈ symplecticGroup (Fin g) ℚ, IsRationallyIntertwined u u'' α β ∧ τ'' = rationalSymplecticAction β τ'
def GaloisInverseAndCommutantTransport : Prop := ∀ g σ (τ τ' : CoordinateFamily g) u, GaloisCompatibleData σ τ τ' u →
  (∃ u', GaloisCompatibleData σ.symm τ' τ u' ∧ ∀ N, 0 < N → CongruentMod N (u' N * u N) 1) ∧
  ∀ φ : MatrixFamily g ℚ, hcLe2 τ * toR φ = toR φ * hcLe2 τ → ∃ φ', IsRationallyIntertwined u u φ φ' ∧ hcLe2 τ' * toR φ' = toR φ' * hcLe2 τ'
def GaloisCompositionAndLevelFourAction : Prop := ∀ g, (∀ σ σ' (τ τ' τ'' : CoordinateFamily g) u u', GaloisCompatibleData σ τ τ' u → GaloisCompatibleData σ' τ' τ'' u' →
    GaloisCompatibleData (σ.trans σ') τ τ'' fun N => u' N * u N) ∧
  ∀ γ : SubFamily g, ∀ τ ∈ siegelProof g, CongruentMod 4 γ.1 1 ∨ CongruentMod 4 γ.1 (-1) → GaloisCompatibleData (RingEquiv.refl ℂ) τ (act2 γ.1 τ) fun _ => γ.1
def ThetaAlgebraicityFromTorsion : Prop := ∀ g, EventuallyOnPositiveMultiples fun M => ∀ (𝔩 : Lie g) τ, TorsionMatrixCompatibility 𝔩 τ →
  Subvariety2 (thetaForms M) (orbitSet (diagonal_equalizer_stable g M) (lieLocus 𝔩 τ)) ∧ dim (thetaForms M) (orbitSet (diagonal_equalizer_stable g M) (lieLocus 𝔩 τ)) = hFinMod 𝔩 τ
def GaloisTransportOfLieDomains : Prop := ∀ g σ (τ τ' : CoordinateFamily g) u, GaloisCompatibleData σ τ τ' u → sd τ' = sd τ ∧
  ∀ 𝔩 : Lie g, IsMinimalLie 𝔩 τ → ∃ liePrime : Lie g, IsMinimalLie liePrime τ' ∧ IsModularlyIntertwined u 𝔩 liePrime ∧
    Module.finrank ℚ liePrime = Module.finrank ℚ 𝔩 ∧ hFinMod liePrime τ' = hFinMod 𝔩 τ ∧ (𝔩 ≤ partner τ → liePrime ≤ partner τ') ∧
    ∀ τ₁ ∈ lieLocus 𝔩 τ, ∃ τ₁' ∈ lieLocus liePrime τ', ∃ u₁, GaloisCompatibleData σ τ₁ τ₁' u₁ ∧ ∀ N, 0 < N → ∃ γ : SubFamily g,
      CongruentMod 4 γ.1 1 ∧ act2 γ.1 '' lieLocus liePrime τ' = lieLocus liePrime τ' ∧ CongruentMod N (u₁ N) (γ.1 * u N)
def QuadraticProjectionBound : Prop := ∀ g (c : ℝ), 0 < c → ∃ C : ℝ, ∀ (𝔩 : Lie g) τ N, IsReduced3 c τ → TorsionMatrixCompatibility 𝔩 τ →
  PrimePowerOrbitLocalSpec (𝔩 : Set (MatrixFamily g ℚ)) N → ∃ v : TensorMatrix g ℤ, (∀ a b, |(v a b : ℝ)| ≤ C * N ^ 2) ∧
    ∀ A : MatrixFamily g ℤ, intToRat (map_mem2 v A) ∈ 𝔩 ∧ ∀ Y ∈ 𝔩, (((N : ℚ) • intToRat A - intToRat (map_mem2 v A)) * Y).trace = 0
def ThetaWellDefinednessAndFiniteness : Prop := ∀ g, EventuallyOnPositiveMultiples fun M => FinitenessConditions (thetaForms M) (diagonal_equalizer_stable g M) ∧ OptFinite2 (thetaForms M) (diagonal_equalizer_stable g M)

end Siegel2
