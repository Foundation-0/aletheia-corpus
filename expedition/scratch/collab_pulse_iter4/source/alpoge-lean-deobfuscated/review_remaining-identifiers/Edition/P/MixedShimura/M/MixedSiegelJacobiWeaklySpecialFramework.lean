/- Reading edition
Defines block Lie algebra elements, Jacobi group lifts and coordinates on the mixed Siegel
space, then states structural facts about weakly special loci, period dimensions, analytic
charts and lattice integrality bounds.
-/

import P.MixedShimura.T.ThetaCoordinateSpecialSets
import P.Siegel.R.ReducedSiegelGeometryAndProjectionBounds

set_option autoImplicit false
noncomputable section
namespace MixedShimura2
open Matrix Complex Siegel2 Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

abbrev IsPowerProductForm (g r : ℕ) (R : Type) := Matrix (SymplecticIndex g) (Fin r) R
abbrev ReducedFourVertexData (r : ℕ) (R : Type) := Matrix (Fin r) (Fin r) R
def e3 (g r : ℕ) : SymplecticIndex g ⊕ (Fin r ⊕ Fin r) ≃ SymplecticIndex (g + r) :=
  (Equiv.sumSumSumComm _ _ _ _).trans (finSumFinEquiv.sumCongr finSumFinEquiv)
section
variable {R : Type} [Field R]
def matrixBlock (a : MatrixFamily g R) (v : IsPowerProductForm g r R) (v' : Matrix (Fin r) (SymplecticIndex g) R) (S c d : ReducedFourVertexData r R) : MatrixFamily (g + r) R :=
  reindex (e3 g r) (e3 g r) (fromBlocks a (fromCols 0 v) (fromRows v' 0) (fromBlocks c S 0 d))
def toSubmodule2 (c : R) (a : MatrixFamily g R) (v : IsPowerProductForm g r R) (S : ReducedFourVertexData r R) : MatrixFamily (g + r) R :=
  matrixBlock a v (-(vᵀ * J (Fin g) R)) S (-c • 1) (c • 1)
def scaledBoxBudget (p q : IsPowerProductForm g r R) : ReducedFourVertexData r R := qᵀ * J (Fin g) R * p - pᵀ * J (Fin g) R * q
def jacobiBlockMatrix (γ : MatrixFamily g R) (b : IsPowerProductForm g r R) (c : ReducedFourVertexData r R) : MatrixFamily (g + r) R :=
  matrixBlock γ b (-(bᵀ * J (Fin g) R * γ)) (c - (2 : R)⁻¹ • (bᵀ * J (Fin g) R * b)) 1 1
def baseChangeSubmodule (K : Type) [Field K] {m n : Type} (U : Submodule ℚ (Matrix m n ℚ)) : Submodule K (Matrix m n K) :=
  Submodule.span K ((fun A => A.map (Rat.cast : ℚ → K)) '' (U : Set (Matrix m n ℚ)))
end
def local_rules {m n : Type} (A : Matrix m n ℝ) : Matrix m n ℂ := A.map ofReal
def realMatrix {m n : Type} (A : Matrix m n ℚ) : Matrix m n ℝ := A.map (Rat.cast : ℚ → ℝ)
def point2 (τ : CoordinateFamily g) (v : IsPowerProductForm g r ℝ) (s : CoordinateFamily r) : CoordinateFamily (g + r) :=
  reindex finSumFinEquiv finSumFinEquiv (fromBlocks τ (periodGraphQuotient τ * local_rules v) (periodGraphQuotient τ * local_rules v)ᵀ
    (s - (2 : ℂ)⁻¹ • ((local_rules v.toRows₂)ᵀ * (periodGraphQuotient τ * local_rules v) + (periodGraphQuotient τ * local_rules v)ᵀ * local_rules v.toRows₂)))
def traceOrthogonalCenter (T : CoordinateFamily (g + r)) : Matrix (Fin g) (Fin r) ℂ := T.submatrix (Fin.castAdd r) (Fin.natAdd g)
def lowerUnit (T : CoordinateFamily (g + r)) : IsPowerProductForm g r ℝ :=
  fromRows ((traceOrthogonalCenter T).map re - (tau2 T).map re * (((tau2 T).map im)⁻¹ * (traceOrthogonalCenter T).map im))
    (-(((tau2 T).map im)⁻¹ * (traceOrthogonalCenter T).map im))
def hSignSq (T : CoordinateFamily (g + r)) : CoordinateFamily r := T.submatrix (Fin.natAdd g) (Fin.natAdd g) +
  (2 : ℂ)⁻¹ • ((local_rules (lowerUnit T).toRows₂)ᵀ * traceOrthogonalCenter T + (traceOrthogonalCenter T)ᵀ * local_rules (lowerUnit T).toRows₂)
def IsLowFixingSymplectic (α : MatrixFamily (g + r) ℚ) : Prop := α ∈ symplecticGroup (Fin (g + r)) ℚ ∧ ∀ j, α *ᵥ low ℚ g j = low ℚ g j
def baseBlockLieSubalgebra (𝔩 : Lie (g + r)) : Lie g := LieSubalgebra.lieSpan ℚ _ {a | toSubmodule2 0 a (0 : IsPowerProductForm g r ℚ) 0 ∈ 𝔩}
def weight_polynomial_matrix_bound (𝔩 : Lie (g + r)) : Submodule ℚ (IsPowerProductForm g r ℚ) := Submodule.span ℚ {v | toSubmodule2 0 0 v 0 ∈ 𝔩}
def two_pow_mono (𝔩 : Lie (g + r)) : Sub r := Submodule.span ℚ {S | toSubmodule2 0 0 (0 : IsPowerProductForm g r ℚ) S ∈ 𝔩}
def lowerRightBlock2 (g r : ℕ) : MatrixFamily (g + r) ℚ := toSubmodule2 1 0 (0 : IsPowerProductForm g r ℚ) 0
def mk (ε : Bool) (𝔥 : Lie g) (B : Submodule ℚ (IsPowerProductForm g r ℚ)) (L : Sub r) : Lie (g + r) :=
  LieSubalgebra.lieSpan ℚ _ {A | ∃ c, (ε = false → c = 0) ∧ ∃ a ∈ 𝔥, ∃ v ∈ B, ∃ S ∈ L, A = toSubmodule2 c a v S}
def IsSplitGadget (𝔥 : Lie g) (B : Submodule ℚ (IsPowerProductForm g r ℚ)) (L : Sub r) : Prop := IsSymplecticLieSubalgebra 𝔥 ∧ (∀ S ∈ L, S.IsSymm) ∧
  (∀ a ∈ 𝔥, ∀ v ∈ B, a * v ∈ B) ∧ ∀ v ∈ B, ∀ v' ∈ B, scaledBoxBudget v v' ∈ L
def lieTangentSubspace {G : ℕ} (𝔩 : Lie G) (T : CoordinateFamily G) : Submodule ℂ (CoordinateFamily G) :=
  Submodule.span ℂ ((fun A => periodGraphQuotient T * toC A * periodGraphInclusion T) '' (𝔩 : Set (MatrixFamily G ℚ)))
def IsReducedMixedPoint (c : ℝ) (T : CoordinateFamily (g + r)) : Prop :=
  T ∈ siegelBlockMatrices g r ∧ IsReduced3 c (tau2 T) ∧ (∀ i j, |lowerUnit T i j| ≤ 1) ∧ ∀ i j, |(hSignSq T i j).re| ≤ 1
def SpannedByBounded {m n : Type} (U : Submodule ℚ (Matrix m n ℚ)) (N : ℕ) : Prop :=
  U ≤ Submodule.span ℚ {A ∈ U | ∃ B : Matrix m n ℤ, (∀ i j, |B i j| ≤ N) ∧ B.map (Int.cast : ℤ → ℚ) = A}
structure WeaklySpecialChart (𝔩 : Lie (g + r)) (T : CoordinateFamily (g + r)) (D : Set (Fin (hFinMod 𝔩 T) → ℂ))
    (Φ : (Fin (hFinMod 𝔩 T) → ℂ) → CoordinateFamily (g + r)) (Ξ : Fin (hFinMod 𝔩 T) → CoordinateFamily (g + r)) : Prop where
  op : IsOpen D ∧ Convex ℝ D ∧ 0 ∈ D ∧ Φ 0 = T ∧ Φ '' D = lieLocus 𝔩 T
  hAnalytic2 : ∀ i j, AnalyticOnNhd ℂ (fun w => Φ w i j) D
  ind : LinearIndependent ℂ Ξ
  rat : ∀ w ∈ D, ∃ k : CoordinateFamily (g + r), k.det ≠ 0 ∧ periodGraphInclusion (Φ w) * k = periodBasisMatrix T * fromRows 1 (∑ i, w i • Ξ i)
  tan : ∀ w ∈ D, Function.Injective (fderiv ℂ (fun w i j => Φ w i j) w) ∧
    ∀ Δ : CoordinateFamily (g + r), Δ ∈ lieTangentSubspace 𝔩 (Φ w) ↔ ∃ y, Δ = Matrix.of (fderiv ℂ (fun w i j => Φ w i j) w y)
  sub : ∀ 𝔨, TorsionMatrixCompatibility 𝔨 T → ∃ U : Submodule ℂ (Fin (hFinMod 𝔩 T) → ℂ), Module.finrank ℂ U = hFinMod (𝔩 ⊓ 𝔨) T ∧
    (∀ w ∈ D, Φ w ∈ lieLocus 𝔨 T ↔ w ∈ U) ∧ ∀ y, Matrix.of (fderiv ℂ (fun w i j => Φ w i j) 0 y) ∈ lieTangentSubspace 𝔨 T ↔ y ∈ U
def left_auxiliary_condition_proof {g₁ r₁ : ℕ} {R : Type} [Zero R] (A : MatrixFamily (g₁ + r₁) R) (B : MatrixFamily (g + r) R) : MatrixFamily ((g₁ + g) + (r₁ + r)) R :=
  let e := (Equiv.sumSumSumComm _ _ _ _).trans ((blockIndexEquiv g₁ r₁ g r).sumCongr (blockIndexEquiv g₁ r₁ g r))
  reindex e e (fromBlocks A 0 0 B)
def pull {r' : ℕ} (D : Matrix (Fin r) (Fin r') ℚ) (T : CoordinateFamily (g + r)) : CoordinateFamily (g + r') :=
  point2 (tau2 T) (lowerUnit T * realMatrix D) ((local_rules (realMatrix D))ᵀ * hSignSq T * local_rules (realMatrix D))
def bracket2 {r' : ℕ} (D : Matrix (Fin r) (Fin r') ℚ) (𝔩 : Lie (g + r)) : Lie (g + r') :=
  LieSubalgebra.lieSpan ℚ _ {A | ∃ c a v S, toSubmodule2 c a v S ∈ 𝔩 ∧ A = toSubmodule2 c a (v * D) (Dᵀ * S * D)}

def LieBlockAlgebraStatement : Prop := ∀ g r, (∀ (R : Type) [Field R] (c c' t : R) (a a' : MatrixFamily g R) (v v' : IsPowerProductForm g r R) (S S' : ReducedFourVertexData r R),
    toSubmodule2 c a v S + t • toSubmodule2 c' a' v' S' = toSubmodule2 (c + t * c') (a + t • a') (v + t • v') (S + t • S') ∧
    (toSubmodule2 c a v S = toSubmodule2 c' a' v' S' ↔ (r = 0 ∨ c = c') ∧ a = a' ∧ v = v' ∧ S = S') ∧ castBlock (toSubmodule2 c a v S) = a ∧
    (scaledBoxBudget v v').IsSymm ∧ (IsInfinitesimallySymplectic a → IsInfinitesimallySymplectic a' → toSubmodule2 c a v S * toSubmodule2 c' a' v' S' - toSubmodule2 c' a' v' S' * toSubmodule2 c a v S =
      toSubmodule2 0 (a * a' - a' * a) (a * v' - a' * v + c' • v - c • v') (scaledBoxBudget v v' + (2 * c') • S - (2 * c) • S'))) ∧
  (∀ (R : Type) [Field R] (A : MatrixFamily (g + r) R) (c : R), (IsInfinitesimallySymplectic A ∧ ∀ j, A *ᵥ low R g j = -c • low R g j) ↔
    ∃ a v S, IsInfinitesimallySymplectic a ∧ S.IsSymm ∧ A = toSubmodule2 c a v S) ∧
  (∀ 𝔲 : Sub r, ∀ A, A ∈ modular_uniform_below_budget g 𝔲 ↔ ∃ S ∈ 𝔲, A = toSubmodule2 0 0 0 S) ∧
  ∀ ε 𝔥 (B : Submodule ℚ (IsPowerProductForm g r ℚ)) L, IsSplitGadget 𝔥 B L → (∀ A, A ∈ mk ε 𝔥 B L ↔
    ∃ c, (ε = false → c = 0) ∧ ∃ a ∈ 𝔥, ∃ v ∈ B, ∃ S ∈ L, A = toSubmodule2 c a v S) ∧
    baseBlockLieSubalgebra (mk ε 𝔥 B L) = 𝔥 ∧ weight_polynomial_matrix_bound (mk ε 𝔥 B L) = B ∧ two_pow_mono (mk ε 𝔥 B L) = L
def JacobiGroupLiftStatement : Prop := ∀ g r, (∀ (R : Type) [Field R] [CharZero R],
    (∀ α : MatrixFamily (g + r) R, (α ∈ symplecticGroup (Fin (g + r)) R ∧ ∀ j, α *ᵥ low R g j = low R g j) ↔
      ∃ γ ∈ symplecticGroup (Fin g) R, ∃ b c, c.IsSymm ∧ α = jacobiBlockMatrix γ b c) ∧ jacobiBlockMatrix 1 (0 : IsPowerProductForm g r R) 0 = 1 ∧
    ∀ γ ∈ symplecticGroup (Fin g) R, ∀ (b : IsPowerProductForm g r R) c, castBlock (jacobiBlockMatrix γ b c) = γ ∧
      (∀ γ' b' c', jacobiBlockMatrix γ b c * jacobiBlockMatrix γ' b' c' = jacobiBlockMatrix (γ * γ') (b + γ * b') (c + c' + (2 : R)⁻¹ • scaledBoxBudget b (γ * b'))) ∧
      ∀ t a v S, IsInfinitesimallySymplectic a → jacobiBlockMatrix γ b c * toSubmodule2 t a v S = toSubmodule2 t (γ * a * γ⁻¹) (γ * v - γ * a * γ⁻¹ * b + t • b)
        (S + scaledBoxBudget b (γ * v) - (2 : R)⁻¹ • scaledBoxBudget b (γ * a * γ⁻¹ * b) + (2 * t) • c) * jacobiBlockMatrix γ b c) ∧
  (∃ P : Subgroup (SubFamily (g + r)), ∀ γ, γ ∈ P ↔ FixesLowVectors γ) ∧
  (∀ γ : SubFamily (g + r), FixesLowVectors γ → IsLowFixingSymplectic (intToRat γ.1) ∧ ∃ (γ₀ : SubFamily g) (b : IsPowerProductForm g r ℤ) (c : ReducedFourVertexData r ℤ), γ₀.1 = castBlock γ.1 ∧
    intToRat γ.1 = jacobiBlockMatrix (intToRat γ₀.1) (b.map Int.cast) ((2 : ℚ)⁻¹ • c.map Int.cast)) ∧
  ∀ (γ₀ : SubFamily g) (b : IsPowerProductForm g r ℤ) (x : ReducedFourVertexData r ℝ), x.IsSymm → ∃ γ : SubFamily (g + r), FixesLowVectors γ ∧ ∃ c : ReducedFourVertexData r ℚ,
    intToRat γ.1 = jacobiBlockMatrix (intToRat γ₀.1) (b.map Int.cast) c ∧ ∀ i j, |x i j + c i j| ≤ 1 / 2
def MixedCoordinateStatement : Prop := ∀ g r, (∀ T ∈ siegelBlockMatrices g r, point2 (tau2 T) (lowerUnit T) (hSignSq T) = T ∧ (hSignSq T).IsSymm ∧
    (T ∈ siegelProof (g + r) ↔ ((hSignSq T).map im).PosDef) ∧ ∀ S, T + idempotent_combination_mul g S = point2 (tau2 T) (lowerUnit T) (hSignSq T + S)) ∧
  (∀ τ ∈ siegelProof g, ∀ (v : IsPowerProductForm g r ℝ) s, s.IsSymm → point2 τ v s ∈ siegelBlockMatrices g r ∧ tau2 (point2 τ v s) = τ ∧ lowerUnit (point2 τ v s) = v ∧
    hSignSq (point2 τ v s) = s ∧ ∀ γ ∈ symplecticGroup (Fin g) ℚ, ∀ b c, c.IsSymm → rationalSymplecticAction (jacobiBlockMatrix γ b c) (point2 τ v s) =
      point2 (rationalSymplecticAction γ τ) (toR γ * v + realMatrix b) (s + local_rules (realMatrix c + (2 : ℝ)⁻¹ • scaledBoxBudget (realMatrix b) (toR γ * v)))) ∧
  (∀ γ : SubFamily (g + r), FixesLowVectors γ → ∀ T, (den γ.1 T).det = (den (castBlock γ.1) (tau2 T)).det) ∧
  ContinuousOn lowerUnit (siegelBlockMatrices g r) ∧ ContinuousOn hSignSq (siegelBlockMatrices g r) ∧
  (Continuous fun p : CoordinateFamily g × IsPowerProductForm g r ℝ × CoordinateFamily r => point2 p.1 p.2.1 p.2.2) ∧
  ∀ c, (∀ τ ∈ siegelProof g, ∃ γ : SubFamily g, IsReduced3 c (act2 γ.1 τ)) → ∀ T ∈ siegelBlockMatrices g r, ∃ γ, FixesLowVectors γ ∧ IsReducedMixedPoint c (act2 γ.1 T)
def ComplexStructureEquivariance : Prop := ∀ g r, ∀ T ∈ siegelBlockMatrices g r, (periodBasisMatrix T).det ≠ 0 ∧ (∀ A, IsAdaptedComplexStructure T A ↔ A = inducedMap T) ∧
  inducedMap T = toSubmodule2 I (local_rules (hcLe2 (tau2 T))) (I • local_rules (lowerUnit T) - local_rules (hcLe2 (tau2 T) * lowerUnit T))
    ((2 * I) • hSignSq T - (2 : ℂ)⁻¹ • local_rules (scaledBoxBudget (lowerUnit T) (hcLe2 (tau2 T) * lowerUnit T))) ∧
  ∀ α, IsLowFixingSymplectic α → rationalSymplecticAction α T ∈ siegelBlockMatrices g r ∧ inducedMap (rationalSymplecticAction α T) = toC α * inducedMap T * (toC α)⁻¹ ∧
    ∀ β, IsLowFixingSymplectic β → rationalSymplecticAction (β * α) T = rationalSymplecticAction β (rationalSymplecticAction α T)
def MumfordTateAlgebraStatement : Prop := ∀ g r, (∀ 𝒮 : Set (Lie (g + r)), degreeBlock (sInf 𝒮) = ⨅ 𝔥 ∈ 𝒮, degreeBlock 𝔥) ∧
  (∃ 𝔭 : Lie (g + r), (∀ A, A ∈ 𝔭 ↔ IsParabolicInfinitesimal A) ∧ ∀ T ∈ siegelBlockMatrices g r, IsAdmissibleExtension 𝔭 T ∧ lieLocus 𝔭 T = siegelBlockMatrices g r ∧
    hFinMod 𝔭 T = (g + r) * (g + r + 1) / 2) ∧
  ∀ T ∈ siegelBlockMatrices g r, IsAdmissibleExtension (partner T) T ∧ (∀ 𝔥, inducedMap T ∈ degreeBlock 𝔥 → partner T ≤ 𝔥) ∧ (∀ 𝔥, IsAdmissibleExtension 𝔥 T → TorsionMatrixCompatibility 𝔥 T ∧ lieLocus 𝔥 T = mixedLieDomain 𝔥) ∧
    (∀ 𝔩 : Lie (g + r), (∀ A ∈ 𝔩, IsParabolicInfinitesimal A) → (TorsionMatrixCompatibility 𝔩 T ↔ partner T ≤ 𝔩.normalizer)) ∧
    (∀ 𝔥, T ∈ mixedLieDomain 𝔥 → ∃ hPrime7, IsAdmissibleExtension hPrime7 T ∧ mixedLieDomain hPrime7 = mixedLieDomain 𝔥) ∧
    ∀ 𝔲 : Sub r, (∀ S ∈ 𝔲, S.IsSymm) → IsAdmissibleExtension (specialHull 𝔲 T) T ∧ TorsionMatrixCompatibility (modular_uniform_below_budget g 𝔲) T ∧ hFinMod (modular_uniform_below_budget g 𝔲) T = Module.finrank ℚ 𝔲 ∧
      lieLocus (modular_uniform_below_budget g 𝔲) T = {T' | ∃ S ∈ baseChangeSubmodule ℂ 𝔲, T' = T + idempotent_combination_mul g S}
def ConjugationTransportStatement : Prop := ∀ g r (α : MatrixFamily (g + r) ℚ), IsLowFixingSymplectic α → IsLowFixingSymplectic α⁻¹ ∧ (∀ 𝔲 : Sub r, HasBoundedDuplicationModel α (modular_uniform_below_budget g 𝔲) (modular_uniform_below_budget g 𝔲)) ∧
  (∀ 𝔲, ∀ T ∈ siegelBlockMatrices g r, HasBoundedDuplicationModel α (specialHull 𝔲 T) (specialHull 𝔲 (rationalSymplecticAction α T))) ∧ ∀ 𝔩 liePrime, HasBoundedDuplicationModel α 𝔩 liePrime →
    (∀ γ : SubFamily (g + r), α = intToRat γ.1 → ∀ N, SizeAtMost2 𝔩 N → SizeAtMost2 liePrime N) ∧ (∀ A, A ∈ castBlockCommutatorPreimage 𝔩 → (∀ B ∈ 𝔩, IsParabolicInfinitesimal B) → α * A * α⁻¹ ∈ castBlockCommutatorPreimage liePrime) ∧
    ∀ T ∈ siegelBlockMatrices g r, (TorsionMatrixCompatibility 𝔩 T → TorsionMatrixCompatibility liePrime (rationalSymplecticAction α T)) ∧ (IsAdmissibleExtension 𝔩 T → IsAdmissibleExtension liePrime (rationalSymplecticAction α T)) ∧
      rationalSymplecticAction α '' lieLocus 𝔩 T = lieLocus liePrime (rationalSymplecticAction α T) ∧ hFinMod liePrime (rationalSymplecticAction α T) = hFinMod 𝔩 T
def UnipotentDecompositionStatement : Prop := ∀ g r, ∀ T ∈ siegelBlockMatrices g r, (∃ v₀ s₀, s₀.IsSymm ∧ lowerRightBlock2 g r ∈ partner (rationalSymplecticAction (jacobiBlockMatrix 1 v₀ s₀) T)) ∧
  (∀ 𝔥 B L, IsSplitGadget 𝔥 B L → (IsAdmissibleExtension (mk true 𝔥 B L) T ↔ Siegel2.IsAdmissibleExtension 𝔥 (tau2 T) ∧ lowerUnit T ∈ baseChangeSubmodule ℝ B ∧ hSignSq T ∈ baseChangeSubmodule ℂ L) ∧
    (TorsionMatrixCompatibility (mk false 𝔥 B L) T ↔ Siegel2.TorsionMatrixCompatibility 𝔥 (tau2 T) ∧ (∀ b ∈ B, hcLe2 (tau2 T) * realMatrix b ∈ baseChangeSubmodule ℝ B ∧ scaledBoxBudget (lowerUnit T) (realMatrix b) ∈ baseChangeSubmodule ℝ L) ∧
      ∀ a ∈ 𝔥, toR a * lowerUnit T ∈ baseChangeSubmodule ℝ B)) ∧
  (∀ 𝔩 : Lie (g + r), (∀ A ∈ 𝔩, IsParabolicInfinitesimal A) → lowerRightBlock2 g r ∈ 𝔩.normalizer → IsSplitGadget (baseBlockLieSubalgebra 𝔩) (weight_polynomial_matrix_bound 𝔩) (two_pow_mono 𝔩) ∧
    mk false (baseBlockLieSubalgebra 𝔩) (weight_polynomial_matrix_bound 𝔩) (two_pow_mono 𝔩) ≤ 𝔩 ∧ (lowerRightBlock2 g r ∈ 𝔩 → 𝔩 = mk true (baseBlockLieSubalgebra 𝔩) (weight_polynomial_matrix_bound 𝔩) (two_pow_mono 𝔩)) ∧
    (TorsionMatrixCompatibility 𝔩 T → TorsionMatrixCompatibility (mk false (baseBlockLieSubalgebra 𝔩) (weight_polynomial_matrix_bound 𝔩) (two_pow_mono 𝔩)) T ∧
      lieLocus 𝔩 T = {T' ∈ siegelBlockMatrices g r | tau2 T' ∈ Siegel2.lieLocus (baseBlockLieSubalgebra 𝔩) (tau2 T) ∧ lowerUnit T' - lowerUnit T ∈ baseChangeSubmodule ℝ (weight_polynomial_matrix_bound 𝔩) ∧
        hSignSq T' - hSignSq T ∈ baseChangeSubmodule ℂ (two_pow_mono 𝔩)} ∧
      2 * hFinMod 𝔩 T = 2 * Siegel2.hFinMod (baseBlockLieSubalgebra 𝔩) (tau2 T) + Module.finrank ℚ (weight_polynomial_matrix_bound 𝔩) + 2 * Module.finrank ℚ (two_pow_mono 𝔩))) ∧
  (lowerRightBlock2 g r ∈ partner T → baseBlockLieSubalgebra (partner T) = Siegel2.partner (tau2 T))
def WeaklySpecialChartStatement : Prop := ∀ g r (𝔩 : Lie (g + r)) T, TorsionMatrixCompatibility 𝔩 T → ∃ D Φ Ξ, WeaklySpecialChart 𝔩 T D Φ Ξ
def WeaklySpecialLatticeStatement : Prop := ∀ g r (𝔩 : Lie (g + r)) T, TorsionMatrixCompatibility 𝔩 T → T ∈ lieLocus 𝔩 T ∧
  (∀ T' ∈ lieLocus 𝔩 T, TorsionMatrixCompatibility 𝔩 T' ∧ lieLocus 𝔩 T' = lieLocus 𝔩 T ∧ hFinMod 𝔩 T' = hFinMod 𝔩 T) ∧
  (∀ T' ∈ siegelBlockMatrices g r, T' ∈ closure (lieLocus 𝔩 T) → T' ∈ lieLocus 𝔩 T) ∧
  (∀ 𝔨, TorsionMatrixCompatibility 𝔨 T → TorsionMatrixCompatibility (𝔩 ⊓ 𝔨) T ∧ lieLocus (𝔩 ⊓ 𝔨) T = lieLocus 𝔩 T ∩ lieLocus 𝔨 T ∧ lieTangentSubspace (𝔩 ⊓ 𝔨) T = lieTangentSubspace 𝔩 T ⊓ lieTangentSubspace 𝔨 T ∧
    (lieLocus 𝔩 T ⊆ lieLocus 𝔨 T ↔ hFinMod 𝔩 T ≤ hFinMod (𝔩 ⊓ 𝔨) T) ∧ (𝔨 ≤ 𝔩.normalizer → TorsionMatrixCompatibility (𝔩 ⊔ 𝔨) T ∧
      hFinMod (𝔩 ⊔ 𝔨) T + hFinMod (𝔩 ⊓ 𝔨) T = hFinMod 𝔩 T + hFinMod 𝔨 T)) ∧
  (∀ S : ReducedFourVertexData r ℚ, idempotent_combination_mul g (local_rules (realMatrix S)) ∈ lieTangentSubspace 𝔩 T → toSubmodule2 0 0 0 S ∈ 𝔩)
def AnalyticCoveringStatement : Prop := ∀ g r (κ : Type) [Fintype κ] (D : Set (κ → ℂ)) (β : (κ → ℂ) → CoordinateFamily (g + r))
  (𝒳 : Set (Set (CoordinateFamily (g + r)))), IsOpen D → IsConnected D → (∀ i j, AnalyticOnNhd ℂ (fun w => β w i j) D) →
    𝒳.Countable → (∀ X ∈ 𝒳, ∃ 𝔩 T, TorsionMatrixCompatibility 𝔩 T ∧ X = lieLocus 𝔩 T) → β '' D ⊆ siegelBlockMatrices g r →
    (∃ w ∈ D, ∀ᶠ w' in 𝓝 w, β w' ∈ ⋃₀ 𝒳) → ∃ X ∈ 𝒳, β '' D ⊆ X
def ProductCompatibilityStatement : Prop := ∀ g₁ r₁ g r, (∀ (s : CoordinateFamily (g₁ + r₁)) (T : CoordinateFamily (g + r)),
    (reindexedBlockDiagonal s T ∈ siegelBlockMatrices _ _ ↔ s ∈ siegelBlockMatrices g₁ r₁ ∧ T ∈ siegelBlockMatrices g r) ∧ (∀ c, IsReducedMixedPoint c s → IsReducedMixedPoint c T → IsReducedMixedPoint c (reindexedBlockDiagonal s T)) ∧
    (reindexedBlockDiagonal s T ∈ siegelBlockMatrices _ _ → inducedMap (reindexedBlockDiagonal s T) = left_auxiliary_condition_proof (inducedMap s) (inducedMap T))) ∧
  (∀ (γ₁ : SubFamily (g₁ + r₁)) (γ : SubFamily (g + r)), FixesLowVectors γ₁ → FixesLowVectors γ → ∃ δ, FixesLowVectors δ ∧ δ.1 = left_auxiliary_condition_proof γ₁.1 γ.1 ∧
    ∀ s ∈ siegelBlockMatrices g₁ r₁, ∀ T ∈ siegelBlockMatrices g r, act2 δ.1 (reindexedBlockDiagonal s T) = reindexedBlockDiagonal (act2 γ₁.1 s) (act2 γ.1 T)) ∧
  (∀ 𝔥 (s : CoordinateFamily (g₁ + r₁)) (T : CoordinateFamily (g + r)), IsAdmissibleExtension 𝔥 (reindexedBlockDiagonal s T) → ∃ 𝔨, TorsionMatrixCompatibility 𝔨 T ∧
    lieLocus 𝔨 T = {T' | IsAdmissibleExtension 𝔥 (reindexedBlockDiagonal s T')} ∧ ∀ Δ, Δ ∈ lieTangentSubspace 𝔨 T ↔ reindexedBlockDiagonal 0 Δ ∈ lieTangentSubspace 𝔥 (reindexedBlockDiagonal s T)) ∧
  ∀ 𝔮 𝔟 ambientLie : Lie (g + r), (∀ A ∈ 𝔮, IsParabolicInfinitesimal A) → 𝔟 ≤ 𝔮 → 𝔮 ≤ 𝔟.normalizer → ambientLie ≤ 𝔮 → ∃ 𝔥 : Lie ((g + g) + (r + r)),
    ∀ X, IsAdmissibleExtension 𝔥 X ↔ ∃ T T', X = reindexedBlockDiagonal T T' ∧ IsAdmissibleExtension 𝔮 T ∧ IsAdmissibleExtension ambientLie T' ∧ T' ∈ lieLocus 𝔟 T
def FaithfulEmbeddingsFromColumns : Prop := ∀ g r r' (D : Matrix (Fin r) (Fin r') ℚ), (∀ T ∈ siegelBlockMatrices g r, pull D T ∈ siegelBlockMatrices g r' ∧
    partner (pull D T) = bracket2 D (partner T) ∧ traceOrthogonalCenter (pull D T) = traceOrthogonalCenter T * local_rules (realMatrix D) ∧
    (pull D T).submatrix (Fin.natAdd g) (Fin.natAdd g) =
      (local_rules (realMatrix D))ᵀ * T.submatrix (Fin.natAdd g) (Fin.natAdd g) * local_rules (realMatrix D) ∧
    ∀ 𝔩, TorsionMatrixCompatibility 𝔩 T → TorsionMatrixCompatibility (bracket2 D 𝔩) (pull D T) ∧ pull D '' lieLocus 𝔩 T = lieLocus (bracket2 D 𝔩) (pull D T) ∧
      ∀ 𝔢 : Sub r, modular_uniform_below_budget g 𝔢 ≤ 𝔩 → (∀ S ∈ 𝔢, Dᵀ * S * D = 0) →
        hFinMod (bracket2 D 𝔩) (pull D T) + Module.finrank ℚ 𝔢 ≤ hFinMod 𝔩 T) ∧
  ∀ 𝔩 : Lie (g + r), (∀ A ∈ 𝔩, IsParabolicInfinitesimal A) → ∀ A, A ∈ bracket2 D 𝔩 ↔ ∃ c a v S, toSubmodule2 c a v S ∈ 𝔩 ∧ A = toSubmodule2 c a (v * D) (Dᵀ * S * D)

def IntegerSolutionBoundStatement : Prop := ∀ (κ : Type) [Fintype κ], ∃ e : ℕ, ∀ (ι : Type) (N : ℕ) (A : ι → κ → ℤ) (b : ι → ℤ),
  (∀ i, |b i| ≤ N ∧ ∀ k, |A i k| ≤ N) →
  (∀ x : κ → ℚ, (∀ i, ∑ k, (A i k : ℚ) * x k = 0) → x ∈ Submodule.span ℚ
    {y | ∃ z : κ → ℤ, (∀ k, |z k| ≤ (N + 2) ^ e) ∧ (∀ i, ∑ k, A i k * z k = 0) ∧ y = fun k => (z k : ℚ)}) ∧
  ((∃ x : κ → ℝ, ∀ i, ∑ k, (A i k : ℝ) * x k = b i) → ∃ (q : ℕ) (z : κ → ℤ), 0 < q ∧ q ≤ (N + 2) ^ e ∧
    (∀ k, |z k| ≤ (N + 2) ^ e) ∧ ∀ i, ∑ k, A i k * z k = q * b i)
def weightSpan : Prop := ∀ g r (c : ℝ), 0 < c → ∃ e : ℕ, ∀ (𝔩 : Lie (g + r)) T N, IsReducedMixedPoint c T → TorsionMatrixCompatibility 𝔩 T → SizeAtMost2 𝔩 N →
  ∃ (q : ℕ) (v₀ : IsPowerProductForm g r ℤ) (s₀ : ReducedFourVertexData r ℤ) (liePrime : Lie (g + r)), 0 < q ∧ q ≤ (N + 2) ^ e ∧ s₀.IsSymm ∧
    (∀ i j, |v₀ i j| ≤ (N + 2) ^ e) ∧ (∀ i j, |s₀ i j| ≤ (N + 2) ^ e) ∧
    HasBoundedDuplicationModel (jacobiBlockMatrix 1 ((q : ℚ)⁻¹ • v₀.map Int.cast) ((q : ℚ)⁻¹ • s₀.map Int.cast)) liePrime 𝔩 ∧ lowerRightBlock2 g r ∈ liePrime.normalizer ∧
    (IsAdmissibleExtension 𝔩 T → lowerRightBlock2 g r ∈ liePrime) ∧ SpannedByBounded (baseBlockLieSubalgebra liePrime).toSubmodule ((N + 2) ^ e) ∧ SpannedByBounded (weight_polynomial_matrix_bound liePrime) ((N + 2) ^ e) ∧
    SpannedByBounded (two_pow_mono liePrime) ((N + 2) ^ e)
def SquareMatrix3 : Prop := ∀ g r, (∀ 𝔩 : Lie (g + r), ∃ N, SizeAtMost2 𝔩 N) ∧
  (∀ (c : ℝ) N, 0 < c → ∃ 𝒩 : Set (Lie (g + r)), 𝒩.Finite ∧ ∀ 𝔩 T, IsReducedMixedPoint c T → SizeAtMost2 𝔩 N →
    (IsAdmissibleExtension 𝔩 T → 𝔩 ∈ 𝒩) ∧ (TorsionMatrixCompatibility 𝔩 T → ∃ liePrime ∈ 𝒩, liePrime ≤ 𝔩 ∧ TorsionMatrixCompatibility liePrime T ∧ lieLocus liePrime T = lieLocus 𝔩 T ∧ ∀ 𝔲, modular_uniform_below_budget g 𝔲 ≤ 𝔩 → modular_uniform_below_budget g 𝔲 ≤ liePrime)) ∧
  ∀ (Γ : Subgroup (SubFamily (g + r))) 𝔥 T, (∀ γ ∈ Γ, FixesLowVectors γ) → IsAdmissibleExtension 𝔥 T →
    ∀ T' ∈ siegelBlockMatrices g r, T' ∈ closure (orbitSet Γ (lieLocus 𝔥 T)) → T' ∈ orbitSet Γ (lieLocus 𝔥 T)
def ExistsPointCommutingWithLieCentralizer : Prop := ∀ g (𝔫 : Lie g), ∃ t ∈ 𝔫, ∀ τ, Siegel2.TorsionMatrixCompatibility 𝔫 τ → ∃ τ' ∈ Siegel2.lieLocus 𝔫 τ, hcLe2 τ' * toR t = toR t * hcLe2 τ' ∧
  ∀ A ∈ 𝔫, A * t = t * A → hcLe2 τ' * toR A = toR A * hcLe2 τ'
def OrbitDimensionAndIntersectionFormula : Prop := ∀ g r (𝔮 𝔟 ambientLie : Lie (g + r)) (𝔲 uPrime2 : Sub r) a a', AdmissibleLieDecomposition 𝔮 𝔟 ambientLie uPrime2 → modular_uniform_below_budget g 𝔲 ≤ 𝔟 → IsAdmissibleExtension 𝔮 a →
  a' ∈ lieLocus 𝔟 a → IsAdmissibleExtension ambientLie a' →
    hFinMod (specialHull uPrime2 a') a' + hFinMod (𝔟 ⊓ specialHull 𝔲 a) a = hFinMod (specialHull 𝔲 a) a + Module.finrank ℚ uPrime2 ∧
    hFinMod ambientLie a' + hFinMod 𝔟 a = hFinMod 𝔮 a + Module.finrank ℚ uPrime2 ∧ lieLocus 𝔟 a ∩ lieLocus ambientLie a' = lieLocus (modular_uniform_below_budget g uPrime2) a'
end MixedShimura2
