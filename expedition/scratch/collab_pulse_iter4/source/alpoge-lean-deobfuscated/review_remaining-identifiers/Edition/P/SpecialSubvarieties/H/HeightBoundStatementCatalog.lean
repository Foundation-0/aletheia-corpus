/- Reading edition
Formulates the quantitative statements used in the argument. They give polynomial bounds
with tower-sized exponents for theta heights, linear relations, Lie algebra generators,
field degrees and torsion orders.
-/

import P.MixedShimura.E.EffectiveReductionStepStatements
import P.AdditionalResults.T.TowerBoundsForReciprocalsAndTheta
set_option autoImplicit false
noncomputable section
namespace GrowthBounds.Le
theorem survives {j R : ℕ} {α β : Type} [Fintype α] [Fintype β] (h : Le j R (Fintype.card α)) (h' : Le j R (Fintype.card β)) :
    Le (j + 1) R (Module.finrank ℚ (Matrix α β ℚ)) :=
  (h.mul h').of_le2 (by rw [Module.finrank_matrix, Module.finrank_self, mul_one])
end GrowthBounds.Le
namespace MixedShimura2
open GrowthBounds
def HasBoundedComplexity (j R : ℕ) (f : ℕ → ℕ) : Prop := ∃ c, Le j R c ∧ ShiftedNatPowerBound c f
namespace HasBoundedComplexity
variable {j k R a : ℕ} {f h : ℕ → ℕ}
theorem const (x : Le j R a) : HasBoundedComplexity j R fun _ => a := ⟨a, x, ShiftedNatPowerBound.const a⟩
theorem id2 : HasBoundedComplexity j R fun x => x := ⟨1, Le.discriminant_estimates_le_bound, ShiftedNatPowerBound.id2⟩
theorem mul (x : HasBoundedComplexity j R f) (y : HasBoundedComplexity j R h) : HasBoundedComplexity (j + 1) R fun N => f N * h N :=
  let ⟨_, a, b⟩ := x; let ⟨_, c, d⟩ := y; ⟨_, a.add c, b.mul d⟩
theorem add (x : HasBoundedComplexity j R f) (y : HasBoundedComplexity j R h) : HasBoundedComplexity (j + 2) R fun N => f N + h N :=
  let ⟨_, a, b⟩ := x; let ⟨_, c, d⟩ := y; ⟨_, (a.add c).add Le.discriminant_estimates_le_bound, b.add d⟩
theorem pow (x : HasBoundedComplexity j R f) (y : Le j R a) : HasBoundedComplexity (j + 1) R fun N => f N ^ a :=
  let ⟨_, b, c⟩ := x; ⟨_, b.mul y, c.pow a⟩
theorem outputMatrix (hR : ScaleAtLeast65536 R) (x : HasBoundedComplexity 99 (E k R) f) : ∃ c, c ≤ E (k + 1) R ∧ ∀ N, f N ≤ (N + 2) ^ c :=
  let ⟨c, a, b⟩ := x; ⟨c, le_E_succ_of_Le hR a, b⟩
theorem real_ceiling_bound (hR : ScaleAtLeast65536 R) (x : HasBoundedComplexity 98 (E k R) f) : ∃ c, c ≤ E (k + 1) R ∧ ∀ X : ℝ, 0 ≤ X → (f ⌈X⌉₊ : ℝ) ≤ (X + 2) ^ c := by
  obtain ⟨c, a, h⟩ := x
  refine ⟨2 * c, le_E_succ_of_Le hR (Le.mul Le.discriminant_estimates_le_bound a), fun X hX => (show _ ≤ ((⌈X⌉₊ : ℝ) + 2) ^ c by exact_mod_cast h _).trans ?_⟩
  rw [pow_mul]
  exact pow_le_pow_left₀ (by positivity) (by nlinarith [Nat.ceil_lt_add_one hX]) c
end HasBoundedComplexity
end MixedShimura2
section
namespace MixedShimura2.Special2
open Matrix Complex NumberField
open ThetaMatrixArithmetic (hIdem4 logDeriv2 normSq2 augmentedCoords survives twistedTranslate thetaChar IsHolomorphicAtIdentity riemannQuarticRelation cellsFromWires rationalInvariantSubspaces Dual)
def ThetaHeightQuadraticStatement : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (M : ℕ), 4 ∣ M → 0 < M → ∀ R₀ : ℕ, GrowthBounds.ScaleAtLeast65536 R₀ → Fintype.card ι ≤ R₀ → M ≤ R₀ → ∃ c : ℝ, c ≤ GrowthBounds.E 1 R₀ ∧
  ∀ (E : Matrix ι ι ℤ) J θ g,
  thetaChar E J θ → riemannQuarticRelation g E θ → g ≤ Fintype.card ι → HasBoundedAnnihilatingPolynomial (valClosure E θ M 0) → ∃ 𝒜 : Submodule ℚ (ι → ℝ),
    (∀ P, P ∈ 𝒜 ↔ HasBoundedAnnihilatingPolynomial (valClosure E θ M P)) ∧ (∀ a, augmentedCoords a ∈ 𝒜) ∧ ∀ P ∈ 𝒜, (∀ N, 0 < N → M ∣ N → HasBoundedAnnihilatingPolynomial (valClosure E θ N P) ∧
      projectiveHeight (valClosure E θ N P) ≤ projectiveHeight (valClosure E θ M P) + c * (projectiveHeight (valClosure E θ M 0) + 1)) ∧ ∀ Q ∈ 𝒜,
      |projectiveHeight (valClosure E θ M (P + Q)) + projectiveHeight (valClosure E θ M (P - Q)) - 2 * projectiveHeight (valClosure E θ M P) - 2 * projectiveHeight (valClosure E θ M Q)| ≤
        c * (projectiveHeight (valClosure E θ M 0) + 1)
def BoundedKernelSpanning : Prop := ∀ n : ℕ, ∀ R₀ : ℕ, GrowthBounds.ScaleAtLeast65536 R₀ → n ≤ R₀ → ∃ c : ℕ, c ≤ GrowthBounds.E 1 R₀ ∧
  ∀ (ν : (Fin n → ℤ) → ℝ) (X : ℝ), 1 ≤ X → (∀ a b, ν (a + b) ≤ ν a + ν b) →
  (∀ (t : ℤ) a, ν (t • a) = |(t : ℝ)| * ν a) → (∀ i, ν (Pi.single i 1) ≤ X) → (∀ a, ν a * X < 1 → ν a = 0) →
  ∀ a, ν a = 0 → ∃ q : ℤ, q ≠ 0 ∧ q • a ∈ Submodule.span ℤ {b | ν b = 0 ∧ ∀ i, |(b i : ℝ)| ≤ (X + 1) ^ c}
def SmallHeightRootOfUnity : Prop := ∃ c : ℕ, c ≤ 5 ∧ ∀ (k : ComplexSubfield) [NumberField k] (x : k), x ≠ 0 →
  Height.logHeight₁ x * (Module.finrank ℚ k + 2) ^ c < 1 → ∃ e : ℕ, 0 < e ∧ e ≤ (Module.finrank ℚ k + 2) ^ c ∧ x ^ e = 1
end MixedShimura2.Special2
end
section
namespace MixedShimura2.MixedArithmeticBounds
open Matrix Complex NumberField MixedShimura2.Special2
open ThetaMatrixArithmetic (hIdem4 logDeriv2 normSq2 augmentedCoords survives twistedTranslate thetaChar ArithmeticCompatibleForms Std riemannQuarticRelation cellsFromWires IsRat queryKey realMatrix IntLatticeEnd Small2)
def ThetaLinearRelationStatement : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι], ∀ R₀ : ℕ, GrowthBounds.ScaleAtLeast65536 R₀ → Fintype.card ι ≤ R₀ → ∃ c : ℕ, c ≤ GrowthBounds.E 1 R₀ ∧
  ∀ (E : Matrix ι ι ℤ) J θ (k : ComplexSubfield) [NumberField k]
  (η : ℝ) (N' R : ℕ) (w : ι → ℝ) (y : Fin (4 * R + 3) → ι → ℤ), thetaChar E J θ → 0 < N' → 1 ≤ η → 60 * R * normSq2 E J w ≤ 1 →
  (∀ σ, IsTrivialOn k σ → ∀ N, 0 < N → ∃ (u : _) (b : ι → ℤ), ThetaLineGaloisCompatibility E θ N σ u w (N' • b)) →
  (∀ N, 0 < N → N' ∣ N → ∀ t : ℚ, |t| ≤ R → HasBoundedAnnihilatingPolynomial (valClosure E θ N ((t : ℝ) • w)) ∧ projectiveHeight (valClosure E θ N ((t : ℝ) • w)) ≤ η) →
  (∀ P x, ∃ a, ‖θ x‖ ≤ Real.exp η * ‖twistedTranslate E (survives N' a) θ P‖) →
  c * Module.finrank ℚ k * (η + Real.log (R + 1)) < R → ∀ n : ℕ, ∃ ξ : Fin _ → ℂ, ξ ≠ 0 ∧ ∀ j : ℤ, |j| ≤ R * 2 ^ n →
    ∀ a : ι → ℤ, ∑ i, ξ i * twistedTranslate E (survives N' (y i)) θ (((j : ℝ) / 2 ^ n) • w + augmentedCoords (N' • a)) = 0
def ThetaTranslationBoundStatement : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (M r : ℕ), 4 ∣ M → 0 < M → ∀ R₀ : ℕ, GrowthBounds.ScaleAtLeast65536 R₀ → Fintype.card ι ≤ R₀ → M ≤ R₀ → r ≤ R₀ → ∃ c : ℕ, c ≤ GrowthBounds.E 2 R₀ ∧
  ∀ (E : Matrix ι ι ℤ) J θ g
  (k : ComplexSubfield) [NumberField k] (X : ℝ) (v : Matrix ι (Fin r) ℝ), thetaChar E J θ → riemannQuarticRelation g E θ → g ≤ Fintype.card ι → Std E →
  Module.finrank ℚ k ≤ X → (∀ i j, |J i j| ≤ X) → HasBoundedAnnihilatingPolynomial (valClosure E θ M 0) → projectiveHeight (valClosure E θ M 0) ≤ X →
  (∀ j, HasBoundedAnnihilatingPolynomial (valClosure E θ M (vᵀ j)) ∧ projectiveHeight (valClosure E θ M (vᵀ j)) ≤ X) →
  (∀ P x, ∃ a, ‖θ x‖ ≤ Real.exp X * ‖valClosure E θ M P a‖) → GaloisTransportAlongLattice E θ k v → IsTranslationBound v ((X + 2) ^ c)
def ExpTranslationBoundStatement : Prop := ∀ r : ℕ, ∀ R₀ : ℕ, GrowthBounds.ScaleAtLeast65536 R₀ → r ≤ R₀ → ∃ c : ℕ, c ≤ GrowthBounds.E 2 R₀ ∧
  ∀ (k : ComplexSubfield) [NumberField k] (X : ℝ) (z : Fin r → ℂ), Module.finrank ℚ k ≤ X →
  (∀ j, Siegel2.ex (z j) ∈ k ∧ projectiveHeight ![1, Siegel2.ex (z j)] ≤ X) → IsTranslationBound (replicateRow Unit z) ((X + 2) ^ c)
def PenalizedGeneratorBounds : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι], ∀ R₀ : ℕ, GrowthBounds.ScaleAtLeast65536 R₀ → Fintype.card ι ≤ R₀ → ∃ m c : ℕ, m ≤ GrowthBounds.E 2 R₀ ∧
  c ≤ GrowthBounds.E 2 R₀ ∧ ∀ (E : Matrix ι ι ℤ) J (X : ℝ), ArithmeticCompatibleForms E J → Std E →
  0 ≤ X → Small2 (IntLatticeEnd J) X → ∃ (A : Fin m → Matrix (ι × Fin 2) (ι × Fin 2) ℤ) (D : Fin m → ℕ),
    (∀ l, EquivariantBasisChanges E J (A l) (D l) ∧ (D l : ℝ) ≤ (X + 2) ^ c ∧ queryKey (upperRightBlock (A l)) ∈ IntLatticeEnd J ∧ ∀ p q, |(A l p q : ℝ)| ≤ (X + 2) ^ c) ∧
      IntLatticeEnd J ⊆ Submodule.span ℚ (Set.range fun l => queryKey (upperRightBlock (A l)))
def ThetaFieldDegreeBound : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι], ∀ R₀ : ℕ, GrowthBounds.ScaleAtLeast65536 R₀ → Fintype.card ι ≤ R₀ → ∃ c : ℕ, c ≤ GrowthBounds.E 1 R₀ ∧
  ∀ (E : Matrix ι ι ℤ) J θ (k : ComplexSubfield) [NumberField k]
  (w : ι → ℝ) (N : ℕ), thetaChar E J θ → 0 < N → (∀ σ, IsTrivialOn k σ → ∃ u b, ThetaLineGaloisCompatibility E θ N σ u w b) → ∃ k' : ComplexSubfield,
    FiniteDimensional ℚ k' ∧ k ≤ k' ∧ Module.finrank ℚ k' ≤ Module.finrank ℚ k * (N + 2) ^ c ∧ firstRadius k' (valClosure E θ N w)
def LinearRelationApproximation : Prop := ∀ (m n : Type) [Fintype m] [Fintype n], ∀ R₀ : ℕ, GrowthBounds.ScaleAtLeast65536 R₀ → Fintype.card m ≤ R₀ → Fintype.card n ≤ R₀ → ∃ c : ℕ, c ≤ GrowthBounds.E 3 R₀ ∧
  ∀ (X : ℕ) (𝒮 : Set (Matrix m n ℤ)) (x : Matrix m n ℂ),
  (∀ i j, |(x i j).re| ≤ X) → (∀ a ∈ 𝒮, (∀ i j, |a i j| ≤ X) ∧ ∃ (e : ℕ) (z : ℤ), 0 < e ∧ e ≤ X ∧
    e * ∑ i, ∑ j, a i j * x i j = z) →
  ∃ (q : ℕ) (z : Matrix m n ℤ) (U : Submodule ℚ (Matrix m n ℚ)), 0 < q ∧ q ≤ (X + 2) ^ c ∧ (∀ i j, |z i j| ≤ (X + 2) ^ c) ∧
    SpannedByBounded U ((X + 2) ^ c) ∧ (∀ w, w ∈ U ↔ ∀ a ∈ 𝒮, ∑ i, ∑ j, a i j * w i j = 0) ∧
    (∀ a ∈ 𝒮, ∑ i, ∑ j, a i j * (x i j + z i j / q) = 0) ∧
    ∀ (K : Type) [Field K] [CharZero K] (w : Matrix m n K), w ∈ baseChangeSubmodule K U ↔ ∀ a ∈ 𝒮, ∑ i, ∑ j, a i j * w i j = 0
end MixedShimura2.MixedArithmeticBounds
end
section
namespace MixedShimura2.MixedArithmeticBounds
open Matrix Complex NumberField Siegel2
open MixedShimura2.Special2 (ComplexSubfield projectiveHeight HasBoundedAnnihilatingPolynomial coordinateRatio valClosure beta2 depth4 UniformFrobeniusCondition GaloisTransportOfNormalizer GlobalSections2 HasPairedFlagTransfer hNPos4 BoundedSeminormKernelGenerators)
open Siegel2.ThetaAndLieBounds (Support2 HasIntegralHeightBound IsOptimalLieSubalgebra)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
def ThetaNormTwoSidedBound (g M b : ℕ) : Prop := ∀ τ : CoordinateFamily g, IsReduced3 (1 / N.reduce2 g) τ → ∀ y,
  Real.exp (-(b * (1 + imaginaryTrace τ))) ≤ ‖eval2 M τ y‖ ∧ ‖eval2 M τ y‖ ≤ b
def MixedLevelBounds (g M b : ℕ) : Prop := GrowthBounds.Good g M b ∧ ThetaNormTwoSidedBound g M b ∧ PointedDifferentialAlgebra.TaggedIndex g M ∧ PointedDifferentialAlgebra.TaggedIndex g (M ^ 2)
def PeriodDataHeightBounds : Prop := ∀ g M R₀, GrowthBounds.Good g M R₀ → ∃ e : ℕ, e ≤ GrowthBounds.E 15 R₀ ∧
  ∀ (τ : CoordinateFamily g) k η, IsReduced3 (1 / N.reduce2 g) τ → Support2 M k τ → HasIntegralHeightBound M k τ η →
  let P := (Module.finrank ℚ k + η + 2) ^ e
  (∀ i j, |hcLe2 τ i j| ≤ P) ∧ imaginaryTrace τ ≤ P ∧ ThetaMatrixArithmetic.Small2 (ThetaMatrixArithmetic.IntLatticeEnd (-hcLe2 τ)) P ∧ ∃ 𝔩, IsOptimalLieSubalgebra 𝔩 τ ∧ ThetaMatrixArithmetic.Small2 (ThetaAndLieBounds.intStep 𝔩) P
def AlgebraicityFieldExtension : Prop := ∀ g M, PointedDifferentialAlgebra.TaggedIndex g M → PointedDifferentialAlgebra.TaggedIndex g (M ^ 2) → ∀ R₀ : ℕ, GrowthBounds.ScaleAtLeast65536 R₀ → g ≤ R₀ → M ≤ R₀ → ∃ C : ℕ, C ≤ GrowthBounds.E 3 R₀ ∧
  ∀ (τ : CoordinateFamily g) k, Support2 M k τ → ∃ k₁ : ComplexSubfield, FiniteDimensional ℚ k₁ ∧ k ≤ k₁ ∧
  Module.finrank ℚ k₁ ≤ C * Module.finrank ℚ k ^ 2 ∧ ∀ r (v : MixedShimura2.IsPowerProductForm g r ℝ) k', k₁ ≤ k' →
    (∀ j, firstRadius k' (valClosure (-J (Fin g) ℤ) (ThetaAndLieBounds.realOrder τ) M (vᵀ j))) → GaloisTransportAlongLattice (-J (Fin g) ℤ) (ThetaAndLieBounds.realOrder τ) k' v
def BoundedRationalTranslationDecomposition : Prop := ∀ g r m, ∀ R₀ : ℕ, GrowthBounds.ScaleAtLeast65536 R₀ → g ≤ R₀ → r ≤ R₀ → m ≤ R₀ → ∃ c : ℕ, c ≤ GrowthBounds.E 5 R₀ ∧
  ∀ τ ∈ siegelProof g, ∀ (v : MixedShimura2.IsPowerProductForm g r ℝ) (ψ : Fin m → MatrixFamily g ℤ) (D : Fin m → ℕ) (X : ℕ),
  (∀ i j, |v i j| ≤ 1) → (∀ l, 0 < D l ∧ D l ≤ X ∧ intToRat (ψ l) ∈ ThetaMatrixArithmetic.IntLatticeEnd (-hcLe2 τ) ∧ ∀ i j, |ψ l i j| ≤ X) →
  ThetaMatrixArithmetic.IntLatticeEnd (-hcLe2 τ) ⊆ Submodule.span ℚ (Set.range fun l => intToRat (ψ l)) →
  IsTranslationBound (of fun p : Fin (m * r) => (D p.divNat : ℝ)⁻¹ • toR (intToRat (ψ p.divNat)) *ᵥ vᵀ p.modNat)ᵀ X →
  ∃ (q : ℕ) (v₀ : MixedShimura2.IsPowerProductForm g r ℤ) (U : _), 0 < q ∧ q ≤ (X + 2) ^ c ∧ (∀ i j, |v₀ i j| ≤ (X + 2) ^ c) ∧ SpannedByBounded U ((X + 2) ^ c) ∧
    IsVectorRelationSpace τ v (hqFixed q v₀) U
def BoundedTraceAnnihilatorDecomposition : Prop := ∀ g r, ∀ R₀ : ℕ, GrowthBounds.ScaleAtLeast65536 R₀ → g ≤ R₀ → r ≤ R₀ → ∃ c : ℕ, c ≤ GrowthBounds.E 5 R₀ ∧
  ∀ (U : Submodule ℚ (MixedShimura2.IsPowerProductForm g r ℚ)) (X : ℕ), SpannedByBounded U X → ∃ χ : Fin (r * r) → ReducedFourVertexData r ℤ,
  (∀ l, IsSymmetricTraceAnnihilator (χ l) U ∧ ∀ i j, |χ l i j| ≤ (X + 2) ^ c) ∧ ∀ (s : CoordinateFamily r) (Y n : ℕ), 0 < n → n ≤ Y → s.IsSymm → X ≤ Y → (∀ i j, |(s i j).re| ≤ Y) →
    IsTranslationBound (replicateRow Unit fun l => (n : ℂ) * ((χ l).map Int.cast * s).trace) Y → ∃ (q : ℕ) (s₀ : ReducedFourVertexData r ℤ) (L : _), 0 < q ∧
      q ≤ (Y + 2) ^ c ∧ (∀ i j, |s₀ i j| ≤ (Y + 2) ^ c) ∧ SpannedByBounded L ((Y + 2) ^ c) ∧ IsCentralRelationSpace s U (hqFixed q s₀) L
def LieAlgebraGeneratorBounds : Prop := ∀ g r, ∀ R₀ : ℕ, GrowthBounds.ScaleAtLeast65536 R₀ → g ≤ R₀ → r ≤ R₀ → ∃ c : ℕ, c ≤ GrowthBounds.E 5 R₀ ∧
  ∀ (𝔩 𝔢 : Submodule ℚ (MatrixFamily g ℚ)) (U : Submodule ℚ (MixedShimura2.IsPowerProductForm g r ℚ)) (L : Sub r) (X q q' : ℕ)
  (v₀ : MixedShimura2.IsPowerProductForm g r ℤ) (s₀ : ReducedFourVertexData r ℤ) (𝔥 : Lie (g + r)), SpannedByBounded 𝔩 X → SpannedByBounded 𝔢 X → SpannedByBounded U X → SpannedByBounded L X → 0 < q → q ≤ X → 0 < q' → q' ≤ X → (∀ i j, |v₀ i j| ≤ X) →
  (∀ i j, |s₀ i j| ≤ X) → s₀.IsSymm → (∀ A, A ∈ 𝔥 ↔ ∃ c a, ∃ v ∈ U, ∃ S ∈ L, jacobiBlockMatrix 1 (hqFixed q v₀) (hqFixed q' s₀) * A *
    (jacobiBlockMatrix 1 (hqFixed q v₀) (hqFixed q' s₀))⁻¹ = toSubmodule2 c a v S ∧ IsInfinitesimallySymplectic a ∧ (∃ b ∈ 𝔩, a - b ∈ 𝔢) ∧ ∀ w ∈ U, a * w ∈ U) →
  SpannedByBounded 𝔥.toSubmodule ((X + 2) ^ c)
def BlockRelationDataBounds : Prop := ∀ g M b, MixedLevelBounds g M b → ∀ r R₀, b ≤ R₀ → r ≤ R₀ → ∃ e : ℕ, e ≤ GrowthBounds.E 16 R₀ ∧
  ∀ (T : CoordinateFamily (g + r)) k (X : ℕ), IsReducedMixedPoint (1 / N.reduce2 g) T → HasBoundedArithmeticData M T k X →
  ∃ (𝔩 : Lie g) (q : ℕ) (v₀ : MixedShimura2.IsPowerProductForm g r ℤ) (U : _), IsOptimalLieSubalgebra 𝔩 (tau2 T) ∧ ThetaMatrixArithmetic.Small2 (ThetaAndLieBounds.intStep 𝔩) ((X + 2) ^ e) ∧
    ThetaMatrixArithmetic.Small2 (ThetaMatrixArithmetic.IntLatticeEnd (-hcLe2 (tau2 T))) ((X + 2) ^ e) ∧ 0 < q ∧ q ≤ (X + 2) ^ e ∧ (∀ i j, |v₀ i j| ≤ (X + 2) ^ e) ∧
    SpannedByBounded U ((X + 2) ^ e) ∧ IsVectorRelationSpace (tau2 T) (lowerUnit T) (hqFixed q v₀) U
def SpecialPointTorsionOrderBound : Prop := ∀ g M b, MixedLevelBounds g M b → ∀ r R₀, b ≤ R₀ → r ≤ R₀ → ∃ c : ℕ, c ≤ GrowthBounds.E 17 R₀ ∧
  ∀ (T : CoordinateFamily (g + r)) (k : ComplexSubfield) [NumberField k] y, Special2.specializationData4 M T k y →
    ∃ N : ℕ, SizeAtMost2 (beta2 ⊥ T) N ∧ (N : ℝ) ≤ (Module.finrank ℚ k + Special2.ht y + 2) ^ c
end MixedShimura2.MixedArithmeticBounds
end
