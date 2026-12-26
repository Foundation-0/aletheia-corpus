/- Reading edition
Introduces complex structures, slice coordinates and Lie subalgebra domains on Siegel
space, stating properties of symplectic transport, slice parametrizations, projection
characterizations and countability of special points.
-/

import P.Siegel.S.SiegelThetaAndLieDomainFoundations

noncomputable section
namespace Siegel2
open Matrix Complex MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

def toC (A : MatrixFamily g ℝ) : MatrixFamily g ℂ := A.map ofReal
def degreeBlock (𝔩 : Lie g) : Submodule ℂ (MatrixFamily g ℂ) := Submodule.span ℂ ((fun A => toC (toR A)) '' (𝔩 : Set (MatrixFamily g ℚ)))
def extendModuli (τ : CoordinateFamily g) : MatrixFamily g ℝ := -(J (Fin g) ℝ * hcLe2 τ)
def conjugateTauMatrix (τ : CoordinateFamily g) : CoordinateFamily g := τ.map (starRingEnd ℂ)
def co (τ₀ τ : CoordinateFamily g) : CoordinateFamily g := (τ - conjugateTauMatrix τ₀)⁻¹ - (τ₀ - conjugateTauMatrix τ₀)⁻¹
def sliceToPoint (τ₀ s : CoordinateFamily g) : CoordinateFamily g := conjugateTauMatrix τ₀ + ((τ₀ - conjugateTauMatrix τ₀)⁻¹ + s)⁻¹
def residue_partition_sum_mem (τ₀ s : CoordinateFamily g) : MatrixFamily g ℂ := periodGraphInclusion (conjugateTauMatrix τ₀) * s * periodGraphQuotient (conjugateTauMatrix τ₀)
def realSliceMatrix (τ₀ s : CoordinateFamily g) : MatrixFamily g ℝ := (residue_partition_sum_mem τ₀ s).map fun z => 2 * z.re
open scoped ComplexOrder in
def additional_joint_input_proof (τ₀ : CoordinateFamily g) : Set (CoordinateFamily g) := {s | s.IsSymm ∧
  ((1 / 4 : ℂ) • ((τ₀.map im)⁻¹).map ofReal - sᴴ * (τ₀.map im).map ofReal * s).PosDef}
def slice (𝔩 : Lie g) (τ₀ : CoordinateFamily g) : Submodule ℂ (CoordinateFamily g) := Submodule.span ℂ {s | s.IsSymm ∧ residue_partition_sum_mem τ₀ s ∈ degreeBlock 𝔩}
def IsCellProjection (𝔩 : Lie g) (N : ℕ) (v : TensorMatrix g ℤ) : Prop := 0 < N ∧
  ∀ A : MatrixFamily g ℤ, intToRat (map_mem2 v A) ∈ 𝔩 ∧ ∀ Y ∈ 𝔩, (((N : ℚ) • intToRat A - intToRat (map_mem2 v A)) * Y).trace = 0
def HasBoundedDuplicationModel (α : MatrixFamily g ℚ) (𝔩 liePrime : Lie g) : Prop := ∀ A, A ∈ 𝔩 ↔ α * A * α⁻¹ ∈ liePrime
def empty2 (S : Matrix (Fin g) (Fin g) ℝ) : MatrixFamily g ℝ := fromBlocks 0 S 0 0

def coefficientNorm2 : Prop := ∀ g, (∀ τ ∈ siegelProof g, hcLe2 τ * hcLe2 τ = -1 ∧ IsInfinitesimallySymplectic (hcLe2 τ) ∧ (extendModuli τ).PosDef ∧ (extendModuli τ).det = 1 ∧
  ∀ A, isComplexStructureAt τ A ↔ A = hcLe2 τ) ∧ Set.InjOn hcLe2 (siegelProof g) ∧ ContinuousOn hcLe2 (siegelProof g) ∧ (siegelProof g).Nonempty
def GramDeterminantBounds : Prop := ∀ g, (∀ (γ : MatrixFamily g ℤ) τ, act2 γ τ = rationalSymplecticAction (intToRat γ) τ) ∧
  (∀ γ : SubFamily g, intToRat γ.1 ∈ symplecticGroup (Fin g) ℚ ∧ ∀ τ ∈ siegelProof g, (den γ.1 τ).det ≠ 0 ∧
    ∀ δ : SubFamily g, den (δ * γ).1 τ = den δ.1 (act2 γ.1 τ) * den γ.1 τ) ∧
  (∀ τ : CoordinateFamily g, rationalSymplecticAction 1 τ = τ ∧ rationalSymplecticAction (-1) τ = τ) ∧
  ∀ α ∈ symplecticGroup (Fin g) ℚ, ContinuousOn (rationalSymplecticAction α) (siegelProof g) ∧ ∀ τ ∈ siegelProof g, rationalSymplecticAction α τ ∈ siegelProof g ∧
    hcLe2 (rationalSymplecticAction α τ) = toR α * hcLe2 τ * (toR α)⁻¹ ∧
    ∀ β ∈ symplecticGroup (Fin g) ℚ, rationalSymplecticAction (β * α) τ = rationalSymplecticAction β (rationalSymplecticAction α τ)
def hCoordBounds : Prop := ∀ g, (∀ U : Submodule ℚ (MatrixFamily g ℚ), Module.finrank ℝ (realSpan2 (U : Set (MatrixFamily g ℚ))) = Module.finrank ℚ U ∧
    ∃ T : Finset (MatrixFamily g ℚ), ∀ A, A ∈ U ↔ ∀ B ∈ T, (B * A).trace = 0) ∧
  (∀ (T : Set (MatrixFamily g ℚ)) (Y : MatrixFamily g ℝ), Y ∈ realSpan2 {A | ∀ B ∈ T, (B * A).trace = 0} ↔
    ∀ B ∈ T, (toR B * Y).trace = 0) ∧
  ∀ (𝔩 : Lie g), (∀ Y Z : MatrixFamily g ℝ, toC Y + I • toC Z ∈ degreeBlock 𝔩 ↔ Y ∈ project2 𝔩 ∧ Z ∈ project2 𝔩) ∧
    (∀ A, toR A ∈ project2 𝔩 ↔ A ∈ 𝔩) ∧ (∀ Y ∈ project2 𝔩, ∀ Z ∈ project2 𝔩, Y * Z - Z * Y ∈ project2 𝔩) ∧
    project2 𝔩 ≤ (project2 𝔩).topologicalClosure ∧ (project2 𝔩 : Set (MatrixFamily g ℝ)) ⊆ closure (toR '' (𝔩 : Set (MatrixFamily g ℚ)))
def LocalUniformization : Prop := ∀ g, (∀ 𝒮 : Set (Lie g), project2 (sInf 𝒮) = ⨅ 𝔥 ∈ 𝒮, project2 𝔥) ∧
  (∃ 𝔰 : Lie g, (∀ A, A ∈ 𝔰 ↔ IsInfinitesimallySymplectic A) ∧ ∀ Y, Y ∈ project2 𝔰 ↔ IsInfinitesimallySymplectic Y) ∧
  (∀ (𝔩 : Lie g) Y, Y ∈ project2 𝔩.normalizer ↔ ∀ A ∈ 𝔩, Y * toR A - toR A * Y ∈ project2 𝔩) ∧
  (∀ T : Set (MatrixFamily g ℚ), ∃ 𝔷 : Lie g, (∀ A, A ∈ 𝔷 ↔ ∀ B ∈ T, A * B = B * A) ∧
    ∀ Y, Y ∈ project2 𝔷 ↔ ∀ B ∈ T, Y * toR B = toR B * Y) ∧
  ∀ τ ∈ siegelProof g, IsAdmissibleExtension (partner τ) τ ∧ ∀ 𝔥, hcLe2 τ ∈ project2 𝔥 → partner τ ≤ 𝔥
def SpecialLieStructure : Prop := ∀ g (𝔩 : Lie g) τ, TorsionMatrixCompatibility 𝔩 τ → (∀ Y ∈ project2 𝔩, hcLe2 τ * Y * hcLe2 τ ∈ project2 𝔩) ∧
  (∀ Y ∈ project2 𝔩, (∀ Z ∈ project2 𝔩, (Y * Z).trace = 0) → Y = 0) ∧ (∃ N, PrimePowerOrbitLocalSpec (𝔩 : Set (MatrixFamily g ℚ)) N) ∧
  (∀ N, PrimePowerOrbitLocalSpec (𝔩 : Set (MatrixFamily g ℚ)) N ↔ ∃ v, IsCellProjection 𝔩 N v) ∧
  (∃ A ∈ project2 𝔩, ∀ Y ∈ project2 𝔩, (hcLe2 τ - A) * Y = Y * (hcLe2 τ - A) ∧ ((hcLe2 τ - A) * Y).trace = 0) ∧
  ∀ N v, IsCellProjection 𝔩 N v → let e := map_mem2 (v.map (Int.cast : ℤ → ℝ))
    (∀ Y, e Y ∈ project2 𝔩) ∧ (∀ Y ∈ project2 𝔩, e Y = (N : ℝ) • Y) ∧ (∀ Y Z, (e Y * Z).trace = (Y * e Z).trace) ∧
    ∀ Y, e (hcLe2 τ * Y - Y * hcLe2 τ) = hcLe2 τ * e Y - e Y * hcLe2 τ
def SiegelCoordinateChart : Prop := ∀ g, ∀ τ₀ ∈ siegelProof g, (∀ τ ∈ siegelProof g, co τ₀ τ ∈ additional_joint_input_proof τ₀ ∧ sliceToPoint τ₀ (co τ₀ τ) = τ) ∧
  (∀ s ∈ additional_joint_input_proof τ₀, sliceToPoint τ₀ s ∈ siegelProof g ∧ co τ₀ (sliceToPoint τ₀ s) = s ∧ ((τ₀ - conjugateTauMatrix τ₀)⁻¹ + s).det ≠ 0) ∧
  co τ₀ τ₀ = 0 ∧ Convex ℝ (additional_joint_input_proof τ₀) ∧ (∃ O, IsOpen O ∧ additional_joint_input_proof τ₀ = O ∩ {s | s.IsSymm}) ∧
  ContinuousOn (co τ₀) (siegelProof g) ∧ ContinuousOn (sliceToPoint τ₀) (additional_joint_input_proof τ₀)
def TangentSymplecticCorrespondence : Prop := ∀ g, ∀ τ₀ ∈ siegelProof g, (∀ s : CoordinateFamily g, s.IsSymm → IsInfinitesimallySymplectic (realSliceMatrix τ₀ s) ∧ realSliceMatrix τ₀ s ∈ anticommutingSubmodule τ₀) ∧
  (∀ Y ∈ anticommutingSubmodule τ₀, IsInfinitesimallySymplectic Y → ∃! s : CoordinateFamily g, s.IsSymm ∧ realSliceMatrix τ₀ s = Y) ∧
  (∀ s ∈ additional_joint_input_proof τ₀, hcLe2 (sliceToPoint τ₀ s) * (1 + realSliceMatrix τ₀ s) = (1 + realSliceMatrix τ₀ s) * hcLe2 τ₀ ∧
    (extendModuli τ₀ * (1 - realSliceMatrix τ₀ s * realSliceMatrix τ₀ s)).PosDef) ∧
  ∀ 𝔩 : Lie g, TorsionMatrixCompatibility 𝔩 τ₀ → (∀ s, s ∈ slice 𝔩 τ₀ ↔ s.IsSymm ∧ realSliceMatrix τ₀ s ∈ project2 𝔩) ∧
    (∀ s, s ∈ slice 𝔩 τ₀ ↔ s.IsSymm ∧ residue_partition_sum_mem τ₀ s ∈ degreeBlock 𝔩) ∧
    Module.finrank ℂ (slice 𝔩 τ₀) = hFinMod 𝔩 τ₀ ∧ Module.finrank ℝ ↥(project2 𝔩 ⊓ anticommutingSubmodule τ₀) = 2 * hFinMod 𝔩 τ₀
def TangentDoublingPolynomial : Prop := ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (Q Y : Matrix κ κ ℝ), Q.PosDef → (Q * Y).IsSymm →
  (Q * (1 - Y * Y)).PosDef → ∃ q : Polynomial ℝ,
    Y = ((2 : ℝ) • Y * (1 - Y * Y)⁻¹) * Polynomial.aeval ((2 : ℝ) • Y * (1 - Y * Y)⁻¹) q
def MemSubvarietyIffCoordInSlice : Prop := ∀ g (𝔩 : Lie g) τ₀, TorsionMatrixCompatibility 𝔩 τ₀ → ∀ τ ∈ siegelProof g, τ ∈ lieLocus 𝔩 τ₀ ↔ co τ₀ τ ∈ slice 𝔩 τ₀
def SubvarietyBasicProperties : Prop := ∀ g (𝔩 : Lie g) τ₀, TorsionMatrixCompatibility 𝔩 τ₀ → τ₀ ∈ lieLocus 𝔩 τ₀ ∧
  (∀ τ ∈ lieLocus 𝔩 τ₀, TorsionMatrixCompatibility 𝔩 τ ∧ lieLocus 𝔩 τ = lieLocus 𝔩 τ₀ ∧ hFinMod 𝔩 τ = hFinMod 𝔩 τ₀) ∧
  (∀ τ ∈ siegelProof g, τ ∈ closure (lieLocus 𝔩 τ₀) → τ ∈ lieLocus 𝔩 τ₀) ∧
  (∀ liePrime, TorsionMatrixCompatibility liePrime τ₀ → (lieLocus 𝔩 τ₀ ⊆ lieLocus liePrime τ₀ ↔ project2 𝔩 ⊓ anticommutingSubmodule τ₀ ≤ project2 liePrime) ∧
    (lieLocus 𝔩 τ₀ ⊆ lieLocus liePrime τ₀ → hFinMod 𝔩 τ₀ ≤ hFinMod liePrime τ₀ ∧ (hFinMod liePrime τ₀ ≤ hFinMod 𝔩 τ₀ → lieLocus 𝔩 τ₀ = lieLocus liePrime τ₀))) ∧
  ∀ (O : Set (CoordinateFamily g)) (𝒳 : Set (Set (CoordinateFamily g))), IsOpen O → τ₀ ∈ O → 𝒳.Finite →
    (∀ X ∈ 𝒳, ∃ liePrime τ', TorsionMatrixCompatibility liePrime τ' ∧ X = lieLocus liePrime τ') → O ∩ lieLocus 𝔩 τ₀ ⊆ ⋃₀ 𝒳 → ∃ X ∈ 𝒳, lieLocus 𝔩 τ₀ ⊆ X
def MinimalLieDomainProperties : Prop := ∀ g (𝔩 : Lie g) τ, (TorsionMatrixCompatibility 𝔩 τ → ∃ ambientLie2 ≤ 𝔩, IsMinimalLie ambientLie2 τ ∧ lieLocus ambientLie2 τ = lieLocus 𝔩 τ ∧ 𝔩 ≤ ambientLie2.normalizer) ∧
  (IsMinimalLie 𝔩 τ → (∀ τ₁ ∈ lieLocus 𝔩 τ, IsMinimalLie 𝔩 τ₁) ∧
    (∀ A ∈ 𝔩, A ∈ Submodule.span ℚ {C | ∃ A ∈ 𝔩, ∃ B ∈ 𝔩, C = A * B - B * A}) ∧
    ∀ liePrime τ', TorsionMatrixCompatibility liePrime τ' → lieLocus 𝔩 τ ⊆ lieLocus liePrime τ' → 𝔩 ≤ liePrime)
def BlockLieProducts : Prop := ∀ g (τ : CoordinateFamily g), (∀ 𝔥 : Lie g, τ ∈ domain2 𝔥 → ∃ hPrime7, IsAdmissibleExtension hPrime7 τ ∧ domain2 hPrime7 = domain2 𝔥) ∧
  (∀ 𝔥 : Lie g, IsAdmissibleExtension 𝔥 τ → TorsionMatrixCompatibility 𝔥 τ ∧ domain2 𝔥 = lieLocus 𝔥 τ ∧ (∀ τ', τ' ∈ domain2 𝔥 ↔ TorsionMatrixCompatibility 𝔥 τ') ∧
    (∀ τ', τ' ∈ domain2 𝔥 ↔ IsAdmissibleExtension 𝔥 τ') ∧ sd τ ≤ hFinMod 𝔥 τ ∧ (hFinMod 𝔥 τ ≤ sd τ → slice 𝔥 τ = slice (partner τ) τ)) ∧
  (∀ 𝔩 : Lie g, TorsionMatrixCompatibility 𝔩 τ → ∃ 𝔥, IsAdmissibleExtension 𝔥 τ ∧ lieLocus 𝔩 τ ⊆ domain2 𝔥 ∧ partner τ ≤ 𝔥 ∧
    hFinMod 𝔥 τ + Module.finrank ℂ ↥(slice 𝔩 τ ⊓ slice (partner τ) τ) = sd τ + hFinMod 𝔩 τ) ∧
  (τ ∈ siegelProof g → TorsionMatrixCompatibility ⊥ τ ∧ lieLocus ⊥ τ = {τ} ∧ ∃ 𝔰, IsAdmissibleExtension 𝔰 τ ∧ domain2 𝔰 = siegelProof g ∧ hFinMod 𝔰 τ = g * (g + 1) / 2)
def LieDomainTransportByIsomorphism : Prop := ∀ g, ∀ α ∈ symplecticGroup (Fin g) ℚ, (∀ 𝔩, ∃ liePrime, HasBoundedDuplicationModel α 𝔩 liePrime) ∧
  (∀ τ ∈ siegelProof g, HasBoundedDuplicationModel α (partner τ) (partner (rationalSymplecticAction α τ)) ∧ sd (rationalSymplecticAction α τ) = sd τ ∧ (IsSpecialPoint τ → IsSpecialPoint (rationalSymplecticAction α τ))) ∧
  ∀ 𝔩 liePrime, HasBoundedDuplicationModel α 𝔩 liePrime → Module.finrank ℚ liePrime = Module.finrank ℚ 𝔩 ∧
    (∀ γ : SubFamily g, α = intToRat γ.1 → ∀ N, PrimePowerOrbitLocalSpec (𝔩 : Set (MatrixFamily g ℚ)) N → PrimePowerOrbitLocalSpec (liePrime : Set (MatrixFamily g ℚ)) N) ∧
    ∀ τ ∈ siegelProof g, (TorsionMatrixCompatibility 𝔩 τ → TorsionMatrixCompatibility liePrime (rationalSymplecticAction α τ)) ∧ (IsMinimalLie 𝔩 τ → IsMinimalLie liePrime (rationalSymplecticAction α τ)) ∧
      (IsAdmissibleExtension 𝔩 τ → IsAdmissibleExtension liePrime (rationalSymplecticAction α τ)) ∧ rationalSymplecticAction α '' lieLocus 𝔩 τ = lieLocus liePrime (rationalSymplecticAction α τ) ∧ hFinMod liePrime (rationalSymplecticAction α τ) = hFinMod 𝔩 τ
def TorsionCriterion : Prop := ∀ g (𝔩 : Lie g) N v τ₀, TorsionMatrixCompatibility 𝔩 τ₀ → IsCellProjection 𝔩 N v → ∀ τ ∈ siegelProof g,
  (PreservesPeriodFlag (v.map (Int.cast : ℤ → ℂ)) τ ↔ TorsionMatrixCompatibility 𝔩 τ)
def SubvarietyContainsLines : Prop := ∀ g (𝔩 : Lie g) τ (S : Matrix (Fin g) (Fin g) ℝ), TorsionMatrixCompatibility 𝔩 τ → empty2 S ∈ project2 𝔩 →
  ∀ z : ℂ, τ + z • S.map ofReal ∈ siegelProof g → τ + z • S.map ofReal ∈ lieLocus 𝔩 τ
def SpecialPointCountabilityAndDensity : Prop := ∀ g (𝔥 : Lie g) τ, IsAdmissibleExtension 𝔥 τ → τ ∈ closure {x ∈ domain2 𝔥 | IsSpecialPoint x}
def SpecialPointsCountableRigid : Prop := ∀ g, {τ : CoordinateFamily g | IsSpecialPoint τ}.Countable ∧ ∀ τ : CoordinateFamily g, IsSpecialPoint τ → sd τ = 0

end Siegel2
