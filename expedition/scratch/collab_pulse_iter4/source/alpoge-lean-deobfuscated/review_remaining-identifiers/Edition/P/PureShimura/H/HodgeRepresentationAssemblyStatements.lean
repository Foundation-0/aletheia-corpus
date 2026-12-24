/- Reading edition
Packages the intermediate statements of a Lie frame reduction, covering minuscule weight
normalization, Galois-twisted representations, projector traces and positivity, and states
that they jointly yield Killing-proportional trace data.
-/

import P.PureShimura.C.CartanModelLieAlgebraStatements
import P.PureShimura.Z.ZilberPinkSubdatumAndModularFormStatements
import P.PureShimura.G.GaloisTwistedSplitGadgets
import P.PureShimura.T.TraceDualBasisToolkit

set_option autoImplicit false
noncomputable section
namespace PureShimura2.LieFrameReduction
open Matrix Complex
open W (reindexRat realSquareMatrix boundedIntegralGeneratorData isIrreducibleDatum FrameworkConditions)
open SubdataAndModularForms (hMem8 complexRho Intertwining2 FixedLocusEmbedding HasNonscalarAdjointCommutant hasBoundedFullSymmetricFrame)
open LT.A (IsIntegralAutomorph Place2)
open LT.M (GaloisTraceDual)
abbrev TriBits := IntermediateField ℚ ℂ

def MinusculeSetsNormalize : Prop := ∀ r (A : Matrix (Fin r) (Fin r) ℤ) (𝓜 : Set (IntVector r)), Lie.eligible A → Aᵀ = A → 2 ≤ r → (∀ μ ∈ 𝓜, Lie.isMinuscule A μ) →
  (∃ μ ∈ 𝓜, μ ≠ 0) → ∃ (e : Fin r ≃ Fin r) (f : IntVector r → IntVector r), (∀ μ ∈ 𝓜, Lie.wronskianDet2 (A.submatrix e e) (μ ∘ e) (f μ)) ∧
    HasRootRealization (A.submatrix e e) (f '' 𝓜)

section
variable (D : Datum2) (J : Vec2 D.n ℝ) (E : TriBits) {ι : Type} [Fintype ι] [DecidableEq ι] (h : ι → ℂ) (ν : IsIntegralAutomorph → ι → ℤ)
  (𝔪 : Submodule ℂ (weights5 ι)) (ρ : Vec2 D.n ℂ →ₗ[ℂ] weights5 ι)
structure IsRootOfBoundedPoly : Prop where
  mem : J ∈ D.X ∧ Lie.IsSpecialPoint E ∧ Condition 𝔪 ∧ ∀ p, h p ∈ E ∧ star (h p) = h p ∧ h p ≠ 0
  lie : ∀ x y, ρ (ad D.L ℂ x *ᵥ y) = ρ x * ρ y - ρ y * ρ x
  partitionEntropy : ∀ k, IsIntegralMatrix2 E (ρ (Pi.single k 1))
  fiberPerm : ∀ x, (ρ x)ᴴ * diagonal h + diagonal h * ρ (star x) = 0
  inj : ∀ x, (∀ σ : IsIntegralAutomorph, ρ (σ ∘ x) = 0) → x = 0
  ran : ∀ x, ρ x ∈ 𝔪
  lift : ∀ X ∈ 𝔪, ∃ x, ρ x = X ∧ ∀ σ : IsIntegralAutomorph, Place2 E σ (.refl ℂ) ∨ ρ (σ ∘ x) = 0
  third_joint_of_generation_and_bounds : ∀ (σ : IsIntegralAutomorph) x, ρ (ad D.L ℂ (σ.symm ∘ permutationTags J) *ᵥ x) = σ.symm I • (ρ x * degree4 (ν σ) - degree4 (ν σ) * ρ x)
variable {D}
def firstCoordsSubmodule (T : weights5 ι) (t : SquareMatrix D.n ℚ) : Prop := ∀ x, ρ (hMem8 t *ᵥ x) * T = T * ρ x
def powAct (K K' : weights5 ι) : Vec2 D.n ℂ →ₗ[ℂ] weights5 ι := LinearMap.mulLeft ℂ K' ∘ₗ LinearMap.mulRight ℂ K ∘ₗ ρ
variable {m : ℕ} (β : Matrix ι (Fin m) ℂ) (ϱ : Fin D.n → SquareMatrix m ℚ) (ψ a : SquareMatrix m ℚ) (z : SquareMatrix m ℝ) (n : IsIntegralAutomorph → ℤ)
def Intertwines (X : weights5 ι) (c : SquareMatrix m ℚ) : Prop := β * hMem8 c = X * β
def matrix_point_norm_two_sided (y : Vec2 D.n ℝ) : SquareMatrix m ℝ := (2 : ℝ) • ∑ k, y k • realSquareMatrix (ϱ k) + z
structure termModel : Prop where
  hControl5 : IsRootOfBoundedPoly D J E h ν 𝔪 ρ ∧ ∀ C, fiberTranslationCentralizer 𝔪 C → ∃ c : ℂ, C = c • 1
  fr : ∃ (K : GaloisTraceDual E) (γ : Matrix (Fin m) ι ℂ) (α δ : ℂ), IsIntegralMatrix2 E β ∧ IsIntegralMatrix2 E γ ∧
    (∀ t u, β.map (K.s t) * γ.map (K.s u) = if t = u then 1 else 0) ∧ ∑ t, (γ * β).map (K.s t) = 1 ∧
    hMem8 ψ = ∑ t, (βᴴ * diagonal (δ • h) * β).map (K.s t) ∧ Intertwines β (α • 1) a ∧ α ∈ E ∧ δ ∈ E ∧ star α = -α ∧ star δ = -δ ∧
    (∀ σ τ : IsIntegralAutomorph, σ α = τ α → ∀ x ∈ E, σ x = τ x) ∧ ∀ (σ : IsIntegralAutomorph) p, 0 < (I * σ (δ * h p)).re * (-1) ^ (n σ + ν σ p)
  rho2 : ∀ k, Intertwines β (ρ (Pi.single k 1)) (ϱ k)
  isImagEigen : ∀ σ : IsIntegralAutomorph, (∃ c : ℝ, β.map σ * z.map ofReal = (I * c) • β.map σ) ∧
    β.map σ * (matrix_point_norm_two_sided ϱ z J).map ofReal = I • degree4 (fun p => 2 * n σ + 1 - 2 * ν σ p) * β.map σ
  killingMatrix2 : ∃ q : ℚ, 0 < q ∧ ∀ x, (complexRho ϱ x * complexRho ϱ x).trace = q * (x ⬝ᵥ killingMatrix2 D.L ℂ *ᵥ x)
end
def ForallBoundedRoot (P : ∀ (D : Datum2) (_ : Vec2 D.n ℝ) (_ : TriBits) {ι : Type} [Fintype ι] [DecidableEq ι], (ι → ℂ) → (IsIntegralAutomorph → ι → ℤ) →
    Submodule ℂ (weights5 ι) → (Vec2 D.n ℂ →ₗ[ℂ] weights5 ι) → Prop) : Prop :=
  ∀ D J E (ι : Type) [Fintype ι] [DecidableEq ι] (h : ι → ℂ) ν 𝔪 ρ, IsRootOfBoundedPoly D J E h ν 𝔪 ρ → P D J E h ν 𝔪 ρ
def ForallTermModel (P : ∀ (D : Datum2) (_ : Vec2 D.n ℝ) (_ : TriBits) {ι : Type} [Fintype ι] [DecidableEq ι], (ι → ℂ) → (IsIntegralAutomorph → ι → ℤ) →
    Submodule ℂ (weights5 ι) → (Vec2 D.n ℂ →ₗ[ℂ] weights5 ι) → ∀ {m : ℕ}, Matrix ι (Fin m) ℂ → (Fin D.n → SquareMatrix m ℚ) → SquareMatrix m ℚ → SquareMatrix m ℚ →
      SquareMatrix m ℝ → (IsIntegralAutomorph → ℤ) → Prop) : Prop := ∀ D J E (ι : Type) [Fintype ι] [DecidableEq ι] (h : ι → ℂ) ν 𝔪 ρ m
  (β : Matrix ι (Fin m) ℂ) ϱ ψ a z n, termModel J E h ν 𝔪 ρ β ϱ ψ a z n → P D J E h ν 𝔪 ρ β ϱ ψ a z n

def BoundedTermModelExists : Prop := ∀ (D : Datum2) J E r A (P : Lie.RationalSlTwoFrame D.L J E (r := r) A ⊤) ϖ s col (n : IsIntegralAutomorph → ℤ), J ∈ D.X → Lie.IsSpecialPoint E → P.IsGaloisCompatible2 →
  WeightStringData A ϖ s col → (∀ σ τ : IsIntegralAutomorph, ((∀ x ∈ E, τ x = σ x) → n τ = n σ) ∧ ((∀ x ∈ E, τ x = star (σ x)) → n τ = -n σ - 1)) →
  ∃ η : Fin r → ℝ, (∀ i, (η i : ℂ) ∈ E ∧ 0 < η i * (-1) ^ P.μ (.refl ℂ) i) ∧ ∃ ρ m β ϱ ψ a z,
    termModel (m := m) J E (fun p : s => ∏ i, (η i : ℂ) ^ p.1 i) (fun σ p => p.1 ⬝ᵥ P.μ σ) (mul_supported A ϖ s col Finset.univ) ρ β ϱ ψ a z n
def IntegralPreimagesAndRealScalarGenerators : Prop := ForallBoundedRoot fun D _ E _ _ _ h _ 𝔪 ρ => (∀ X ∈ 𝔪, IsIntegralMatrix2 E X → (∃ x, ρ x = X ∧ (∀ k, x k ∈ E) ∧
      ∀ σ : IsIntegralAutomorph, Place2 E σ (.refl ℂ) ∨ ρ (σ ∘ x) = 0) ∧ (Xᴴ * diagonal h + diagonal h * X = 0 → ∃ x, ρ (permutationTags (countable_algebraicClosure_rat x)) = X)) ∧
  (∀ ω ∈ boundedIntegralGeneratorData D, ∃ f ∈ E, star f = f ∧ ∀ x, ρ (hMem8 ω *ᵥ x) = f • ρ x) ∧
  ∀ f ∈ E, star f = f → ∃ ω ∈ boundedIntegralGeneratorData D, ∀ x, ρ (hMem8 ω *ᵥ x) = f • ρ x
def EquationHeightBound : Prop := ForallBoundedRoot fun D J E _ _ _ h ν 𝔪 ρ => (∀ K K', IsAdmissibleConjugator E h ν 𝔪 K K' → IsRootOfBoundedPoly D J E h ν 𝔪 (powAct ρ K K')) ∧
  ∀ (subspace3 : Fin 2 → _) (U : Fin 2 → _) K K', (∀ i, logT E h ν 𝔪 (subspace3 i) (U i)) → IsAdmissibleConjugator E h ν 𝔪 K K' → TrivialAnticommutant ν 𝔪 U K K' → isIrreducibleDatum D → HasNonscalarAdjointCommutant D → hasBoundedFullSymmetricFrame D →
    ∃ t, SubdataAndModularForms.CutOutInWeight2 D J t ∧ firstCoordsSubmodule ρ (totalVariationDistance (U 0)) (t 0) ∧ firstCoordsSubmodule (powAct ρ K K') (totalVariationDistance (U 1)) (t 1)
def DensePeriodSubspaceIsTop : Prop := ForallBoundedRoot fun D J E _ _ _ h ν 𝔪 ρ => ∀ subspace3 U t, logT E h ν 𝔪 subspace3 U → firstCoordsSubmodule ρ (totalVariationDistance U) t → D.EquivariantBasisChanges D t → reindexRat t J = J → HasNonscalarAdjointCommutant D →
  ∃ H φ c J', FixedLocusEmbedding D t H φ c ∧ reindexRat φ J' + c = J ∧ HasNonscalarAdjointCommutant H ∧ hasBoundedFullSymmetricFrame H ∧ IsRootOfBoundedPoly H J' E h ν subspace3 (ρ ∘ₗ (hMem8 φ).mulVecLin)
def TermModelProperties : Prop := ForallTermModel fun D J E _ _ _ h ν 𝔪 ρ m β ϱ ψ a z n =>
  (∀ K K', IsAdmissibleConjugator E h ν 𝔪 K K' → termModel J E h ν 𝔪 (powAct ρ K K') (K' * β) ϱ ψ a z n) ∧ (∀ X, IsIntegralMatrix2 E X → ∃ c, Intertwines β X c) ∧
  (∀ i j, ϱ i * ϱ j - ϱ j * ϱ i = ∑ k, (D.L.c i k j : ℚ) • ϱ k ∧ (ϱ i)ᵀ * ψ + ψ * ϱ i = 0 ∧ a * ϱ i = ϱ i * a) ∧
  (ψᵀ = -ψ ∧ ψ.det ≠ 0 ∧ aᵀ * ψ + ψ * a = 0 ∧ Irreducible (minpoly ℚ a) ∧ zᵀ * realSquareMatrix ψ + realSquareMatrix ψ * z = 0 ∧
    z ∈ Algebra.adjoin ℝ {realSquareMatrix a} ∧ ∃ ω ∈ boundedIntegralGeneratorData D, (∀ i, ∑ k, ω k i • ϱ k = a * a * ϱ i) ∧ boundedIntegralGeneratorData D ⊆ Algebra.adjoin ℚ {ω}) ∧ a ≠ 0 ∧
  (∀ c : SquareMatrix m ℚ, c * a = a * c → (∀ i, c * ϱ i = ϱ i * c) → c ∈ Algebra.adjoin ℚ {a}) ∧
  (realSquareMatrix ψ * NormedSpace.exp ((Real.pi / 2) • matrix_point_norm_two_sided ϱ z J)).PosDef
def ProjectorTraceCompatibility : Prop := ForallTermModel fun D J E _ _ _ h ν 𝔪 ρ m β ϱ ψ a z n => ∀ subspace3 U t e (N N' : ℕ), logT E h ν 𝔪 subspace3 U → firstCoordsSubmodule ρ (totalVariationDistance U) t →
  D.EquivariantBasisChanges D t → reindexRat t J = J → Intertwines β (blockProjectionMatrix U) e → (∀ C, (∀ X ∈ 𝔪, X * blockProjectionMatrix U = blockProjectionMatrix U * X → C * X = X * C) → C * blockProjectionMatrix U = blockProjectionMatrix U * C) →
  (∀ σ, ∀ p ∈ U, ν σ p = n σ ∨ ν σ p = n σ + 1) → (∀ X ∈ subspace3, (X * X * blockProjectionMatrix U).trace * N' = (X * X).trace * N) →
  (e * e = e ∧ eᵀ * ψ = ψ * e ∧ a * e = e * a ∧ ∀ x, t *ᵥ x = x ↔ (∑ k, x k • ϱ k) * e = e * ∑ k, x k • ϱ k) ∧
  (∀ c : SquareMatrix m ℚ, c * a = a * c → (∀ x, t *ᵥ x = x → c * ∑ k, x k • ϱ k = (∑ k, x k • ϱ k) * c) → c * e = e * c) ∧
  ∀ y ∈ D.X, reindexRat t y = y → (matrix_point_norm_two_sided ϱ z y ^ 2 * realSquareMatrix e = -realSquareMatrix e ∧ ∀ v, realSquareMatrix e *ᵥ v = v → v ≠ 0 → 0 < v ⬝ᵥ (realSquareMatrix ψ * matrix_point_norm_two_sided ϱ z y) *ᵥ v) ∧
    ∀ v ∈ D.pp y, reindexRat t v = v → ((∑ k, v k • realSquareMatrix (ϱ k)) ^ 2 * realSquareMatrix e).trace * N' = ((∑ k, v k • realSquareMatrix (ϱ k)) ^ 2).trace * N
def PrimeToPTorsionGeneration : Prop := ForallTermModel fun D _ E _ _ _ h ν 𝔪 ρ m β ϱ _ a _ _ => ∀ U K K' (t : Fin 2 → SquareMatrix D.n ℚ) (e : Fin 2 → SquareMatrix m ℚ),
  IsAdmissibleConjugator E h ν 𝔪 K K' → CoordStepRel U K' → firstCoordsSubmodule ρ (totalVariationDistance (U 0)) (t 0) → firstCoordsSubmodule (powAct ρ K K') (totalVariationDistance (U 1)) (t 1) → Intertwines β (blockProjectionMatrix (U 0)) (e 0) →
  Intertwines (K' * β) (blockProjectionMatrix (U 1)) (e 1) → ((e 0).rank = (e 1).rank ∧ (e 0).rank ≤ (e 1 * e 0).rank + (minpoly ℚ a).natDegree) ∧
  ∃ p ∈ Algebra.adjoin ℝ {realSquareMatrix a}, p ≠ 0 ∧ p * p = p ∧ ∀ (g : Fin 2 → SquareMatrix D.n ℝ) (A : Fin 2 → SquareMatrix m ℝ),
    (∀ i, g i ∈ FrameworkConditions D ∧ g i * realSquareMatrix (t i) = realSquareMatrix (t i) * g i ∧ IsUnit (A i) ∧ A i * realSquareMatrix a = realSquareMatrix a * A i ∧
      ∀ j, A i * realSquareMatrix (ϱ j) = (∑ l, g i l j • realSquareMatrix (ϱ l)) * A i) →
    (realSquareMatrix (e 0) * p).rank ≤ (realSquareMatrix (e 1) * (A 1)⁻¹ * A 0 * realSquareMatrix (e 0) * p).rank + 2
def HyperbolicityFromHeightBounds : Prop := ForallTermModel fun D J E _ _ _ h ν _ ρ _ β ϱ ψ a _ _ => ∀ (H H' : Datum2) (φ : Matrix (Fin D.n) (Fin H.n) ℚ)
  (φ' : Matrix (Fin D.n) (Fin H'.n) ℚ) J' weights2 subspace3 residueSpace2 U U' e, IsRootOfBoundedPoly H J' E h ν subspace3 (ρ ∘ₗ (hMem8 φ).mulVecLin) →
  IsRootOfBoundedPoly H' weights2 E h ν residueSpace2 (ρ ∘ₗ (hMem8 φ').mulVecLin) → UniformResiduesBelowDepth h ν subspace3 residueSpace2 U U' → Intertwines β (blockProjectionMatrix U) e →
  ∃ e', e' * e = e' ∧ (∀ b ∈ Intertwining2 ϱ a φ, b * hMem8 e' = hMem8 e' * b) ∧ SubdataAndModularForms.DualityCondition ϱ ψ a J φ' e'
def KillingTraceProportionalFrame : Prop := ∀ D, isIrreducibleDatum D → HasNonscalarAdjointCommutant D → hasBoundedFullSymmetricFrame D → ∃ y t m ϱ ψ a z e, SubdataAndModularForms.GaussianFiltrationData (D := D) (m := m) ϱ ψ a y z t e ∧
  (realSquareMatrix ψ * NormedSpace.exp ((Real.pi / 2) • matrix_point_norm_two_sided ϱ z y)).PosDef ∧ ∃ q : ℚ, 0 < q ∧ ∀ i, ∀ y ∈ D.X, reindexRat (t i) y = y →
    ∀ v ∈ D.pp y, reindexRat (t i) v = v → ((∑ k, v k • realSquareMatrix (ϱ k)) ^ 2 * realSquareMatrix (e i)).trace = q * (v ⬝ᵥ killingMatrix2 D.L ℝ *ᵥ v)
def AssemblyOfIngredients : Prop := Lie.boundedWeightRealization → MinusculeSetsNormalize → CanonicalHeights2 → BoundedConjugatorPair → RetractionForLocalCharts → BoundedTermModelExists → EquationHeightBound → DensePeriodSubspaceIsTop → TermModelProperties → ProjectorTraceCompatibility → PrimeToPTorsionGeneration → HyperbolicityFromHeightBounds → KillingTraceProportionalFrame
theorem leftLeaf (h : KillingTraceProportionalFrame) : SubdataAndModularForms.positiveRepresentationTraceBounds := fun D a b c =>
  let ⟨y, t, m, ϱ, ψ, a, z, e, d, _⟩ := h D a b c
  ⟨y, t, m, ϱ, ψ, a, z, e, d⟩

end PureShimura2.LieFrameReduction
