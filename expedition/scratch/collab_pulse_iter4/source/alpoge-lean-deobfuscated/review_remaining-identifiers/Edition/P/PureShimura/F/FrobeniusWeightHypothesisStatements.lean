/- Reading edition
States conditional hypotheses about torus endomorphisms, Galois actions on torsion,
Frobenius weights, and adic vanishing, recording which combinations of inputs imply which
reductions.
-/

import P.PureShimura.A.ArithmeticHypothesesForFrobeniusTori
import P.PureShimura.H.HeckeTubeRelationAxioms

set_option autoImplicit false
noncomputable section
namespace PureShimura2.hasTranslationInvariantSize
open Matrix Polynomial Datum2
open Transfer4 (RulePiece queryKey Eqv logT coordWeight)
open SourceHypotheses (Good Condition)
open PadicFrobeniusLift (tailComplementSum)
open Top (TriBits)
open LatticeModel (isAdmissibleTorusPoint isFixedTorusConjugate)

variable (D : Datum2)
def SeparatedByPoints (𝔱 : RationalSubspace D.n) (δ₀ : SquareMatrix D.n ℚ) : Prop := isFixedTorusConjugate D 𝔱 δ₀ ∧ (∀ a, δ₀ *ᵥ a = a → a ∈ 𝔱) ∧ (minpoly ℚ δ₀).Separable ∧
  D.n ≤ (minpoly ℚ δ₀).natDegree - 1 + Module.finrank ℚ 𝔱
variable {D}
def TorsionReductionRigidity : Prop := ∀ (D : Datum2) 𝔱 x, isAdmissibleTorusPoint D 𝔱 x → ∃ δ₀, SeparatedByPoints D 𝔱 δ₀ ∧ (∀ δ, isFixedTorusConjugate D 𝔱 δ → ∃ P : ℚ[X], δ = aeval δ₀ P) ∧
  ∃ P : ℂ[X], D.complexAdjoint x = aeval (normProduct.ratMatrixToComplex δ₀) P
def FixingEndomorphismProperties : Prop := ∀ (D : Datum2), ∀ x ∈ D.X, ∀ δ, (∀ a, δ * ad D.L ℚ a = ad D.L ℚ (δ *ᵥ a) * δ) → δ.det ≠ 0 → realMatrix δ *ᵥ x = x →
  D.EquivariantBasisChanges D δ ∧ (minpoly ℚ δ).Separable ∧ (∀ b ∈ minpolyRootSet δ, ‖b‖ = 1) ∧ ∀ P, IsMultiplicativeOnRoots (minpolyRootSet δ) P → D.EquivariantBasisChanges D (aeval δ P) ∧
    ∀ a, δ *ᵥ a = a → aeval δ P *ᵥ a = a
def ThetaTorsionAndClosedSubgroupBounds : Prop := ∀ (D : Datum2) (C : D.ThetaFamilyData) k y, C.Support2 k y → ∀ M, 0 < M → (∀ σ u u', C.GaloisCompatibleData σ y y u → C.GaloisCompatibleData σ y y u' →
  sameValueAt M (u M) (u' M)) ∧ ∃ E : TriBits, FiniteDimensional ℚ E ∧ ∀ σ u, Invariant2 E σ → C.GaloisCompatibleData σ y y u → sameValueAt M (u M) 1
def unipotentGrowth : Prop := ∀ (D : Datum2) (C : D.ThetaFamilyData), (∀ k y, C.Support2 k y → ∃ N, 0 < N ∧ ∀ p (v : RulePiece p), ¬ p ∣ N → One v k → Good C v y) ∧
  ∀ x, D.IsSpecialPoint x → ∃ k, C.Support2 k x ∧ ∀ τ u, τ (C.ζ 3) = C.ζ 3 → C.GaloisCompatibleData τ x x u → Invariant2 k τ
def WeightTriangularityTransfer : Prop := ∀ (n l : ℕ) (H : Transfer4.WeightedLieData n l) (μ : Fin l → ℤ) (F : Type) [Field F] (σ : F →+* F) (G c : SquareMatrix n F)
  (s : ℤ → Finset F), (∀ i, ∀ a ∈ s i, σ a = a ∧ ∀ j, a ∈ s j → j = i) → LatticeModel.isWeightTriangular H μ c → LatticeModel.Intertwining2 σ G G c →
  (∀ i j, H.wt i ⬝ᵥ μ = H.wt j ⬝ᵥ μ → aeval c (∏ a ∈ s (H.wt i ⬝ᵥ μ), (Polynomial.X - Polynomial.C a)) i j = 0) → LatticeModel.isWeightTriangular H μ G
section
variable {C : D.ThetaFamilyData} {p : ℕ} [Fact p.Prime] (e : LatticeModel.Environment D C p)
def weightedSimplex (x : Vec2 D.n ℝ) (δ₀ : SquareMatrix D.n ℚ) : Prop := normProduct.inSomeLocalChart e.w C x ∧ (∃ d, d.Coprime p ∧ normProduct.IsBoundedIsogeny D D d δ₀) ∧ normProduct.translateWitt δ₀ x = x ∧
  ∃ wt : ℂ → ℤ, (∀ z b, normProduct.ratMatrixToComplex δ₀ *ᵥ z = b • z → ad D.L ℂ (Complex.I • permutationTags x) *ᵥ z = (wt b : ℂ) • z) ∧
    ∀ b ∈ minpolyRootSet δ₀, (∀ ε : ℝ, 0 < ε → ∃ q : ℚ, e.v.ν (b - q) < ε) ∧ ∀ b' ∈ minpolyRootSet δ₀, e.v.ν (b - b') < 1 → wt b = wt b'
def IsThetaFrobCongruent (x : Vec2 D.n ℝ) : Prop := ∀ x' u, C.GaloisCompatibleData e.v.σ x x' u → ∃ α, (∃ j, normProduct.IsBoundedIsogeny D D (p ^ j) α) ∧ normProduct.translateWitt α x = x' ∧
  (∀ M, 0 < M → M.Coprime p → Eqv p M α (queryKey (u M))) ∧ ∀ d β, Nat.Coprime d p → normProduct.IsBoundedIsogeny D D d β → normProduct.translateWitt β x' = x →
    ∀ (z : Vec2 D.n ℂ) (k : ℤ) (a : ℂ), z ≠ 0 → ad D.L ℂ (Complex.I • permutationTags x) *ᵥ z = (k : ℂ) • z → normProduct.ratMatrixToComplex (β * α) *ᵥ z = a • z →
      e.v.ν a = e.v.ν p ^ k
end
def IntegralLiftsFromUnitDet : Prop := LatticeModel.forAllLargePrimeData fun e _ => ∀ M, ∀ a ∈ e.𝒜 M, ∀ (x : a.R →+* e.w.V) (f : Fin e.s.m → a.R),
  IsUnit (x (Matrix.of fun i j => a.d i (f j)).det) → (∀ j, x (f j) ∈ e.ι.range) → ∃ ξ : a.R →+* e.W, e.ι.comp ξ = x
def FrobeniusWeightCompatibility : Prop := LatticeModel.forAllLargePrimeData fun e _ => ∀ x δ₀, weightedSimplex e x δ₀ → IsThetaFrobCongruent e x
def LiftsFromFrobeniusAndFibers : Prop := LatticeModel.frobeniusLiftsExist → LatticeModel.boundedFiberWitnesses → IntegralLiftsFromUnitDet
def FrobeniusWeightReduction : Prop := F.CanonicalHeights2 → F.hTwoLeC → LinearGroup.FrobeniusNorm → FixingEndomorphismProperties → WeightTriangularityTransfer → LatticeModel.frobeniusLiftsExist → LatticeModel.boundedFiberWitnesses → LatticeModel.UniqueFrobeniusLift → LatticeModel.TransportNaturalUnderChartMaps → LatticeModel.factorization3 → LatticeModel.HasInvariantPlacementSize → IntegralLiftsFromUnitDet → FrobeniusWeightCompatibility
def EigenDecomposition (S : Scheme2) : Prop := ∀ D, Top.IsVariableOrZero D → ∃ k : TriBits, FiniteDimensional ℚ k ∧ ∀ 𝔱 x δ₀, isAdmissibleTorusPoint D 𝔱 x → SeparatedByPoints D 𝔱 δ₀ → ∃ N, 0 < N ∧
  ∀ q (w : RulePiece q) u, ¬ q ∣ N → One w (k ⊔ IntermediateField.adjoin ℚ (minpolyRootSet δ₀)) → (S.C D).GaloisCompatibleData w.σ x x u → ∃ ψ, isFixedTorusConjugate D 𝔱 ψ ∧
    (∀ M, 0 < M → M.Coprime q → Eqv q M ψ (queryKey (u M))) ∧ ∀ (z : Vec2 D.n ℂ) (k : ℤ) (a : ℂ), z ≠ 0 →
      ad D.L ℂ (Complex.I • permutationTags x) *ᵥ z = (k : ℂ) • z → normProduct.ratMatrixToComplex ψ *ᵥ z = a • z → w.ν a = w.ν q ^ k
def MainPadicAssembly : Prop := StabilizerFixesCentralizerModLevel → TorsionReductionRigidity → FixingEndomorphismProperties → unipotentGrowth → FrobeniusWeightCompatibility → ∀ S, LatticeModel.hasUniformReductionData S → EigenDecomposition S
def GeneralFrobReductionAssembly : Prop := LinearGroup.FrobeniusNorm → LinearGroup.ValuationMatrixBounds → StabilizerFixesCentralizerModLevel → TorsionReductionRigidity → FixingEndomorphismProperties → ThetaTorsionAndClosedSubgroupBounds → unipotentGrowth → FrobeniusPolynomialInterpolation → ∀ S, EigenDecomposition S → LatticeModel.GeneralFrobAndReductionSpec S
def GaloisPowerCriterionReduction : Prop := LinearGroup.FrobeniusNorm → LinearGroup.ValuationMatrixBounds → TorsionReductionRigidity → FixingEndomorphismProperties → ThetaTorsionAndClosedSubgroupBounds → unipotentGrowth → VanishingSetReductionBound → BoundedDegreeAlgebraicRelations → ∀ S, EigenDecomposition S → LatticeModel.factorial_power_intertwined_mod_subgroup S
def TorsionRigidityReduction : Prop := FixingEndomorphismProperties → PolynomialRootExtraction → PadicTorsionExponentBound → LatticeModel.TranscendenceStatement

variable (C : D.ThetaFamilyData) (l : ℕ) [Fact l.Prime]
def CompatibleLAdicSystem (y : Vec2 D.n ℝ) (σ : IsIntegralAutomorph) (a : SquareMatrix D.n ℤ_[l]) : Prop := ∃ u, C.GaloisCompatibleData σ y y u ∧
  ∀ (j : ℕ) i i', (l : ℤ_[l]) ^ j ∣ a i i' - u (l ^ j) i i'
variable {l} in
def VanishesAtPoint {n : ℕ} {F : Type} [Field F] [Algebra ℚ_[l] F] (Q : MvPolynomial (Fin n × Fin n) F) (a : SquareMatrix n ℤ_[l]) : Prop :=
  MvPolynomial.eval (fun i => algebraMap ℚ_[l] F (a i.1 i.2)) Q = 0
def GaloisBoundStatement (S : Scheme2) : Prop := ∀ D, Top.IsVariableOrZero D → ∀ (r₀ : ℕ) [Fact r₀.Prime], 2 < r₀ → ∀ y k, Condition D r₀ y → (S.C D).Support2 k y → ∃ c, 0 < c ∧
  ∀ (l : ℕ) [Fact l.Prime] (F : Type) [Field F] [Algebra ℚ_[l] F] (Q : MvPolynomial (Fin D.n × Fin D.n) F) (E : TriBits) (r : ℕ),
    FiniteDimensional ℚ E → 0 < r → (∀ p (v : RulePiece p) a, ¬ p ∣ r → One v E → CompatibleLAdicSystem (S.C D) l y v.σ a → VanishesAtPoint Q a) →
    ∀ σ a, Invariant2 k σ → CompatibleLAdicSystem (S.C D) l y σ a → VanishesAtPoint Q (a ^ c)
def AdicVanishingReduction : Prop := LinearGroup.FrobeniusNorm → LinearGroup.ValuationMatrixBounds → PlaceExistenceHypothesis → FixingEndomorphismProperties → ThetaTorsionAndClosedSubgroupBounds → unipotentGrowth → FrobeniusGeneratedPowers → PowerVanishingDescent → ∀ S, PadicFrobeniusLift.uniformAuxiliaryPrimeGenerators S → GaloisBoundStatement S

end PureShimura2.hasTranslationInvariantSize
