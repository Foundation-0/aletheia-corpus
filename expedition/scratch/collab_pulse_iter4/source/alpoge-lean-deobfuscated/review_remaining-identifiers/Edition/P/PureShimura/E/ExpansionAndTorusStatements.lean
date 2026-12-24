/- Reading edition
Collects uniform statements about expansion data at growth points, symmetries of expansion
terms, separability, auxiliary prime commuting elements, simultaneous diagonalisation,
rational tori, height bounds and arithmetic forward steps.
-/

import P.PureShimura.S.SemisimplicityAndGeneralPositionStatements
import P.SpecialPoints.Q.QuantitativeReductionSizeBounds
import P.PureShimura.C.CrystalChartTransportAxioms
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds2.QuantitativeReduction.TenVarPoly]
set_option autoImplicit false
noncomputable section
namespace PureShimura2.LatticeModel
open Matrix Datum2
open Transfer4 (RulePiece logT Eqv queryKey Lower2)
variable {D : Datum2} {C : D.ThetaFamilyData} {p : ℕ} [Fact p.Prime] {e : Environment D C p}
def ExpansionDataFromGrowth : Prop := forAllLargePrimesEnv (degree18 := (PureShimuraBounds2.Y.affineLineGrading 14)) (Sₜ := PureShimuraBounds2.Y.KernelTestBounds.top) fun {_ C _ _} e _ => ∀ y u, SourceHypotheses.Good C e.v y → C.GaloisCompatibleData e.v.σ y y u →
  ∃ E b γ, HasTaggedMatrixLimit u γ ∧ ExpansionTermIndex (⟨y, 1, E⟩ : CoordinateFamily e) b γ
def ExpansionTermSymmetries : Prop := forAllLargePrimesEnv (degree18 := (PureShimuraBounds2.Y.affineLineGrading 14)) (Sₜ := PureShimuraBounds2.Y.KernelTestBounds.top) fun {_ _ p _} e c => ∀ (P : CoordinateFamily e) b γ, ExpansionTermIndex P b γ → slashAction2 P γ ∧
  (∀ η j, HasLocalProductExpansion P η j → (∀ η' j', HasLocalProductExpansion P η' j' → HasLocalProductExpansion P (η * η') (j * j') ∧ (η = η' ↔ j = j')) ∧ (η * γ = γ * η →
    j ∈ FiniteGrowthAlgebra.G e.H ⊤ e.W.toSubring ∧ j.map e.σ = j ∧ j * b = b * j ∧ ∃ m, 0 < m ∧ m ≤ p ^ c ∧ weightAt P γ (η ^ m) (j ^ m))) ∧
  ∀ η ∈ e.hImageMem4, IntegralChangeOfBasis P (P.rightMulA η) → ∃ j, HasLocalProductExpansion P η j
def ExpansionCoordinatesSeparable : Prop := forAllLargePrimesEnv (degree18 := (PureShimuraBounds2.Y.affineLineGrading 15)) (Sₜ := PureShimuraBounds2.Y.KernelTestBounds.top) fun e _ => ∀ (P : CoordinateFamily e) b γ, ExpansionTermIndex P b γ → ∀ q, tripleNormLimit (γ.map (· q))
def ExpansionBaseSeparable : Prop := forAllLargePrimesEnv (degree18 := (PureShimuraBounds2.Y.affineLineGrading 36)) (Sₜ := PureShimuraBounds2.Y.KernelTestBounds.top) fun e _ => ∀ (P : CoordinateFamily e) b γ, ExpansionTermIndex P b γ → tripleNormLimit b ∧ ∀ η j, weightAt P γ η j → tripleNormLimit j
def ThetaBoundForTorusVectors : Prop := ∀ D : Datum2, PureShimuraBounds2.Y.ExponentVector (PureShimuraBounds2.Y.Condition D) (PureShimuraBounds2.Y.affineLineGrading 1) PureShimuraBounds2.Y.Condition fun (c : ℕ) => ∀ y ∈ D.X, ∀ (t : Vec2 D.n ℤ) (B : ℕ), (∀ i, |t i| ≤ B) → ad D.L ℝ y *ᵥ countable_algebraicClosure_rat (matrixCentralizer t) = 0 →
  ∃ θ, ∃ N ≤ (B + 2) ^ c, thetaChar D t θ N
def AuxiliaryPrimeCommutingElements : Prop := forAllLargePrimesEnv (degree18 := (PureShimuraBounds2.Y.affineLineGrading 16)) (Sₜ := PureShimuraBounds2.Y.KernelTestBounds.top) fun {D C p _} e c => ∀ (q : {q : Nat.Primes // q.1 ≠ p}) (P : CoordinateFamily e) b γ u, 2 < q.1.1 → ExpansionTermIndex P b γ →
  C.GaloisCompatibleData e.v.σ P.y P.y u → HasTaggedMatrixLimit u γ → SourceHypotheses.Condition D q.1.1 P.y → sameValueAt q.1.1 (u q.1.1) 1 →
  (∃ η ∈ e.hImageMem4, IntegralChangeOfBasis P (P.rightMulA η) ∧ η * γ = γ * η ∧ fixedVectorsCommuteAt D q η) ∧ ∀ t θ N, Nat.Coprime N p → thetaChar D t θ N →
    ad D.L ℝ P.y *ᵥ countable_algebraicClosure_rat (matrixCentralizer t) = 0 → SourceHypotheses.weightedSimplex q.1.1 u t → ∃ η ∈ e.hImageMem4, IntegralChangeOfBasis P (P.rightMulA η) ∧ η * γ = γ * η ∧ fixedVectorsCommuteAt D q η ∧
      η *ᵥ alpha_coroot p (matrixCentralizer t) = alpha_coroot p (matrixCentralizer t) ∧ scaledPowersIntegral ((q.1.1 * N) ^ (q.1.1 * N * p) ^ c) η ∧ ∃ j, hasDenominatorBound ((q.1.1 * N) ^ j) η
def SimultaneousDiagonalisationExists : Prop := forAllLargePrimesLoc (degree18 := (PureShimuraBounds2.Y.affineLineGrading 5)) (Sₜ := PureShimuraBounds2.Y.KernelTestBounds.top) fun e _ => ∀ (b : SquareMatrix e.s.N e.K) (s : Finset (SquareMatrix e.s.N e.K)), b ∈ FiniteGrowthAlgebra.G e.H ⊤ ⊤ → tripleNormLimit b → b.map e.σ = b →
  (∀ j ∈ s, j ∈ FiniteGrowthAlgebra.G e.H ⊤ e.W.toSubring ∧ tripleNormLimit j ∧ j.map e.σ = j ∧ j * b = b * j ∧ (∀ j' ∈ s, j * j' = j' * j) ∧
    ∀ i i', e.v.ν (((j - 1) ^ e.s.N) i i').1 < 1) → ∃ ϱ, e.DiagonalTorsion ⊤ ϱ ∧ e.isFixedTorusConjugate ϱ b ∧ ∀ j ∈ s, e.isFixedTorusConjugate ϱ j
def SlotIndexFromFrameBound : Prop := forAllLargePrimesEnv (degree18 := (PureShimuraBounds2.Y.affineLineGrading 14)) (Sₜ := PureShimuraBounds2.Y.KernelTestBounds.top) fun {_ _ p _} e c => ∀ c₀ Y, TransitionSystem e c₀ Y → ∀ Λ P b γ ϱ (B : ℕ), ExpansionTermIndex P b γ → e.modularRelationBound Λ e.μ b 1 → e.DiagonalTorsion Λ ϱ →
  e.isFixedTorusConjugate ϱ b → (∀ i j, e.v.ν (ϱ i j) ≤ p ^ B) → ∃ f h₁ Q Z Δ, FrobeniusStepData Y c Λ P b γ ϱ (c * (B + 1)) f h₁ Q Z Δ
def RationalTorusFromCommuting : Prop := forAllLargePrimesEnv (degree18 := (PureShimuraBounds2.Y.affineLineGrading 11)) (Sₜ := PureShimuraBounds2.Y.KernelTestBounds.top) fun {D _ p _} e _ => ∀ (Z : CoordinateFamily e) c x h η j q, FieldInequalityAt Z c x h → Lie.isAutomorphismMatrix e.H.L h → η ∈ e.hImageMem4 →
  j ∈ FiniteGrowthAlgebra.G e.H ⊤ ⊤ → Eq (Z.rightMulA η) (Z.survives j) →
  fixedVectorsCommuteAt D q η → ∃ 𝔱 δ d, isAdmissibleTorusPoint D 𝔱 Z.y ∧ isFixedTorusConjugate D 𝔱 δ ∧ Nat.Coprime d p ∧ normProduct.IsBoundedIsogeny D D d δ ∧ auxWidth p δ * Z.a = Z.a * η ∧
    e.C j * Z.E = Z.E * normProduct.ratMatrixToComplex δ ∧ (∀ a, δ *ᵥ a = a → a ∈ 𝔱) ∧ D.n ≤ ((η - 1).map (· q)).rank + Module.finrank ℚ 𝔱 ∧
    (∀ g ∈ e.hImageMem4, g * η = η * g → ∀ a ∈ 𝔱, (Z.a * g) *ᵥ Z.a⁻¹ *ᵥ alpha_coroot p a = alpha_coroot p a) ∧
    ∀ ϱ, e.DiagonalTorsion ⊤ ϱ → e.isFixedTorusConjugate ϱ j → (∀ i, e.H.wt i ≠ 0 → (ϱ⁻¹ * e.C j * ϱ) i i ≠ 1) ∧
      ∀ j' ∈ FiniteGrowthAlgebra.G e.H ⊤ ⊤, j'.map e.σ = j' → j' * j = j * j' → e.isFixedTorusConjugate ϱ j'
def ExtensionNormalisesBasepoint (S : Scheme2) : Prop := ∀ D, Top.IsVariableOrZero D → Lie.IsIrreducibleRational D.L → ∀ (g : DominatesLogIterates D (S.C D)) (ζ : ℂ), IsAlgebraic ℚ ζ → PureShimuraBounds2.Y.ExponentVector ((PureShimuraBounds2.QuantitativeReduction.paddedTensor S D).conj2 ((PureShimuraBounds2.Y.Condition D).conj2 ((PureShimuraBounds2.Y.Condition g).conj2 (PureShimuraBounds2.Y.Condition ζ)))) (PureShimuraBounds2.Y.affineLineGrading 14) PureShimuraBounds2.Y.Condition fun (c : ℕ) =>
  ∀ y k η U t (B : ℕ), (S.C D).Support2 k y →
  (S.C D).HasIntegralHeightBound k y η → GeneralPosition2 D U t y → D.PrimePowerOrbitLocalSpec U B → (∀ i, |t i| ≤ B) → ∃ (r : ℕ) (k₁ : IntermediateField ℚ ℂ) (_ : NumberField k₁),
    0 < r ∧ ζ ∈ k₁ ∧ Real.log r ≤ (Module.finrank ℚ k + η + B + 2) ^ c ∧ Module.finrank ℚ ↥(k ⊔ k₁) ≤ c * Module.finrank ℚ k ∧
    (∀ q : ℕ, q.Prime → (q : ℤ) ∣ NumberField.discr k₁ → q ∣ r) ∧ ∀ (p : ℕ) [Fact p.Prime] (e : Environment D (S.C D) p), e.toDominatesLogIterates = g → ¬ p ∣ r →
      (∀ a ∈ k₁, e.v.σ a = a) → SourceHypotheses.Good (S.C D) e.v y ∧ ∀ (P : CoordinateFamily e) b γ, P.y = y → ExpansionTermIndex P b γ →
        ∃ E b' Λ, ExpansionTermIndex (⟨y, 1, E⟩ : CoordinateFamily e) b' γ ∧ genericFiberImageIsWeightSpace U t Λ (⟨y, 1, E⟩ : CoordinateFamily e)
def BaseRationalAndFrameRefined : Prop := forAllLargePrimesEnv (degree18 := (PureShimuraBounds2.Y.affineLineGrading 18)) (Sₜ := PureShimuraBounds2.Y.KernelTestBounds.top) fun {D _ p _} e _ => ∀ U t Λ (P : CoordinateFamily e) b γ η j ϱ, GeneralPosition2 D U t P.y → genericFiberImageIsWeightSpace U t Λ P → ExpansionTermIndex P b γ → weightAt P γ η j →
  η *ᵥ alpha_coroot p (matrixCentralizer t) = alpha_coroot p (matrixCentralizer t) → (∀ a ∈ U, η *ᵥ alpha_coroot p a ∈ Submodule.span (HasBoundedProjectiveCoords p) (alpha_coroot p '' (U : Set (Vec2 D.n ℚ)))) →
  e.DiagonalTorsion ⊤ ϱ → e.isFixedTorusConjugate ϱ b → e.isFixedTorusConjugate ϱ j → (∀ i, e.H.wt i ≠ 0 → (ϱ⁻¹ * e.C j * ϱ) i i ≠ 1) →
  (∃ k ∈ FiniteGrowthAlgebra.G e.H Λ e.W.toSubring, b = k * e.H.scale2 e.μ e.ϖ) ∧ ∃ rhoPrime, e.DiagonalTorsion Λ rhoPrime ∧ ∀ g, e.isFixedTorusConjugate ϱ g → e.isFixedTorusConjugate rhoPrime g
def HeightBoundsExist : Prop := forAllLargePrimesEnv (degree18 := (PureShimuraBounds2.Y.affineLineGrading 1)) (Sₜ := PureShimuraBounds2.Y.KernelTestBounds.top) fun {_ C _ _} e _ => ∀ j, ∃ a, HeightBounded C e.v j a
def PolynomialHeightBound3 (S : Scheme2) : Prop := ∀ D, Top.IsVariableOrZero D → Lie.IsIrreducibleRational D.L → PureShimuraBounds2.Y.ExponentVector ((PureShimuraBounds2.QuantitativeReduction.paddedTensor S D).conj2 (PureShimuraBounds2.Y.Condition D)) (PureShimuraBounds2.Y.affineLineGrading 1) PureShimuraBounds2.Y.Condition fun (c : ℕ) => ∀ (p : ℕ) [Fact p.Prime] (v : RulePiece p) j, c < p →
  HeightBounded (S.C D) v j ((j * p + 2) ^ c)
def ArithmeticForwardStepsExist : Prop := forAllLargePrimesEnv (degree18 := (PureShimuraBounds2.Y.affineLineGrading 19)) (Sₜ := PureShimuraBounds2.Y.KernelTestBounds.top) fun {D C p _} e c => ∀ c₀ c₁ Y U t Λ P b γ ϱ N f h₁ Q Z Δ a, 0 < c₀ → 0 < c₁ → TransitionSystem e c₀ Y →
  GeneralPosition2 D U t P.y → genericFiberImageIsWeightSpace U t Λ P →
  ExpansionTermIndex P b γ → (∃ k ∈ FiniteGrowthAlgebra.G e.H Λ e.W.toSubring, b = k * e.H.scale2 e.μ e.ϖ) → FrobeniusStepData Y c₁ Λ P b γ ϱ N f h₁ Q Z Δ → HeightBounded C e.v (2 * N) a →
  ∃ x ∈ D.subspaceSlice U P.y, ∃ (w : ℕ → IntGL D.n) (w' : SquareMatrix D.n (HasBoundedProjectiveCoords p)) (E : EnvironmentMatrix e), w' ∈ levelCongruenceSet D p 3 ∧ HasTaggedMatrixLimit (fun M => (w M).1) w' ∧
    SingleStepContraction (p ^ (2 * N)) ⟨x, w'⁻¹, E⟩ Z ∧ ∀ M, logT p M → (w M ∈ D.level2 3 ∧ (w M).1 *ᵥ t = t ∧ ∀ a ∈ U, queryKey (w M).1 *ᵥ a ∈ U) ∧
      ∀ E', (c₀ * c₁ * (a + 1) * p ^ (N + 1)) ^ c ≤ E' →
        Transfer4.ForwardStep C e.v E' M P.y (act2 (w M) x) ∧ Transfer4.ForwardStep C e.v E' M (act2 (w M) x) P.y
end PureShimura2.LatticeModel
