/- Reading edition
Defines the coordinate, period, endomorphism and torsion hypotheses used to bound
canonical heights, exceptional primes and the number of small rational points.
-/

import P.Heights.A.AbelianVarietyHeightBoundStatements
import P.Heights.T.ThetaUniformizationAndHeightStatements
import P.Periods.S.SmallHeightThetaRelations
import P.AbelianHeights.T.ThetaHeightReductionStatements
import P.AbelianHeights.H.HeightProofStatementsAndReductions
set_option autoImplicit false

noncomputable section
namespace CanonicalHeights2
open CategoryTheory AlgebraicGeometry AbelianVarietyArithmetic ThetaArithmetic.T Transcendence.K Torsion5 Jacobian2 diagonalEqualizer diagonalEqualizer.stepFiber Matrix Module Additive NumberField
open ArithmeticCore.AbelianHeights2 (AbelianVariety2 ImportedTopFormModel)
open ArithmeticCore.AbelianHeights2.AbelianVariety2 (sectionValue2)
def ThetaCoordinatesCutOutInWeight : Prop := ForAllThetaCoordinateModels fun {h _} _ x _ _ => CutOutByHomogeneousRelations (PeriodLatticeRealization.relationDegree2 h 4) x
def DualBoundOfThetaHeight : Prop := ForAllThetaData fun _ W ε θ => ∀ R H, 0 < R → Even R → HasUniformTupleHeightBound (levelThetaCoord 4 ε θ) H → ArithmeticCore.AbelianHeights2.Dual.ThetaHeightBounded W R (2 * H)
variable {K : Ground2} {A : AbelianVariety2 K} {m : ℕ}
abbrev mollify (A : AbelianVariety2 K) : AbelianVariety3 K := ⟨A.toOver, A.grp, A.proper, A.integral⟩
abbrev GeometricPoint2 (A : AbelianVariety2 K) : Type := Hypotheses.GeometricPoint2 (mollify A)
abbrev endAlgebra (A : AbelianVariety2 K) : Type := A.toOver ⟶ A.toOver
abbrev RationalPeriodMap (g h : ℕ) : Type := RatCharSpace (Fin g) →ₗ[ℚ] RatCharSpace (Fin h)
abbrev PeriodQuotient (h : ℕ) : Type := V (Fin h) ⧸ standardLattice2 h
def up (A : AbelianVariety2 K) : RationalPoints A →+ GeometricPoint2 A := Hypotheses.CoordinateFamily.map (mollify A) (i := RingHom.id K) (algebraMap K Q) (RingHom.comp_id _)
def toAbsoluteGaloisGroup {k : GroundField} (l : K ≤ k) (s : Q ≃ₐ[k] Q) : absoluteGaloisGroup K := ⟨s.toRingEquiv, fun z m => s.commutes ⟨z, l m⟩⟩
def RepresentsEmbeddingCoordinates (c : ImportedEmbedding A m) (y : GeometricPoint2 A → Fin m → Q) : Prop := ∀ P : GeometricPoint2 A, ∃ j, IsDefinedOn (A := A) (i := algebraMap K Q) P (c.U j) ∧
  y P = fun i => sectionValue2 P.schemeHom _ (c.s j i)
def push (f : A.toOver ⟶ A.toOver) (P : GeometricPoint2 A) : GeometricPoint2 A := ofMul (P.hom ≫ f)
def KernelAndGraphConditions {e : Q →+* ℂ} {g : ℕ} (Ω : Matrix (Fin g) (Fin g) ℂ) (j : V (Fin g) →+ KernelTestBounds (mollify A) e) (Λ : AddSubgroup (Fin g → ℂ))
    (u : AddSubgroup ((Fin g → ℂ) × GeometricPoint2 A)) : Prop := (∀ a, remaining_condition Ω a ∈ Λ ↔ j a = 0) ∧
  ∀ a P, (remaining_condition Ω a, P) ∈ u ↔ j a = Hypotheses.CoordinateFamily.map (mollify A) e rfl P
structure CoordinateRankEmbedding (c : ImportedEmbedding A m) (e : Q →+* ℂ) (y : GeometricPoint2 A → Fin m → Q) (Ω : Matrix (Fin A.dim) (Fin A.dim) ℂ)
    (j : V (Fin A.dim) →+ KernelTestBounds (mollify A) e) (Λ : AddSubgroup (Fin A.dim → ℂ)) (u : AddSubgroup ((Fin A.dim → ℂ) × GeometricPoint2 A)) : Prop where
  projective_chart_result_of_embedding : RepresentsEmbeddingCoordinates c y
  tr : ExplicitRepresentation (mollify A) Ω j
  inducedMap : KernelAndGraphConditions Ω j Λ u
  base : Base Λ u
  exceptionRateNNReal : ∃ H ϑ, AuxIndex2 Λ H ϑ ∧ (∀ a b, (hermitianForm H (remaining_condition Ω a) (remaining_condition Ω b)).im = sym a b) ∧ (∀ z, ϑ z ≠ 0) ∧
    (∀ z P, (z, P) ∈ u → ∃ κ : ℂ, ϑ z = κ • (e ∘ y P)) ∧ (∀ z w (κ : ℂ), ϑ z = κ • ϑ w → z - w ∈ Λ) ∧
    ∀ z (κ : ℂ) η, ϑ z = κ • (e ∘ η) → ∃ P, (z, P) ∈ u
def CoordIndex (P : ∀ {K : Ground2} [NumberField K] {A : AbelianVariety2 K} {m : ℕ}, ImportedEmbedding A m → Prop) : Prop :=
  ∀ (K : Ground2) [NumberField K] (A : AbelianVariety2 K) (m : ℕ) (c : ImportedEmbedding A m), P c
def EmbeddingCoordinateProperties : Prop := CoordIndex fun {K _ A _} c => (∃ y, RepresentsEmbeddingCoordinates c y) ∧ Function.Injective (up A) ∧ ∀ y, RepresentsEmbeddingCoordinates c y → (∀ P, y P ≠ 0) ∧
  (∀ P P', NonzeroScalarProportional (y P) (y P') → P = P') ∧ (∀ (s : absoluteGaloisGroup K) P, NonzeroScalarProportional (y (s • P)) (s.1 ∘ y P)) ∧ (∀ P, ht (y (up A P)) = c.logHeight3 P) ∧
  ∀ S : Set (RationalPoints A), (∀ O : A.toOver.left.Opens, Nonempty O → ∃ P ∈ S, IsDefinedOn P O) → ∀ P, P ∈ valClosure y (up A '' S)
def CoordinateRankEmbeddingExists : Prop := CoordIndex fun c => ∀ e, ∃ y Ω j Λ u, CoordinateRankEmbedding c e y Ω j Λ u
structure EmbeddingPeriodData (c : ImportedEmbedding A m) where
  (e : Q →+* ℂ) (ε : ℚ → Q) (M k : ComplexSubfield) (X : Ab M e ε (Fin A.dim)) (y : GeometricPoint2 A → Fin m → Q) (j : V (Fin A.dim) →+ KernelTestBounds (mollify A) e)
  (Λ : AddSubgroup (Fin A.dim → ℂ)) (u : AddSubgroup ((Fin A.dim → ℂ) × GeometricPoint2 A)) (π : RatCharSpace (Fin A.dim) →+ GeometricPoint2 A)
  (W : Matrix (Fin (8 * A.dim)) (Fin (8 * A.dim)) ℂ) (φ : Fin 8 → RatCharSpace (Fin (8 * A.dim)) →ₗ[ℚ] RatCharSpace (Fin A.dim)) (l : ℕ) (κ : ℂ)
  (θ : RatCharSpace (Fin (8 * A.dim)) → Q)
  binaryEquiv : NumberField M
  emb : CoordinateRankEmbedding c e y X.Ω j Λ u
  hAnalytic2 : ∀ a, Hypotheses.CoordinateFamily.map (mollify A) e rfl (π a) = j (withTensor a)
  un : IsLevelStructure X π W φ l
  shearMatrix : ArithmeticCore.AbelianHeights2.Dual.IsIntegralBlockSplit π.ker φ
  hFinMod : ArithmeticThetaValues e W κ ε θ
  le : K ≤ k
  fd : FiniteDimensional ℚ k ∧ finrank ℚ k ≤ slotDegree 1 A.dim * finrank ℚ K
  fix : ∀ (s : Q ≃ₐ[k] Q) (P : GeometricPoint2 A), 8 • P = 0 → toAbsoluteGaloisGroup le s • P = P
  law : HasCompatibleLifts k ε θ fun s N U => ∀ a, N • a ∈ intLattice _ → ∀ i, toAbsoluteGaloisGroup le s • π (φ i a) = π (φ i (U a))
def PeriodSetupExists : Prop := CoordIndex fun c => Nonempty (EmbeddingPeriodData c)
def ForAllPeriodSetups (P : ∀ {K : Ground2} [NumberField K] {A : AbelianVariety2 K} {m : ℕ} {c : ImportedEmbedding A m}, EmbeddingPeriodData c → Prop) : Prop :=
  CoordIndex fun c => ∀ s : EmbeddingPeriodData c, P s
variable {c : ImportedEmbedding A m}
def EmbeddingPeriodData.Hom (s : EmbeddingPeriodData c) : Set (RatCharSpace (Fin A.dim) →ₗ[ℚ] RatCharSpace (Fin (8 * A.dim))) := {ψ | IsPeriodLinear s.X.Ω s.W ψ ∧ ∀ a, s.π a = 0 → ψ a ∈ intLattice _}
def EightBlockHomDecomposition : Prop := ForAllPeriodSetups fun {_ _ A _ _} s => ∃ ψ : Fin 8 → RationalPeriodMap A.dim (8 * A.dim), (∀ i, ψ i ∈ s.Hom ∧ IsIsogenyBounded s.X.Ω s.W 1 (ψ i)) ∧ (∀ b, b = ∑ i, ψ i (s.φ i b)) ∧
  (∀ a, ψ 4 a ∈ intLattice _ → s.π a = 0) ∧ (∀ C y, IsIsogenyBounded s.W s.W C y → IsIsogenyBounded s.X.Ω s.W C (y ∘ₗ ψ 4)) ∧
  ∀ (f : endAlgebra A) i, IsMonHom f → ∃ (a : RationalPeriodMap A.dim A.dim) (y : RationalPeriodMap (8 * A.dim) (8 * A.dim)), IsPeriodLinear s.X.Ω s.X.Ω a ∧ (∀ b, push f (s.π b) = s.π (a b)) ∧ IsPeriodLinear s.W s.W y ∧
    (∀ b ∈ intLattice _, y b ∈ intLattice _) ∧ y ∘ₗ ψ 4 = s.l • (ψ i ∘ₗ a)
def GaloisCompatibleHomCoordinates : Prop := ForAllPeriodSetups fun s => ∀ ψ ∈ s.Hom, ∀ (γ : Q ≃ₐ[s.k] Q) a a', toAbsoluteGaloisGroup s.le γ • s.π a = s.π a' →
  NonzeroScalarProportional (levelThetaCoord 4 s.ε s.θ (ψ a')) (γ ∘ levelThetaCoord 4 s.ε s.θ (ψ a))
def ForAllPeriodCoordinateModels (P : ∀ {K : Ground2} [NumberField K] {A : AbelianVariety2 K} {m : ℕ} {c : ImportedEmbedding A m} (_ : EmbeddingPeriodData c) {T : Type}
    [AddCommGroup T], (T → LayeredIndex (Fin (8 * A.dim)) 4 → Q) → (RatCharSpace (Fin (8 * A.dim)) →+ T) → (T →+ PeriodQuotient (8 * A.dim)) → Prop) : Prop :=
  ForAllPeriodSetups fun s => ∀ (T : Type) [AddCommGroup T] x τ ρ, PointsOverEmbedding (T := T) s.e s.W x τ ρ → P s x τ ρ
def InducedByPeriodMap (s : EmbeddingPeriodData c) {T : Type} [AddCommGroup T] (ρ : T →+ PeriodQuotient (8 * A.dim)) (ψ : RationalPeriodMap A.dim (8 * A.dim)) (f : GeometricPoint2 A →+ T) : Prop :=
  ∀ N : Matrix _ _ ℂ, (∀ a, remaining_condition s.W (withTensor (ψ a)) = N *ᵥ remaining_condition s.X.Ω (withTensor a)) → ∀ z P (b : V (Fin (8 * A.dim))), (z, P) ∈ s.u → remaining_condition s.W b = N *ᵥ z → ρ (f P) = b
def InducedHomFamilyExists : Prop := ForAllPeriodCoordinateModels fun {_ _ A _ _} s T _ x τ ρ => ∃ F : RationalPeriodMap A.dim (8 * A.dim) → GeometricPoint2 A →+ T, (∀ ψ ∈ s.Hom, InducedByPeriodMap s ρ ψ (F ψ) ∧ weightedSimplex s.y (x ∘ F ψ) ∧
    (∀ a, F ψ (s.π a) = τ (ψ a)) ∧ ((∀ a, ψ a ∈ intLattice _ → s.π a = 0) → Function.Injective (F ψ)) ∧
    (∀ ψ' ∈ s.Hom, F (ψ - ψ') = F ψ - F ψ') ∧ ∀ (f : endAlgebra A) (a : RationalPeriodMap A.dim A.dim), IsMonHom f → ψ ∘ₗ a ∈ s.Hom → (∀ b, push f (s.π b) = s.π (a b)) →
      ∀ P, F (ψ ∘ₗ a) P = F ψ (push f P))
def CanonicalHeightBoundForInducedHom : Prop := ForAllPeriodCoordinateModels fun s _ _ x _ ρ => ∀ ψ ∈ s.Hom, ∀ f (C : ℕ), InducedByPeriodMap s ρ ψ f → IsIsogenyBounded s.X.Ω s.W C ψ →
  ∀ P, canonicalHeight3 (ht ∘ x) (f P) ≤ (16 * C + 1) * canonicalHeight3 (ht ∘ s.y) P
def EndomorphismPushProperties : Prop := ForAllPeriodSetups fun {K _ A _ _} s => ∀ f : A.toOver ⟶ A.toOver, IsMonHom f → (∀ P P', push f (P + P') = push f P + push f P') ∧
  (∀ (γ : absoluteGaloisGroup K) P, push f (γ • P) = γ • push f P) ∧ (∀ P : RationalPoints A, up A (ofMul (toMul P ≫ f)) = push f (up A P)) ∧
  ∃ N : Matrix _ _ ℂ, ∀ z P, (z, P) ∈ s.u → (N *ᵥ z, push f P) ∈ s.u
def PrimeToPTorsionGeneration : Prop := ForAllPeriodSetups fun {_ _ A _ _} s => ∀ S : Set (RationalPoints A), IsContentGenerator S → ∀ p n : ℕ, p.Prime → ¬ p ∣ n → ∀ P : GeometricPoint2 A, n • P = 0 →
  P ∈ AddSubgroup.closure {P' | ∃ (f : endAlgebra A) (b : GeometricPoint2 A) (n' : ℕ), IsMonHom f ∧ b ∈ valClosure s.y (AddSubgroup.closure (up A '' S)) ∧ ¬ p ∣ n' ∧ n' • b = 0 ∧
    P' = push f b}
def hasCompactSupport2 (g d B : ℕ) : ℕ := (B + 2 * d) ^ ack 8 g
def PeriodCoordinatesSatisfyDomain : Prop := ForAllPeriodCoordinateModels fun {_ _ A _ _} s _ _ x τ _ => A.dim ≠ 0 →
  ProjectiveHeightData s.k (ack 5 A.dim) (PeriodLatticeRealization.relationDegree2 (8 * A.dim) 4) x (levelThetaCoord 4 s.ε s.θ) τ
def EmbeddingCanonicalHeightAgreement : Prop := ForAllPeriodSetups fun {_ _ A _ c} s => HasCanonicalHeight c.logHeight3 ∧ ∀ P, c.canonicalHeight8 P = canonicalHeight3 (ht ∘ s.y) (up A P)
def RationalImageAndCanonicalHeightBound : Prop := ForAllPeriodCoordinateModels fun {_ _ A _ c} s _ _ x _ ρ => ∀ ψ ∈ s.Hom, ∀ f C, InducedByPeriodMap s ρ ψ f → IsIsogenyBounded s.X.Ω s.W C ψ → ∀ P : RationalPoints A,
  Corresponds s.k (x (f (up A P))) ∧ canonicalHeight3 (ht ∘ x) (f (up A P)) ≤ (16 * C + 1) * c.canonicalHeight8 P
def ThetaHeightBoundOfGeneratingSet : Prop := ForAllPeriodSetups fun {K _ A _ c} s => A.dim ≠ 0 → ∀ B (t : ℝ), Lw (ack 5 A.dim) (slotDegree 1 A.dim * finrank ℚ K) B →
  IsContentGenerator {P | c.canonicalHeight8 P ≤ t} → 1 ≤ hasCompactSupport2 A.dim (finrank ℚ K) B * t ∧ HasUniformTupleHeightBound (levelThetaCoord 4 s.ε s.θ) (hasCompactSupport2 A.dim (finrank ℚ K) B * t)
def ConditionalSmallPointCount : Prop := ValuationHeights3.Small2 → CoordIndex fun {K _ A _} c =>
  {P | (ack 11 (A.dim + finrank ℚ K) : ℕ) * c.canonicalHeight8 P ≤ 1}.encard ≤ (ack 11 (A.dim + finrank ℚ K) : ℕ)
def BadReductionLogNormBound : Prop := ForAllPeriodSetups fun {K _ A _ c} s => A.dim ≠ 0 → ∀ t H : ℝ, 0 ≤ t → IsContentGenerator {P | c.canonicalHeight8 P ≤ t} → HasUniformTupleHeightBound (levelThetaCoord 4 s.ε s.θ) H →
  ∃ S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K)), (∀ w ∉ S, A.HasGoodReductionAt2 w) ∧
    ∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) ≤ hasCompactSupport2 A.dim (finrank ℚ K) 0 * (H + t + 1)
def RegularFormBoundOfThetaHeight : Prop := ForAllPeriodSetups fun {K _ A _ _} s => A.dim ≠ 0 → ∀ H, HasUniformTupleHeightBound (levelThetaCoord 4 s.ε s.θ) H → ∀ ω : ImportedTopFormModel K A.functionField2 A.dim,
  ω.Regular2 → ArithmeticCore.AbelianHeights2.Neron2.formIdealHeightBound ω (H + (ack 31 A.dim : ℕ))
def ImportedHeightBoundCriterion : Prop := ∀ (K : Ground2) [NumberField K] (A : AbelianVariety2 K) (H H' : ℝ), (H ≤ H' → ImportedBelow A H → ImportedBelow A H') ∧
  ∀ S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K)), 1 ≤ H → (∀ w ∉ S, A.HasGoodReductionAt2 w) → ∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) ≤ H → H' ≤ H →
    (∀ ω : ImportedTopFormModel K A.functionField2 A.dim, ω.Regular2 → ArithmeticCore.AbelianHeights2.Neron2.formIdealHeightBound ω H') → ImportedBelow A H
def GeneratesOfMultipleInClosure : Prop := ∀ (K : Ground2) (A : AbelianVariety2 K) (S S' : Set (RationalPoints A)) (N : ℕ), N ≠ 0 →
  (∀ P ∈ S, N • P ∈ AddSubgroup.closure S') → IsContentGenerator S → IsContentGenerator S'
def NumericalBounds : Prop := ∀ g d, 4 * ack 11 (g + d) ^ 3 + ack 31 g * ack 11 (g + d) ≤ ack 32 (g + d) ∧
  hasCompactSupport2 g d (ack 7 (ack 5 g + slotDegree 1 g * d)) ≤ ack 11 (g + d)
def CompanionStatement : Prop := BoundedHeightFiniteness2
def EmbeddingAndRegularFormExist : Prop := ∀ (K : Ground2) [NumberField K] (A : AbelianVariety2 K), (∃ m, Nonempty (ImportedEmbedding A m)) ∧
  ∃ ω : ImportedTopFormModel K A.functionField2 A.dim, ω.Regular2

end CanonicalHeights2
