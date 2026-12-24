/- Reading edition
Defines encoded chart witnesses, primitive recursive approximations and first-order
transfer statements, then combines them with descent and decomposition inputs to derive
the quantitative uniformity statement.
-/

import P.AdditionalResults.B.BoxFiltrationsAndUniformLogExponents
import P.Hypersurfaces.F.FormulaClosureAndEffectiveFormResults
import P.UniformPoints.Q.QuantitativeUniformityStatements

set_option autoImplicit false
noncomputable section
namespace UniformPoints2
open MvPolynomial IntermediateField Set GT
open Filter hiding map
open UniformBounds2 (TranscendenceBasisWithDualDerivations TaggedIndex HasPointsOnFGSubalgebras ForAllFieldExtensions ForAllDerivationBases ForAllAlgClosedCharZero PrimeDefects)
open SmoothHypersurfaces2.Vojta (Val HasBoundedRationalExpression HasBoundedAlgebraicRelation GridBoundary HasBoundedImplicitDerivative RestrictsWithDiagonal base_scale_input scaledAndReciprocalFamily HasComputableWitness)
open BoundContext (defectIdeal)
open DerivationHeights.Frame2.J (map_log_jacobian_det)
open Complexes.FirstOrder3
section cmFieldPropertiesProof
variable {k K L ι σ : Type} [Field k] [Field K] [Field L] [Algebra k K] [Algebra k L] [Fintype ι] {N r s C p c : ℕ}
def CertificateConditions (E b m : ℕ) (τ : Fin p → L) (u : Fin c → Fin p → L) (f : L) : Prop := 0 < p ∧ p ≤ b ∧ c ≤ b ∧ m ≤ b ∧ GridBoundary E τ ∧ f ≠ 0 ∧ (∀ a, τ a ≠ 0) ∧ ∃ v : Fin c → Fin p → Fin p → L,
  (∀ j, base_scale_input (u j) (v j) ≠ 0 ∧ ∀ i, HasBoundedImplicitDerivative b τ (u j i) fun a => v j a i) ∧ RestrictsWithDiagonal b (fun _ : Unit => (0 : L)) (fun j => scaledAndReciprocalFamily (base_scale_input (u j) (v j) ^ m / f) τ (u j) 1) fun _ _ => 0
variable (L) in
def Lang2 (E : ℕ → ℕ) : Prop := ∀ b m p c (τ : Fin p → L) (u : Fin c → Fin p → L) f, ¬ CertificateConditions (E b) b m τ u f
def HasRationalCertificate (E b n : ℕ) (y : ι → L) : Prop := ∃ m p c, ∃ (τ : Fin p → L) (u : Fin c → Fin p → L) (f : L), CertificateConditions E b m τ u f ∧ HasBoundedRationalExpression n y f ∧ ∀ i, HasBoundedRationalExpression n y (τ i) ∧ ∀ j, HasBoundedRationalExpression n y (u j i)
def pre (e : ℕ → L) (n : ℕ) (i : Fin n) : L := e i
def point2 (N : ℕ) (κ : Fin C → L) (e : ℕ → L) (i : ℕ) (j : Fin N) : L := ∑ l, κ l * e ((i.pair j).pair l)
variable (k) in
def HasChartJacobianForm [Fintype σ] [DecidableEq σ] (u : σ → K) (m : ℕ) (f : K) : Prop := ∃ (η : Option σ → K) (q : Option σ → k) (χ A B : MvPolynomial (Option σ) k) (i : σ) (D : σ → Derivation k K K),
  adjoin k (range η) = ⊤ ∧ TranscendenceBasisWithDualDerivations (η ∘ some) D ∧ Irreducible χ ∧ aeval η χ = 0 ∧ eval q χ = 0 ∧ eval q (pderiv none χ) ≠ 0 ∧ eval q B ≠ 0 ∧ q (some i) = 0 ∧
    aeval η B = η (some i) * aeval η A * f * map_log_jacobian_det D u ^ m
def IsThetaSystemPolynomial [Fintype σ] (n : ℕ) (y : ι → ℂ) (P : MvPolynomial σ ℂ) : Prop := ∃ a : (Fin n → Option σ) → ℂ, (∀ w, HasBoundedAlgebraicRelation n y (a w)) ∧ P = polyOfCoeffs9 a
def encodedChartWitness (n : ℕ) (y : ι → ℂ) (η : Fin s ⊕ Fin r → ℂ) (m : ℕ) (f : ℂ) : Prop := ∃ (a : Fin n → ℂ) (η' q : Option (Fin r) → ℂ) (χ A B : MvPolynomial (Option (Fin r)) ℂ) (i : Fin r) (v : Fin r → Fin r → ℂ),
  (∀ l, HasBoundedAlgebraicRelation n y (a l)) ∧ (∀ o, HasBoundedAlgebraicRelation n y (q o) ∧ HasBoundedRationalExpression n (Sum.elim a η) (η' o)) ∧ (∀ o, HasBoundedRationalExpression n (Sum.elim a η') (η o)) ∧ IsThetaSystemPolynomial n y χ ∧ IsThetaSystemPolynomial n y A ∧ IsThetaSystemPolynomial n y B ∧ Irreducible χ ∧ eval η' χ = 0 ∧ eval q χ = 0 ∧
    eval q (pderiv none χ) ≠ 0 ∧ eval q B ≠ 0 ∧ q (some i) = 0 ∧ (∀ j, ∃ v', HasBoundedImplicitDerivative n (Sum.elim a (η' ∘ some)) (η (.inr j)) (Sum.elim v' (v · j))) ∧
    eval η' B = η' (some i) * eval η' A * f * (Matrix.of v).det ^ m
def AdmissibleData2 (m : ℕ) (κ : Fin C → L) (ξ : Fin N → L) (η : Fin s ⊕ Fin r → L) (f : Option (Fin r) → L) : Prop := 0 < r ∧ 0 < m ∧ f none ≠ 0 ∧
  (∀ o, HasBoundedAlgebraicRelation C (Sum.elim κ (η ∘ .inr)) (η o) ∧ HasBoundedRationalExpression C (Sum.elim κ ξ) (η o)) ∧ ∀ o, HasBoundedRationalExpression C (Sum.elim κ η) (f o)
def PointCountAlternatives (R : ℕ → ℕ → ℕ) (n m : ℕ) (κ : Fin C → ℂ) (e : ℕ → ℂ) (ξ : Fin N → ℂ) (η : Fin s ⊕ Fin r → ℂ) (f : Option (Fin r) → ℂ) : Prop := let y := Sum.elim κ (pre e n)
  (∃ A ≠ 0, IsThetaSystemPolynomial n y A ∧ eval (fun i => f (some i) / f none) A = 0) ∨ (∃ o, encodedChartWitness n y η m (f o)) ∨
  (∃ P, IsThetaSystemPolynomial n y P ∧ ((eval ξ P = 0 ∧ ∃ i ≤ n, eval (point2 N κ e i) P ≠ 0) ∨ eval ξ P ≠ 0 ∧ ∀ i < (N + 2) ^ (n + 1), eval (point2 N κ e i) P = 0)) ∨ ∃ b ≤ n, R n b ≠ 0 ∧ HasRationalCertificate (R n b - 1) b n (pre e n)
def isPrimrecApproximation (E : ℕ → ℕ) (R : ℕ → ℕ → ℕ) : Prop := Primrec₂ R ∧ ∀ b, (∀ n, R n b = 0 ∨ R n b = E b + 1) ∧ ∀ᶠ n in atTop, R n b = E b + 1
variable (k) in
def BoundedAlgebraicRelations2 (C : ℕ) (w : ι → K) : Prop := ∀ s ≤ Fintype.card ι + 1, ∀ l : Fin s → K, (∀ i, l i ∈ Submodule.span k (range w)) → ¬ AlgebraicIndependent k l →
  ∃ A ≠ (0 : MvPolynomial (Fin s) k), A.totalDegree ≤ C ∧ aeval l A = 0
def hRankMul (m : ℕ) (κ : Fin C → k) (ξ : Fin N → L) (j : K →ₐ[k] L) (η : Fin s ⊕ Fin r → K) (f : Option (Fin r) → K) : Prop := adjoin k (range η) = ⊤ ∧ IsTranscendenceBasis k (η ∘ .inr) ∧
  (AlgebraicIndependent k fun i => f (some i) / f none) ∧ AdmissibleData2 m (algebraMap k L ∘ κ) ξ (j ∘ η) (j ∘ f) ∧ ∀ o, ¬ HasChartJacobianForm k (η ∘ .inr) m (f o)
end cmFieldPropertiesProof
def forAllCharZeroFields (P : ∀ (L : Type) [Field L] [CharZero L], Prop) : Prop := ∀ (L : Type) [Field L] [CharZero L], P L

def computableHasPrimrecApprox : Prop := ∀ E, Computable E → ∃ R, isPrimrecApproximation E R
def boundedPredicatesMonotone : Prop := forAllCharZeroFields fun L _ _ => ∀ (ι : Type) [Fintype ι] (y : ι → L) t, (∀ (μ : Type) [Fintype μ] (z : μ → L) (s : ι ↪ μ) b, ∀ b' ≥ b, z ∘ s = y → (Val b y t → Val b' z t) ∧ (HasBoundedRationalExpression b y t → HasBoundedRationalExpression b' z t) ∧
    (HasBoundedAlgebraicRelation b y t → HasBoundedAlgebraicRelation b' z t) ∧ ∀ v, HasBoundedImplicitDerivative b y t v → ∃ v', v' ∘ s = v ∧ HasBoundedImplicitDerivative b' z t v') ∧ ∀ e : ℕ → L, (t ∈ adjoin ℚ (range e) → ∀ᶠ n in atTop, HasBoundedRationalExpression n (pre e n) t) ∧
    (IsAlgebraic (adjoin ℚ (range y ∪ range e)) t → ∀ᶠ n in atTop, HasBoundedAlgebraicRelation n (Sum.elim y (pre e n)) t)
def LangDescends : Prop := ∀ E, forAllCharZeroFields fun K _ _ => forAllCharZeroFields fun Ω _ _ => (∀ S : Finset K, Nonempty (Algebra.adjoin ℚ (S : Set K) →ₐ[ℚ] Ω)) → Lang2 Ω E → Lang2 K E
def existsComputableBoundRationals : Prop := ∃ E, Computable E ∧ Lang2 ℚ E
def LangImpliesAlgebraic : Prop := ∀ E, forAllCharZeroFields fun W _ _ => GeneralType2 ℚ W → Lang2 W E → Algebra.IsAlgebraic ℚ W
def blockCoordinatesCharacterize : Prop := ∀ E, forAllCharZeroFields fun Ω _ _ => forAllCharZeroFields fun L _ _ => ∀ (φ : Ω →+* L) (e : ℕ → Ω), (∀ b n, HasRationalCertificate (E b) b n (pre (φ ∘ e) n) → ¬ Lang2 Ω E) ∧
  (adjoin ℚ (range e) = ⊤ → ¬ Lang2 Ω E → ∃ b, ∀ᶠ n in atTop, HasRationalCertificate (E b) b n (pre (φ ∘ e) n))
def noGeneralTypeSubfield : Prop := ∀ E, PrimeDefects fun Ω F L _ _ _ _ _ _ => IsAlgClosed F → Lang2 Ω E → ∀ U : Submodule Ω F, U.FG → ∀ (ν : Type) [Fintype ν] (ξ : ν → L),
  adjoin F (range ξ) = ⊤ → (∀ P ∉ defectIdeal F ξ, ∃ x : ν → F, (∀ i, x i ∈ U) ∧ defectIdeal F ξ ≤ defectIdeal F x ∧ P ∉ defectIdeal F x) → ∀ W : IntermediateField F L, GeneralType2 F W → W = ⊥

def irreducibleIdealFacts : Prop := ForAllFieldExtensions fun k K _ _ _ => ∀ (σ : Type) [Fintype σ], (IsAlgClosed k → ∀ P : MvPolynomial σ k, Irreducible (map (algebraMap k K) P) ↔ Irreducible P) ∧
  ∀ η : Option σ → K, AlgebraicIndependent k (η ∘ some) → (∀ χ ∈ defectIdeal k η, Irreducible χ → defectIdeal k η = Ideal.span {χ}) ∧ (defectIdeal k η ≠ ⊥ → ∃ χ ∈ defectIdeal k η, Irreducible χ)
def chartExponentsObstructSections : Prop := ForAllDerivationBases fun k _ _ _ _ _ _ _ u D => ∀ m f, HasChartJacobianForm k u m f → ¬ TaggedIndex D m (fun _ => 1) f
def AbsoluteValueDegreeRepresentation : Prop := ForAllDerivationBases fun k _ _ _ _ _ _ _ u D => IsAlgClosed k → ∀ m > 0, ∀ f, ¬ TaggedIndex D m (fun _ => 1) f → HasChartJacobianForm k u m f
def DimensionUltraproduct : Prop := UniformBounds2.ForAllBaseChangeEmbeddings fun k F L K _ _ _ _ _ _ _ _ j => IsAlgClosed k → UniformBounds2.GridBoundary F j → ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (u : σ → K) m f, HasChartJacobianForm k u m f → HasChartJacobianForm F (j ∘ u) m (j f)
def ForAllAlgClosedComplexEmbeddings (P : ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K], (K →+* ℂ) → ∀ (ι : Type) [Fintype ι], (ι → k) → Prop) : Prop :=
  ∀ (k K : Type) [Field k] [CharZero k] [IsAlgClosed k] [Field K] [Algebra k K] φ (ι : Type) [Fintype ι] y, P k K φ ι y
def boundedObjectsDescend : Prop := ForAllAlgClosedComplexEmbeddings fun k K _ _ _ _ φ _ _ y => let ψ := φ.comp (algebraMap k K); (∀ n t, HasBoundedAlgebraicRelation n (ψ ∘ y) t → t ∈ ψ.range) ∧ ∀ (σ : Type) [Fintype σ],
  (∀ n (P : MvPolynomial σ ℂ), IsThetaSystemPolynomial n (ψ ∘ y) P → ∃ Q : MvPolynomial σ k, Q.totalDegree ≤ n ∧ P = map ψ Q) ∧
  ∀ e : ℕ → k, Algebra.IsAlgebraic (adjoin ℚ (range y ∪ range e)) k → ∀ Q : MvPolynomial σ k, ∀ᶠ n in atTop, IsThetaSystemPolynomial n (Sum.elim (ψ ∘ y) (pre (ψ ∘ e) n)) (map ψ Q)
def encodedWitnessGivesChart : Prop := ForAllAlgClosedComplexEmbeddings fun k K _ _ _ _ φ _ _ y => ∀ s r (η : Fin s ⊕ Fin r → K) n m f, adjoin k (range η) = ⊤ → IsTranscendenceBasis k (η ∘ .inr) →
  encodedChartWitness n (φ ∘ algebraMap k K ∘ y) (φ ∘ η) m (φ f) → HasChartJacobianForm k (η ∘ .inr) m f
def chartEventuallyEncoded : Prop := ForAllAlgClosedComplexEmbeddings fun k K _ _ _ _ φ _ _ y => ∀ s r (η : Fin s ⊕ Fin r → K) m f (e : ℕ → k), adjoin k (range η) = ⊤ → Algebra.IsAlgebraic (adjoin ℚ (range y ∪ range e)) k →
  HasChartJacobianForm k (η ∘ .inr) m f → ∀ᶠ n in atTop, encodedChartWitness n (Sum.elim (φ ∘ algebraMap k K ∘ y) (pre (φ ∘ algebraMap k K ∘ e) n)) (φ ∘ η) m (φ f)

def ComputableRelationDegreeForRatios : Prop := HasComputableWitness fun σ C => ForAllAlgClosedCharZero fun k _ => ∀ N ≤ σ, ∀ (X : Set (Fin N → k)) (L : Type) [Field L] [Algebra k L] (ξ : Fin N → L) (a : Fin σ → MvPolynomial (Fin N) k) (b : MvPolynomial (Fin N) k),
  UniformBounds2.GeneralPosition2.CutOutInWeight2 σ X → (∀ P, aeval ξ P = 0 ↔ ∀ x ∈ X, eval x P = 0) → (∀ i, (a i).totalDegree ≤ σ) → b.totalDegree ≤ σ → BoundedAlgebraicRelations2 k C fun i => aeval ξ (a i) / aeval ξ b
def sectionsInBoundedSpan : Prop := HasComputableWitness fun σ c => ∀ N ≤ σ, ∀ m ≤ σ, ForAllDerivationBases fun k K κ _ _ _ _ _ y D => ∀ ξ : Fin N → K, range y ⊆ range ξ → adjoin k (range ξ) = ⊤ →
  (∀ θ ∈ UniformBounds2.toFamily2 k ξ, ∃ P ≠ (0 : MvPolynomial (Option κ) k), P.totalDegree ≤ σ ∧ aeval (Option.elim · θ y) P = 0) →
    ∃ d ≠ 0, ∀ g, TaggedIndex D m (fun O => UniformBounds2.ht ξ O ^ (2 * N * m)) g → d * g ∈ Submodule.span k (insert 1 (range ξ)) ^ c
def existsAdmissibleSetup : Prop := HasComputableWitness fun σ C => σ ≤ C ∧ ForAllAlgClosedCharZero fun k _ => ∀ N ≤ σ, ∀ (X : Set (Fin N → k)) (α : Fin σ → k), UniformBounds2.GeneralPosition2.CutOutInWeight2 σ X → Dominates2 σ X →
  ∃ (K L : Type) (_ : Field K) (_ : Field L) (_ : Algebra k K) (_ : Algebra k L) (j : K →ₐ[k] L) (ξ : Fin N → L) (κ : Fin C → k), ∃ r ≤ σ, ∃ m ≤ σ, ∃ (η : Fin σ ⊕ Fin r → K) (f : _),
    hRankMul m κ ξ j η f ∧ range α ⊆ range κ ∧ ∀ P, aeval ξ P = 0 ↔ ∀ x ∈ X, eval x P = 0

def blockCoordinatesFirstOrder : Prop := ForBoundedPolynomialFamilies fun Γ ι _ _ => ∀ E b n (y : ∀ a, ι a → ℂ), bigN Γ E → bigN Γ b → bigN Γ n → Vec2 Γ y → IsFormula Γ fun a => HasRationalCertificate (E a) (b a) (n a) (y a)
def encodedWitnessFirstOrder : Prop := ForBoundedPolynomialFamilies fun Γ ι _ _ => ∀ n m s r (y : ∀ a, ι a → ℂ) (η : ∀ a, Fin (s a) ⊕ Fin (r a) → ℂ) f, bigN Γ n → bigN Γ m → bigN Γ s → bigN Γ r → Vec2 Γ y → Vec2 Γ η → AdmissibleSubspaceSequence Γ f →
  IsFormula Γ fun a => encodedChartWitness (n a) (y a) (η a) (m a) (f a)
def segmentOutputsFirstOrder : Prop := ∀ (Γ : EncodedContext) R n m C N s r (κ : ∀ a, Fin (C a) → ℂ) (e : Γ.α → ℕ → ℂ) (ξ : ∀ a, Fin (N a) → ℂ) (η : ∀ a, Fin (s a) ⊕ Fin (r a) → ℂ) f, Primrec₂ R → bigN Γ n → bigN Γ m → bigN Γ C → bigN Γ N → bigN Γ s → bigN Γ r →
  Vec2 Γ κ → Vec2 Γ e → Vec2 Γ ξ → Vec2 Γ η → Vec2 Γ f → IsFormula Γ fun a => AdmissibleData2 (m a) (κ a) (ξ a) (η a) (f a) → PointCountAlternatives R (n a) (m a) (κ a) (e a) (ξ a) (η a) (f a)
def forAllPointCountData (P : ℕ → ((ℕ → ℕ → ℕ) → ℕ → Prop) → Prop) : Prop := ∀ m C N s r (κ : Fin C → ℂ) e (ξ : Fin N → ℂ) (η : Fin s ⊕ Fin r → ℂ) f, AdmissibleData2 m κ ξ η f → P (m + C + N + s + r) fun R n => PointCountAlternatives R n m κ e ξ η f
def segmentOutputExists : Prop := ∀ E R, isPrimrecApproximation E R → forAllPointCountData fun _ O => ∃ n, O R n
def segmentOutputBounded : Prop := ∀ E R, isPrimrecApproximation E R → HasComputableWitness fun σ c => forAllPointCountData fun s O => s ≤ σ → ∃ n ≤ c, O R n
def boundedFromExistence : Prop := segmentOutputExists → segmentOutputBounded

def Core (h : ∀ (L : Type) [Field L], Prop) : Prop := HasComputableWitness fun σ c => ForAllAlgClosedCharZero fun k _ => ∀ (K L : Type) [Field K] [Field L] [Algebra k K] [Algebra k L] (j : K →ₐ[k] L) m C N s r (κ : Fin C → k) (ξ : Fin N → L)
  (η : Fin s ⊕ Fin r → K) f, h L → m + C + N + s + r ≤ σ → hRankMul m κ ξ j η f → forAllCharZeroFields fun Ω _ _ => ∀ (ρ : Ω →+* k) (e : ℕ → Ω), HasPointsOnFGSubalgebras ℚ Ω → (∀ i, defectIdeal k ξ ≤ defectIdeal k (point2 N κ (ρ ∘ e) i)) →
    ∃ n ≤ c, ∃ P ∉ defectIdeal k ξ, P.totalDegree ≤ n ∧ ∀ i < (N + 2) ^ (n + 1), eval (point2 N κ (ρ ∘ e) i) P = 0
def HeightBoundsForLinearRelations : Prop := segmentOutputBounded → Core fun L _ => Nonempty (L →+* ℂ)
def coreWithoutComplexEmbedding : Prop := (Core fun L _ => Nonempty (L →+* ℂ)) → Core fun _ _ => True
def uniformFromCore : Prop := existsAdmissibleSetup → (Core fun _ _ => True) → Uniform3
def smoothHypersurfaceDominates : Prop := ForAllAlgClosedCharZero fun k _ => ∀ N σ δ (F : MvPolynomial (Fin N) k), 3 ≤ N → N ≤ σ → N < δ → F.IsHomogeneous δ → (∀ x, (∀ i, eval x (pderiv i F) = 0) → x = 0) → Dominates2 σ {x | eval x F = 0}
def HolomorphicCoordinateHeightComparison : Prop := HasComputableWitness fun σ B => ForAllAlgClosedCharZero fun k _ => ∀ N ≤ σ, ∀ X : Set (Fin N → k), UniformBounds2.GeneralPosition2.CutOutInWeight2 σ X → ∃ 𝒵 : Set (Set _), 𝒵.encard ≤ B ∧ ⋃₀ 𝒵 = X ∧ ∀ Z ∈ 𝒵, Coordinates4.Irred2 X Z ∧ UniformBounds2.GeneralPosition2.CutOutInWeight2 B Z
def PeriodRepresentationOfChartBounds : Prop := HolomorphicCoordinateHeightComparison → Uniform3 → PeriodRepresentation ∧ Count2
theorem reduction_main (chartData2 : existsAdmissibleSetup) (qc : segmentOutputExists) (qs : boundedFromExistence) (snd : HeightBoundsForLinearRelations) (point_count_of_dimension_ultraproduct : coreWithoutComplexEmbedding) (top : uniformFromCore) (hBoundE2 : smoothHypersurfaceDominates) (cmp : HolomorphicCoordinateHeightComparison) (cast_val_of_dvd : PeriodRepresentationOfChartBounds) : Quantitative2 :=
  have u := top chartData2 (point_count_of_dimension_ultraproduct (snd (qs qc)))
  ⟨u, u.imp fun _ h => ⟨h.1, fun k _ _ _ σ N l t a K b X c F δ n d o s e => h.2 k σ N l t a K b X c (e ▸ hBoundE2 k N σ δ F n l d o s)⟩, cast_val_of_dvd cmp u⟩
end UniformPoints2
