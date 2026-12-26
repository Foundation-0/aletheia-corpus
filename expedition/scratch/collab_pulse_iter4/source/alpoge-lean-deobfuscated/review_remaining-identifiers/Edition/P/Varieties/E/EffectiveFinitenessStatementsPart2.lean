/- Reading edition
Defines the intermediate propositions of an effective finiteness argument, covering
degree-limited primality, separating sections, bounded linear approaches, height-bounded
relations, integral models, and counts of automorphisms and number fields.
-/

import P.Varieties.E.EffectiveFinitenessStatements
import P.Varieties.R.ReductionAndImportedFoundations
import P.UniformPoints.G.GeneralPositionStatementBundles

noncomputable section

open MvPolynomial NumberField IsDedekindDomain Module SmoothHypersurfaces2 SmoothHypersurfaces2.Vojta ProjectiveVarieties2.E ProjectiveVarieties2.B IntermediateField
open Filter hiding map

namespace ProjectiveVarieties2.C

section Interpolation4
variable {N p : ℕ} {L J ι : Type} [Field L] [Fintype J] [Fintype ι]

def IsPrimeToDegree (k : ℕ) (G : J → Poly2 N L) : Prop := (∃ x, CoordinateFamily G x) ∧ ∀ a b : Poly2 N L, a.totalDegree ≤ k → b.totalDegree ≤ k →
  (∀ x, CoordinateFamily G x → eval x (a * b) = 0) → (∀ x, CoordinateFamily G x → eval x a = 0) ∨ ∀ x, CoordinateFamily G x → eval x b = 0

def crossMinorDifference (n m e : ℕ) (G : J → Poly2 N L) (h : Fin N × (Fin (N - (n + 1)) → J) → Poly2 N L)
    (u u' : Fin N × (Fin (N - (n + 1)) → J)) (κ : Fin (N - (n + 1)) → Fin N) : Poly2 N L :=
  X u'.1 ^ (e + m * (n + 1)) * h u * jacobianMinor G u'.2 κ ^ m -
      X u.1 ^ (e + m * (n + 1)) * h u' * jacobianMinor G u.2 κ ^ m

def HasSeparatingSections (n d m e : ℕ) (G : J → Poly2 N L) : Prop := ∃ h : Fin (n + 1) → Fin N × (Fin (N - (n + 1)) → J) → Poly2 N L,
  (∀ i u, (h i u).IsHomogeneous (e + m * ((N - (n + 1)) * (d - 1))) ∧
    ∀ u' κ x, CoordinateFamily G x → eval x (crossMinorDifference n m e G (h i) u u' κ) = 0) ∧ ∃ (x : Fin N → L) (u : _) (w : Fin n → Fin N → L),
    CoordinateFamily G x ∧ (∀ a j, ∑ i, eval x (pderiv i (G j)) * w a i = 0) ∧ ∀ c : Fin (n + 1) → L, ∑ i, c i * eval x (h i u) = 0 →
      (∀ a, ∑ i, c i * ∑ j, eval x (pderiv j (h i u)) * w a j = 0) → c = 0

def SupportedWithPowers (Z : Set L) (c e : ℕ) (G : J → Poly2 N L) : Prop := (∀ j, HasBoundedDegreeCoeffsIn Z e (G j)) ∧ ∀ l, HasBoundedIdealRepresentation Z e (withJacobianMinors c G) (X l ^ e)

def combinedRowEntries {q m : ℕ} (τ : Fin p → L) (π : (Fin m → Fin p) → L) (Ξ : Fin p × Fin q → L) (t : Fin p → Fin p → L) :
    Option (Fin p) × (Fin m → Fin p) ⊕ Fin p × Fin q → L :=
  Sum.elim (fun u => invOrOne (u.1.elim 1 τ * multilinearContract π (t ∘ u.2))) fun u => invOrOne (Ξ u)

def IsDiagonalRestrictionData (k : ℕ) {q c m : ℕ} (y : ι → L) (τ : Fin p → L) (π : (Fin m → Fin p) → L) (z : Fin q → L)
    (Ξ : Fin c → Fin p × Fin q → L) (t : Fin c → Fin p → Fin p → L) : Prop :=
  RestrictsWithDiagonal k (fun _ : Unit => (0 : L)) (fun h => combinedRowEntries τ π (Ξ h) (t h)) (fun _ _ => 0) ∧
    RestrictsWithDiagonal k y (fun h => Sum.elim (combinedRowEntries τ π (Ξ h) (t h)) fun u : Fin p × Fin q ⊕ Fin p × Fin q =>
      guardByZero ![Ξ h (u.elim id id)] (u.elim (fun u => z u.2) fun u => (z u.2)⁻¹))
      fun h => Sum.elim (fun _ => 0) fun u => (Ξ h (u.elim id id))⁻¹

def HasBoundedLinearApproach (E k : ℕ) (y : ι → L) (τ : Fin p → L) : Prop := ∃ q ≤ k, ∃ c ≤ k, ∃ m ≤ k, ∃ (z : Fin q → L)
  (v : Fin q → Fin p → L) (Ξ : Fin c → Fin p × Fin q → L) (t : Fin c → Fin p → Fin p → L) (π : (Fin m → Fin p) → L),
    Vojta.GridBoundary E τ ∧ π ≠ 0 ∧ (∀ I, HasBoundedRationalExpression k y (π I)) ∧ (∀ a, τ a ≠ 0 ∧ HasBoundedRationalExpression k y (τ a)) ∧
    (∀ l, z l ≠ 0 ∧ HasBoundedRationalExpression k y (z l) ∧ Vojta.HasBoundedImplicitDerivative k τ (z l) (v l)) ∧ (∀ h, (∀ u, HasBoundedRationalExpression k y (Ξ h u)) ∧ ∀ a b, HasBoundedRationalExpression k y (t h a b) ∧
      ∑ j, t h j a * ∑ l, Ξ h (j, l) * (v l b / z l) = if b = a then 1 else 0) ∧ IsDiagonalRestrictionData k y τ π z Ξ t

def HasBoundedProjection (n k : ℕ) (G : J → Poly2 N L) (y : ι → L) (τ : Fin p → L) : Prop := ∃ e ≤ k, ∃ (χ : Poly2 (n + 1) L)
  (a : Option (Fin (n + 1)) → Poly2 N L) (f : Fin N → Poly2 (n + 1) L), χ ≠ 0 ∧ HasBoundedDegreeCoeffsIn {s | Vojta.Val k τ s} k χ ∧
    (∀ o, (a o).IsHomogeneous e ∧ HasBoundedDegreeCoeffsIn {s | HasBoundedAlgebraicRelation k y s} k (a o)) ∧ (∀ i, HasBoundedDegreeCoeffsIn {s | HasBoundedAlgebraicRelation k y s} k (f i)) ∧
    (∀ x t, CoordinateFamily G x → eval x (a none) ≠ 0 → (∀ o, eval x (a (some o)) = eval x (a none) * t o) →
      eval t χ = 0 ∧ ∀ i j, x i * eval t (f j) = x j * eval t (f i)) ∧
    ∃ x t i, CoordinateFamily G x ∧ eval x (a none) ≠ 0 ∧ (∀ o, eval x (a (some o)) = eval x (a none) * t o) ∧ eval t (f i) ≠ 0

def HasBoundedHeightRelation (n c : ℕ) (B : ℝ) [NumberField L] (I : Ideal (Poly2 N L)) : Prop := ∃ (L' R : Type) (_ : Field L')
  (_ : NumberField L') (_ : Algebra L L') (_ : Field R) (_ : Algebra L' R) (x : Fin N → R) (t : Fin (n + 1) → R)
  (χ : Poly2 (n + 1) L), finrank ℚ L' ≤ c ∧ BirationalCase2.IsHomogeneousGenericPoint (I.map (map (algebraMap L L'))) x ∧
    adjoin L' (Set.range t) = ⊤ ∧ χ ≠ 0 ∧ aeval t (map (algebraMap L L') χ) = 0 ∧ χ.totalDegree ≤ c ∧
      ∀ α, Height.logHeight₁ (χ.coeff α) ≤ B

end Interpolation4

def FiltrationYieldsApproach (D : SystemData3) (k E : ℕ) : Prop := 0 < D.a ∧ D.n + 1 ≤ D.N → (∀ j, (D.G j).IsHomogeneous D.d) →
  (∀ e ≤ k, JacobianMinorLocalGeneration (D.N - (D.n + 1)) D.d e D.G) → IsPrimeToDegree k D.G → HasSeparatingSections D.n D.d D.a D.e D.G →
  SupportedWithPowers (rangeWithZero D.y) (D.N - (D.n + 1)) D.e D.G → ∃ p ≤ k, ∃ τ : Fin p → ℂ, HasBoundedLinearApproach E k D.y τ ∧ HasBoundedProjection D.n k D.G D.y τ

def ForAllGenericPoints (Q : ∀ (N n _d : ℕ) (k R J : Type) [Field k] [Field R] [Algebra k R] [Fintype J] (_ : J → Poly2 N k)
    (_ : Fin N → R) (_ : Fin n → Derivation k R R), Prop) : Prop := ∀ (N n d : ℕ) (k R J : Type) [Field k] [CharZero k]
  [IsAlgClosed k] [Field R] [Algebra k R] [Fintype J] (G : J → Poly2 N k) (x : Fin N → R) (y : Fin n → R) D,
    IsSmoothCanonical n d 0 0 G → IsGeneratingGenericPoint G x → UniformBounds2.TranscendenceBasisWithDualDerivations y D → Q N n d k R J G x D

def IsCompatibleMinorFrame {N n : ℕ} {k R J : Type} [Field k] [Field R] [Algebra k R] (d : ℕ) (G : J → Poly2 N k) (x : Fin N → R)
    (D : Fin n → Derivation k R R) (ρ : (Fin (N - (n + 1)) → J) → R) : Prop :=
  (∀ ι ι' κ, ρ ι * aeval x (jacobianMinor G ι' κ) = ρ ι' * aeval x (jacobianMinor G ι κ)) ∧ (∃ ι, ρ ι ≠ 0) ∧ ∀ (m : ℕ) (g : R),
    UniformBounds2.TaggedIndex D m (fun _ => 1) g ↔ ∀ (O : ValuationSubring R) l ι, Over k O → x l ≠ 0 → (∀ j, x j / x l ∈ O) →
      g * (ρ ι * x l ^ (n + 1) / x l ^ ((N - (n + 1)) * (d - 1))) ^ m ∈ O

def HasFrameWitness : Prop := ForAllGenericPoints fun _ _ d _ _ _ _ _ _ _ G x D => ∃ ρ, IsCompatibleMinorFrame d G x D ρ

def SectionsImplyGeneralType : Prop := ForAllGenericPoints fun _ n d k R _ _ _ _ _ G _ _ => ∀ m e, 0 < m → HasSeparatingSections n d m e G → GT.GeneralType2 k R

def ValuativeHomogeneousLift : Prop := ForAllGenericPoints fun N n d k R _ _ _ _ _ G x _ => importedIsModel n d 0 0 (hom_isSaturated (gen G)) → ∀ (e s : ℕ) (σ : R),
  (∀ l, X l ^ e ∈ gen (withJacobianMinors (N - (n + 1)) G)) → (∀ (O : ValuationSubring R) l, Over k O → (∀ j, x j / x l ∈ O) →
    σ / x l ^ s ∈ O) → ∀ l, ∃ h : Poly2 N k, h.IsHomogeneous (e + s) ∧ aeval x h = x l ^ e * σ

def GeneralTypeYieldsSections : Prop := HasComputableWitness fun σ m => 0 < m ∧ ForAllGenericPoints fun N n d k R _ _ _ _ _ G _ _ => n ≤ σ →
  importedIsModel n d 0 0 (hom_isSaturated (gen G)) → GT.GeneralType2 k R → ∀ e, (∀ l, X l ^ e ∈ gen (withJacobianMinors (N - (n + 1)) G)) → HasSeparatingSections n d m e G

def PrimeIffPrimeToDegree : Prop := ForAllClosedHomogeneous fun _ _ _ _ _ _ G => ∀ c, IsLocalCompleteIntersection c G → ((hom_isSaturated (gen G)).IsPrime ↔ ∀ k, IsPrimeToDegree k G)

def LogDerivativeDecomposition : Prop := ∀ (ι K : Type) [Fintype ι] [Field K] [CharZero K] (p m : ℕ) (y : ι → K) (τ : Fin p → K)
  (π : (Fin m → Fin p) → K), AlgebraicIndependent ℚ τ →
  (∀ O : ValuationSubring K, Over ℚ O → hasIntegralLogTensorExpansion ℚ O {z | (∀ i, y i ∈ O) → O.valuation z = 1} τ π) →
    ∃ (q c : ℕ) (z : Fin q → K) (Ξ : Fin c → Fin p × Fin q → K) (t : Fin c → Fin p → Fin p → K),
      (∀ l, z l ≠ 0 ∧ z l ∈ adjoin ℚ (Set.range τ)) ∧
      (∀ h (D : Derivation ℚ K K) a, D (τ a) = ∑ j, t h j a * ∑ l, Ξ h (j, l) * (D (z l) / z l)) ∧
      ∀ O : ValuationSubring K, Over ℚ O → ∃ h, (∀ i (I : Fin m → Fin p), one2 τ i * multilinearContract π (t h ∘ I) ∈ O) ∧
        ∀ u, Ξ h u ∈ O ∧ ((∀ i, y i ∈ O) → O.valuation (z u.2) = 1 ∨ O.valuation (Ξ h u) < 1)

def EventuallyBoundedApproach : Prop := ∀ (ι K : Type) [Fintype ι] [Field K] [CharZero K] (p m : ℕ) (y : ι → K) (τ : Fin p → K)
  (π : (Fin m → Fin p) → K), adjoin ℚ (Set.range y) = ⊤ → AlgebraicIndependent ℚ τ → π ≠ 0 →
  (∀ O : ValuationSubring K, Over ℚ O → hasIntegralLogTensorExpansion ℚ O {z | (∀ i, y i ∈ O) → O.valuation z = 1} τ π) →
    ∀ᶠ k in atTop, ∀ E, HasBoundedLinearApproach E k y τ

def ApproachBaseChangeIff : Prop := ∀ (ι K L : Type) [Fintype ι] [Field K] [Field L] (φ : K →+* L) (E k p : ℕ) (y : ι → K)
  (τ' : Fin p → L), HasBoundedLinearApproach E k (φ ∘ y) τ' ↔ ∃ τ, τ' = φ ∘ τ ∧ HasBoundedLinearApproach E k y τ

def NonarchimedeanProductBound : Prop := HasComputableWitness fun σ c => 0 < c ∧ ∀ (k T p q h m : ℕ) (K : Type) [Field K] [CharZero K] (y : Fin T → K)
  (τ : Fin p → K) (π : (Fin m → Fin p) → K) (z : Fin q → K) (Ξ : Fin h → Fin p × Fin q → K)
  (t : Fin h → Fin p → Fin p → K) (w : AbsoluteValue K ℝ) (v : Fin m → Fin p → K) (size2 : Fin m → Fin q → K)
  (o : Option (Fin p)) (Λ : ℝ), k + p + q + h + m ≤ σ → (∀ l, z l ≠ 0) → IsDiagonalRestrictionData k y τ π z Ξ t →
  (∀ s i a, v i a = ∑ j, t s j a * ∑ l, Ξ s (j, l) * size2 i l) → 1 ≤ Λ → (∀ i l, w (size2 i l) ≤ Λ) →
    ((∀ N : ℕ, 0 < N → 1 ≤ w N) → w (o.elim 1 τ * multilinearContract π v) ≤ c * Λ ^ m) ∧ (IsNonarchimedean w →
      w (c * (o.elim 1 τ * multilinearContract π v)) ≤ Λ ^ m ∧ (w c = 1 → (∀ i, w (y i) ≤ 1) → (∀ b, w b < 1 → w b * Λ ≤ 1) →
        (∀ i l, w (z l) = 1 → w (size2 i l) ≤ 1) → w (o.elim 1 τ * multilinearContract π v) ≤ 1))

def ApproachHeightBound : Prop := ∃ E : ℕ → ℕ, Computable E ∧ HasComputableWitness fun σ c => ∀ (k T p M : ℕ) (K : Type) [Field K] [NumberField K]
  (y : Fin T → K) (τ : Fin p → K), k + p + finrank ℚ K ≤ σ → 0 < M → HasBoundedLinearApproach (E σ) k y τ → (IsAdapted M fun O => ∀ i, y i ∈ O) →
    ∀ a, Height.logHeight₁ (τ a) ≤ c * (1 + Real.log M + Real.log |(discr K : ℝ)|)

def EventuallyBoundedProjection : Prop := ∀ (N n d p : ℕ) (ι K R J : Type) [Fintype ι] [Field K] [CharZero K] [Field R] [Fintype J]
  [Algebra (AlgebraicClosure K) R] (φ : AlgebraicClosure K →+* ℂ) (y : ι → K) (τ : Fin p → K)
  (G : J → Poly2 N (AlgebraicClosure K)) (x : Fin N → R), adjoin ℚ (Set.range y) = ⊤ → (∀ j, (G j).IsHomogeneous d) →
  IsGeneratingGenericPoint G x → Algebra.trdeg (AlgebraicClosure K) R = n → IsAlgebraicOverParams n R (algebraMap K (AlgebraicClosure K) ∘ τ) →
    ∀ᶠ k in atTop, HasBoundedProjection n k (quarterMin φ G) (φ ∘ algebraMap K _ ∘ y) (φ ∘ algebraMap K _ ∘ τ)

def ProjectionHeightModel : Prop := HasComputableWitness fun σ c => ∀ (N n d k T p : ℕ) (K J : Type) [Field K] [NumberField K] [Fintype J] (φ : K →+* ℂ)
  (G : J → Poly2 N K) (y : Fin T → K) (τ : Fin p → K) (B : ℝ), N + n + k + p + finrank ℚ K ≤ σ → 1 ≤ B → IsGeneralTypeSystem n d G →
  HasBoundedProjection n k (quarterMin φ G) (φ ∘ y) (φ ∘ τ) → (∀ a, Height.logHeight₁ (τ a) ≤ B) → HasBoundedHeightRelation n c (c * B) (hom_isSaturated (gen G))

def IntegralModelWitnesses : Prop := (∀ (N c e : ℕ) (K L J : Type) [Field K] [Field L] [Fintype J] (φ : K →+* L) (G : J → Poly2 N K),
    (∀ Z, SupportedWithPowers Z c e G → SupportedWithPowers (φ '' Z) c e (quarterMin φ G)) ∧ ∀ (O : ValuationSubring K) (Z : Set L), Z ⊆ φ '' O →
      SupportedWithPowers Z c e (quarterMin φ G) → hasIntegralModel c O G) ∧ HasComputableWitness fun σ e => ∀ (N c d q M : ℕ) (K : Type) [Field K] [NumberField K]
  (G : Fin q → Poly2 N K), N + c + d + q ≤ σ → 0 < M → (∀ j, (G j).IsHomogeneous d) → (IsAdapted M fun O => hasIntegralModel c O G) →
    ∃ e' ≤ e, ∃ y : Fin e → K, SupportedWithPowers (rangeWithZero y) c e' G ∧ IsAdapted M fun O => ∀ i, y i ∈ O

def IntegralModelHeightRelation : Prop := HasComputableWitness fun σ c => ∀ (N n d s M : ℕ) (K : Type) [Field K] [NumberField K] (G : Fin (s + 1) → Poly2 N K),
  N + d + s + finrank ℚ K ≤ σ → 0 < M → importedIsModel n d 0 0 (hom_isSaturated (gen G)) → IsGeneralTypeSystem n d G →
  (IsAdapted M fun O => hasIntegralModel (N - (n + 1)) O G) →
    HasBoundedHeightRelation n c (c * (1 + Real.log M + Real.log |(discr K : ℝ)|)) (hom_isSaturated (gen G))

def NormalizedIntegralGenerators : Prop := HasComputableWitness fun σ c => ∀ (N n d : ℕ) (K : Type) [Field K] [NumberField K]
  (S : Finset (HeightOneSpectrum (𝓞 K))) (I : Ideal (Poly2 N K)), N + d ≤ σ → BirationalCase2.IsAdmissibleVariety n d S I → ∃ D ≤ c,
    ∃ (g : GL (Fin N) K) (t : ℕ) (G : Fin (c + 1) → Poly2 N K), 0 < t ∧ (t : ℝ) ≤ rowSchedule c (finrank ℚ K) |(discr K : ℝ)| ∧
      hom_isSaturated (gen G) = move g I ∧ importedIsModel n D 0 0 (move g I) ∧ IsGeneralTypeSystem n D G ∧
        IsAdapted (t * ∏ w ∈ S, Ideal.absNorm w.asIdeal) fun O => hasIntegralModel (N - (n + 1)) O G

def ForBoundedNumberFields (Q : ∀ (_c _N _n _d : ℕ) (K : Type) [Field K] [NumberField K] (_ : Finset (HeightOneSpectrum (𝓞 K))), Prop) :
    Prop := HasComputableWitness fun σ c => ∀ (N n d : ℕ) (K : Type) [Field K] [NumberField K] S, N + d + finrank ℚ K ≤ σ → Q c N n d K S

def BoundedRelationWithSupport : Prop := ForBoundedNumberFields fun c N n d K _ _ S => ∀ I : Ideal (Poly2 N K), BirationalCase2.IsAdmissibleVariety n d S I →
  HasBoundedHeightRelation n c (c * SmoothHypersurfaces2.EffectiveCase2.logConductorSize S) I

def BirationalClassCount : Prop := ForBoundedNumberFields fun c N n d K _ _ S => ∃ T : Finset (Ideal (Poly2 N K)),
  (T.card : ℝ) ≤ Real.exp (c * SmoothHypersurfaces2.EffectiveCase2.logConductorSize S) ∧ ∀ I, BirationalCase2.IsAdmissibleVariety n d S I →
    ∃ J ∈ T, BirationalCase2.IsAdmissibleVariety n d S J ∧ BirationalCase2.Birational2 (AlgebraicClosure K) I J

def AutomorphismCountBound : Prop := ForBoundedNumberFields fun c N n d K _ _ S => ∀ (I : Ideal (Poly2 N K)) (R : Type) [Field R]
  [Algebra (AlgebraicClosure K) R] (x : Fin N → R), BirationalCase2.IsAdmissibleVariety n d S I →
  BirationalCase2.IsHomogeneousGenericPoint (I.map (map (algebraMap K (AlgebraicClosure K)))) x → ENat.card (R ≃ₐ[AlgebraicClosure K] R) ≤ c

def BoundedRamificationFieldCount : Prop := HasComputableWitness fun σ c => ∀ (K Ω : Type) [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω]
  (M : ℕ), finrank ℚ K ≤ σ → 0 < M → ∃ T : Finset (IntermediateField K Ω), (T.card : ℝ) ≤ (2 * M * |(discr K : ℝ)|) ^ c ∧
    ∀ L : IntermediateField K Ω, Module.rank K L ≤ σ → (∀ y ∈ L, IsFixedByInertiaOver {(M : K)⁻¹} y) → L ∈ T

def FamilyCountByFields : Prop := ∀ (K Ω R : Type) [Field K] [CharZero K] [Field Ω] [Field R] [Algebra K Ω] [IsAlgClosure K Ω]
  [Algebra Ω R] [Algebra K R] [IsScalarTower K Ω R] (T : Set K) (𝓕 : Set (IntermediateField K R)) (c : ℕ)
  (𝓛 : Finset (IntermediateField K Ω)), (∀ L : IntermediateField K Ω, Module.rank K L ≤ c → (∀ y ∈ L, IsFixedByInertiaOver T y) → L ∈ 𝓛) →
  ENat.card (R ≃ₐ[Ω] R) ≤ c → (∀ W ∈ 𝓕, UniformBounds2.FinitelyGeneratedExtension K W ∧ UniformBounds2.FinitenessOverClosure K W ∧ adjoin Ω (W : Set R) = ⊤) →
  (∀ W ∈ 𝓕, ∀ W' ∈ 𝓕, ∀ (O : ValuationSubring Ω) (σ : Ω ≃ₐ[K] Ω) (α β : R ≃+* R), (∀ t ∈ T, algebraMap K Ω t ∈ O) →
    ActsTriviallyOnResidueField O σ → (∀ c, α (algebraMap Ω R c) = algebraMap Ω R (σ c) ∧ β (algebraMap Ω R c) = algebraMap Ω R (σ c)) →
    (∀ w ∈ W, α w = w) → (∀ w ∈ W', β w = w) → α = β) → 𝓕.encard ≤ (𝓛.card * c ^ c : ℕ)

end ProjectiveVarieties2.C
