/- Reading edition
Defines homogeneous evaluation spaces and twisted coordinates, then formulates determinant
estimates, torsion criteria and descent bounds for projective coordinates of small
generators.
-/

import P.Heights.C.CanonicalHeightModelsAndEffectiveBounds
set_option autoImplicit false

noncomputable section
namespace CanonicalHeights2
open Module Matrix
open Fintype (card)
section cmFieldPropertiesProof
variable {ι κ T Z : Type}
def homogeneousEvaluationSpan (e : ℕ) (y : Z → ι → Q) : Submodule Q (Z → Q) := .span Q (Set.range fun w z => tensorPower e (y z) w)
def spanRank2 (e : ℕ) (y : Z → ι → Q) (S : Set Z) : ℕ := finrank Q (homogeneousEvaluationSpan e fun z : S => y z)
def hGram (x : T → ι → Q) (s : Q ≃+* Q) (p : T × T) : ι × ι → Q := toTensor2 (x p.1) (s ∘ x p.2)
def orthogonalityDefect {r : ℕ} (v : AlgebraicAbsoluteValue) (A : Matrix (Fin r) (Fin r) Q) : ℝ := ∑ i, Real.log (localSupNorm v (A i)) - Real.log (v A.det)
def Ab (p : ℕ) (v : AlgebraicAbsoluteValue) : Prop := p.Prime ∧ IsNonarchimedean v ∧ v p = (p : ℝ)⁻¹
def thetaChar (k : GroundField) (s : Q ≃+* Q) (Ω : ℝ) : Prop := ∃ P : Finset ℕ, Ω ≤ ∑ p ∈ P, Real.log p ∧ ∀ p ∈ P, ∃ (v : AlgebraicAbsoluteValue) (s' : Q ≃+* Q), Ab p v ∧
  (∀ z, v z ≤ 1 → v (s' z - z) < 1) ∧ ∀ z ∈ k, s' z = s z
variable [Fintype ι] [Fintype κ]
def degreeClosure (e : ℕ) (y : Z → ι → Q) (S : Set Z) : Set Z := {b | ∀ p : HomogeneousFormCoeffs e ι, (∀ a ∈ S, p ⬝ᵥ tensorPower e (y a) = 0) → p ⬝ᵥ tensorPower e (y b) = 0}
variable [AddCommGroup T]
omit [Fintype ι] in
def row (y : T → ι → Q) (n a b : ℕ) (z : T) := toTensor2 (tensorPower a (y (n • z))) (tensorPower b (y z))
omit [Fintype ι] in
def HasRowSpanning (y : T → ι → Q) (C : ℕ) : Prop := ∀ ν a b, C * 4 ^ ν ≤ b → ∃ c : T → Q, (∀ z, c z ≠ 0) ∧
  Submodule.span Q (Set.range fun J z => c z * row y (2 ^ ν) a b z J) = homogeneousEvaluationSpan (a * 4 ^ ν + b) y
def degree4 (S : Set T) (b : T) : Set (T × T) := (fun a => (a, a + b)) '' S
def TrivialTwistedTorsionFiber (x : T → ι → Q) (s : Q ≃+* Q) (Γ : Set T) : Prop := ∀ b, (0, b) ∈ valClosure (hGram x s) (degree4 Γ 0) → IsOfFinAddOrder b → b = 0
omit [AddCommGroup T] in
def ProjectivelyLinearOnSubgroup (x : T → ι → Q) (s : Q ≃+* Q) (Γ : Set T) : Prop := ∃ M : Matrix ι ι Q, ∀ a ∈ Γ, NonzeroScalarProportional (s ∘ x a) (M *ᵥ x a)
def ClosedSubgroupAndTorsionBounds (x : T → ι → Q) (R : ℕ) : Prop := (∀ K : AddSubgroup T, valClosure x K ⊆ K → (∀ b ∈ K, 2 • b = 0 → b = 0) → (K : Set T).Finite) ∧
  ∀ l : ℕ, 0 < l → {b : T | l • b = 0}.encard ≤ (l ^ R : ℕ)
def IsHeightControlled (k : GroundField) (x : T → ι → Q) (S : Set T) (t U : ℝ) : Prop :=
  0 ≤ t ∧ 1 ≤ U ∧ (∀ a ∈ S, Corresponds k (x a) ∧ canonicalHeight3 (ht ∘ x) a ≤ t) ∧ ∀ a, ht (x a) ≤ canonicalHeight3 (ht ∘ x) a + U
end cmFieldPropertiesProof

def DiagonalProductLogRatioBound : Prop := ∀ (v : AlgebraicAbsoluteValue) (r r' : ℕ) (A A' : Matrix (Fin r) (Fin r) Q) (S T : Matrix (Fin r) (Fin r') Q) (l l' : Fin r → Q) (α α' : ℝ),
  A.det ≠ 0 → A'.det ≠ 0 → Function.Injective T.mulVec → (∀ i, l i ≠ 0) → A * S = diagonal l * A * T → A' * S = diagonal l' * A' * T →
  0 < α → (∀ I : Finset (Fin r), I.card = r' → α ≤ ∏ i ∈ I, v (l i) ∧ ∏ i ∈ I, v (l' i) ≤ α') →
    Real.log α - Real.log α' ≤ orthogonalityDefect v A + orthogonalityDefect v A' + 2 * Real.log (wt v (r ^ (2 * r)))
def SectionDefectHeightBounds : Prop := ∀ (F : GroundField) (r D : ℕ) (A : Matrix (Fin r) (Fin r) Q), FiniteDimensional ℚ F → finrank ℚ F ≤ D → A.det ≠ 0 →
  (∀ i, Corresponds F (A i)) → (∀ (P : Finset ℕ) (v : ℕ → AlgebraicAbsoluteValue), (∀ p ∈ P, Ab p (v p)) → ∑ p ∈ P, orthogonalityDefect (v p) A ≤ D * (∑ i, ht (A i) + r * Real.log r)) ∧
    ∀ (φ : Q →+* ℂ) (v : AlgebraicAbsoluteValue), (∀ z, v z = ‖φ z‖) → orthogonalityDefect v A ≤ D * (∑ i, ht (A i) + r * Real.log r)
def CommonEvaluationBasisExists : Prop := ∀ (Z J : Type) [Fintype J] (f : J → Z → Q) (A B : Set Z),
  (∀ p : J → Q, (∀ z ∈ A, ∑ j, p j * f j z = 0) ↔ ∀ z ∈ B, ∑ j, p j * f j z = 0) → ∃ (r : ℕ) (j : Fin r → J) (z z' : Fin r → Z),
    r = finrank Q (Submodule.span Q (Set.range fun j (b : B) => f j b)) ∧ (∀ i, z i ∈ A ∧ z' i ∈ B) ∧
    (of fun i l => f (j l) (z i)).det ≠ 0 ∧ (of fun i l => f (j l) (z' i)).det ≠ 0 ∧
    ∀ g ∈ Submodule.span Q (Set.range f), ∃ c : Fin r → Q, ∀ w ∈ A ∪ B, g w = ∑ l, c l * f (j l) w
def HilbertFunctionGrowthBounds : Prop := ∀ (ι Z : Type) [Fintype ι] (y : Z → ι → Q) (S : Set Z) (k₀ m N J : ℕ), (∀ z, y z ≠ 0) → S.Nonempty →
  (∀ e, 0 < spanRank2 e y S ∧ spanRank2 e y S ≤ spanRank2 (e + 1) y S ∧ spanRank2 e y S ≤ (e + 1) ^ card ι) ∧
    (0 < N → (k₀ + J * N * m + 1) ^ card ι < 2 ^ J → ∃ i < J * N, N * spanRank2 (k₀ + i * m + m) y S ≤ (N + 1) * spanRank2 (k₀ + i * m) y S)
def PadicSeparationDefectBound : Prop := ∀ (ι Z : Type) [Fintype ι] (y : Z → ι → Q) (S : Set Z) (p : ℕ) (v : AlgebraicAbsoluteValue) (r k a t : ℕ) (g : Fin r → Z → Q)
  (z z' : Fin r → Z) (P P' : Z → Fin 2 → Q) (ϖ : Q) (I : Finset (Fin r)), Ab p v → (∀ w, y w ≠ 0) → (∀ i, z i ∈ S ∧ z' i ∈ S) →
  (of fun i l => g l (z i)).det ≠ 0 → (of fun i l => g l (z' i)).det ≠ 0 →
  (∀ f ∈ homogeneousEvaluationSpan (k + a * t) y, ∃ c : Fin r → Q, ∀ w ∈ S, f w = ∑ l, c l * g l w) → (∀ i j, (fun w => P w i * P' w j) ∈ homogeneousEvaluationSpan t y) →
  ϖ ≠ 0 → v ϖ < 1 → (∀ i, v (P (z' i) 0 * P' (z' i) 1 - P (z' i) 1 * P' (z' i) 0) ≤ v ϖ * (localSupNorm v (P (z' i)) * localSupNorm v (P' (z' i)))) →
  (∀ i ∈ I, P (z i) ≠ 0 ∧ P' (z i) ≠ 0 ∧ ¬ ProjectivelyCongruent v (P (z i)) (P' (z i))) →
    a * ((I.card : ℝ) + spanRank2 k y S - r) * -Real.log (v ϖ) ≤ orthogonalityDefect v (of fun i l => g l (z i)) + orthogonalityDefect v (of fun i l => g l (z' i))
def DiscreteValueAndLogHeightBounds : Prop := ∀ (k : GroundField) (D : ℕ), FiniteDimensional ℚ k → finrank ℚ k ≤ D → (∀ p v, Ab p v →
  (∀ z ∈ k, v z < 1 → v z ^ D ≤ (p : ℝ)⁻¹) ∧ ∃ π ∈ k, π ≠ 0 ∧ v π < 1 ∧ ∀ z ∈ k, z ≠ 0 → ∃ n : ℤ, v z = v π ^ n) ∧
    ∀ z ∈ k, z ≠ 0 → ∀ (P : Finset ℕ) (v : ℕ → AlgebraicAbsoluteValue), (∀ p ∈ P, Ab p (v p)) → ∑ p ∈ P, |Real.log (v p z)| ≤ 2 * D * ht ![1, z]
def FixedSubfieldDiscriminantBound : Prop := ∀ (k : GroundField) (Ω : ℝ), FiniteDimensional ℚ k → 0 ≤ Ω → ∃ (k₁ : GroundField) (_ : NumberField k₁), k₁ ≤ k ∧
  (∀ z ∈ k, (∀ s, thetaChar k s Ω → s z = z) → z ∈ k₁) ∧ Real.log |(NumberField.discr k₁ : ℝ)| ≤ 2 * finrank ℚ k ^ 3 * Ω
def FiniteDegreeClosureCardBound : Prop := ∀ (ι Z : Type) [Fintype ι] (x : Z → ι → Q) (β e : ℕ) (K : Set Z), (∀ a, x a ≠ 0) → (∀ a b, NonzeroScalarProportional (x a) (x b) → a = b) →
  CutOutByHomogeneousRelations β x → degreeClosure e x K ⊆ K → K.Finite → K.encard ≤ ((e + β + 2) ^ (2 ^ card ι) : ℕ)
def TwistedTensorAdditionAndSpans : Prop := ∀ (ι T : Type) [Fintype ι] [AddCommGroup T] (x : T → ι → Q) L s, ProjectiveAdditionLaw x L →
  (∃ L', ProjectiveAdditionLaw (hGram x s) L') ∧ ∀ C, HasRowSpanning x C → HasRowSpanning (hGram x s) C
def SubgroupClosureProperty : Prop := ∀ (ι T : Type) [Fintype ι] [AddCommGroup T] (y : T → ι → Q) L (Γ : AddSubgroup T) e, ProjectiveAdditionLaw y L →
  ∃ H : AddSubgroup T, Γ ≤ H ∧ degreeClosure (4 * e) y H ⊆ H ∧ ∀ g ∈ H, ∀ n ≤ e, degreeClosure n y ((· + g) '' Γ) = degreeClosure n y Γ
def PrimeTorsionTranslationCoordinates : Prop := ∀ (ι T : Type) [Fintype ι] [AddCommGroup T] (x : T → ι → Q) L (k : GroundField) (l : ℕ) (b : T) (zeta9 : Q), ProjectiveAdditionLaw x L →
  (∀ a a', NonzeroScalarProportional (x a) (x a') → a = a') → l.Prime → b ≠ 0 → l • b = 0 → IsPrimitiveRoot zeta9 l → zeta9 ∈ k → (∀ i, Support2 k (L i)) → Corresponds k (x b) →
    ∃ (n : ℕ) (P : Fin n → Matrix (Fin 2) (Fin (2 * l) → ι) Q), n ≤ (l * card ι + 1) ^ 3 ∧ (∀ j i, Support2 k (P j i)) ∧ ∀ a, ∃ (j : Fin n) (c ζ : Q),
      c ≠ 0 ∧ IsPrimitiveRoot ζ l ∧ NonzeroScalarProportional (P j *ᵥ tensorPower _ (x a)) ![1, c] ∧ NonzeroScalarProportional (P j *ᵥ tensorPower _ (x (a + b))) ![1, ζ * c] ∧
      ∀ U : ℝ, (∀ m : ℕ, ht (x (a + m • b)) ≤ U) → ht ![1, c] ≤ l * (U + (l * card ι + 1) ^ 2)

def DoublingEvaluationSpanFormula : Prop := ForAllProjectiveHeightData fun _ R _ x _ => HasRowSpanning x (slotDegree 2 R)
def GaloisActionOnDomainPoints : Prop := ForAllProjectiveHeightData fun {_ T _} _ _ _ k _ _ x _ => ∀ γ : Q ≃+* Q, (∀ z ∈ k, γ z = z) → ∃ ρ : T ≃+ T, ∀ a, NonzeroScalarProportional (x (ρ a)) (γ ∘ x a)
def PrimeTorsionVanishingByClosure : Prop := ForAllProjectiveHeightData fun k R _ x _ => ∀ (k' : GroundField) s (l Z : ℕ) b (ζ : Q) S t U, k ≤ k' → FiniteDimensional ℚ k' → finrank ℚ k' + l ≤ Z →
  IsHeightControlled k' x S t U → Z ^ slotDegree 4 R * (t + 1) ≤ U → thetaChar k' s (U / Z) → l.Prime → l • b = 0 → IsPrimitiveRoot ζ l → ζ ∈ k' → Corresponds k' (x b) →
  (∀ n ≤ Z ^ slotDegree 3 R, degreeClosure n (hGram x s) (degree4 (AddSubgroup.closure S) b) = degreeClosure n (hGram x s) (degree4 (AddSubgroup.closure S) 0)) → b = 0
def TwistedTorsionFiberOfHeightBounds : Prop := ForAllProjectiveHeightData fun k R _ x _ => ∀ s (Z : ℕ) S t U, ClosedSubgroupAndTorsionBounds x R → finrank ℚ k + 1 ≤ Z → IsHeightControlled k x S t U → Z ^ slotDegree 6 R * (t + 1) ≤ U →
  thetaChar k s (U / Z) → TrivialTwistedTorsionFiber x s (AddSubgroup.closure S)
def BoundedCoordinateDescent : Prop := ForAllProjectiveHeightData fun {ι _ _} _ _ _ k R _ x _ => ∀ S t U, IsHeightControlled k x S t U → (∀ b, b ∈ valClosure x (AddSubgroup.closure S)) →
  ∃ g : (ι → Q) ≃ₗ[Q] ι → Q, (∀ y, ht (g y) ≤ ht y + slotDegree 1 R * (t + U)) ∧ (∃ C, ∀ y, ht y ≤ ht (g y) + C) ∧ ∀ k₁ : GroundField,
    (∀ z ∈ k, (∀ s, ProjectivelyLinearOnSubgroup x s (AddSubgroup.closure S) → s z = z) → z ∈ k₁) → ∀ a ∈ AddSubgroup.closure S, Corresponds k₁ (g (x a))
def QuarticDoublingAndModelBound : Prop := ForAllProjectiveHeightData fun {ι _ _} _ _ _ _ R β x ξ => ∀ (g : (ι → Q) ≃ₗ[Q] ι → Q) (k₁ : GroundField) Y (H : ℝ), (∀ b, b ∈ degreeClosure (2 * R) x Y) →
  (∀ a ∈ Y, ∀ m ∈ ({1, 2} : Set ℕ), Corresponds k₁ (g (x (m • a))) ∧ ht (g (x (m • a))) ≤ H) → HasBoundedDuplicationModel β ξ (slotDegree 2 R * (H + 1)) ∧
    ∃ F : Matrix ι (Fin 4 → ι) Q, (∀ i, Support2 k₁ (F i)) ∧ ∀ a, NonzeroScalarProportional (F *ᵥ tensorPower 4 (g (x a))) (g (x (2 • a)))
def GeneratingHeightLowerBound : Prop := ForAllProjectiveHeightData fun k R _ x _ => ∀ (Z : ℕ) S t U, IsHeightControlled k x S t U → finrank ℚ k + U ≤ Z → (∀ b, b ∈ valClosure x (AddSubgroup.closure S)) →
  1 ≤ Z ^ slotDegree 4 R * t
def CoordinateHeightImprovement : Prop := ForAllProjectiveHeightData fun {ι _ _} _ _ _ _ R _ x _ => ∀ (g : (ι → Q) ≃ₗ[Q] ι → Q) (k₁ : GroundField) [NumberField k₁] (F : Matrix ι (Fin 4 → ι) Q)
  (κ : ℕ) (ω : ℝ), R ≤ κ → (∀ i, Support2 k₁ (F i)) → (∀ a, NonzeroScalarProportional (F *ᵥ tensorPower 4 (g (x a))) (g (x (2 • a)))) →
  finrank ℚ k₁ + Real.log |(NumberField.discr k₁ : ℝ)| ≤ ω →
  (∀ b, b ∈ degreeClosure (ack 7 κ) x {a | Corresponds k₁ (g (x a)) ∧ (ack 7 κ : ℕ) * canonicalHeight3 (ht ∘ x) a ≤ ω}) →
  (∀ a, canonicalHeight3 (ht ∘ x) a ≤ ω → ht (g (x a)) ≤ κ * ((ack 7 κ : ℕ) * ω)) → ∃ g' : (ι → Q) ≃ₗ[Q] ι → Q,
    ∀ a, Corresponds k₁ (g (x a)) → canonicalHeight3 (ht ∘ x) a ≤ ω → ht (g' (x a)) ≤ (ack 7 κ : ℕ) * ω / κ
def ModelHeightBoundOfLinearDescent : Prop := ForAllProjectiveHeightData fun k R _ x ξ => ∀ (d : ℕ) S (t : ℝ), finrank ℚ k ≤ d → 0 ≤ t → ClosedSubgroupAndTorsionBounds x R →
  (∀ a ∈ S, Corresponds k (x a) ∧ canonicalHeight3 (ht ∘ x) a ≤ t) → (∀ b, b ∈ valClosure x (AddSubgroup.closure S)) →
  (∀ s, TrivialTwistedTorsionFiber x s (AddSubgroup.closure S) → ProjectivelyLinearOnSubgroup x s (AddSubgroup.closure S)) →
    1 ≤ (2 * d) ^ ack 8 R * t ∧ HasUniformTupleHeightBound ξ ((2 * d) ^ ack 8 R * t)

end CanonicalHeights2
