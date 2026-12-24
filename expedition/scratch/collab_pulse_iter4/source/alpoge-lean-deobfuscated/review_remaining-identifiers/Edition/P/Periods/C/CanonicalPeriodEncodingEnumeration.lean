/- Reading edition
Defines a bounded search for period encodings, selects minimal representatives using
finite compatibility tests, and states soundness, completeness, and uniqueness up to
isomorphism.
-/

import P.Periods.E.ExplicitPeriodEnumerationCorrectness
import P.Periods.C.ComputableEquivariantFormComparison

namespace PeriodLatticeRealization.PeriodEncodingEnumeration

open Finset Transcendence.K BoundedHeightSearch Witnesses

section
variable {s n g k m m' : ℕ} {f : Fin (s + 1) → ℤ}

instance : DecidableEq (CertificatePoint g k) := inferInstance

instance : Fintype (CertificatePoint g k) := inferInstance

instance : DecidableEq (RawEncoding n) := inferInstance

def RelationWitness (q d : ℕ) (o : Fin m → CompanionAlgebra f) (v : Fin m → CertificatePoint g k → CompanionAlgebra f)
    (v' : Fin m' → CertificatePoint g k → CompanionAlgebra f) (S : Finset (CertificatePoint g k × CertificatePoint g k)) : Prop :=
  let weightFn := fun (x : S × Fin m' × Fin m') (u : Fin m' × (Fin d → Fin m)) => (∏ t, v (u.2 t) x.1.1.1) *
    ((if u.1 = x.2.1 then v' x.2.2 x.1.1.2 else 0) - if u.1 = x.2.2 then v' x.2.1 x.1.1.2 else 0)
  (∀ l, ModEqPair q (PiIExponential.up l) 0 → ∃ l', (l, l') ∈ S) ∧
    ∃ i, minorRank2 (fun z : Option _ => z.elim (fun u => if u.1 = i then ∏ t, o (u.2 t) else 0) weightFn) ≠ minorRank2 weightFn

instance (q d : ℕ) (o : Fin m → CompanionAlgebra f) (v : Fin m → CertificatePoint g k → CompanionAlgebra f)
    (v' : Fin m' → CertificatePoint g k → CompanionAlgebra f) (S : Finset (CertificatePoint g k × CertificatePoint g k)) :
    Decidable (RelationWitness q d o v v' S) := @instDecidableAnd _ _ inferInstance inferInstance

def AffineCompatible (r : CompanionAlgebra f) (v : Fin m → CertificatePoint g k → CompanionAlgebra f) (l l' : CertificatePoint g k) : Prop :=
  ∀ i j, quadratic_packing_normal_form r (v i l) * v j l' = quadratic_packing_normal_form r (v j l) * v i l'

instance (r : CompanionAlgebra f) (v : Fin m → CertificatePoint g k → CompanionAlgebra f) (l l' : CertificatePoint g k) :
    Decidable (AffineCompatible r v l l') := by
  unfold AffineCompatible
  infer_instance

variable (f g k n) in
abbrev CertificateData2 : Type := Σ m, ((Fin m → CompanionAlgebra f) × (Fin m → CertificatePoint g k → CompanionAlgebra f)) × RawEncoding n

instance : DecidableEq (CertificateData2 n g k f) := @Sigma.instDecidableEqSigma _ _ _ fun _ => inferInstance

variable (Z : Finset (CompanionAlgebra f)) (κ : Fin n → CompanionAlgebra f) (q d : ℕ)

def EncodingsCorrespond (x y : CertificateData2 n g k f) : Prop := ∃ S : Finset (CertificatePoint g k × CertificatePoint g k),
  (∃ p ∈ S, PiIExponential.up p.1 = 0 ∧ PiIExponential.up p.2 = 0) ∧
    (∀ p ∈ S, ∃ p' ∈ S, ModEqPair (16 * k * certificateDenominator g k) (PiIExponential.up p'.1) (2 • PiIExponential.up p.1) ∧
      ModEqPair (16 * k * certificateDenominator g k) (PiIExponential.up p'.2) (2 • PiIExponential.up p.2)) ∧
    (∀ r ∈ Z, (∀ i, quadratic_packing_normal_form r (κ i) = κ i) →
      ∀ p ∈ S, ∃ p' ∈ S, AffineCompatible r x.2.1.2 p.1 p'.1 ∧ AffineCompatible r y.2.1.2 p.2 p'.2) ∧
    RelationWitness q d x.2.1.1 x.2.1.2 y.2.1.2 S ∧ RelationWitness q d y.2.1.1 y.2.1.2 x.2.1.2 (S.image Prod.swap)

instance (x y : CertificateData2 n g k f) : Decidable (EncodingsCorrespond Z κ q d x y) := @Fintype.decidableExistsFintype _ _
  (fun _ => @instDecidableAnd _ _ inferInstance (@instDecidableAnd _ _ inferInstance inferInstance)) _

def RawEncoding.basisCombination2 (x : RawEncoding n) : ℕ :=
  Encodable.encode (x.1.map List.ofFn, x.2.map (·.map (Prod.map List.ofFn id)))

def minimalRelatedEncodings (L : Finset (CertificateData2 n g k f)) : Finset (RawEncoding n) :=
  {x ∈ L | ∀ y ∈ L, EncodingsCorrespond Z κ q d x y → x.2.2.basisCombination2 ≤ y.2.2.basisCombination2}.image (·.2.2)

variable (T : Fin n → Matrix (Fin n) (Fin n) ℤ) (δ : Fin n → ℚ)

def HasBoundedCertificate (B : ℕ) (ζ : CompanionAlgebra f) (o : Fin m → Fin n → ℚ)
    (F : Fin m' → (Fin (relationDegree2 g (16 * k)) → Fin m) → Fin n → ℚ) (v : Fin m → CertificatePoint g k → CompanionAlgebra f) : Prop :=
  ∃ c : Finset _, (∀ a, ModEqPair q (PiIExponential.up a) 0 → a ∈ c) ∧ ∃ y ∈ Fintype.piFinset fun _ => powerBasisCombinations f (boundedRationals2 B),
    CertificateConditions2 k ζ y (commonZeros2 f B) κ (∑ i, δ i • κ i) c v (fun a => ∑ i, o a i • κ i) fun a μ => ∑ i, F a μ i • κ i

instance (B : ℕ) (ζ : CompanionAlgebra f) (o : Fin m → Fin n → ℚ)
    (F : Fin m' → (Fin (relationDegree2 g (16 * k)) → Fin m) → Fin n → ℚ) (v : Fin m → CertificatePoint g k → CompanionAlgebra f) :
    Decidable (HasBoundedCertificate κ q δ B ζ o F v) :=
  @Fintype.decidableExistsFintype _ _ (fun _ => @instDecidableAnd _ _ inferInstance inferInstance) _

variable (g k) in
def certificateCandidates (H B : ℕ) (ζ : CompanionAlgebra f) : Finset (CertificateData2 n g k f) := (range (H + 1) ×ˢ range (H + 1)).biUnion fun p =>
  {x ∈ ((Fintype.piFinset fun _ : Fin p.1 => box T ((H + 1) ^ (3 * n))) ×ˢ Fintype.piFinset fun _ : Fin p.2 =>
    Fintype.piFinset fun _ : Fin (relationDegree2 g (16 * k)) → Fin p.1 => box T ((H + 1) ^ (3 * n))) ×ˢ
      Fintype.piFinset fun _ : Fin p.1 => Fintype.piFinset fun _ : CertificatePoint g k => powerBasisCombinations f (boundedRationals2 B) |
    HasBoundedCertificate κ q δ B ζ x.1.1 x.1.2 x.2}.image fun x => ⟨p.1, (fun a => ∑ i, x.1.1 a i • κ i, x.2), encodeOriginAndForms x.1.1 x.1.2⟩

end

variable {n : ℕ} (T : Fin n → Matrix (Fin n) (Fin n) ℤ) (δ : Fin n → ℚ)

def candidateEncodingFamilies (g k q d H B : ℕ) : Finset (Finset (RawEncoding n)) := (range B).biUnion fun s =>
  (Fintype.piFinset fun _ : Fin (s + 1) => Icc (-B : ℤ) B).biUnion fun f =>
    {x ∈ (Fintype.piFinset fun _ : Fin n => powerBasisCombinations f (boundedRationals2 B)) ×ˢ powerBasisCombinations f (boundedRationals2 B) | IsAdmissible15 T H B x.1 ∧
      x.2 ^ (2 * certificateDenominator g k ^ 2) = 1 ∧ ∀ j ∈ Ioo 0 (2 * certificateDenominator g k ^ 2), x.2 ^ j ≠ 1}.image fun x =>
        minimalRelatedEncodings (commonZeros2 f B) x.1 q d (certificateCandidates g k x.1 q T δ H B x.2)

def minimalCodeUnion (S : Finset (Finset (RawEncoding n))) : Finset (RawEncoding n) :=
  {o ∈ S | ∀ o' ∈ S, ∑ x ∈ o, 2 ^ x.basisCombination2 ≤ ∑ x ∈ o', 2 ^ x.basisCombination2}.biUnion id

def periodEnumerationHeightBound (b n S k : ℕ) : ℕ :=
  let B := Witnesses.enumerationBound2 b n S (presentationTorsionLevel b k)
  let D := degreeHeightBound2 b n k B + n * B * (2 * presentationTorsionLevel b k ^ 2) + B
  let H := 3 ^ (D * D)
  (H * H) ^ H * 2 ^ H * H ^ H + H + (k + D + D)

def enumerateEncodingsWithBound (E b : ℕ) : Finset (RawEncoding n) :=
  let S := searchBound (b + n) (arithmeticModulusBound T δ b) E
  let q := (dimensionAdjustedFactorialBound (b + n) S).factorial
  let d := 4 ^ adjustedEquivariantComparisonBound (b + n) S (q * q)
  (range (b + 1)).biUnion fun g =>
    let k := q * q * (densityDegreeBound g q d).factorial
    let H := periodEnumerationHeightBound (b + n) (arithmeticModulusBound T δ b) S k + 2 * certificateDenominator g k ^ 2
    minimalCodeUnion (candidateEncodingFamilies T δ g k q d H (fieldSearchBound T H))

def enumeratePeriodEncodings (e : ℕ → ℕ) (C : ℕ → ℕ → ℕ) (b : ℕ) : Finset (RawEncoding n) :=
  enumerateEncodingsWithBound T δ (uniformLevelHeightBound e C (b + n)) b

open AbelianVarietyGalois

def PeriodEnumerationCorrectness : Prop := ∀ e C, HeightFunctions.EliminationBound e C → ∀ (K : ComplexSubfield) [NumberField K] (n : ℕ)
  (β : Module.Basis (Fin n) ℚ K) (T : Fin n → Matrix (Fin n) (Fin n) ℤ), (∀ i j, β i * β j = ∑ k, T i k j • β k) →
    ∀ δ b, δ ≠ 0 → IsIntegral ℤ (basisCombination2 β δ) →
      (∀ x ∈ enumeratePeriodEncodings T δ e C b, ∃ A : AbelianVariety3 K, GoodReductionAwayFrom b (basisCombination2 β δ) A ∧ QuotientRepresentation (x.realize2 β) A) ∧
        (∀ A : AbelianVariety3 K, GoodReductionAwayFrom b (basisCombination2 β δ) A → ∃ x ∈ enumeratePeriodEncodings T δ e C b, QuotientRepresentation (x.realize2 β) A) ∧
          ∀ x ∈ enumeratePeriodEncodings T δ e C b, ∀ y ∈ enumeratePeriodEncodings T δ e C b, ∀ A B : AbelianVariety3 K,
            QuotientRepresentation (x.realize2 β) A → QuotientRepresentation (y.realize2 β) B → Isomorphic2 A B → x = y

end PeriodLatticeRealization.PeriodEncodingEnumeration
