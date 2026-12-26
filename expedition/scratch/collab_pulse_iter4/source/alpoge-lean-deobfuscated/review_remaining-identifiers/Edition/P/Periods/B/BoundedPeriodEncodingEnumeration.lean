/- Reading edition
Defines a finite enumeration of period encodings using bounded algebra searches,
bidirectional correspondence tests, and selection of representatives by numerical code.
-/

import P.Periods.E.ExplicitPeriodEncodingSearch

section
open ArithBounds.CoordinateBoundParameters
namespace Reduction24

open Matrix NumberField MvPolynomial

abbrev TableIndex (g k : ℕ) : Type := BoundedCoordinatePair (Fin g) (16 * k * certificateDenominator g k)

def densityDegreeBound (g q d : ℕ) : ℕ := relationDegree2 g (16 * q) * d + 8 * d + d * d + 1

end Reduction24

end

section
open ArithBounds.EffectiveBounds ArithBounds.CoordinateBoundParameters
namespace Reduction24.PeriodEncodingEnumeration

open Finset Presentation3

section
variable {s n g k m m' : ℕ} {f : Fin (s + 1) → ℤ}

instance : DecidableEq (TableIndex g k) := inferInstance

instance : Fintype (TableIndex g k) := inferInstance

instance : DecidableEq (RawEncoding n) := inferInstance

def RelationWitness2 (q d : ℕ) (o : Fin m → CompanionAlgebra f) (v : Fin m → TableIndex g k → CompanionAlgebra f)
    (v' : Fin m' → TableIndex g k → CompanionAlgebra f) (S : Finset (TableIndex g k × TableIndex g k)) :
      Prop :=
  let entryMap := fun (x : S × Fin m' × Fin m') (u : Fin m' × (Fin d → Fin m)) =>
    (∏ t, v (u.2 t) x.1.1.1) *
    ((if u.1 = x.2.1 then v' x.2.2 x.1.1.2 else 0) - if u.1 = x.2.2 then v' x.2.1 x.1.1.2 else 0)
  (∀ l, ModEqPair q (integerRepresentatives l) 0 → ∃ l', (l, l') ∈ S) ∧
    ∃ i, minorRank2 (fun z : Option _ => z.elim (fun u => if u.1 = i then ∏ t,
      o (u.2 t) else 0) entryMap) ≠ minorRank2 entryMap

instance (q d : ℕ) (o : Fin m → CompanionAlgebra f) (v : Fin m → TableIndex g k → CompanionAlgebra f)
    (v' : Fin m' → TableIndex g k → CompanionAlgebra f) (S : Finset (TableIndex g k × TableIndex g k)) :
    Decidable (RelationWitness2 q d o v v' S) := @instDecidableAnd _ _ inferInstance inferInstance

def AffineCompatible (r : CompanionAlgebra f) (v : Fin m → TableIndex g k → CompanionAlgebra f) (l l' : TableIndex g k) :
    Prop :=
  ∀ i j, quadratic_packing_normal_form r (v i l) * v j l' = quadratic_packing_normal_form r (v j l) * v i l'

instance (r : CompanionAlgebra f) (v : Fin m → TableIndex g k → CompanionAlgebra f) (l l' : TableIndex g k) :
    Decidable (AffineCompatible r v l l') := by
  unfold AffineCompatible
  infer_instance

variable (f g k n) in
abbrev CertificateData2 : Type := Σ m, ((Fin m → CompanionAlgebra f) × (Fin m → TableIndex g k → CompanionAlgebra f)) × RawEncoding n

instance : DecidableEq (CertificateData2 n g k f) := @Sigma.instDecidableEqSigma _ _ _ fun _ => inferInstance

variable (Z : Finset (CompanionAlgebra f)) (κ : Fin n → CompanionAlgebra f) (q d : ℕ)

def EncodingsCorrespond2 (x y : CertificateData2 n g k f) : Prop := ∃ S : Finset (TableIndex g k × TableIndex g k),
  (∃ p ∈ S, integerRepresentatives p.1 = 0 ∧ integerRepresentatives p.2 = 0) ∧
    (∀ p ∈ S, ∃ p' ∈ S, ModEqPair (16 * k * certificateDenominator g k) (integerRepresentatives p'.1) (2 • integerRepresentatives p.1) ∧
      ModEqPair (16 * k * certificateDenominator g k) (integerRepresentatives p'.2) (2 • integerRepresentatives p.2)) ∧
    (∀ r ∈ Z, (∀ i, quadratic_packing_normal_form r (κ i) = κ i) →
      ∀ p ∈ S, ∃ p' ∈ S, AffineCompatible r x.2.1.2 p.1 p'.1 ∧ AffineCompatible r y.2.1.2 p.2 p'.2) ∧
    RelationWitness2 q d x.2.1.1 x.2.1.2 y.2.1.2 S ∧ RelationWitness2 q d y.2.1.1 y.2.1.2 x.2.1.2 (S.image Prod.swap)

instance (x y : CertificateData2 n g k f) : Decidable (EncodingsCorrespond2 Z κ q d x y) := @Fintype.decidableExistsFintype _ _
  (fun _ => @instDecidableAnd _ _ inferInstance (@instDecidableAnd _ _ inferInstance inferInstance))
    _

def RawEncoding.encodingCode (x : RawEncoding n) : ℕ :=
  Encodable.encode (x.1.map List.ofFn, x.2.map (·.map (Prod.map List.ofFn id)))

def minimalRelatedEncodings (L : Finset (CertificateData2 n g k f)) : Finset (RawEncoding n) :=
  {x ∈ L | ∀ y ∈ L, EncodingsCorrespond2 Z κ q d x y → x.2.2.encodingCode ≤ y.2.2.encodingCode}.image (·.2.2)

variable (T : Fin n → Matrix (Fin n) (Fin n) ℤ) (δ : Fin n → ℚ)

def HasBoundedPeriodWitness (B : ℕ) (ζ : CompanionAlgebra f) (o : Fin m → Fin n → ℚ)
    (F : Fin m' → (Fin (relationDegree2 g (16 * k)) → Fin m) → Fin n → ℚ) (v : Fin m →
      TableIndex g k → CompanionAlgebra f) : Prop :=
  ∃ c : Finset _, (∀ a, ModEqPair q (integerRepresentatives a) 0 → a ∈ c) ∧ ∃ y ∈ Fintype.piFinset fun _ =>
    powerBasisCombinations f (PeriodAndCoordinateBounds.boundedRationals3 B),
    CertificateRelations k ζ y (boundedRoots f B) κ (∑ i, δ i • κ i) c v (fun a => ∑ i, o a i • κ i) fun a μ => ∑ i,
      F a μ i • κ i

instance (B : ℕ) (ζ : CompanionAlgebra f) (o : Fin m → Fin n → ℚ)
    (F : Fin m' → (Fin (relationDegree2 g (16 * k)) → Fin m) → Fin n → ℚ) (v : Fin m →
      TableIndex g k → CompanionAlgebra f) :
    Decidable (HasBoundedPeriodWitness κ q δ B ζ o F v) :=
  @Fintype.decidableExistsFintype _ _ (fun _ => @instDecidableAnd _ _ inferInstance inferInstance) _

variable (g k) in
def certificateCandidates2 (H B : ℕ) (ζ : CompanionAlgebra f) : Finset (CertificateData2 n g k f) :=
  (range (H + 1) ×ˢ range (H + 1)).biUnion fun p =>
  {x ∈ ((Fintype.piFinset fun _ : Fin p.1 =>
    PeriodAndCoordinateBounds.boundedRationalCoordinates T ((H + 1) ^ (3 * n))) ×ˢ Fintype.piFinset fun _ : Fin p.2 =>
    Fintype.piFinset fun _ : Fin (relationDegree2 g (16 * k)) → Fin p.1 =>
      PeriodAndCoordinateBounds.boundedRationalCoordinates T ((H + 1) ^ (3 * n))) ×ˢ
      Fintype.piFinset fun _ : Fin p.1 => Fintype.piFinset fun _ : TableIndex g k =>
        powerBasisCombinations f (PeriodAndCoordinateBounds.boundedRationals3 B) |
    HasBoundedPeriodWitness κ q δ B ζ x.1.1 x.1.2 x.2}.image fun x => ⟨p.1, (fun a => ∑ i, x.1.1 a i • κ i, x.2),
      encodeOriginAndForms x.1.1 x.1.2⟩

end

variable {n : ℕ} (T : Fin n → Matrix (Fin n) (Fin n) ℤ) (δ : Fin n → ℚ)

def candidateEncodingSets (g k q d H B : ℕ) : Finset (Finset (RawEncoding n)) := (range B).biUnion fun s =>
  (Fintype.piFinset fun _ : Fin (s + 1) => Icc (-B : ℤ) B).biUnion fun f =>
    {x ∈ (Fintype.piFinset fun _ : Fin n => powerBasisCombinations f (PeriodAndCoordinateBounds.boundedRationals3 B)) ×ˢ powerBasisCombinations f
      (PeriodAndCoordinateBounds.boundedRationals3 B) | IsAdmissible16 T H B x.1 ∧
      x.2 ^ (2 * certificateDenominator g k ^ 2) = 1 ∧ ∀ j ∈ Ioo 0 (2 * certificateDenominator g k ^ 2),
        x.2 ^ j ≠ 1}.image fun x =>
        minimalRelatedEncodings (boundedRoots f B) x.1 q d (certificateCandidates2 g k x.1 q T δ H B x.2)

def minimalCodeUnion (S : Finset (Finset (RawEncoding n))) : Finset (RawEncoding n) :=
  {o ∈ S | ∀ o' ∈ S, ∑ x ∈ o, 2 ^ x.encodingCode ≤ ∑ x ∈ o', 2 ^ x.encodingCode}.biUnion id

def periodEnumerationHeightBound (b n S k : ℕ) : ℕ :=
  let B := Presentation3.presentationInputBound b n S (presentationTorsionLevel b k)
  let D := degreeHeightBound2 b n k B + n * B * (2 * presentationTorsionLevel b k ^ 2) + B
  let H := 3 ^ (D * D)
  (H * H) ^ H * 2 ^ H * H ^ H + H + (k + D + D)

def enumerateEncodingsWithBound (E b : ℕ) : Finset (RawEncoding n) :=
  let S := heightSupportEncodingBound (b + n) (discriminantBound3 T δ b) E
  let q := (dimensionAdjustedFactorialBound (b + n) S).factorial
  let d := 4 ^ adjustedEquivariantComparisonBound (b + n) S (q * q)
  (range (b + 1)).biUnion fun g =>
    let k := q * q * (densityDegreeBound g q d).factorial
    let H := periodEnumerationHeightBound (b + n) (discriminantBound3 T δ b) S k + 2 * certificateDenominator g k ^ 2
    minimalCodeUnion (candidateEncodingSets T δ g k q d H (fieldSearchBound2 T H))

def enumeratePeriodEncodings (e : ℕ → ℕ) (C : ℕ → ℕ → ℕ) (b : ℕ) : Finset (RawEncoding n) :=
  enumerateEncodingsWithBound T δ (uniformLevelHeightBound e C (b + n)) b

end Reduction24.PeriodEncodingEnumeration

end
