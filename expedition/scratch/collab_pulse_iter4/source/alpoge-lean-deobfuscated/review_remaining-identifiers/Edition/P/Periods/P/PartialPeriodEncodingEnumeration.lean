/- Reading edition
Defines a partial search for period polynomial encodings using bounded algebra
presentations and decidable certificate tests, and states its conditional soundness and
completeness.
-/

import P.Periods.U.UniformArithmeticBoundDefinitions
import P.Periods.C.CompanionAlgebraArithmeticTests
import P.Periods.F.FiniteThetaInterpolationRankCriterion
import P.Periods.E.EffectiveGoodReductionEnumeration

namespace PeriodLatticeRealization.PeriodEncodingEnumeration

open Finset Matrix Transcendence.K BoundedHeightSearch Witnesses

abbrev RawEncoding (n : ℕ) : Type := List (Fin n → ℚ) × List (List ((Fin n → ℚ) × List ℕ))

section
variable {s n g m j : ℕ} {f : Fin (s + 1) → ℤ} (k : ℕ) (ζ : CompanionAlgebra f) (y : LayeredIndex (Fin g) (certificateDenominator g k) → CompanionAlgebra f)

def certificateTableEntry {r t : ℕ} (l : LayeredIndex (Fin g) t) (b : LayeredIndex (Fin g) r) : CompanionAlgebra f :=
  twistedThetaSum ζ y (PiIExponential.up l) ((certificateDenominator g k / r) • PiIExponential.up b)

def CertificateConditions2 (Z : Finset (CompanionAlgebra f)) (κ : Fin n → CompanionAlgebra f) (δ : CompanionAlgebra f) (c : Finset (LayeredIndex (Fin g) k))
    (v : Fin m → LayeredIndex (Fin g) (16 * k * certificateDenominator g k) → CompanionAlgebra f) (o : Fin m → CompanionAlgebra f)
    (F : Fin j → (Fin (relationDegree2 g (16 * k)) → Fin m) → CompanionAlgebra f) : Prop :=
  let M := certificateDenominator g k
  let t := fun (b : LayeredIndex (Fin g) (16 * k)) (l : LayeredIndex (Fin g) (16 * k * M)) =>
    if ∀ a ∈ c, (k : ℤ) ∣ (PiIExponential.up b).1 ⬝ᵥ (PiIExponential.up a).2 - (PiIExponential.up b).2 ⬝ᵥ (PiIExponential.up a).1 then certificateTableEntry k ζ y l b else 0
  let z := fun {r : ℕ} (b : LayeredIndex (Fin g) r) => certificateTableEntry k ζ y (0 : LayeredIndex (Fin g) 1) b
  ((∃ a ∈ c, PiIExponential.up a = 0) ∧ IsAlgebraicThetaNull ζ y) ∧ (minorRank2 (Sum.elim v t) = minorRank2 v ∧ minorRank2 v = minorRank2 t) ∧
    ((∀ i l, ∑ μ, F i μ * ∏ a, v (μ a) l = 0) ∧ minorRank2 F +
      minorRank2 (fun l (μ : Fin (relationDegree2 g (16 * k)) → Fin m) => ∏ a, v (μ a) l) = m ^ relationDegree2 g (16 * k)) ∧
    (∀ l, PiIExponential.up l = 0 → ∀ i, v i l = o i) ∧
    (∀ a b : LayeredIndex (Fin g) 8, ImportedBelowScaled Z torsionPairIndex
      (fun b' : LayeredIndex (Fin g) 8 => if ModEqPair 2 (PiIExponential.up b') (PiIExponential.up b) then z b' else 0) (2 * δ) (z a)) ∧
    (∀ a b : LayeredIndex (Fin g) (16 * k), ModEqPair (16 * k / 9) (PiIExponential.up a) 0 → ModEqPair (16 * k / 9) (PiIExponential.up b) 0 →
      ImportedBelowScaled Z torsionPairIndex
        (fun b' : LayeredIndex (Fin g) (16 * k) => if ModEqPair (16 * k / 3) (PiIExponential.up b') (PiIExponential.up b) then z b' else 0) (3 * δ) (z a)) ∧
    ∀ l, ∀ a ∈ c, ∀ i i', (ModEqPair (4 * M * k) (PiIExponential.up l) ((4 * M) • PiIExponential.up a) → RatioInvariantOrScaledDivisibility Z κ (2 * δ) (v i l) (v i' l)) ∧
      (ModEqPair (16 * M / 3 * k) (PiIExponential.up l) ((16 * M / 3) • PiIExponential.up a) → RatioInvariantOrScaledDivisibility Z κ (3 * δ) (v i l) (v i' l))

instance (Z : Finset (CompanionAlgebra f)) (κ : Fin n → CompanionAlgebra f) (δ : CompanionAlgebra f) (c : Finset (LayeredIndex (Fin g) k))
    (v : Fin m → LayeredIndex (Fin g) (16 * k * certificateDenominator g k) → CompanionAlgebra f) (o : Fin m → CompanionAlgebra f)
    (F : Fin j → (Fin (relationDegree2 g (16 * k)) → Fin m) → CompanionAlgebra f) : Decidable (CertificateConditions2 k ζ y Z κ δ c v o F) := by
  unfold CertificateConditions2
  iterate 6 refine @instDecidableAnd _ _ inferInstance ?_
  infer_instance

end

variable {n : ℕ} (T : Fin n → Matrix (Fin n) (Fin n) ℤ)

def existsBoundedSplitPresentation (H B : ℕ) (P : ∀ {s} {f : Fin (s + 1) → ℤ}, (Fin n → CompanionAlgebra f) → Prop) : Prop :=
  ∃ s ∈ range B, ∃ f ∈ Fintype.piFinset fun _ : Fin (s + 1) => Icc (-B : ℤ) B,
    ∃ κ ∈ Fintype.piFinset fun _ => powerBasisCombinations f (boundedRationals2 B), IsAdmissible15 T H B κ ∧ P κ

instance (H B : ℕ) (P : ∀ {s} {f : Fin (s + 1) → ℤ}, (Fin n → CompanionAlgebra f) → Prop) [∀ s f κ, Decidable (@P s f κ)] :
    Decidable (existsBoundedSplitPresentation T H B P) := by
  unfold existsBoundedSplitPresentation
  infer_instance

def IsCertifiedEncoding (δ : Fin n → ℚ) (g k H B : ℕ) {m j : ℕ} (o : Fin m → Fin n → ℚ)
    (F : Fin j → (Fin (relationDegree2 g (16 * k)) → Fin m) → Fin n → ℚ) : Prop := existsBoundedSplitPresentation T H B fun {_ f} κ =>
  ∃ ζ ∈ powerBasisCombinations f (boundedRationals2 B), ∃ y ∈ Fintype.piFinset fun _ => powerBasisCombinations f (boundedRationals2 B), ∃ c,
    ∃ v ∈ Fintype.piFinset fun _ => Fintype.piFinset fun _ => powerBasisCombinations f (boundedRationals2 B),
      CertificateConditions2 k ζ y (commonZeros2 f B) κ (∑ i, δ i • κ i) c v (fun a => ∑ i, o a i • κ i) fun a μ => ∑ i, F a μ i • κ i

instance (δ : Fin n → ℚ) (g k H B : ℕ) {m j : ℕ} (o : Fin m → Fin n → ℚ)
    (F : Fin j → (Fin (relationDegree2 g (16 * k)) → Fin m) → Fin n → ℚ) : Decidable (IsCertifiedEncoding T δ g k H B o F) := by
  unfold IsCertifiedEncoding
  infer_instance

def encodeOriginAndForms {d m j : ℕ} (o : Fin m → Fin n → ℚ) (F : Fin j → (Fin d → Fin m) → Fin n → ℚ) : RawEncoding n :=
  (List.ofFn o, List.ofFn fun a => List.ofFn fun c =>
    (F a (finFunctionFinEquiv.symm c), List.ofFn fun i => (finFunctionFinEquiv.symm c i : ℕ)))

def boundedEncodings (δ : Fin n → ℚ) (b k H B : ℕ) : Finset (RawEncoding n) :=
  (range (b + 1) ×ˢ range (H + 1) ×ˢ range (H + 1)).biUnion fun p =>
    {x ∈ (Fintype.piFinset fun _ : Fin p.2.1 => box T ((H + 1) ^ (3 * n))) ×ˢ Fintype.piFinset fun _ : Fin p.2.2 =>
      Fintype.piFinset fun _ : Fin (relationDegree2 p.1 (16 * k)) → Fin p.2.1 => box T ((H + 1) ^ (3 * n)) |
        IsCertifiedEncoding T δ p.1 k H B x.1 x.2}.image fun x => encodeOriginAndForms x.1 x.2

def searchPeriodEncodings (δ : Fin n → ℚ) (b k H : ℕ) : Part (Finset (RawEncoding n)) :=
  (Nat.rfind fun B => Part.some (decide (existsBoundedSplitPresentation T H B fun _ => True))).map (boundedEncodings T δ b k H)

def arithmeticModulusBound (δ : Fin n → ℚ) (b : ℕ) : ℕ :=
  n.factorial * (n * (∑ i, ∑ j, ∑ k, (T i j k).natAbs) ^ 2) ^ n + (leftMulMatrixOfCoords T δ).det.num.natAbs + (b + n) + 3

def partialEncodingsOfHeightBound (E : ℕ) (δ : Fin n → ℚ) (b : ℕ) : Part (Finset (RawEncoding n)) :=
  let S := searchBound (b + n) (arithmeticModulusBound T δ b) E
  let k := (dimensionAdjustedFactorialBound (b + n) S).factorial
  searchPeriodEncodings T δ b k (presentationCoefficientBound (b + n) (arithmeticModulusBound T δ b) S + 2 * certificateDenominator b k ^ 2)

def partialPeriodEncodings (e : ℕ → ℕ) (C : ℕ → ℕ → ℕ) (δ : Fin n → ℚ) (b : ℕ) : Part (Finset (RawEncoding n)) :=
  partialEncodingsOfHeightBound T (uniformLevelHeightBound e C (b + n)) δ b

open AbelianVarietyGalois

noncomputable def basisCombination2 {K : ComplexSubfield} (β : Module.Basis (Fin n) ℚ K) (v : Fin n → ℚ) : AlgNumbers := (∑ i, v i • β i : K)

noncomputable def RawEncoding.realize2 {K : ComplexSubfield} (β : Module.Basis (Fin n) ℚ K) (x : RawEncoding n) : VarietyEncoding :=
  (x.1.map (basisCombination2 β), x.2.map (·.map (Prod.map (basisCombination2 β) id)))

def PartialPeriodEnumerationCorrect : Prop := ∀ e C, HeightFunctions.EliminationBound e C → ∀ (K : ComplexSubfield) [NumberField K] (n : ℕ)
  (β : Module.Basis (Fin n) ℚ K) (T : Fin n → Matrix (Fin n) (Fin n) ℤ), (∀ i j, β i * β j = ∑ k, T i k j • β k) →
    ∀ δ b, δ ≠ 0 → IsIntegral ℤ (basisCombination2 β δ) → ∃ out ∈ partialPeriodEncodings T e C δ b,
      (∀ x ∈ out, ∃ A : AbelianVariety3 K, GoodReductionAwayFrom b (basisCombination2 β δ) A ∧ QuotientRepresentation (x.realize2 β) A) ∧
        ∀ A : AbelianVariety3 K, GoodReductionAwayFrom b (basisCombination2 β δ) A → ∃ x ∈ out, QuotientRepresentation (x.realize2 β) A

end PeriodLatticeRealization.PeriodEncodingEnumeration
