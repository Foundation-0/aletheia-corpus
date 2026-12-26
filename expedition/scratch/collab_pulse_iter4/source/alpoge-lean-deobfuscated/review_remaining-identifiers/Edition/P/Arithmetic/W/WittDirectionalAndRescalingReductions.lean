/- Reading edition
Defines coefficient bounds and reduction statements for translated Witt columns,
directional derivatives, truncated rescaling substitutions and inverse Witt coordinates
after clearing denominators.
-/

import P.Arithmetic.W.WittSubstitutionFiltrationLemmas

noncomputable section
namespace ArithmeticCore.FixedDegree2
open MvPolynomial AuxiliaryTheory.CoordinateModels.WittPolynomials ArithmeticCore.V ArithmeticCore.V.FourPointHypotheses
open ArithmeticCore.UniformSelection.WittPolynomialInputs (WittCoordinatePolynomial)
open ArithmeticCore.V.PeriodRepresentation (evalSpace WittWeightBound)
open Fintype (card)

section Defs
variable (p : ℕ) [Fact p.Prime] (m : ℕ)

def coefficientSubmodule2 {K S σ : Type} [Field K] [CommRing S] [Algebra K S] (𝔅 : Submodule K S) :
    Submodule K (MvPolynomial σ S) where
  carrier := {f | ∀ b, f.coeff b ∈ 𝔅}
  add_mem' ha hb b := by simpa using 𝔅.add_mem (ha b) (hb b)
  zero_mem' b := by simp
  smul_mem' a f hf b := by simpa using 𝔅.smul_mem a (hf b)

def universalWittMatrix (S ι κ : Type) [CommRing S] :
    Matrix ι κ (WittVector p (CoordPolynomial S fun _ : ι × κ => m + 1)) :=
  fun l k => wittVariables p (fun _ : ι × κ => m + 1) S (l, k)

def translatedColumnMatrix {R ι κ : Type} [CommRing R] [DecidableEq κ] (a : ι → ℕ) (k : κ)
    (ν : Matrix ι κ (WittVector p R)) : Matrix ι κ (WittVector p (CoordPolynomial R fun _ : ι => m + 1)) :=
  fun l k' => if k' = k then (a l : WittVector p _) + wittVariables p (fun _ : ι => m + 1) R l
    else WittVector.map C (ν l k')

end Defs

def UniversalColumnCoeffReduction : Prop := LinearSubstitutionCoeffFormula → ∀ (p : ℕ) [Fact p.Prime] (m Γ θ d : ℕ)
  (K S ι κ : Type) [Field K] [CharP K p] [CommRing S] [Algebra K S] [Fintype ι] [Fintype κ]
  [DecidableEq κ] (Q : WittCoordinatePolynomial K (m + 1) ι) (x : CoordinateFamily p ι S) (𝔅 : Submodule K S)
  (I : WittMultiIndex fun _ : κ => m + 1) (k : κ), 2 * m ≤ Γ → Q ∈ weightAtMost p _ K 1 d → ActiveKeysBounded p m Γ θ x Q 𝔅 →
  index p m Γ I < (θ + 1) * p ^ m →
    ∃ G : CoordPolynomial (CoordPolynomial S fun _ : ι × κ => m + 1) fun _ : ι => m + 1,
      (∀ ν : Matrix ι κ (WittVector p S), (segmentPoint p m x ν Q).coeff I =
        ev S _ (fun l => ν l k) (G.map (ev S _ fun q : ι × κ => ν q.1 q.2).toRingHom)) ∧
      (∀ a : ι → ℕ, ev (CoordPolynomial S fun _ : ι × κ => m + 1) _
          (fun l => (a l : WittVector p (CoordPolynomial (CoordPolynomial S fun _ : ι × κ => m + 1) fun _ : ι => m + 1)) +
            wittVariables p _ _ l) G =
        (segmentPoint p m (CoordinateFamily.map C (CoordinateFamily.map C x)) (translatedColumnMatrix p m a k
            (universalWittMatrix p m S ι κ)) Q).coeff
          I) ∧
      (∀ γ, G.coeff γ ∉ coefficientSubmodule2 𝔅 →
        2 * Finsupp.weight (fun v : CoordIndex fun _ : ι => m + 1 => v.1.2 * p ^ v.1.2) γ < p ^ m ∧
          Finsupp.weight (fun v : CoordIndex fun _ : ι => m + 1 => p ^ v.1.2) γ ≤ d * p ^ m) ∧
      ∀ γ b, (G.coeff γ).coeff b ≠ 0 → indexWeight p 1 γ + indexWeight p 1 b ≤ d

def DirectionalSlotDegreeBound : Prop := ∀ (p : ℕ) [Fact p.Prime] (m B T : ℕ) (K R ι κ : Type) [Field K]
  [CharP K p] [CommRing R] [Algebra K R] [Fintype ι] [Fintype κ] [DecidableEq κ]
  (Q : WittCoordinatePolynomial K (m + 1) ι) (x : CoordinateFamily p ι R) (ν : Matrix ι κ (WittVector p R)) (a : ι → ℕ) (k : κ)
  (I : WittMultiIndex fun _ : κ => m + 1), (∀ l, 1 ≤ a l ∧ a l ≤ B) → Preliminaries6 p m B T Q →
  (T + 1) * p ^ m ≤ slotDegree p I k →
    ∀ c ∈ ((segmentPoint p m (CoordinateFamily.map C x) (translatedColumnMatrix p m a k ν) Q).coeff I).support,
      p ^ m ≤ Finsupp.weight (fun v : CoordIndex fun _ : ι => m + 1 => p ^ v.1.2) c

def TranslatedWittVanishing : Prop := ShiftedGridVanishingCriterion → ∀ (p : ℕ) [Fact p.Prime] (m B d : ℕ) (K ι : Type) [Field K]
  [CharP K p] [Fintype ι] (f : CoordPolynomial K fun _ : ι => m + 1), B < p → 2 * card ι * d < B →
  (∀ b ∈ f.support,
    2 * Finsupp.weight (fun v : CoordIndex fun _ : ι => m + 1 => v.1.2 * p ^ v.1.2) b < p ^ m ∧
      Finsupp.weight (fun v : CoordIndex fun _ : ι => m + 1 => p ^ v.1.2) b ≤ d * p ^ m) →
  (∀ a : ι → ℕ, (∀ l, 1 ≤ a l ∧ a l ≤ B) →
    ∀ c ∈ (ev K _ (fun l => (a l : WittVector p (CoordPolynomial K fun _ : ι => m + 1)) + wittVariables p _ K l) f).support,
      p ^ m ≤ Finsupp.weight (fun v : CoordIndex fun _ : ι => m + 1 => p ^ v.1.2) c) →
  f = 0

def TranslatedWittSubmoduleReduction : Prop := TranslatedWittVanishing → ShiftedGridVanishingCriterion →
    ∀ (p : ℕ) [Fact p.Prime] (m B d : ℕ)
  (K A ι : Type) [Field K] [CharP K p] [CommRing A] [Algebra K A] [Fintype ι] (Z : Submodule K A)
  (G : CoordPolynomial A fun _ : ι => m + 1), B < p → 2 * card ι * d < B →
  (∀ γ, G.coeff γ ∉ Z →
    2 * Finsupp.weight (fun v : CoordIndex fun _ : ι => m + 1 => v.1.2 * p ^ v.1.2) γ < p ^ m ∧
      Finsupp.weight (fun v : CoordIndex fun _ : ι => m + 1 => p ^ v.1.2) γ ≤ d * p ^ m) →
  (∀ a : ι → ℕ, (∀ l, 1 ≤ a l ∧ a l ≤ B) → ∀ c,
    (ev A _ (fun l => (a l : WittVector p (CoordPolynomial A fun _ : ι => m + 1)) + wittVariables p _ A l) G).coeff c ∉ Z →
      p ^ m ≤ Finsupp.weight (fun v : CoordIndex fun _ : ι => m + 1 => p ^ v.1.2) c) →
  ∀ γ, G.coeff γ ∈ Z

def ColumnEvaluationFiltrationBound : Prop := PeriodRepresentation.weightedSpanLawsStatement → ∀ (p : ℕ) [Fact p.Prime] (m c d : ℕ)
  (K S ι κ η : Type) [Field K] [CharP K p] [CommRing S] [Algebra K S]
  (ν : Matrix ι κ (WittVector p S))
  (w : η → WittVector p S) (𝔅 : Submodule K S) (k : κ)
  (G : CoordPolynomial (CoordPolynomial S fun _ : ι × κ => m + 1) fun _ : ι => m + 1), (∀ l a, WittWeightBound p K (m + 1) w c (ν l a)) →
  (∀ γ, G.coeff γ ∈ coefficientSubmodule2 𝔅) → (∀ γ b, (G.coeff γ).coeff b ≠ 0 → indexWeight p 1 γ + indexWeight p 1 b ≤ d) →
    ev S _ (fun l => ν l k) (G.map (ev S _ fun q : ι × κ => ν q.1 q.2).toRingHom) ∈
      𝔅 * evalSpace p K (m + 1) w (c * d : ℕ)

end ArithmeticCore.FixedDegree2

end

noncomputable section
namespace ArithmeticCore.FixedDegree2
open MvPolynomial AuxiliaryTheory.CoordinateModels.WittPolynomials ArithmeticCore.V ArithmeticCore.V.FourPointHypotheses
open ArithmeticCore.UniformSelection.WittPolynomialInputs (WittCoordinatePolynomial evalWittPolynomial squareThickening)
open ArithmeticCore.V.PeriodRepresentation (evalSpace WittWeightBound)
open Fintype (card)

section Defs
variable (p : ℕ) [Fact p.Prime] (m : ℕ) {K S σ ν : Type} [Field K] [CommRing S] [Algebra K S]

def translatedWittCoordinates (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (x : CoordinateFamily p (σ ⊕ ν) S) :
    σ ⊕ ν → MvPolynomial (σ ⊕ ν) (WittVector p S) :=
  Sum.elim (fun s => X (Sum.inl s)) fun i =>
    aeval (fun l => C (x l) + X l) (MvPolynomial.map (WittVector.map (algebraMap K S)) (ρ i)) -
      C (evalWittPolynomial p K x (ρ i))

def IsBoundedTruncatedInverse (K : Type) [Field K] [Algebra K S] {η : Type} (w : η → WittVector p S) (d T : ℕ)
    (h g : σ ⊕ ν → MvPolynomial (σ ⊕ ν) (WittVector p S)) : Prop :=
  ∀ l, (g l).coeff 0 = 0 ∧ (∀ a, WittWeightBound p K (m + 1) w (d * a.degree : ℕ) ((g l).coeff a)) ∧
    (∀ a ∈ (aeval g (h l) - X l).support, T < a.degree) ∧ ∀ a ∈ (aeval h (g l) - X l).support,
        T < a.degree

def shiftedWittJetSubstitution (x : CoordinateFamily p (σ ⊕ ν) S) (g : σ ⊕ ν → MvPolynomial (σ ⊕ ν) (WittVector p S))
    (Q : WittCoordinatePolynomial K (m + 1) (σ ⊕ ν)) : CoordPolynomial S fun _ : σ ⊕ ν => m + 1 :=
  ev K _ (fun l => WittVector.map C (x l) +
    eval₂Hom (WittVector.map C) (wittVariables p (fun _ : σ ⊕ ν => m + 1) S) (g l)) Q
end Defs

def BoundedWittTranslationInverse : Prop := ∀ (p : ℕ) [Fact p.Prime] (m c k T : ℕ) (K S σ ν η : Type) [Field K]
    [CharP K p] [Field S]
  [Algebra K S] [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν]
  (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (x : CoordinateFamily p (σ ⊕ ν) S) (w : η → WittVector p S),
  card (σ ⊕ ν) ≤ k → (∀ i, (ρ i).totalDegree ≤ k) → (∀ l, WittWeightBound p K (m + 1) w c (x l)) →
  isBoundedUnit p m K w c (evalWittPolynomial p K x (jacobianDet9 ρ)) →
    ∃ g, IsBoundedTruncatedInverse p m K w ((c + k + 2) ^ 4) T (translatedWittCoordinates p ρ x) g

def ActiveKeySubstitutionBound : Prop := ∀ (p : ℕ) [Fact p.Prime] (m Γ θ c k T : ℕ) (K S σ ν η : Type) [Field K]
    [CharP K p]
  [Field S] [Algebra K S] [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν]
  (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (Q : WittCoordinatePolynomial K (m + 1) (σ ⊕ ν)) (x : CoordinateFamily p (σ ⊕ ν) S)
  (g : σ ⊕ ν → MvPolynomial (σ ⊕ ν) (WittVector p S)) (w : η → WittVector p S) (𝔅 : Submodule K S)
  (I : WittMultiIndex fun _ : σ ⊕ ν => m + 1), 2 * m + 2 ≤ Γ → m + Γ + θ + card (σ ⊕ ν) ≤ k →
      Q ∈ weightAtMost p _ K 1 k →
  (∀ l, WittWeightBound p K (m + 1) w c (x l)) → IsBoundedTruncatedInverse p m K w ((c + k + 2) ^ 4) T
      (translatedWittCoordinates p ρ x) g →
  ActiveKeysBounded p m Γ θ x Q 𝔅 → index p m Γ I < θ * p ^ m →
    (shiftedWittJetSubstitution p m x g Q).coeff I ∈ 𝔅 * evalSpace p K (m + 1) w ((c + k + 2) ^ 6 : ℕ)

def PerturbedWittJetBound : Prop := ∀ (p : ℕ) [Fact p.Prime] (m Γ t c k T : ℕ) (K S σ ν η : Type)
    [Field K] [CharP K p]
  [Field S] [Algebra K S] [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν]
  (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (Q : WittCoordinatePolynomial K (m + 1) (σ ⊕ ν)) (x : CoordinateFamily p (σ ⊕ ν) S)
  (g : σ ⊕ ν → MvPolynomial (σ ⊕ ν) (WittVector p S)) (w : η → WittVector p S)
  (I : WittMultiIndex fun _ : σ ⊕ ν => m + 1), 2 * m + 2 ≤ Γ → m + Γ + card (σ ⊕ ν) ≤ k → T ≤ 2 * k * p ^ m →
  (∀ i, (ρ i).totalDegree ≤ k) → Q ∈ weightAtMost p _ K 1 k → JacobianMultipleInThickening p m ρ t k Q →
  (∀ l, WittWeightBound p K (m + 1) w c (x l)) → isBoundedUnit p m K w c (evalWittPolynomial p K x (jacobianDet9 ρ)) →
  IsBoundedTruncatedInverse p m K w ((c + k + 2) ^ 4) T (translatedWittCoordinates p ρ x) g → index p m Γ I ≤ T →
  ∑ i, slotDegree p I (Sum.inr i) + p ^ m ≤ t * p ^ m →
    (shiftedWittJetSubstitution p m x g Q).coeff I ∈
      positiveFilteredSpan p K (m + 1) k (fun i : ν => evalWittPolynomial p K x (ρ i)) * evalSpace p K (m + 1) w
          ((c + k + 2) ^ 6 : ℕ)

def DirectionalSegmentCoeffBound : Prop := ∀ (p : ℕ) [Fact p.Prime] (m Γ θ t k c : ℕ) (K S σ ν κ η : Type)
    [Field K] [CharP K p]
  [Field S] [Algebra K S] [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Fintype κ]
      [DecidableEq κ]
  (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (Q : WittCoordinatePolynomial K (m + 1) (σ ⊕ ν)) (x : CoordinateFamily p (σ ⊕ ν) S)
  (g : σ ⊕ ν → MvPolynomial (σ ⊕ ν) (WittVector p S)) (v : Matrix (σ ⊕ ν) κ (WittVector p S))
  (A : Finset κ)
  (w : η → WittVector p S) (𝔅 : Submodule K S) (I : WittMultiIndex fun _ : κ => m + 1),
  2 * m + 2 ≤ Γ → m + Γ + θ + card (σ ⊕ ν) ≤ k → t ≤ k → (∀ i, (ρ i).totalDegree ≤ k) →
      Q ∈ weightAtMost p _ K 1 k →
  (∀ l, WittWeightBound p K (m + 1) w c (x l) ∧ ∀ a, WittWeightBound p K (m + 1) w c (v l a)) →
  IsBoundedTruncatedInverse p m K w ((c + k + 2) ^ 4) ((θ + k + 1) * p ^ m) (translatedWittCoordinates p ρ x) g →
  (∀ I' : WittMultiIndex fun _ : σ ⊕ ν => m + 1, index p m Γ I' < θ * p ^ m →
    (shiftedWittJetSubstitution p m x g Q).coeff I' ∈ 𝔅 * evalSpace p K (m + 1) w ((c + k + 2) ^ 6 : ℕ)) →
  (∀ I' : WittMultiIndex fun _ : σ ⊕ ν => m + 1, index p m Γ I' ≤ (θ + k + 1) * p ^ m →
    ∑ i, slotDegree p I' (Sum.inr i) + p ^ m ≤ t * p ^ m → (shiftedWittJetSubstitution p m x g Q).coeff I' ∈
      positiveFilteredSpan p K (m + 1) k (fun i : ν => evalWittPolynomial p K x (ρ i)) * evalSpace p K (m + 1) w
          ((c + k + 2) ^ 6 : ℕ)) →
  index p m Γ I < (θ + 1) * p ^ m → ∑ a ∈ Aᶜ, slotDegree p I a + 3 * p ^ m ≤ t * p ^ m →
      (segmentPoint p m x v Q).coeff I ∈
    (𝔅 ⊔ positiveFilteredSpan p K (m + 1) k fun i : ν × Option A =>
      i.2.elim (evalWittPolynomial p K x (ρ i.1)) fun a => ∑ l, evalWittPolynomial p K x (pderiv l (ρ i.1)) * v l a) *
      evalSpace p K (m + 1) w ((c + k + 2) ^ 10 : ℕ)

def JacobianThickeningVanishing : Prop := ∀ (p : ℕ) [Fact p.Prime] (m t k : ℕ) (K S σ ν : Type) [Field K]
    [CharP K p]
  [Field S] [Algebra K S] [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν]
  (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (Q : WittCoordinatePolynomial K (m + 1) (σ ⊕ ν)) (x : CoordinateFamily p (σ ⊕ ν) S),
  k < t → JacobianMultipleInThickening p m ρ t k Q → IsUnit (evalWittPolynomial p K x (jacobianDet9 ρ)) → Q = 0

def FilteredWittTranslationReduction : Prop := PeriodRepresentation.weightedSpanLawsStatement → FormalInverseWithGrowth →
    BoundedWittTranslationInverse
def PolynomialSubstitutionBound : Prop := PeriodRepresentation.weightedSpanLawsStatement → WittFiltrationCriterion →
    ActiveKeySubstitutionBound
def PerturbedWittJetReduction : Prop := PeriodRepresentation.weightedSpanLawsStatement → WittFiltrationCriterion → PerturbedWittJetBound
def DirectionalSegmentCoeffReduction : Prop := PeriodRepresentation.weightedSpanLawsStatement → WittFiltrationCriterion →
    LinearSubstitutionCoeffFormula → DirectionalSegmentCoeffBound

end ArithmeticCore.FixedDegree2

end

noncomputable section
namespace ArithmeticCore.FixedDegree2
open MvPolynomial AuxiliaryTheory.CoordinateModels.WittPolynomials ArithmeticCore.V ArithmeticCore.V.FourPointHypotheses
open ArithmeticCore.UniformSelection.WittPolynomialInputs (WittCoordinatePolynomial evalWittPolynomial)
open ArithmeticCore.V.PeriodRepresentation (evalSpace WittWeightBound)
open Fintype (card)

section Defs
variable (p : ℕ) [Fact p.Prime] (m : ℕ) {K S σ ν κ : Type} [Field K] [CommRing S] [Algebra K S]
  [Fintype σ] [Fintype ν] [Fintype κ]

def linearWittDirections (v : Matrix (σ ⊕ ν) κ (WittVector p S)) : CoordinateFamily p (σ ⊕ ν) (CoordPolynomial S fun _ : κ => m + 1) :=
  fun l => ∑ a, WittVector.map C (v l a) * wittVariables p (fun _ : κ => m + 1) S a

def translatedCoordinateDirections (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (x : CoordinateFamily p (σ ⊕ ν) S)
    (v : Matrix (σ ⊕ ν) κ (WittVector p S)) : CoordinateFamily p (σ ⊕ ν) (CoordPolynomial S fun _ : κ => m + 1) :=
  fun l => eval₂ (WittVector.map C) (linearWittDirections p m v) (translatedWittCoordinates p ρ x l)

def derivJacobian (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (x : CoordinateFamily p (σ ⊕ ν) S)
    (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (A : Finset κ) : CoordinateFamily p (ν × A) S :=
  fun i => ∑ l, evalWittPolynomial p K x (pderiv l (ρ i.1)) * v l i.2

def directionalDerivativeExactSpan (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (x : CoordinateFamily p (σ ⊕ ν) S)
    (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (A : Finset κ) (U : ℕ) : Submodule K S :=
  Submodule.map (ev K (fun _ : ν × A => m + 1) (derivJacobian p ρ x v A)).toLinearMap
    (weightAtLeast p (fun _ : ν × A => m + 1) K 1 ((U : ℝ) / p ^ m) ⊓
      weightAtMost p (fun _ : ν × A => m + 1) K 1 ((U : ℝ) / p ^ m))
end Defs

def SubstitutedJetFiltrationBound : Prop := ∀ (p : ℕ) [Fact p.Prime] (m Γ θ c k T : ℕ) (K S σ ν η : Type)
  [Field K] [CharP K p] [Field S] [Algebra K S] [Fintype σ] [DecidableEq σ] [Fintype ν]
  [DecidableEq ν] (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (Q : WittCoordinatePolynomial K (m + 1) (σ ⊕ ν))
  (x : CoordinateFamily p (σ ⊕ ν) S) (g : σ ⊕ ν → MvPolynomial (σ ⊕ ν) (WittVector p S))
  (w : η → WittVector p S) (I' : WittMultiIndex fun _ : σ ⊕ ν => m + 1),
  2 * m + 2 ≤ Γ → m + Γ + θ + card (σ ⊕ ν) ≤ k → Q ∈ weightAtMost p _ K 1 k →
  (∀ l, WittWeightBound p K (m + 1) w c (x l)) →
  IsBoundedTruncatedInverse p m K w ((c + k + 2) ^ 4) T (translatedWittCoordinates p ρ x) g →
  index p m Γ I' ≤ (θ + k + 1) * p ^ m →
    (shiftedWittJetSubstitution p m x g Q).coeff I' ∈ evalSpace p K (m + 1) w ((c + k + 2) ^ 6 : ℕ)

def SegmentCoeffReconstruction : Prop := ∀ (p : ℕ) [Fact p.Prime] (m Γ θ k d : ℕ) (K S σ ν κ η : Type)
  [Field K] [CharP K p] [Field S] [Algebra K S] [Fintype σ] [DecidableEq σ] [Fintype ν]
  [DecidableEq ν] [Fintype κ] [DecidableEq κ] (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K))
  (Q : WittCoordinatePolynomial K (m + 1) (σ ⊕ ν)) (x : CoordinateFamily p (σ ⊕ ν) S)
  (g : σ ⊕ ν → MvPolynomial (σ ⊕ ν) (WittVector p S)) (v : Matrix (σ ⊕ ν) κ (WittVector p S))
  (w : η → WittVector p S) (I : WittMultiIndex fun _ : κ => m + 1),
  2 * m + 2 ≤ Γ → m + Γ + θ + card (σ ⊕ ν) ≤ k → (∀ i, (ρ i).totalDegree ≤ k) →
  Q ∈ weightAtMost p _ K 1 k → IsBoundedTruncatedInverse p m K w d ((θ + k + 1) * p ^ m) (translatedWittCoordinates p ρ x) g →
  index p m Γ I < (θ + 1) * p ^ m →
    (segmentPoint p m x v Q).coeff I =
      (ev S (fun _ : σ ⊕ ν => m + 1) (translatedCoordinateDirections p m ρ x v)
        (shiftedWittJetSubstitution p m x g Q)).coeff I

def DirectionalMonomialCoeffBound : Prop := ∀ (p : ℕ) [Fact p.Prime] (m Γ θ c k : ℕ)
  (K S σ ν κ η : Type) [Field K] [CharP K p] [Field S] [Algebra K S] [Fintype σ] [DecidableEq σ]
  [Fintype ν] [DecidableEq ν] [Fintype κ] [DecidableEq κ]
  (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (x : CoordinateFamily p (σ ⊕ ν) S)
  (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (A : Finset κ) (w : η → WittVector p S)
  (I' : WittMultiIndex fun _ : σ ⊕ ν => m + 1) (I : WittMultiIndex fun _ : κ => m + 1),
  2 * m + 2 ≤ Γ → m + Γ + θ + card (σ ⊕ ν) ≤ k → (∀ i, (ρ i).totalDegree ≤ k) →
  (∀ l, WittWeightBound p K (m + 1) w c (x l) ∧ ∀ a, WittWeightBound p K (m + 1) w c (v l a)) →
  index p m Γ I < (θ + 1) * p ^ m →
    (ev S (fun _ : σ ⊕ ν => m + 1) (translatedCoordinateDirections p m ρ x v) (monomial I' 1)).coeff I ∈
      ⨆ (U : ℕ) (_ : index p m Γ I' + ∑ i, slotDegree p I' (Sum.inr i) ≤
          index p m Γ I + ∑ a ∈ Aᶜ, slotDegree p I a + U ∧ U ≤ ∑ a ∈ A, slotDegree p I a),
        directionalDerivativeExactSpan p m ρ x v A U * evalSpace p K (m + 1) w ((c + k + 2) ^ 4 : ℕ)

def SubstitutedJetFiltrationReduction : Prop := PeriodRepresentation.weightedSpanLawsStatement →
    WittFiltrationCriterion → SubstitutedJetFiltrationBound
def LinearSubstitutionIndexBound : Prop := PeriodRepresentation.weightedSpanLawsStatement → WittFiltrationCriterion →
    SegmentCoeffReconstruction
def DirectionalMonomialCoeffReduction : Prop := PeriodRepresentation.weightedSpanLawsStatement →
    WittFiltrationCriterion → DirectionalMonomialCoeffBound
def DirectionalSegmentAssembly : Prop :=
  PeriodRepresentation.weightedSpanLawsStatement → SubstitutedJetFiltrationBound → SegmentCoeffReconstruction →
      DirectionalMonomialCoeffBound →
    DirectionalSegmentCoeffBound

end ArithmeticCore.FixedDegree2

end

noncomputable section
namespace ArithmeticCore.FixedDegree2
open MvPolynomial AuxiliaryTheory.CoordinateModels.WittPolynomials ArithmeticCore.V ArithmeticCore.V.FourPointHypotheses
open ArithmeticCore.UniformSelection.WittPolynomialInputs (WittCoordinatePolynomial)
open ArithmeticCore.V.PeriodRepresentation (evalSpace WittWeightBound)
open Fintype (card)

section Defs
variable (p : ℕ) [Fact p.Prime] (m : ℕ) {S ι : Type} [CommRing S]

def truncatedOneAddZPow {A : Type} [CommRing A] (h : WittVector p A) (e : ℤ) (n : ℕ) : WittVector p A :=
  (1 + h) ^ e.toNat * (∑ i ∈ Finset.range n, (-h) ^ i) ^ (-e).toNat

def rescaledWittFamily (x : CoordinateFamily p ι S) (u₁ : WittVector p S) (e : ι → ℤ) (δ n : ℕ) :
    CoordinateFamily p ι (CoordPolynomial S fun _ : Option ι => m + 1) := fun l =>
  WittVector.map C (x l) *
    truncatedOneAddZPow p ((δ : WittVector p _) * WittVector.map C u₁ *
      wittVariables p (fun _ : Option ι => m + 1) S none) (e l) n *
    (1 + wittVariables p (fun _ : Option ι => m + 1) S (some l))

def rescaledWittJet {K : Type} [Field K] [Algebra K S] (Q : WittCoordinatePolynomial K (m + 1) ι) (x : CoordinateFamily p ι S)
    (u₁ : WittVector p S) (e : ι → ℤ) (δ n : ℕ) : CoordPolynomial S fun _ : Option ι => m + 1 :=
  ev K _ (rescaledWittFamily p m x u₁ e δ n) Q

def RescalingHypotheses {K κ η : Type} [Field K] [Algebra K S] [Fintype ι]
    (Γ θ D k c ε N δ : ℕ) (Q : WittCoordinatePolynomial K (m + 1) ι) (e : ι → ℤ) (x u' t : CoordinateFamily p ι S) (u : WittVector p S)
    (y : Option ι × κ → WittVector p S) (v : Matrix ι κ (WittVector p S)) (w : η → WittVector p S) :
    Prop :=
  2 * m + 2 ≤ Γ ∧ m + θ + D + N + ε + card ι + ∑ l, (e l).natAbs ≤ k ∧ Q ∈ weightAtMost p _ K 1 k ∧
    HasWeightedRescaling p m K Q D k e ε N ∧ (δ = 1 ∧ ε = 0 ∨ δ = 0 ∧ ∀ a, y (none, a) = 0) ∧
    (∀ l, t l * u' l = u ^ ε) ∧ (∀ l, x l * u ^ (-e l).toNat = u ^ (e l).toNat * u' l) ∧
    (∀ l a, u * v l a = x l * (u * y (some l, a) + e l * y (none, a))) ∧ isBoundedUnit p m K w c u ∧
    (∀ l, isBoundedUnit p m K w c (x l)) ∧ ∀ i, WittWeightBound p K (m + 1) w c (y i)
end Defs

def RescalingTransitionMatrixBound : Prop := ∀ (p : ℕ) [Fact p.Prime] (m Γ θ D k c ε N δ : ℕ)
    (K S ι κ η : Type) [Field K] [CharP K p]
  [Field S] [Algebra K S] [Fintype ι] [Fintype κ] (Q : WittCoordinatePolynomial K (m + 1) ι) (e : ι → ℤ)
      (x u' t : CoordinateFamily p ι S)
  (u u₁ : WittVector p S) (y : Option ι × κ → WittVector p S) (v : Matrix ι κ (WittVector p S))
  (w : η → WittVector p S),
  RescalingHypotheses p m Γ θ D k c ε N δ Q e x u' t u y v w → u * u₁ = 1 →
  ∃ M : (WittMultiIndex fun _ : Option ι => m + 1) → (WittMultiIndex fun _ : κ => m + 1) → S,
    (∀ I, index p m Γ I < (θ + 1) * p ^ m → (segmentPoint p m x v Q).coeff I =
      ∑ J ∈ (rescaledWittJet p m Q x u₁ e δ ((θ + 1) * p ^ m + 1)).support,
          (rescaledWittJet p m Q x u₁ e δ ((θ + 1) * p ^ m + 1)).coeff J * M J I) ∧
    (∀ J I, M J I ≠ 0 → index p m Γ J ≤ index p m Γ I) ∧
    (∀ J I, ∀ a ≤ k + 1, u.coeff 0 ^ (a * p ^ m) * M J I ∈ evalSpace p K (m + 1) w
        ((c + k + 2) ^ 5 : ℕ)) ∧
    ∀ J I, index p m Γ I < index p m Γ J + p ^ m → u.coeff 0 ^ (δ * p ^ m) * M J I ∈
      evalSpace p K (m + 1) (Sum.elim (Sum.elim (fun o : Option ι => o.elim u u') t) y)
          ((k + 2) ^ 5 : ℕ)

def RescaledActiveCoeffBound : Prop := ∀ (p : ℕ) [Fact p.Prime] (m Γ θ D k c ε N δ : ℕ) (K S ι κ η : Type)
    [Field K] [CharP K p]
  [Field S] [Algebra K S] [Fintype ι] [Fintype κ] (Q : WittCoordinatePolynomial K (m + 1) ι) (e : ι → ℤ)
      (x u' t : CoordinateFamily p ι S)
  (u u₁ : WittVector p S) (y : Option ι × κ → WittVector p S) (v : Matrix ι κ (WittVector p S))
  (w : η → WittVector p S) (𝔅 : Submodule K S),
  RescalingHypotheses p m Γ θ D k c ε N δ Q e x u' t u y v w → u * u₁ = 1 → ActiveKeysBounded p m Γ θ x Q 𝔅 →
    ∀ J, index p m Γ J < θ * p ^ m → (rescaledWittJet p m Q x u₁ e δ
        ((θ + 1) * p ^ m + 1)).coeff J ∈ 𝔅 * evalSpace p K (m + 1) w ((c + k + 2) ^ 5 : ℕ)

def RescaledCoeffSpanDecomposition : Prop := ∀ (p : ℕ) [Fact p.Prime] (m Γ θ D k c ε N δ : ℕ) (K S ι κ η : Type)
    [Field K] [CharP K p]
  [Field S] [Algebra K S] [Fintype ι] [Fintype κ] (Q : WittCoordinatePolynomial K (m + 1) ι) (e : ι → ℤ)
      (x u' t : CoordinateFamily p ι S)
  (u u₁ : WittVector p S) (y : Option ι × κ → WittVector p S) (v : Matrix ι κ (WittVector p S))
  (w : η → WittVector p S) (𝔅 : Submodule K S),
  RescalingHypotheses p m Γ θ D k c ε N δ Q e x u' t u y v w → u * u₁ = 1 →
  (∀ J, index p m Γ J < θ * p ^ m → (rescaledWittJet p m Q x u₁ e δ
      ((θ + 1) * p ^ m + 1)).coeff J ∈ 𝔅 * evalSpace p K (m + 1) w ((c + k + 2) ^ 5 : ℕ)) →
    ∀ J, index p m Γ J < (θ + 1) * p ^ m → u.coeff 0 ^ (N * p ^ m) *
        (rescaledWittJet p m Q x u₁ e δ ((θ + 1) * p ^ m + 1)).coeff J ∈
      Submodule.span K {(∏ l, (x l).coeff 0) ^ (D * p ^ m)} * evalSpace p K (m + 1)
          (Sum.elim (Sum.elim (fun o : Option ι => o.elim u u') t) y)
              ((k + 2) ^ 5 : ℕ) ⊔ 𝔅 * evalSpace p K (m + 1) w ((c + k + 2) ^ 6 : ℕ)

def RescalingTransitionReduction : Prop := PeriodRepresentation.weightedSpanLawsStatement → WittFiltrationCriterion →
    LinearSubstitutionCoeffFormula →
    RescalingTransitionMatrixBound
def RescaledActiveCoeffReduction : Prop := PeriodRepresentation.weightedSpanLawsStatement → WittFiltrationCriterion →
    RescaledActiveCoeffBound
def RescaledCoeffDecompositionReduction : Prop := PeriodRepresentation.weightedSpanLawsStatement →
    WittFiltrationCriterion → RescaledCoeffSpanDecomposition

end ArithmeticCore.FixedDegree2

end

noncomputable section
namespace ArithmeticCore.FixedDegree2
open MvPolynomial AuxiliaryTheory.CoordinateModels.WittPolynomials ArithmeticCore.V ArithmeticCore.V.FourPointHypotheses
open ArithmeticCore.UniformSelection.WittPolynomialInputs (WittCoordinatePolynomial)
open ArithmeticCore.V.PeriodRepresentation (evalSpace WittWeightBound)

section Defs
variable (p : ℕ) [Fact p.Prime] (m : ℕ) {S ι : Type} [CommRing S]

def rescalingLinearMatrix [DecidableEq ι] (x : CoordinateFamily p ι S) (u₁ : WittVector p S) (e : ι → ℤ) (δ : ℕ) :
    Matrix ι (Option ι) (WittVector p S) :=
  fun l o => o.elim ((δ : WittVector p S) * u₁ * (e l : WittVector p S) * x l) fun l' => if l =
      l' then x l else 0

def rescalingCorrectionFamily (u₁ : WittVector p S) (e : ι → ℤ) (δ n : ℕ) :
    CoordinateFamily p (Option ι) (CoordPolynomial S fun _ : Option ι => m + 1) :=
  let Y := wittVariables p (fun _ : Option ι => m + 1) S
  let h := (δ : WittVector p _) * WittVector.map C u₁ * Y none
  fun o => o.elim (Y none) fun l => (1 + Y (some l) + (e l : WittVector p _) * h) * truncatedOneAddZPow p
      h (-e l) n - 1
end Defs

def RescalingCorrectionCoeffFormula : Prop := ∀ (p : ℕ) [Fact p.Prime] (m Γ δ n : ℕ) (K S ι : Type) [Field K]
    [CharP K p] [CommRing S]
  [Algebra K S] [Fintype ι] [DecidableEq ι] (Q : WittCoordinatePolynomial K (m + 1) ι) (e : ι → ℤ) (x : CoordinateFamily p ι S)
      (u₁ : WittVector p S)
  (I : WittMultiIndex fun _ : Option ι => m + 1), 2 * m + 2 ≤ Γ → index p m Γ I < n →
    (segmentPoint p m x (rescalingLinearMatrix p x u₁ e δ) Q).coeff I =
        ∑ J ∈ (rescaledWittJet p m Q x u₁ e δ n).support,
      (rescaledWittJet p m Q x u₁ e δ n).coeff J *
          (ev K _ (rescalingCorrectionFamily p m u₁ e δ n) (monomial J 1)).coeff I

def ClearedWittInverseCoeffBound : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (K S : Type) [Field K] [CharP K p]
    [CommRing S] [Algebra K S]
  (u u₁ : WittVector p S), u * u₁ = 1 → ∀ j ≤ m, u.coeff 0 ^ ((2 * j + 1) * p ^ j) * u₁.coeff j ∈
    evalSpace p K (m + 1) (fun _ : Unit => u) (((2 * j + 1) * p ^ j : ℕ) / p ^ m)

def RescalingCorrectionCoeffBound : Prop := ∀ (p : ℕ) [Fact p.Prime] (m Γ δ n : ℕ) (K S ι : Type) [Field K]
    [CharP K p] [CommRing S]
  [Algebra K S] (e : ι → ℤ) (u u₁ : WittVector p S) (J I : WittMultiIndex fun _ : Option ι => m + 1),
      2 * m + 2 ≤ Γ → δ ≤ 1 → 2 ≤ n →
  u * u₁ = 1 → let M := (ev K _ (rescalingCorrectionFamily p m u₁ e δ n) (monomial J 1)).coeff I
    (M ≠ 0 → index p m Γ J ≤ index p m Γ I) ∧ ∀ a : ℕ, index p m Γ I ≤ index p m Γ J + a →
      u.coeff 0 ^ (δ * a) * M ∈ evalSpace p K (m + 1) (fun _ : Unit => u) (a / p ^ m)

def RescalingCorrectionFormulaReduction : Prop := WittFiltrationCriterion → RescalingCorrectionCoeffFormula
def ClearedWittInverseCoeffReduction : Prop := PeriodRepresentation.weightedSpanLawsStatement → WittFiltrationCriterion →
    ClearedWittInverseCoeffBound
def RescalingCorrectionBoundReduction : Prop := PeriodRepresentation.weightedSpanLawsStatement →
    WittFiltrationCriterion → ClearedWittInverseCoeffBound → RescalingCorrectionCoeffBound
def RescalingTransitionAssembly : Prop :=
  PeriodRepresentation.weightedSpanLawsStatement → LinearSubstitutionCoeffFormula → RescalingCorrectionCoeffFormula →
      RescalingCorrectionCoeffBound → RescalingTransitionMatrixBound

end ArithmeticCore.FixedDegree2

end
