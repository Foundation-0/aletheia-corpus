/- Reading edition
Defines filtered submodule chains and formulates the steps connecting Witt polynomial
vanishing, period encodings and bounds on negative local logarithmic sums over number
fields.
-/

import P.Arithmetic.C.CharpolyTangentHeightDescent

noncomputable section
namespace ArithmeticCore.FixedDegree2
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial NumberField Module ArithmeticCore.V ArithmeticCore.V.FourPointHypotheses ArithmeticCore.UniformSelection.WittPolynomialInputs HeightElimination
open ArithmeticCore.NumberFields ArithmeticCore.NumberFields.Constants2
open ArithmeticCore.V.PeriodRepresentation (evalSpace)
open ArithmeticCore.V.QuotientAndDeterminantSizeBounds (specialize QuotientRepresentation GridBoundary ExceptionalFamily)
open ArithmeticCore.V.Vojta (Bounded2 QuotientHeightBound)
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure)
open StatementData (ht)
open Fintype (card)

def positiveFilteredSpan (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n k : ℕ) {κ S : Type} [CommRing S] [Algebra K S]
    (r : CoordinateFamily p κ S) : Submodule K S :=
  (weightAtLeast p (fun _ : κ => n) K 1 1 ⊓ weightAtMost p (fun _ : κ => n) K 1 k).map (ev K (fun _ : κ => n) r).toLinearMap

def HasStageChain {K S φ : Type} [Field K] [CommRing S] [Algebra K S] (𝒪 𝓡 : Submodule K S) (𝓕 : ℕ → φ → Submodule K S)
    (len : ℕ) : Prop := ∃ 𝒞 : ℕ → Submodule K S, 𝒞 0 = ⊥ ∧
  (∀ a < len, 𝒞 (a + 1) ≤ 𝒪 ∧ ∀ f, 𝒞 (a + 1) ≤ 𝓕 a f ⊔ (𝒞 a ⊔ 𝓡) * 𝒪) ∧ (1 : S) ∈ (𝒞 len ⊔ 𝓡) * 𝒪

structure IsBasis2 (γ ι ζ φ μ κ : Type) where
  D : MvPolynomial (γ ⊕ ι) ℤ
  z : μ → φ → ζ → MvPolynomial (γ ⊕ ι) ℤ
  β : μ → φ → MvPolynomial (γ ⊕ ι) ℤ
  ρ : κ → MvPolynomial (γ ⊕ ι) ℤ

namespace IsBasis2
variable {γ ι ζ φ μ κ : Type} (𝒜 : IsBasis2 γ ι ζ φ μ κ)
def Size2 (g : ℕ) : Prop :=
  Bounded2 g 𝒜.D ∧ (∀ j f i, Bounded2 g (𝒜.z j f i)) ∧ (∀ j f, Bounded2 g (𝒜.β j f)) ∧ ∀ i, Bounded2 g (𝒜.ρ i)
def embedInterval (j : μ) : PeriodRepresentation γ ι ζ φ :=
  ⟨𝒜.D, Polynomial.X, fun f i => Polynomial.C (𝒜.z j f i), fun f => Polynomial.C (𝒜.β j f), Polynomial.monic_X⟩
def HasWittStageChain (p : ℕ) [Fact p.Prime] (n k len : ℕ) (weightedColumnBlocks : ℕ → μ) (c : γ → ResidueClosureWittVectors p) : Prop :=
  ∀ (S : Type) [Field S] [Algebra (PrimeFieldClosure p) S] (x : CoordinateFamily p ι S) (E : WittVector p S),
    let val := evalParamsVars (fun g => WittVector.map (algebraMap (PrimeFieldClosure p) S) (c g)) x
    val 𝒜.D * E = 1 → HasStageChain (evalSpace p (PrimeFieldClosure p) n (fun o : Option ι => o.elim E x) k)
      (positiveFilteredSpan p (PrimeFieldClosure p) n k fun i => val (𝒜.ρ i))
      (fun a f => Submodule.span (PrimeFieldClosure p) {(E * val (𝒜.β (weightedColumnBlocks a) f)).coeff 0 ^ p ^ (n - 1)} *
        evalSpace p (PrimeFieldClosure p) n (fun i => E * val (𝒜.z (weightedColumnBlocks a) f i)) k) len
end IsBasis2

section System
variable (p : ℕ) [Fact p.Prime] (n : ℕ) {α β κ : Type} (den : MvPolynomial α (ResidueClosureWittVectors p)) (num : β → MvPolynomial α (ResidueClosureWittVectors p))
  (ρ : κ → MvPolynomial α (ResidueClosureWittVectors p))
def ForwardChain (u : ℕ → α) (τ : α ⊕ β → ℝ) (γ : ℕ → ℝ) (k len : ℕ) : Prop :=
  ∀ (S : Type) [Field S] [Algebra (PrimeFieldClosure p) S] (x : CoordinateFamily p (α ⊕ β) S) (E : WittVector p S),
    evalWittPolynomial p (PrimeFieldClosure p) (x ∘ .inl) den * E = 1 → (∀ l, x (.inr l) = E * evalWittPolynomial p (PrimeFieldClosure p) (x ∘ .inl) (num l)) →
    let 𝒪 := evalSpace p (PrimeFieldClosure p) n (fun o : Option α => o.elim E (x ∘ .inl)) k
    let 𝓡 := positiveFilteredSpan p (PrimeFieldClosure p) n k fun i => evalWittPolynomial p (PrimeFieldClosure p) (x ∘ .inl) (ρ i)
    ∃ 𝒞 : ℕ → Submodule (PrimeFieldClosure p) S, 𝒞 0 = ⊥ ∧ (∀ a < len, 𝒞 (a + 1) ≤ 𝒪 ∧ ∀ q ∈ 𝒞 (a + 1),
      ∃ P R : WittCoordinatePolynomial (PrimeFieldClosure p) n (α ⊕ β), P ∈ weightAtMost p _ _ τ (γ a) ∧ P ∈ weightAtMost p _ _ 1 k ∧ R ∈ weightAtMost p _ _ 1 k ∧
        q ∈ Submodule.span (PrimeFieldClosure p) {ev (PrimeFieldClosure p) _ x P} * 𝒪 ⊔ (𝒞 a ⊔ 𝓡) * 𝒪 ∧
        ev (PrimeFieldClosure p) _ x (P - leftVariableFrobeniusPower p (PrimeFieldClosure p) n (u a) * R) ∈ (𝒞 a ⊔ 𝓡) * 𝒪) ∧ (1 : S) ∈ (𝒞 len ⊔ 𝓡) * 𝒪
end System

def augmentedGraphEquations {α β κ R : Type} [CommRing R] (den : MvPolynomial α R) (num : β → MvPolynomial α R)
    (ρ : κ → MvPolynomial α R) : Option (β ⊕ κ) → MvPolynomial ((α ⊕ β) ⊕ Bool) R
  | some (.inl l) => rename (.inl ∘ .inl) den * X (.inl (.inr l)) - rename (.inl ∘ .inl) (num l)
  | some (.inr i) => rename (.inl ∘ .inl) (ρ i)
  | none => X (.inr true) - (1 + X (.inr false) * rename (.inl ∘ .inl) den)

def VanishingAtPolesCriterion : Prop := ∀ (p : ℕ) [Fact p.Prime] (K α β S : Type) [Field K] [CharP K p] [Field S] [Algebra K S] (n : ℕ)
  (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) (x : CoordinateFamily p (α ⊕ β) S)
  (A : WittCoordinatePolynomial K n (α ⊕ β)), 0 < n → Function.Injective (ev K (fun _ : α => n) (x ∘ .inl)) →
  (evalWittPolynomial p K (x ∘ .inl) den).coeff 0 ≠ 0 →
  (∀ l, evalWittPolynomial p K (x ∘ .inl) den * x (.inr l) = evalWittPolynomial p K (x ∘ .inl) (num l)) → ev K _ x A = 0 →
    VanishesOnGraph p K n den num A

def ForwardChainDenominatorVanishing : Prop := ∀ (N n k H len t c : ℕ), 0 < n → c = ((N + n + k + t + 2) * (H + 2) ^ len) ^ 10 →
  ∀ k' ≥ c ^ 3, ∀ (p : ℕ) [Fact p.Prime] (α β κ : Type) [Fintype α] [Fintype β] [Fintype κ]
    (den : MvPolynomial α (ResidueClosureWittVectors p)) (num : β → MvPolynomial α (ResidueClosureWittVectors p)) (ρ : κ → MvPolynomial α (ResidueClosureWittVectors p)) (u : ℕ → α)
    (τ : (α ⊕ β) ⊕ Bool → ℝ) (γ : ℕ → ℝ), den.totalDegree ≤ N → (∀ l, (num l).totalDegree ≤ N) →
    (∀ i, (ρ i).totalDegree ≤ N) → (∀ l, 0 ≤ τ l ∧ τ l ≤ t) → ForwardChain p n den num ρ u (τ ∘ .inl) γ k len →
    ∀ x : (α ⊕ β) ⊕ Bool → ResidueClosureWittVectors p, (∀ i, eval x (augmentedGraphEquations den num ρ i) = 0) →
      vanishesOnWittNullSpace p n (3 * len) k' x (augmentedGraphEquations den num ρ)
        (fun j => if j % 3 = 1 then .inl (.inl (u (j / 3))) else .inr true)
        (fun j => if j % 3 = 1 then H * (H + 2) ^ (j / 3) else c + 1) τ
        (fun j => if j % 3 = 1 then ((H + 1) * (H + 2) ^ (j / 3) : ℕ) * γ (j / 3) + (t * (n * N + N + 1) : ℕ) else c) →
      (eval (fun l => x (.inl (.inl l))) den).coeff 0 = 0

variable (G : ℕ → ℕ)
def NumberFieldForwardChainObstruction : Prop := ∀ (γ α β κ : Type) [Fintype γ] [Fintype α] [Fintype β] [Fintype κ]
  (den : MvPolynomial (γ ⊕ α) ℤ) (num : β → MvPolynomial (γ ⊕ α) ℤ) (ρ : κ → MvPolynomial (γ ⊕ α) ℤ) (u : ℕ → α)
  (n len y g : ℕ), 0 < n → n + len + card α + card β + card κ ≤ y → y ≤ g → Bounded2 g den → (∀ l, Bounded2 g (num l)) →
  (∀ i, Bounded2 g (ρ i)) → ∀ (F : Type) [Field F] [NumberField F] (J : ℝ) (γ' : ℕ → ℝ) (c : γ → 𝓞 F) z τ M,
    IntegralPresentationData den num g (G y) (1 / (g + 2) ^ G y) J c z τ M → (∀ i, evalParamsVars c (z ∘ .inl) (ρ i) = 0) →
    (∀ a < len, 0 ≤ γ' a ∧ (γ' a + 1 / g) * J ≤ logNorm2 (z (.inl (u a)))) →
    ¬ ∀ (p : ℕ) [Fact p.Prime] (s : 𝓞 F →+* ResidueClosureWittVectors p), g < p → IsUnit (s M) →
      ForwardChain p n (specialize (s ∘ c) den) (fun l => specialize (s ∘ c) (num l)) (fun i => specialize (s ∘ c) (ρ i)) u τ γ'
        g len

def boundaryIndexEmbed {γ ι φ μ : Type} (j : μ) : Option γ ⊕ GridBoundary ι φ → Option γ ⊕ Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2) :=
  Sum.map id (Sum.map id fun w => (j, w))

def PeriodEncodingForwardChainBound : Prop := ∀ (γ ι ζ φ μ κ : Type) [Fintype ι] [Fintype ζ] [Fintype φ] [Fintype μ] [DecidableEq μ]
  [Nonempty μ] (𝒜 : IsBasis2 γ ι ζ φ μ κ) (n k len g : ℕ) (weightedColumnBlocks : ℕ → μ) (den cof : μ → _) (num : μ → _)
  (ρ' : κ → MvPolynomial (Option γ ⊕ Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) ℤ), 0 < n →
  (∀ j, QuotientRepresentation (𝒜.embedInterval j) (n * k) 0 (den j) (cof j) (num j)) → n + k + card φ + card μ ≤ g → 𝒜.Size2 g →
  (∀ j, Bounded2 g (den j) ∧ Bounded2 g (cof j) ∧ ∀ l, Bounded2 g (num j l)) →
  (∀ (R : Type) [CommRing R] c' x (c : γ → R) (t : ι → R), (∀ a, c' (some a) = c' none * c a) →
    (∀ l, x (.inl (some l)) = x (.inl none) * t l) →
    ∀ i, evalParamsVars c' x (ρ' i) = (c' none * x (.inl none)) ^ g * evalParamsVars c t (𝒜.ρ i)) →
  ∀ (p : ℕ) [Fact p.Prime] (c' : Option γ → ResidueClosureWittVectors p) (c : γ → ResidueClosureWittVectors p), (∀ a, c' (some a) = c' none * c a) →
    𝒜.HasWittStageChain p n k len weightedColumnBlocks c → ∀ (τ : _ ⊕ μ × ExceptionalFamily ζ φ → ℝ) (s s' : μ → ℝ), (∀ j, 0 ≤ s j ∧ ∀ f,
      τ (.inl (.inr (j, .inl (f, 1)))) ≤ s j ∧ τ (.inl (.inr (j, .inl (f, 2)))) ≤ s' j ∧
        ∀ i, τ (.inr (j, some (f, true, i))) ≤ s j) → ∀ k' ≥ G g,
    ForwardChain p n (specialize c' (∏ j, rename (boundaryIndexEmbed j) (den j)))
      (fun l => specialize c' (rename (boundaryIndexEmbed l.1) (num l.1 l.2) * ∏ j ∈ Finset.univ.erase l.1, rename (boundaryIndexEmbed j) (den j)))
      (fun i => specialize c' (ρ' i)) (fun a => .inr (weightedColumnBlocks a, .inr 0)) τ
      (fun a => τ (.inl (.inr (weightedColumnBlocks a, .inr 1))) + s' (weightedColumnBlocks a) + (n * k : ℕ) * s (weightedColumnBlocks a)) k' len

def StageChainLocalLogBound : Prop := ∀ (γ ι ζ φ μ κ : Type) [Fintype γ] [Fintype ι] [Fintype ζ] [Fintype φ] [Fintype μ] [Fintype κ]
  [Nonempty μ] (𝒜 : IsBasis2 γ ι ζ φ μ κ) (n len y g : ℕ) (weightedColumnBlocks : ℕ → μ), 0 < n →
  n + len + card ι + card κ + card μ * (card φ + 1) * (card ζ + 1) ≤ y → y ≤ g → card γ ≤ g → 𝒜.Size2 g →
  (∀ (p : ℕ) [Fact p.Prime], g < p → ∀ c, 𝒜.HasWittStageChain p n g len weightedColumnBlocks c) →
  ∀ (F : Type) [Field F] [NumberField F] (J : ℝ) (c : γ → F) (t : ι → F) (a : μ → InfinitePlace F → φ)
    (b : μ → FinitePlace F → φ), (g + 2) ^ G y * (UniformExplicitBoundsForm.parameterHeight c + logDegreeDiscScale (G y) F) ≤ J → (∀ l, ht (t l) ≤ g * J) →
    evalParamsVars c t 𝒜.D ≠ 0 → (∀ j f, evalParamsVars c t (𝒜.β j f) ≠ 0) → (∀ i, evalParamsVars c t (𝒜.ρ i) = 0) →
    (∀ j (w : InfinitePlace F) i, w (evalParamsVars c t (𝒜.z j (a j w) i) / evalParamsVars c t 𝒜.D) ≤ 1) →
    (∀ j (w : FinitePlace F) i, w (evalParamsVars c t (𝒜.z j (b j w) i) / evalParamsVars c t 𝒜.D) ≤ 1) →
    ¬ ∀ i < len, finrank ℚ F * J ≤
      negLogPlaceSum (fun f => evalParamsVars c t (𝒜.β (weightedColumnBlocks i) f) / evalParamsVars c t 𝒜.D) (a (weightedColumnBlocks i)) (b (weightedColumnBlocks i))

def LocalizedUniversalFamily : Prop := PeriodRepresentation.weightedSpanLawsStatement → VanishingAtPolesCriterion
def ForwardChainVanishingReduction : Prop := QuantitativeInputs → PeriodRepresentation.weightedSpanLawsStatement → VanishingAtPolesCriterion → ForwardChainDenominatorVanishing
def NumberFieldWittVanishingReduction : Prop := heightScaleProperties → GrowthIterationProperties → UniformExplicitBoundsForm.primeSelectionBound (importedProjectiveLevelBound 0 1) →
  UniformExplicitBoundsForm.UniformAuxiliaryVanishing fun y => (y + 2) ^ (6 * 10 ^ 18)
def ForwardChainObstructionReduction : Prop := heightScaleProperties → GrowthIterationProperties → largeNormTranslate → Vojta.TransferCertificate.SpecializationDegreeAndLogHouseBounds (importedProjectiveLevelBound 0 1) →
  (UniformExplicitBoundsForm.UniformAuxiliaryVanishing fun y => (y + 2) ^ (6 * 10 ^ 18)) → ForwardChainDenominatorVanishing → NumberFieldForwardChainObstruction fun y => (y + 2) ^ (2 * 10 ^ 19)
def FilteredQuotientBound : Prop := PeriodRepresentation.weightedSpanLawsStatement → Lifts3.HomogeneousClearing → PeriodEncodingForwardChainBound fun g => (g + 2) ^ 20
def StageChainLocalLogBoundReduction : Prop := heightScaleProperties → GrowthIterationProperties → IntegralScalingEstimates → Vojta.PolynomialBoundProperties →
  ExplicitInequalities2.AuxiliaryLinearCombinationNormBound (importedProjectiveLevelBound 0 1) → Vojta.TransferCertificate.LinearPeriodPolynomialEncodingBound (importedProjectiveLevelBound 0 1) → QuotientHeightBound (importedProjectiveLevelBound 0 1) →
  (PeriodEncodingForwardChainBound fun g => (g + 2) ^ 20) → (NumberFieldForwardChainObstruction fun y => (y + 2) ^ (2 * 10 ^ 19)) →
  StageChainLocalLogBound fun y => (y + 2) ^ 10 ^ 20

end ArithmeticCore.FixedDegree2
