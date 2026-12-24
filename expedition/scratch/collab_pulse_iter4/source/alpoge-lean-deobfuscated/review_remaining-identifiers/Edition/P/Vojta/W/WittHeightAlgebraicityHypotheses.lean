/- Reading edition
Defines quantitative hypotheses and implications connecting prime selection, Witt
vanishing, period independence, weighted root sums and height algebraicity for period
representations.
-/

import P.Vojta.A.AdmissibleGrowthAndForwardStepsPart2
import P.Vojta.T.TransferCertificateCoreStatements

section

noncomputable section
namespace ArithmeticCore.V.FourPointHypotheses
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials NumberField Module StatementData ArithmeticCore.UniformSelection.WittPolynomialInputs ArithmeticCore.V.QuotientAndDeterminantSizeBounds ArithmeticCore.V.Vojta ArithmeticCore.V.Vojta.TransferCertificate
open ArithmeticCore.V.PeriodRepresentation
open ArithmeticCore.HeightElimination (logHouse onePlusLogAbsDiscriminant)
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure)
open Fintype (card)
variable (a : ℕ) (G : ℕ → ℕ)

section Rational
open MvPolynomial

def scaledWittEval {p : ℕ} [Fact p.Prime] {n : ℕ} {ζ S : Type} [CommRing S] [Algebra (PrimeFieldClosure p) S] (β : WittVector p S)
    (R : CoordPolynomial (PrimeFieldClosure p) fun _ : ζ => n) (z : CoordinateFamily p ζ S) : S := β.coeff 0 ^ p ^ (n - 1) * ev (PrimeFieldClosure p) _ z R

def HasWeightedPeriodRepresentation {γ σ ν ζ φ : Type} (𝒜 : PeriodRepresentation γ (σ ⊕ ν) ζ φ) (p : ℕ) [Fact p.Prime] (n k e : ℕ)
    (c : γ → WittVector p (PrimeFieldClosure p)) : Prop :=
  ∃ (m : ℕ) (A : Fin m → CoordPolynomial (PrimeFieldClosure p) fun _ : σ => n) (R : Fin m → φ → CoordPolynomial (PrimeFieldClosure p) fun _ : ζ => n)
    (h : MvPolynomial σ (PrimeFieldClosure p)), h ≠ 0 ∧ h.totalDegree ≤ e ∧ (∀ i, A i ∈ weightAtMost p _ _ 1 k ∧ ∀ f, R i f ∈ weightAtMost p _ _ 1 k) ∧
    ∀ (S : Type) [Field S] [IsAlgClosed S] [Algebra (PrimeFieldClosure p) S] (x : CoordinateFamily p (σ ⊕ ν) S) (Θ : WittVector p S)
      (β : φ → WittVector p S) (Z : φ → CoordinateFamily p ζ S), let c' := fun g => WittVector.map (algebraMap (PrimeFieldClosure p) S) (c g)
      (evalParamsVars c' x 𝒜.D).coeff 0 ≠ 0 → evalCoeffPoly c' x Θ 𝒜.W = 0 →
      (∀ f i, evalParamsVars c' x 𝒜.D * Z f i = evalCoeffPoly c' x Θ (𝒜.z f i)) →
      (∀ f, evalParamsVars c' x 𝒜.D * β f = evalCoeffPoly c' x Θ (𝒜.β f)) →
      ∃ q : Fin m → S, (∀ i f, q i = scaledWittEval (β f) (R i f) (Z f)) ∧
        ev (PrimeFieldClosure p) _ (fun l => x (.inl l)) (wittFrobeniusSubstitution p (fun _ : σ => n) _ h) =
          ∑ i, ev (PrimeFieldClosure p) _ (fun l => x (.inl l)) (A i) * q i

def PeriodTransferBound (q : ℕ → Prop) : Prop :=
  ∀ (γ σ ν ζ φ : Type) [Fintype γ] [Fintype σ] [Fintype ν] [Fintype ζ] [Fintype φ] (𝒜 : PeriodRepresentation γ (σ ⊕ ν) ζ φ)
    (I : Ideal (MvPolynomial γ ℤ)) (n k e d g Q : ℕ) (δ C r : ℝ), q 𝒜.W.natDegree → 0 < n → n + card σ + d ≤ a →
    𝒜.Unramified2 I → (∀ (p : ℕ) [Fact p.Prime], k < p → ∀ c, VanishesOnIdeal I c → HasWeightedPeriodRepresentation 𝒜 p n k e c) →
    k + e + card γ + card ν + card ζ + card φ ≤ g → periodRepresentationBound g 𝒜 → 1 ≤ g * δ → C ≤ g → 1 ≤ (Q + 1) * r →
      ∃ ρ : ℝ, 1 ≤ (Q + 2) ^ G g * ρ ∧ PeriodSmallAuxPolynomialBound 𝒜 I d e δ C r ρ

def UniformNumberFieldPrimeSelectionBound : Prop := ∀ (d : ℕ) (ι κ : Type) [Fintype ι] [Fintype κ] (n s y k : ℕ),
  d + card ι + card κ + n + s ≤ y → y ≤ k → 0 < n → NumberFieldPrimeSelectionBound d ι κ n s k ((k + 2) ^ G y) ((k + 2) ^ G y)

def UniformAuxiliaryVanishing : Prop := ∀ (d : ℕ) (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ), 0 < n → 0 < k →
  ∃ ρ : ℝ, 1 ≤ (k + 2) ^ G (d + card ι + card κ + n + s) * ρ ∧
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
  ∀ (J : ℝ) (z : ι → 𝓞 F) (r : κ → MvPolynomial ι (𝓞 F)) (u : ℕ → ι) (g : ℕ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (M : ℤ),
    onePlusLogAbsDiscriminant F ≤ ρ * J → (∀ l, logHouse (z l) ≤ τ l * J ∧ τ l ≤ k) →
    (∀ i, (r i).totalDegree ≤ k ∧ (∀ a, logHouse ((r i).coeff a) ≤ ρ * J) ∧ eval z (r i) = 0) →
    (∀ j < s, g j ≤ k ∧ 0 ≤ γ j ∧ γ j + 1 / k ≤ g j * (integerLogHeight (Algebra.norm ℤ (z (u j))) / J)) → M ≠ 0 → integerLogHeight M ≤ k * J →
    ∃ (p : ℕ) (_ : Fact p.Prime) (σ : Fin d → (𝓞 F →+* WittVector p (PrimeCoordinates.PrimeFieldClosure p))), ¬ (p : ℤ) ∣ M ∧ k < p ∧
      (∀ x, ∏ i, σ i x = ((Algebra.norm ℤ x : ℤ) : WittVector p (PrimeCoordinates.PrimeFieldClosure p))) ∧
      ∀ Q ∈ null (ι := ι × Fin d) (κ := κ × Fin d) (φ := Unit) p (PrimeCoordinates.PrimeFieldClosure p) n k
        (fun q => eval₂ ((WittVector.map C).comp (σ q.2))
          (fun l => wittVariables p (fun _ : ι × Fin d => n) (PrimeCoordinates.PrimeFieldClosure p) (l, q.2)) (r q.1))
        (fun q => τ q.1) γ (fun j _ => (∏ i, wittFrobeniusSubstitution p _ _ (X (u j, i))) ^ g j) s,
        ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι × Fin d => n) (fun q => σ q.2 (z q.1)) Q = 0

def WeightedHomogeneousRelationBound : Prop := ∀ (γ α β σ : Type) [Fintype γ] [Fintype α] [Fintype β] [Fintype σ]
  (den : MvPolynomial (γ ⊕ α) ℤ) (num : β → MvPolynomial (γ ⊕ α) ℤ) (e : σ → α) (u : α) (n k d b a' κ E g Q : ℕ)
  (r : ℝ), card σ + d ≤ a → 0 < n → n + k + d + b + a' + κ + E + card γ + card α + card β + card σ ≤ g → Bounded2 g den →
  (∀ l, Bounded2 g (num l)) → 1 ≤ (Q + 1) * r → ∃ ρ : ℝ, 1 ≤ (Q + 2) ^ G g * ρ ∧
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ (J γ' : ℝ) (c : γ → 𝓞 F) z τ M,
    BoundedRationalSpecialization den num k ρ J c z τ M → 0 ≤ γ' → (d * γ' + 1) * J ≤ b * integerLogHeight (Algebra.norm ℤ (z (.inl u))) →
    (∀ (p : ℕ) [Fact p.Prime], k < p → ¬ (p : ℤ) ∣ M → ∀ s : 𝓞 F →+* WittVector p (PrimeCoordinates.PrimeFieldClosure p),
      denominatorFrobeniusPower p _ n (β := β) (specialize (s ∘ c) den) ≠ 0 →
      IsLiftData p _ n (specialize (s ∘ c) den) (fun l => specialize (s ∘ c) (num l)) e u τ γ' b a' κ E k) →
    hasSmallHomogeneousRelation κ (r * J) fun i => z (.inl (e i))

def HomogeneousRelationBound : Prop := ∀ (γ α β σ : Type) [Fintype γ] [Fintype α] [Fintype β] [Fintype σ]
  (den : MvPolynomial (γ ⊕ α) ℤ) (num : β → MvPolynomial (γ ⊕ α) ℤ) (e : σ → α) (u : α) (n k d κ g Q : ℕ) (r : ℝ),
  card σ + d ≤ a → 0 < n → 0 < k → n + k + d + κ + card γ + card α + card β + card σ ≤ g → Bounded2 g den →
  (∀ l, Bounded2 g (num l)) → 1 ≤ (Q + 1) * r → ∃ ρ : ℝ, 1 ≤ (Q + 2) ^ G g * ρ ∧
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ (J γ' : ℝ) (c : γ → 𝓞 F) z τ M,
    BoundedRationalSpecialization den num k ρ J c z τ M → 0 ≤ γ' → (d * γ' + 1 / k) * J ≤ integerLogHeight (Algebra.norm ℤ (z (.inl u))) →
    (∀ (p : ℕ) [Fact p.Prime], k < p → ¬ (p : ℤ) ∣ M → ∀ s : 𝓞 F →+* WittVector p (PrimeCoordinates.PrimeFieldClosure p),
      WeightedCopyFamily p _ n (specialize (s ∘ c) den) (fun l => specialize (s ∘ c) (num l)) e u τ γ' κ k) →
    hasSmallHomogeneousRelation κ (r * J) fun i => z (.inl (e i))

def LinearPeriodQuotientReduction : Prop := ∀ (γ σ ν ζ φ : Type) [Fintype σ] [Fintype ν] [Fintype ζ] [Fintype φ] [Nonempty φ]
  (𝒜 : PeriodRepresentation γ (σ ⊕ ν) ζ φ) (n k e g : ℕ) den cof num, 0 < n → 𝒜.W.natDegree = 1 → QuotientRepresentation 𝒜 (n * k) e den cof num →
  n + k + e + card σ + card ν + card ζ + card φ ≤ g → periodRepresentationBound g 𝒜 → Bounded2 g den → Bounded2 g cof →
  (∀ l, Bounded2 g (num l)) → ∀ (p : ℕ) [Fact p.Prime] (c' : Option γ → WittVector p (PrimeCoordinates.PrimeFieldClosure p))
    (c : γ → WittVector p (PrimeCoordinates.PrimeFieldClosure p)), (∀ g, c' (some g) = c' none * c g) → HasWeightedPeriodRepresentation 𝒜 p n k e c →
    ∀ (τ : GridBoundary (σ ⊕ ν) φ ⊕ ExceptionalFamily ζ φ → ℝ) (s s' : ℝ), 0 ≤ s → (∀ f, τ (.inl (GridBoundary.boundaryFactor f true)) ≤ s ∧
      τ (.inl (.inr (.inl (f, 2)))) ≤ s' ∧ ∀ i, τ (.inr (some (f, true, i))) ≤ s) →
    ∀ k'' ≥ G g, WeightedCopyFamily p _ n (specialize c' den) (fun l => specialize c' (num l)) GridBoundary.coordIndex4 (.inr (.inr 0)) τ
      (τ (.inl (.inr (.inr 1))) + s' + (n * k : ℕ) * s) e k''

def BoundedFrobeniusDerivativeRepresentation : Prop := ∀ s n k : ℕ, s + n ≤ a → 0 < n → ∃ e ≤ G k, ∀ (p : ℕ) [Fact p.Prime], e < p →
  ∀ (K : Type) [Field K] [CharP K p] [Infinite K] (Q : WittCoordinatePolynomial K n (Fin s)), Q ≠ 0 → Q ∈ weightAtMost p _ K 1 k →
    ∃ (m : ℕ) (J : Fin m → WittMultiIndex fun _ : Fin s => n) (A : Fin m → WittCoordinatePolynomial K n (Fin s)) (h : MvPolynomial (Fin s) K),
      h ≠ 0 ∧ h.totalDegree ≤ e ∧ wittFrobeniusSubstitution p _ K h = ∑ i, A i * D p K (J i) Q ∧
      ∀ i, indexWeight p 1 (J i) ≤ (2 * (s + 1) * n : ℕ) ∧ A i ∈ weightAtMost p _ K 1 e

end Rational

section Covers
open Polynomial

def WeightedRootBound : Prop := ∀ N c n : ℕ, n ≤ a → ∃ c' ≤ G (N + c), ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K]
  [CharP K p]
  (η S : Type) [CommRing S] [Algebra K S] (x : η → WittVector p S) (g : (WittVector p S)[X]) (θ : WittVector p S)
  (u : S), g.natDegree ≤ N → (∀ k, WittWeightBound p K n x c (g.coeff k)) → g.eval θ = 0 →
    u * ((derivative g).eval θ).coeff 0 = 1 → WittWeightBound p K n x c (WittVector.teichmuller p (θ.coeff 0)) →
    WittWeightBound p K n x c (WittVector.teichmuller p u) → WittWeightBound p K n x c' θ

def WeightedWittSumBound : Prop := ∀ N M n k : ℕ, n ≤ a → 0 < n → ∃ E k' : ℕ, E + k' ≤ G (N + M + k) ∧ 0 < E ∧
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K]
  [CharP K p] (η ζ Ω : Type) [Field Ω] [Algebra K Ω] (x : η → WittVector p Ω) (ε : Fin N → WittVector p Ω)
  (Z : Fin N → ζ → WittVector p Ω) (b : ζ → Fin (M + 1) → η) (R : CoordPolynomial K fun _ : ζ => n),
    (∀ i, (lossWeight ε i).coeff 0 ≠ 0) → (∀ j < N, ∃ l, (∏ i, (X - C (ε i))).coeff j = x l) →
    (∀ i w, ε i ^ M * Z i w = ∑ j, x (b w j) * ε i ^ (M - j)) → R ∈ weightAtMost p _ K 1 k →
    ∑ i, (lossWeight ε i ^ E).coeff 0 ^ p ^ (n - 1) * ev K _ (Z i) R ∈ evalSpace p K n x k'

def LevelDescentBound : Prop := ∀ N M n k : ℕ, n ≤ a → 0 < n → ∃ E k' : ℕ, E + k' ≤ G (N + M + k) ∧ 0 < E ∧ k ≤ k' ∧
  ∀ (γ σ ν ζ φ : Type) [Fintype φ] [Nonempty φ] (𝒜 : PeriodRepresentation γ (σ ⊕ ν) ζ φ) (I : Ideal (MvPolynomial γ ℤ)) τ ℬ,
    𝒜.W.natDegree = N → (∀ f, (𝒜.β f).natDegree ≤ M ∧ ∀ i, (𝒜.z f i).natDegree ≤ M) → 𝒜.Unramified2 I → RepresentsLossWeightPowerSum E τ →
    IsTrivialReduction 𝒜 M τ ℬ → ∀ (p : ℕ) [Fact p.Prime] (c : γ → WittVector p (PrimeFieldClosure p)) (e : ℕ), VanishesOnIdeal I c →
      HasWeightedPeriodRepresentation 𝒜 p n k e c → HasWeightedPeriodRepresentation ℬ p n k' e c
end Covers

def holdsAfterForwardStep (P : (ℕ → ℕ) → Prop) : Prop := ∀ a G G', ForwardStep a G G' → P G'

structure ArithmeticBoundInputs : Prop where
  height : holdsAfterForwardStep QuotientHeightBound
  specializationHeight : holdsAfterForwardStep SpecializationDegreeAndLogHouseBounds
  residue : holdsAfterForwardStep ReducedRepresentativeLogHouseBound
  short : holdsAfterForwardStep smallIndependentRowsBound
  algebra : holdsAfterForwardStep WittDeterminantCoeffZeroVanishing
  wittMembership : holdsAfterForwardStep WeightedCopyAuxiliarySubspaceBound
  merge : holdsAfterForwardStep AuxiliaryLinearCombinationNormBound
  jacobianMatrix : holdsAfterForwardStep LinearPeriodPolynomialEncodingBound
  weights : holdsAfterForwardStep RootDerivativePowerSumBound
  base : holdsAfterForwardStep LevelDownwardClosureBound
  hInputFamily : holdsAfterForwardStep WittCoordinatePerturbationBound
  input : holdsAfterForwardStep LinearPeriodQuotientReduction

def UniformAuxiliaryVanishingReduction : Prop := ∀ a G G', ForwardStep a G G' → UniformNumberFieldPrimeSelectionBound G → UniformAuxiliaryVanishing G'
def WeightedHomogeneousRelationReduction : Prop := ∀ a G G', ForwardStep a G G' → (∀ b Q, G (b + Q) ≤ (Q + 2) ^ G b) → UniformAuxiliaryVanishing G →
  WittDeterminantCoeffZeroVanishing G → smallIndependentRowsBound G → SpecializationDegreeAndLogHouseBounds G → WeightedHomogeneousRelationBound a G'
def DenominatorProductBound : Prop := ∀ a G G', ForwardStep a G G' → WeightedCopyAuxiliarySubspaceBound G → SpecializationDegreeAndLogHouseBounds G → WeightedHomogeneousRelationBound a G →
  HomogeneousRelationBound a G'
def DegreeOnePeriodReduction : Prop := ∀ a G G', ForwardStep a G G' → HomogeneousRelationBound a G → AuxiliaryLinearCombinationNormBound G → LinearPeriodPolynomialEncodingBound G →
  LinearPeriodQuotientReduction G → SpecializationDegreeAndLogHouseBounds G → QuotientHeightBound G → PeriodTransferBound a G' (· = 1)
def WeightedRootBoundOfForwardStep : Prop := ∀ a G G', ForwardStep a G G' → WeightedRootBound a G'
def WeightedSumFromRootBound : Prop := ∀ a G G', ForwardStep a G G' → WeightedRootBound a G → WeightedWittSumBound a G'
def LevelDescentFromWeightedSum : Prop := ∀ a G G', ForwardStep a G G' → WeightedWittSumBound a G → LevelDescentBound a G'
def PeriodDegreeReduction : Prop := PeriodTransferOfLevelDownwardClosure → ∀ a G G', ForwardStep a G G' → RootDerivativePowerSumBound G → LevelDownwardClosureBound G →
  LevelDescentBound a G → PeriodTransferBound a G (· = 1) → PeriodTransferBound a G' fun _ => True
def IteratedBaseGrowthAddBound : Prop := ∀ a i b Q, (baseGrowth a)^[i + 1] (b + Q) ≤ (Q + 2) ^ (baseGrowth a)^[i + 1] b

end ArithmeticCore.V.FourPointHypotheses
