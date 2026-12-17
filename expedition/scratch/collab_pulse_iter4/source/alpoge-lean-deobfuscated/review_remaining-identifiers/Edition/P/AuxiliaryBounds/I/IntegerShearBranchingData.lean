/- Reading edition
Defines integer SL2 matrix families with pairwise independent first rows and bounded
entries, their branch points over algebraic closures of prime fields, the averaged
branching operator, and threshold, averaging and shear conditions for profiles.
-/

module
public import P.AuxiliaryBounds.W.WeightedRationalApproximationConditions
public import P.ZeroEstimates.T.ThresholdIterationDefinitions
public import P.PrimeCoordinates.C.ChartSupportFrobeniusData

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

structure ModularBranchData (A : ArithmeticModel) (Hn : ℕ) (t₀ lam σ : ℝ) where
  k : ℕ
  mappedLift : Fin k → Matrix (Fin 2) (Fin 2) ℤ
  det_eq : ∀ v, (mappedLift v).det = 1
  pairwise_first_rows_independent : Pairwise fun v v' : Fin k => mappedLift v 0 0 * mappedLift v' 0 1 ≠ mappedLift v 0 1 * mappedLift v' 0 0
  sup_le : ∀ v, matrixHeight (mappedLift v) ≤ Hn
  pathIdentity : (k : ℝ) * t₀ = lam
  scaledPartitionFamily : Fin k → PartitionPath CoordSlot
  secondPath : Fin k → PartitionPath CoordSlot
  plus : ∀ v, (scaledPartitionFamily v).IsFinitelyAdapted ∧ (secondPath v).IsFinitelyAdapted
  norm_le_of_boundedBy : ∀ v, norm2 (A.F (scaledPartitionFamily v)) ≤ σ ∧ norm2 (A.F (secondPath v)) ≤ σ
  read : ∀ v, mappedLift v 0 1 ≠ 0

namespace ModularBranchData
variable {A : ArithmeticModel} {Hn : ℕ} {t₀ lam σ : ℝ} (D : ModularBranchData A Hn t₀ lam σ)

open Classical in
def branchSpace (P : Nat.Primes) (v : Fin D.k) : OnePoint (algClosureZMod P) :=
  if ((D.mappedLift v 0 0 : ℤ) : algClosureZMod P) = 0 then OnePoint.infty
  else ((-((D.mappedLift v 0 1 : ℤ) : algClosureZMod P) / ((D.mappedLift v 0 0 : ℤ) : algClosureZMod P) : algClosureZMod P) : OnePoint (algClosureZMod P))

def Good (P : Nat.Primes) : Prop :=
  Function.Injective (D.branchSpace P) ∧ ∀ v, D.branchSpace P v ≠ ((0 : algClosureZMod P) : OnePoint (algClosureZMod P))

open Classical in
def branchAverage (P : Nat.Primes) (W : EquivariantModel (algClosureZMod P)) (u : W.M.F) : W.M.F :=
  lam.toNNReal⁻¹ • supportFiberLimit (P : ℕ) (Finset.univ.image (D.branchSpace P))
    (fun x => if h : ∃ v, D.branchSpace P v = x then
      t₀.toNNReal • ((u ⊞₂ W.F (D.scaledPartitionFamily h.choose)) ⊞₂ W.F (D.secondPath h.choose)) else 0)
    ((0 : algClosureZMod P) : OnePoint (algClosureZMod P))

end ModularBranchData

def upperThreshold2 (γ : ℝ → ℝ) (e : ℝ) (om : ℕ → ℝ → ℝ≥0) : ℕ → ℝ → ℝ≥0 :=
  fun i μ => (ThresholdIteration.upperThreshold2 (γ μ) e (fun j => (om j μ : ℝ)) i).toNNReal

def lowerThreshold2 (e : ℝ) (om : ℕ → ℝ → ℝ≥0) : ℕ → ℝ → ℝ≥0 :=
  fun i μ => (ThresholdIteration.lowerThreshold2 e (fun j => (om j μ : ℝ)) i).toNNReal

def doubleLowerThreshold (γ : ℝ → ℝ) (e : ℝ) (om : ℕ → ℝ → ℝ≥0) : ℕ → ℝ → ℝ≥0 :=
  fun i μ => (ThresholdIteration.doubleLowerThreshold (γ μ) e (fun j => (om j μ : ℝ)) i).toNNReal

def thresholdProfile (γ : ℝ → ℝ) (e : ℝ) (N : ℕ) : ℕ → ℝ → ℝ≥0 := fun i μ => (ThresholdIteration.thresholdIterate (γ μ) e N i).toNNReal

open Classical in
def HasMeanWeightTransformBound (w : Setup2) (ω : PrimeWeights2) (S : ℝ) (n : ℕ) (V : Fin 2 → SampleDomain → ℤ) (γ : ℝ → ℝ) (e : ℝ) (i₀ : ℕ)
    (o : ℝ) (Hn : ℕ) (t₀ lam σ : ℝ) : Prop :=
  ∀ om : ℕ → ℝ → ℝ≥0, IsDecreasingProfile i₀ om → (∀ i μ, (om i μ : ℝ) ≤ S) →
    (∀ i μ, (om i μ : ℝ) ≤ om (i + 1) μ + max (γ μ) 0) →
    (∀ i μ μ', 0 < μ → 0 < μ' → |(om i μ : ℝ) - om i μ'| ≤ S * |Real.log μ - Real.log μ'|) →
    ∃ (Θ : Type) (_ : Fintype Θ) (_ : Nonempty Θ) (D : Θ → ModularBranchData w.A Hn t₀ lam σ), ∀ P ∈ ω.S,
      ((Finset.univ.filter fun θ => ¬ (D θ).Good P).card : ℝ) / Fintype.card Θ ≤ o ∧
      ∃ E : Fin 2 → SampleDomain → ZMod ((P : ℕ) ^ n), Bounds5 (tau2 S) E V ∧
        (∑ θ, if (D θ).Good P then
            dist ((D θ).branchAverage P (w.A.res P) (w.coneSum2 P n ![om, om] E)) (w.coneSum2 P n ![upperThreshold2 γ e om, lowerThreshold2 e om] E)
          else 0) / Fintype.card Θ ≤ o

def midpointAveragingStep (w : Setup2) (ω : PrimeWeights2) (S G : ℝ) (n : ℕ) (V : Fin 2 → SampleDomain → ℤ) : Prop :=
  ∀ (a c : ℕ → ℝ → ℝ≥0) (B e : ℝ), IsDecreasingProfile n a → IsDecreasingProfile n c → (∀ i μ, (a i μ : ℝ) ≤ S) → c ≤ a →
    B ≤ G → e ≤ 1 → w.HasWeightedApprox ω S n (fun _ => ![a, c]) V B e →
      w.HasWeightedApprox ω S n (fun _ => ![fun i μ => (a i μ + c i μ) / 2, fun i μ => (a i μ + c i μ) / 2]) V (B + S ^ 30)
        (e + 2 / S)

def pairToSingleModulus (w : Setup2) (ω : PrimeWeights2) (S G : ℝ) (n : ℕ) (V : Fin 2 → SampleDomain → ℤ) (q : ℕ) [NeZero q] : Prop :=
  ∀ (a c : ℕ → ℝ → ℝ≥0) (B e : ℝ), IsDecreasingProfile n a → IsDecreasingProfile n c → (∀ i μ, (a i μ : ℝ) ≤ S) → c ≤ a →
    B ≤ G → e ≤ 1 → w.HasWeightedApprox ω S n (fun _ => ![a, c]) V B e →
      w.Has2 ω S n (fun _ _ => a) (fun _ : Unit => q) (B + S ^ 30) (e + 1 / S)

def shearCompatiblePair (ω : PrimeWeights2) (S : ℝ) (n : ℕ) (V : Fin 2 → SampleDomain → ℤ) (q : ℕ) [NeZero q] (multiplier3 : ℕ) : Prop :=
  (∃ U : SampleDomain → ZMod q, Uniform2 U ∧ V 0 = lift2 U) ∧
    (∃ g : RenamingGroup, rename2 g (V 0) = (fun o => V 0 o + (multiplier3 : ℤ) * V 1 o) ∧ rename2 g (V 1) = fun o => -V 1 o) ∧
    ∀ P ∈ ω.S, ¬ (P : ℕ) ∣ multiplier3 ∧
      ∃ E : Fin 2 → SampleDomain → ZMod ((P : ℕ) ^ n), Bounds5 (tau2 S) E V ∧ Indep (E 1) (pair2 (V 0) (E 0))

end ZeroEstimates
