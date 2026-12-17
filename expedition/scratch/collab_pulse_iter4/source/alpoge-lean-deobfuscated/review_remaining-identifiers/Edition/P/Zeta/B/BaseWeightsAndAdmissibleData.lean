/- Reading edition
Defines band-windowed weight systems, an admissible local parameter bundle, a bounded
injective lifting predicate, modular coordinate shifts, and triple index types for base
analytic estimates.
-/

module
public import P.Zeta.B.BaseGridAndFamilyConstructions
public import P.Zeta.D.DominatedValuationPredicate
public import P.Zeta.A.ActionCloseness
public import P.Zeta.P.ProfileFamilyScaleConditions

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.Base

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.Filter ZetaTheory.BlockIndex3

def twoFifths (h : ℝ) : ℝ≥0 := (2 / 5 * h).toNNReal

open Classical in
def bandBlockWeight (η : ℝ) (m i : ℕ) : WeightSystem := fun j k => if DefectVanishesOn.insideCentralWindow η k then DefectVanishesOn.shiftedRampWeight m i j k else 0

def fifthBandBlockWeight (η : ℝ) (m i : ℕ) : WeightSystem := fun j k => bandBlockWeight η m i j k / 5

structure WideScaleApproximationBounds (ce C c : ℕ) (B x : ℝ) (sc : InfiniteDepthScaling) (h η ε Θ : ℝ) (m κ kl logTwoSteps N R : ℕ) : Prop where
  scale9 : ProfileFamilyConstruction.ProfileScaleHypotheses ce c B x sc h
  hh : 0 < h
  hη : 0 < η
  eta_le_one_div_fifty : η ≤ 1 / 50
  wide : GridParameters c sc (baseGrid2 h η hh hη eta_le_one_div_fifty kl logTwoSteps) sc.T
  hInput3 : ((baseGrid2 h η hh hη eta_le_one_div_fifty kl logTwoSteps).β * sc.T) ^ c ≤ sc.G
  prime_power_scale_of_bounds : PrimePowerApproximation.isAdmissible2 sc
  hGridInvBetaLeTau : (baseGrid2 h η hh hη eta_le_one_div_fifty kl logTwoSteps).β⁻¹ ≤ sc.τ
  hTwoLeN2 : 2 ≤ sc.n
  ε_pos : 0 < ε
  epsBound : ε ≤ 1 / 10
  hKeyEq : κ = ⌈ε⁻¹ ^ 2⌉₊
  m_pos : 1 ≤ m
  mLeN : m ≤ sc.n
  hmLeTheta2 : (m : ℝ) ≤ Θ
  hKappaLeTheta : (κ : ℝ) ≤ Θ
  hInvEpsLeTheta : ε⁻¹ ≤ Θ
  hLogYLeTheta : Real.log sc.Y ≤ Θ
  theta_ge_hundred : 100 ≤ Θ
  hThetaPowBound : Θ ^ c ≤ sc.T
  hThetaLower3 : (C : ℝ) ≤ Θ
  hNLogYLeTheta : sc.n * Real.log sc.Y ≤ Θ
  hLogHTLeTheta : Real.log (h * sc.T) ≤ Θ
  hInvEtaLeTheta : η⁻¹ ≤ Θ
  hKTwoEq : logTwoSteps = ⌈Real.log 2 / η⌉₊
  kl_eq : kl = ⌈Real.log ε⁻¹ / η⌉₊
  alphaSizeBound : ((C : ℝ) / ε) ^ (2 * m) * ((κ : ℝ) * m) ^ C * sc.T ^ c ≤ N
  hNLeTwoTheta : Real.log N ≤ Θ
  radiusLower : (twoFifths h : ℝ) * Θ ^ C ≤ R

def WideScaleApproximationBounds.baseGridPoint {ce C c : ℕ} {B x : ℝ} {sc : InfiniteDepthScaling} {h η ε Θ : ℝ} {m κ kl logTwoSteps N R : ℕ}
    (hS : WideScaleApproximationBounds ce C c B x sc h η ε Θ m κ kl logTwoSteps N R) : ExtendedGridPoint :=
  baseGrid2 h η hS.hh hS.hη hS.eta_le_one_div_fifty kl logTwoSteps

def isBoundedInjectiveSet (C : ℕ) {κ m : ℕ} (𝓔 : Finset (CoordIndex2 κ m → ℤ)) (N : ℕ) : Prop :=
  𝓔.Nonempty ∧ Function.Injective (gridLiftInt 𝓔 N) ∧
    ∀ x α, |(gridLiftInt 𝓔 N x α : ℝ)| ≤ N * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C

def addLiftMod {κ m : ℕ} (𝓔 : Finset (CoordIndex2 κ m → ℤ)) (N Q : ℕ) (a : CoordIndex2 κ m → ZMod Q) (x : weightedSimplex 𝓔 N) :
    CoordIndex2 κ m → ZMod Q :=
  fun α => a α + ((gridLiftInt 𝓔 N x α : ℤ) : ZMod Q)

abbrev BlockSlotIndex (κ N n : ℕ) : Type := (Fin κ × Fin N) × Fin (n + 1)

open Classical in
def indexedBandWeight {κ N : ℕ} (η : ℝ) (n : ℕ) (α : BlockSlotIndex κ N n) : WeightSystem := fun j k =>
  if DefectVanishesOn.insideCentralWindow η k then DefectVanishesOn.shiftedRampWeight n α.2 j k else 0

end ZetaTheory.Base
