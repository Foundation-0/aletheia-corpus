/- Reading edition
Records the parameter data for the zero-density argument, the uniform rational approximant
hypothesis, per-prime local data convertible into a local cover, and the refined setup
collecting discriminant, prime and scale constraints.
-/

module

public import P.Zeta.D.DepthProfileConstructionStatements
public import P.Zeta.C.ConjugateBoxSumApproximation
public import P.Zeta.L.LocalSequenceCoverStructure
public import P.Zeta.I.ImportedHeightTransferSites
public import P.Zeta.C.ComplementProfileBlocks
public import P.ZeroEstimates.A.ApproximationExistenceAndDepthStep

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace ZetaTheory

open ZeroEstimates ZeroEstimates.Field AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

variable (L : Type) [Field L] [NumberField L] [IsGalois ℚ L]

structure ZeroDensityData (β₀ A a : ℝ) (c : ℕ) (B : ℝ) where
  x : ℝ
  η : ℝ
  K : ℕ
  w : ZeroEstimates.Field.Quantitative2.Setup2 L
  sc : InfiniteDepthScaling
  h : ℝ
  q : ℕ
  qNeZero : NeZero q
  N : ℕ
  I : ℕ
  matrixBlock : Fin N → Fin I
  start : Fin N → ℕ
  num : Fin N → ℕ
  ψ : Fin N → (L ≃ₐ[ℚ] L) → ℕ → ℕ
  D : ℝ
  J : ∀ ν : Fin N, w.VanishingWeightsFamily sc ((fun _ => q) ν) fun τ' =>
    WeightSystem.toBoundedStep (WeightSystem.indicatorBelow (reversedProfile K (start ν) (ψ ν τ'))) h η
  hEtaLower4 : x ^ (-a) ≤ η
  etaLe : η ≤ 1 / 50
  primeField : (K : ℝ) * η = Real.log x
  hSieve2 : FieldScaleHypotheses w c B x sc h
  xsq_le_log : x ^ 2 ≤ Real.log q
  log_two_mul_cube_le : Real.log q ≤ 2 * x ^ 2
  hNLeTwoTheta : (N : ℝ) ≤ x ^ a
  index_le_pow : (I : ℝ) ≤ x ^ a
  card_fiber_le : ∀ b, ((Finset.univ.filter fun ν => matrixBlock ν = b).card : ℝ) ≤ x
  psi_le_num : ∀ ν τ j, ψ ν τ j ≤ num ν
  num_le : ∀ ν, (num ν : ℝ) ≤ x
  ψ_zero : ∀ ν τ (j : ℕ), β₀ < ((j : ℝ) + 1) * η → ψ ν τ j = 0
  hStartLe : ∀ ν, (start ν : ℝ) * η + β₀ ≤ Real.log x
  pairwise_first_rows_independent : ∀ ν ν', ν ≠ ν' → matrixBlock ν = matrixBlock ν' → ∀ τ, (∃ j, ψ ν τ j ≠ 0) → (∃ j, ψ ν' τ j ≠ 0) →
    (start ν : ℝ) * η + β₀ < start ν' * η ∨ (start ν' : ℝ) * η + β₀ < start ν * η
  hChoice4 : @conjugateBoxSumApprox L _ _ _ w (Fin N) _ _ sc (fun _ => q) (fun _ => qNeZero) _ J (x ^ a) D (x ^ (-A))


def HasApproximantsUniform (c₁ c : ℕ) : Prop :=
  ∀ (w : ZeroEstimates.Field.Quantitative2.Setup2 L) (β : L ≃ₐ[ℚ] L) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint), w.HasWitnessAtScale c sc g sc.T →
    ∀ (a : ℕ → ℝ → ℝ≥0) (q : ℕ) [NeZero q], IsDecreasingProfile sc.n a → g.IsBandConstant a → (∀ m μ, a m μ ≤ 1) →
      sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ q → (q : ℝ) ≤ Real.exp sc.T →
      Nonempty (w.RationalApproximantFamily sc.ω β q sc.n a (sc.T ^ c) (g.β * sc.T ^ c) (sc.T ^ c₁)⁻¹ (sc.T ^ (4 * c₁ + 4))⁻¹
        (sc.T ^ c₁)⁻¹)

def HasApproximants (w : ZeroEstimates.Field.Quantitative2.Setup2 L) (c₁ c : ℕ) : Prop :=
  ∀ (β : L ≃ₐ[ℚ] L) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint), w.HasWitnessAtScale c sc g sc.T →
    ∀ (a : ℕ → ℝ → ℝ≥0) (q : ℕ) [NeZero q], IsDecreasingProfile sc.n a → g.IsBandConstant a → (∀ m μ, a m μ ≤ 1) →
      sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ q → (q : ℝ) ≤ Real.exp sc.T →
      Nonempty (w.RationalApproximantFamily sc.ω β q sc.n a (sc.T ^ c) (g.β * sc.T ^ c) (sc.T ^ c₁)⁻¹ (sc.T ^ (4 * c₁ + 4))⁻¹
        (sc.T ^ c₁)⁻¹)

theorem exists_approximant_constant (hH : ZeroEstimates.Field.Quantitative2.BandApproximantExists L) (c₁ : ℕ) : ∃ c, HasApproximantsUniform L c₁ c := hH c₁

variable {L}

structure PrimeLocalData (w : ZeroEstimates.Field.Quantitative2.Setup2 L) (sc : InfiniteDepthScaling) (B : ℝ) (depth6 : ℕ) (ℛ : RealizationSystem w sc depth6 B) (Z : ℝ)
    (cp : PermutingSymmetry w.toExt) (p : Place2 L) (S : ImportedHeightTransferSite w.toLocalExpansionData cp p) where
  primeBound : 5 ≤ (p.1.P : ℕ)
  pow_le : ((p.1.P : ℕ) : ℝ) ^ Fintype.card w.D ≤ Z
  Frame2 : L ≃ₐ[ℚ] L
  frob : ∀ a : 𝓞 L, p.1.ι (Frame2 • a) = p.1.ι a ^ (p.1.P : ℕ)
  g : ExtendedGridPoint
  width_params_exist : w.HasBalancedWitness depth6 sc g
  hAdmit : g.β * sc.T ≤ B
  hKLe12 : (g.K : ℝ) ≤ Z
  scaled_bound_le : Real.exp (g.K * g.η) ≤ Z
  N₁ : ℕ
  m₁ : ℕ
  index7 : ℕ
  hFiberCondition : 2 ≤ N₁
  hFiberBound2 : 1 ≤ m₁
  hFiberRange : m₁ ≤ index7
  hFiberEstimate : (N₁ : ℝ) * g.η ≤ 1 / 50
  clippedFloor : (N₁ : ℝ) * m₁ * g.η = Real.log (p.1.P : ℕ)
  primeField : g.K = N₁ * index7
  υ : ℕ
  hLoLower : sc.lo ^ 2 ≤ ((p.1.P : ℕ) : ℝ) ^ υ
  hLoUpper : ((p.1.P : ℕ) : ℝ) ^ υ ≤ (p.1.P : ℕ) * sc.lo ^ 2
  γ : ℝ
  hRadiusPos5 : 0 < γ
  indep : Indep S (gatheredPairSet ℛ g) (g.β * Z).toNNReal sc.T γ

def PrimeLocalData.toLocalSequenceCover2 {w : ZeroEstimates.Field.Quantitative2.Setup2 L} {sc : InfiniteDepthScaling} {B : ℝ} {depth6 : ℕ} {ℛ : RealizationSystem w sc depth6 B} {Z : ℝ}
    (hundred_le : 100 ≤ Z) (scale_le_S : w.supportedSet ^ 10 ≤ Z) (hZLeNPrime : Z ≤ sc.n) (hLoPrimeBound : Real.log sc.lo ≤ Real.sqrt Z)
    (degreeBound11 : Real.log sc.Y ≤ Real.sqrt Z) {cp : PermutingSymmetry w.toExt} {p : Place2 L} {S : ImportedHeightTransferSite w.toLocalExpansionData cp p}
    (E : PrimeLocalData w sc B depth6 ℛ Z cp p S) : ZeroDensityData2 L where
  w := w
  sc := sc
  B := B
  depth6 := depth6
  ℛ := ℛ
  Z := Z
  hundred_le := hundred_le
  scale_le_S := scale_le_S
  hZLeNPrime := hZLeNPrime
  hLoPrimeBound := hLoPrimeBound
  degreeBound11 := degreeBound11
  p := p
  primeBound := E.primeBound
  pow_le := E.pow_le
  Frame2 := E.Frame2
  frob := E.frob
  g := E.g
  width_params_exist := E.width_params_exist
  hAdmit := E.hAdmit
  hKLe12 := E.hKLe12
  scaled_bound_le := E.scaled_bound_le
  N₁ := E.N₁
  m₁ := E.m₁
  index7 := E.index7
  hFiberCondition := E.hFiberCondition
  hFiberBound2 := E.hFiberBound2
  hFiberRange := E.hFiberRange
  hFiberEstimate := E.hFiberEstimate
  clippedFloor := E.clippedFloor
  primeField := E.primeField
  υ := E.υ
  hLoLower := E.hLoLower
  hLoUpper := E.hLoUpper
  cp := cp
  S := S
  γ := E.γ
  hRadiusPos5 := E.hRadiusPos5
  indep := E.indep


structure RefinedSetup {β₀ A a : ℝ} {c : ℕ} {B : ℝ} (Support2 : ZeroDensityData L β₀ A a c B) (K₀ Q cH windowProfileFamily2 bound5 upperExponent : ℕ) where
  I_pos : 1 ≤ Support2.I
  hAOne8 : 12 ≤ A
  ha0_2 : 0 ≤ a
  hBeta0Pos : 0 < β₀
  hBetaLe11 : β₀ ≤ 1 / 10
  hQK0 : Q ≤ K₀
  hDiscrLe : |NumberField.discr L| ≤ K₀
  hNotDvd5 : ¬ (Q : ℤ) ∣ NumberField.discr L
  exists_nondegenerate_residue_approx : HasApproximants L Support2.w 20 cH
  hOneLeCH : 1 ≤ cH
  hCHLeC : cH ≤ c
  hXPowLeT : (Support2.x ^ (a + 12)) ^ (cH + 1) ≤ Support2.sc.T
  hQPrime : Q.Prime
  hFiveLeQ : 5 ≤ Q
  M₀ : ℕ
  hMZeroPos : 0 < M₀
  hEtaDivLower : Support2.η * Support2.x ^ (-7 : ℝ) ≤ Support2.η / M₀
  hEtaDivUpper : Support2.η / M₀ ≤ Support2.η * Support2.x ^ (-6 : ℝ)
  q₀ : ℕ
  hqZeroPrime : q₀.Prime
  hValOne12 : frobeniusShare L 1 q₀ = 1
  hqZeroLower : Support2.x ^ ((a + 12) * cH + 10 * (a + 8)) ≤ q₀
  hLogQBound5 : (q₀ : ℝ) ≤ 2 * Support2.x ^ ((a + 12) * cH + 10 * (a + 8))
  Z : ℝ
  hZLower : (q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) * Support2.x ^ (4 * (a + 30)) ≤ Z
  hZLe9 : Z ≤ Support2.x ^ (40 * Fintype.card (L ≃ₐ[ℚ] L) * ((a + 12) * cH + 11 * (a + 31)))
  hundred_le : 100 ≤ Z
  sc' : InfiniteDepthScaling
  B' : ℝ
  depth6 : ℕ
  ℛ : RealizationSystem Support2.w sc' depth6 B'
  hTPrimeEq : sc'.T = Z ^ windowProfileFamily2
  n'_eq : sc'.n = ⌈Z⌉₊
  hOmegaPrimeEq : sc'.ω = Support2.sc.ω
  hLoPrimeEq : sc'.lo = Support2.sc.lo
  Y'_eq : sc'.Y = Support2.sc.Y
  scale_le_S : Support2.w.supportedSet ^ 10 ≤ Z
  hZLeNPrime : Z ≤ sc'.n
  hLoPrimeBound : Real.log sc'.lo ≤ Real.sqrt Z
  degreeBound11 : Real.log sc'.Y ≤ Real.sqrt Z
  hKZeroLtQZero : K₀ < q₀
  hZPowLeH : Z ^ (10 * (windowProfileFamily2 + upperExponent) + 100) ≤ Support2.h
  hTPowLe10 : sc'.T ^ 20 ≤ Support2.sc.T
  hFourLeExponent : 4 ≤ depth6
  e'_eq : sc'.e = (sc'.T ^ depth6)⁻¹
  power_bound : Support2.sc.e ≤ sc'.e / sc'.T ^ 2
  gridPoint : ExtendedGridPoint
  gridOffset : ℕ
  hGridEtaEq : gridPoint.η = Support2.η / M₀
  hGridBetaEq : gridPoint.β = Support2.h * Real.exp (-(gridOffset * (Support2.η / M₀)))
  hGridBetaLower : Support2.h * Support2.x / (Real.exp 1 * (q₀ : ℝ) ^ 2) ≤ gridPoint.β
  hGridBetaUpper : gridPoint.β ≤ Support2.h * Support2.x / (q₀ : ℝ) ^ 2
  hGridAdmissible : Support2.w.HasBalancedWitness depth6 sc' gridPoint
  hBetaTLeBPrime : gridPoint.β * sc'.T ≤ B'
  hGridKEq : gridPoint.K = gridOffset + M₀ * Support2.K
  cp : PermutingSymmetry Support2.w.toExt
  chain2 : ∀ p : Place2 L, ImportedHeightTransferSite Support2.w.toLocalExpansionData cp p
  supp : Finset (Place2 L)
  mem_supp : ∀ p : Place2 L, p ∈ supp ↔ (K₀ < (p.1.P : ℕ) ∧ (p.1.P : ℕ) ≤ q₀ ^ 2) ∨ (p.1.P : ℕ) = Q
  β : ℝ
  β_eq : β = Support2.h * Support2.x / (q₀ : ℝ) ^ 3
  γ : ℝ
  pl : ∀ p ∈ supp, PrimeLocalData Support2.w sc' B' depth6 ℛ Z cp p (chain2 p)
  hPlanBetaEq : ∀ p hp, (pl p hp).g.β = β
  hPlanGammaEq : ∀ p hp, (pl p hp).γ = γ
  hPlanNOneEq : ∀ p hp, (pl p hp).N₁ = ⌈Support2.x ^ (2 * (a + 30))⌉₊
  hPlanMOneEq : ∀ p hp, (pl p hp).m₁ = ⌈Real.log (p.1.P : ℕ) * Support2.x ^ (a + 30)⌉₊
  hExpThreshold : ∀ p hp, Support2.h * Support2.x ≤ β * Real.exp ((((pl p hp).index7 : ℝ) - (pl p hp).m₁) * (pl p hp).N₁ * (pl p hp).g.η)
  hPrevExpLt : ∀ p hp, β * Real.exp ((((pl p hp).index7 : ℝ) - 1 - (pl p hp).m₁) * (pl p hp).N₁ * (pl p hp).g.η) <
    Support2.h * Support2.x
  hPlanWithinBounds : ∀ p hp, (PrimeLocalData.toLocalSequenceCover2 hundred_le scale_le_S hZLeNPrime hLoPrimeBound degreeBound11 (pl p hp)).withinBounds bound5
  logHeight_le_bound : doubleLowerThreshold chain2 supp ≤ Real.exp (Z ^ upperExponent)
  r' : ℕ
  hqLower2 : (Q : ℝ) ^ r' * (q₀ : ℝ) ^ Support2.sc.n * Support2.sc.lo ^ 3 ≤ Support2.q
  hqUpper : Support2.q < (Q : ℝ) ^ (r' + 1) * (q₀ : ℝ) ^ Support2.sc.n * Support2.sc.lo ^ 3

namespace RefinedSetup

variable {β₀ A a : ℝ} {c : ℕ} {B : ℝ} {Support2 : ZeroDensityData L β₀ A a c B} {K₀ Q cH windowProfileFamily2 bound5 upperExponent : ℕ}
  (R : RefinedSetup Support2 K₀ Q cH windowProfileFamily2 bound5 upperExponent)

def localZeroDensityData (p : Place2 L) (hp : p ∈ R.supp) : ZeroDensityData2 L :=
  PrimeLocalData.toLocalSequenceCover2 R.hundred_le R.scale_le_S R.hZLeNPrime R.hLoPrimeBound R.degreeBound11 (R.pl p hp)

def agreeOn : ℝ := Support2.η / R.M₀

end RefinedSetup

end ZetaTheory
