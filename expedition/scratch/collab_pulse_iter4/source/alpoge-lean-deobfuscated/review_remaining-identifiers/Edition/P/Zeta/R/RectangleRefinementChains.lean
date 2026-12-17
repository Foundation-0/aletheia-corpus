/- Reading edition
Defines chains of rectangle representations refined one Galois step at a time, the
gathered sums along a gluing chain, and the admissibility conditions relating chain size,
moduli and scale parameters.
-/

module
public import P.Zeta.D.DepthTruncatedScalesAndRealizations
public import P.Zeta.I.ImportedHeightTransferSites
public import P.ZeroEstimates.G.GaloisRectangleStepChain
public import P.ZeroEstimates.R.RecursiveModulusLiftSetup

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace ZetaTheory.SmallDigitFold
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates ZeroEstimates.Field ZeroEstimates.Field.Quantitative2

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

structure RectangleRefinementChain (g : ExtendedGridPoint) (n R : ℕ) (component2 : ℕ → (L ≃ₐ[ℚ] L)) (ϑ : ℝ) where
  S : ℕ → (L ≃ₐ[ℚ] L) → RectangleRepresentation g
  l : ℕ → ℕ
  Lw : ℕ → ℕ
  hPointwiseEq3 : ∀ r τ' i, (S r τ').φ i = 1
  stage_identity : ∀ r τ' i, (S r τ').f i ≤ n
  hGaugeCondition2 : ∀ τ' i, (S 0 τ').f i = 0
  parameter_bounds : ∀ r < R, Real.exp ((Lw r : ℝ) * g.η) ≤ ϑ
  hStepCondition2 : ∀ r < R, ∀ i, (S (r + 1) (component2 r)).f i =
    (S r (component2 r)).f i + if l r ≤ i ∧ i < l r + Lw r then 1 else 0
  hStepControl : ∀ r < R, ∀ τ', τ' ≠ component2 r → (S (r + 1) τ').f = (S r τ').f

def RectangleRefinementChain.weight3 {g : ExtendedGridPoint} {n R : ℕ} {component2 : ℕ → (L ≃ₐ[ℚ] L)} {ϑ : ℝ} (C : RectangleRefinementChain g n R component2 ϑ) (r : ℕ) : GaloisWeightFamily L :=
  fun τ' => (C.S r τ').toBoundedStep

variable {w : Setup2 L} {sc : InfiniteDepthScaling} {depth6 : ℕ} {B : ℝ}

def gatheredChainSum (ℛ : RealizationSystem w sc depth6 B) (G : ChainGluingData (w.galoisConjugateBasis 1) w.supportedSet) (a : ℕ → GaloisWeightFamily L) : w.W.M.F :=
  coneSum (Finset.range G.n) fun k => ℛ.evalOrZero (a (G.n - k)) (G.stepModulus k) (G.X k)

def gatheredMinorSum (ℛ : RealizationSystem w sc depth6 B) (G : ChainGluingData (w.galoisConjugateBasis 1) w.supportedSet) (a : ℕ → GaloisWeightFamily L) : w.W.M.F :=
  coneSum (Finset.range G.n) fun k => ℛ.evalOrZero (a (G.n - k)) (G.M k) fun o => coordReduce (w.galoisConjugateBasis 1) (G.M k) (G.largeRecursionAtLevel k o)

structure GluingChainConditions (w : Setup2 L) (G : ChainGluingData (w.galoisConjugateBasis 1) w.supportedSet) (c : ℕ) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint) (p₀ : Place2 L)
    (component2 : ℕ → (L ≃ₐ[ℚ] L)) : Prop where
  width_params_exist : w.HasBalancedWitness c sc g
  q_eq : p₀.1.P = G.q₀
  hBound28 : ∀ k < G.n, p₀.1.ι (component2 (G.n - 1 - k) • G.π k) = 0
  hLogQBound5 : ((G.q₀ : ℕ) : ℝ) ≤ sc.T
  card_le : ((G.n : ℝ) + 2) * (Fintype.card w.D : ℝ) ≤ sc.T
  hPowerLower5 : sc.T ^ c ≤ (G.u : ℝ)
  hShareLe : 8 * ((G.n : ℝ) + 1) * (Fintype.card w.D : ℝ) / G.u ≤ sc.τ
  exists_nondegenerate_residue_approx : ∀ P ∈ sc.ω.S,
    4 * ((G.n : ℝ) + 1) * (Fintype.card w.D : ℝ) * ((P : ℕ) : ℝ) ^ sc.n / (G.topModulus : ℝ) ≤ sc.τ / 8
  hScaleLeModulusPow : sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ (G.topModulus : ℝ)
  size_le : ((G.n : ℝ) + 2) * (Fintype.card w.D : ℝ) * Real.log ((G.S * G.u * G.B₀ * G.topModulus : ℕ) : ℝ) ≤ sc.T

end ZetaTheory.SmallDigitFold
