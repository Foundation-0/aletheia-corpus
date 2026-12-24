/- Reading edition
Assuming band approximants, constructs for suitable primes and coprime moduli a scaled
chain of realizations with Gram pairings bounded below and a matching initial
normalization family.
-/

module
public import P.AuxiliaryBounds.F.FieldCopySumsOverGaloisTwists
public import P.AuxiliaryBounds.G.GaloisProfileSumsAndResidueLifts
public import P.AuxiliaryBounds.Q.QuantitativeApproximantExistenceStatements
public import P.ZeroEstimates.F.FrobeniusSharesAndKernelPrimeSums
import P.AuxiliaryBounds.G.GridBandApproximantsFromIntervals
import P.AuxiliaryBounds.W.WeightedApproximantFamilies
import P.AuxiliaryBounds.G.GaloisVanishingWeightGramBounds
import P.AuxiliaryBounds.W.WindowedLiftGramEstimates
import P.AuxiliaryBounds.F.FieldApproximationBoundTransport
import P.ZeroEstimates.I.IndependentRecursiveModulusSetupExistence
import P.AuxiliaryBounds.B.BoxEstimatesForConjugateBases
import P.AuxiliaryBounds.S.SplitPrimeVanishingSequence
import P.ZeroEstimates.P.PrimePowerBudgetAllocation
import P.ZeroEstimates.P.PrimePowerBudgetGrowthBound
import P.ZeroEstimates.C.ChainScalingErrorEstimates
import P.AuxiliaryBounds.S.ScalingParameterConsequences
import P.ZeroEstimates.C.ChainGluingSizeEstimates
import P.AuxiliaryBounds.I.IntervalAndTowerStepRepresentations
import P.AuxiliaryBounds.I.InfiniteDepthScalingBounds
import P.PrimeCoordinates.F.FiniteProbabilityRenamingCouplings

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroEstimates.Field.Quantitative2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

set_option maxHeartbeats 800000 in
theorem exists_uniform_chain_realization (hH : BandApproximantExists L) (c₁ : ℕ) : ∃ c : ℕ, ∀ (w : Setup2 L) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint), w.HasBalancedWitness c sc g →
    ∀ (p₀ : Place2 L), ((p₀.1.P : ℕ) ∈ ZeroEstimates.splitPrimes L) → ((p₀.1.P : ℕ) : ℝ) ≤ sc.T →
    ∀ (R : ℕ) (τ₀ τ₁ : L ≃ₐ[ℚ] L), R ≤ sc.n + 1 → 0 < R →
    ∀ (C : ImportedChain g sc.n R τ₀ τ₁ (((p₀.1.P : ℕ) : ℝ) * (1 - 1 / sc.T))),
    ∀ (N₀ u : ℕ), 1 ≤ N₀ → Nat.Coprime N₀ (p₀.1.P : ℕ) →
      sc.T ^ c * ((p₀.1.P : ℕ) : ℝ) ^ ((R : ℝ) / (Fintype.card w.D : ℝ)) ≤ (u : ℝ) →
      sc.Y ^ sc.n * (g.β * sc.T) ^ (c * (sc.n + 2)) ≤ ((N₀ * u : ℕ) : ℝ) →
      (Fintype.card w.D : ℝ) * Real.log ((N₀ * u : ℕ) : ℝ) ≤ sc.T →
    ∃ (sc' : InfiniteDepthScaling) (G : ChainGluingData (w.galoisConjugateBasis 1) w.supportedSet) (hR : G.n = R) (G₀ e₀ ε₀ κ : ℝ)
      (iteratedData : ∀ r k (τ' : L ≃ₐ[ℚ] L), w.RationalApproximantFamily sc'.ω τ' (G.stepModulus k) sc'.n (C.S r τ').toBoundedStep G₀ G₀ e₀ sc'.τ ε₀)
      (levelData5 : ∀ r k (τ' : L ≃ₐ[ℚ] L), w.RationalApproximantFamily sc'.ω τ' (G.M k) sc'.n (C.S r τ').toBoundedStep G₀ G₀ e₀ sc'.τ ε₀),
      G.AdmissibleScale w c₁ sc' g p₀ τ₀ τ₁ G₀ e₀ ε₀ ∧ G.q₀ = p₀.1.P ∧
      G.M 0 ≤ N₀ * u ∧
      (Fintype.card w.D : ℝ) * (((N₀ * u : ℕ) : ℝ) - G.M 0) ≤ sc'.τ / 4 * ((N₀ * u : ℕ) : ℝ) ∧
      (∃ A : ℝ, 0 ≤ A ∧ (Ideal.absNorm (Ideal.span {G.totalLift, (G.S : 𝓞 L)}) : ℝ) ≤ A ^ Fintype.card w.D ∧
        (G.N : ℝ) * w.supportedSet ^ 2 * A * N₀ * sc.T ^ 40 ≤ G.M 0) ∧
      sc'.T = sc.T ^ 20 ∧ sc.T ^ 8 ≤ (G.N : ℝ) ∧ (G.N : ℝ) ≤ 2 * sc.T ^ 8 ∧ sc.T ^ 20 ≤ g.β ∧
      sc'.e ≤ (sc'.T ^ 2)⁻¹ ∧ 0 ≤ κ ∧ 16 * (G.n : ℝ) * (Fintype.card w.D : ℝ) * κ * sc.T ≤ 1 ∧
      100 * (Fintype.card w.D : ℝ) ^ 2 * sc'.e * √sc'.T ≤ 1 / (4 * sc.T) ∧ sc'.τ ≤ (sc.T ^ 40)⁻¹ ∧
      sc'.ω = sc.ω ∧ sc'.n = sc.n ∧ sc'.lo = sc.lo ∧ sc'.Y = sc.Y ∧ sc.T ≤ sc'.T ∧ sc.e ≤ sc'.e ∧ sc.G ≤ sc'.G ∧
      sc'.τ ≤ sc.τ ∧ 10 * (Fintype.card w.D : ℝ) * sc'.Y ^ sc'.n ≤ sc'.τ * (G.M 0 : ℝ) ∧
      (∀ r k τ' (X : SampleDomain → ResidueVector w.D (G.stepModulus k)), Uniform2 X → norm2 ((iteratedData r k τ').Y X) ≤ 2 * √sc.T) ∧
      (∀ (Γ : Type) (Z : SampleDomain → Γ), Loc Z → H Z ≤ sc.T → ∀ r k τ' (X : SampleDomain → ResidueVector w.D (G.M k)), Uniform2 X →
        -κ ≤ pairing2 (partitionValue w.W Z) ((levelData5 r k τ').Y X)) ∧
      ∃ J' : w.VanishingWeightsFamily sc' (G.M 0) (fun τ' => (C.S R τ').toBoundedStep), ∀ τ', (J' τ').Y = (levelData5 G.n 0 τ').Y := by
  obtain ⟨cH, hF⟩ := exists_vanishing_weights_wide L hH
  obtain ⟨shiftedExponent, hShiftedExponentEq⟩ : ∃ shiftedExponent, shiftedExponent = c₁ + 2 := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, a = 20 * shiftedExponent + 5 := ⟨_, rfl⟩
  obtain ⟨aH, haHEq⟩ : ∃ aH, aH = a * cH := ⟨_, rfl⟩
  obtain ⟨combinedExponent, hCombinedExponentEq⟩ : ∃ combinedExponent, combinedExponent = aH + a + 200 := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = 1000 * (combinedExponent + aH + 2 * a + shiftedExponent + 10) + 120 * (c₁ + aH) + 80 := ⟨_, rfl⟩
  refine ⟨c, ?_⟩
  intro w sc g hR p₀ hsplit hq₀ R τ₀ τ₁ hRStep hRBound hTauSpec N₀ u hN₀ hcop hu hHeightBound hLogLt
  obtain ⟨⟨⟨he, hInvBetaLeTau⟩, hK, hKEta, hTPowLeBeta, hlo, hΛ, hScaleSpec, hThin, hYAux⟩, -, hActiveAll, hDBound⟩ := hR
  have hHundredLeT : 100 ≤ sc.T := sc.hundred_le_T
  have hOneLeT : 1 ≤ sc.T := by linarith
  have hTPos : 0 < sc.T := by linarith
  have hOneLeBeta : 1 ≤ g.β := (one_le_pow₀ hOneLeT).trans hTPowLeBeta
  have hBetaPos : 0 < g.β := by linarith
  have hOneLeBetaT : 1 ≤ g.β * sc.T := by nlinarith
  have hTPowLeBetaOfLe : ∀ m, m ≤ c → sc.T ^ m ≤ g.β := fun m hm => (pow_le_pow_right₀ hOneLeT hm).trans hTPowLeBeta
  have hBetaTPowMono : ∀ m, m ≤ c → (g.β * sc.T) ^ m ≤ (g.β * sc.T) ^ c := fun m hm => pow_le_pow_right₀ hOneLeBetaT hm
  have hScBounds := ScalingConsequences.lo_le_Y_and_seven_le_Y sc
  have hOneLeY : 1 ≤ sc.Y := by linarith [hScBounds.2]
  have hNLeT : (sc.n : ℝ) ≤ sc.T := ScalingConsequences.n_le_T2 sc
  have hTLeTPowA : sc.T ≤ sc.T ^ a := le_self_pow₀ hOneLeT (by omega)
  have hTLePowTwenty : sc.T ≤ sc.T ^ 20 := le_self_pow₀ hOneLeT (by norm_num)
  have hOneLeTTwenty : 1 ≤ sc.T ^ 20 := hOneLeT.trans hTLePowTwenty
  have hBoxEstimates := w.reduction8.conjugate_basis_bound 1
  have hOneLeD : 1 ≤ w.supportedSet := hBoxEstimates.one_le
  have hDLeT : w.supportedSet ≤ sc.T := (le_self_pow₀ hOneLeD (by norm_num : (10 : ℕ) ≠ 0)).trans hDBound
  have hOneLeCardD : (1 : ℝ) ≤ (Fintype.card w.D : ℝ) := by
    have : 0 < Fintype.card w.D := Fintype.card_pos_iff.2 (w.galoisConjugateBasis 1).index_nonempty
    exact_mod_cast this
  have hCardDLeT : (Fintype.card w.D : ℝ) ≤ sc.T := hBoxEstimates.card_le.trans hDLeT
  have hOneLePrime : (1 : ℝ) ≤ ((p₀.1.P : ℕ) : ℝ) := by exact_mod_cast (p₀.1.P).2.one_lt.le
  have hRT : (R : ℝ) ≤ sc.T + 1 := by
    have : (R : ℝ) ≤ (sc.n : ℝ) + 1 := by exact_mod_cast hRStep
    linarith
  obtain ⟨π, hPiAux, hPiPowNe, hPiSpec⟩ := ScalingConsequences.exists_vanishing_house_seq w p₀ hsplit R hRBound τ₀ τ₁
  have hOneLeDSqPrimeSq : 1 ≤ w.supportedSet ^ 2 * ((p₀.1.P : ℕ) : ℝ) ^ 2 :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ hOneLeD) (one_le_pow₀ hOneLePrime)
  have hV1 : 1 ≤ w.supportedSet ^ 4 * (w.supportedSet ^ 2 * ((p₀.1.P : ℕ) : ℝ) ^ 2) :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ hOneLeD) hOneLeDSqPrimeSq
  have hTPowBound4 : 1 ≤ 8 * ((R : ℝ) + 1) * (Fintype.card w.D : ℝ) * g.β := by
    have : (1 : ℝ) ≤ 8 * ((R : ℝ) + 1) := by linarith
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le this hOneLeCardD) hOneLeBeta
  have hOneLeTTwentyPow : 1 ≤ (sc.T ^ 20) ^ (c₁ + aH) := one_le_pow₀ hOneLeTTwenty
  have hX1 : 1 ≤ (sc.T ^ 20) ^ (c₁ + aH) * (w.supportedSet ^ 4 * (w.supportedSet ^ 2 * ((p₀.1.P : ℕ) : ℝ) ^ 2)) *
      (8 * ((R : ℝ) + 1) * (Fintype.card w.D : ℝ) * g.β) :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hOneLeTTwentyPow hV1) hTPowBound4
  have hScaleEstimate := ScalingConsequences.prime_power_budget_product_le_capacity (T := sc.T) (β := g.β) (Y := sc.Y) (supportedSet := w.supportedSet)
    (q := ((p₀.1.P : ℕ) : ℝ)) (d := (Fintype.card w.D : ℝ)) (M := ((N₀ * u : ℕ) : ℝ)) (n := sc.n) (R := R)
    (c₁ := c₁ + aH) (c := c) hHundredLeT hOneLeBeta hOneLeY hOneLeD hDLeT hOneLePrime hq₀ hOneLeCardD hCardDLeT hRStep hNLeT (by omega) hHeightBound
  obtain ⟨e, R', B₀, he1, hRNonneg, hRPrimeSpec, hdvd, hNondeg, huX, hW, hAvoid, hSB, hGapLe⟩ :=
    ScalingConsequences.exists_prime_power_budget_parameters p₀.1.P (R := R) (T := sc.T) (d := (Fintype.card w.D : ℝ)) (β := g.β)
      (M := N₀ * u) hRBound hOneLeT hq₀ hX1 (by positivity) hV1 hOneLeCardD hOneLeBeta hScaleEstimate
  have : NeZero B₀ := ⟨hRPrimeSpec.ne'⟩
  have : NeZero R' := ⟨hRNonneg.ne'⟩
  have hDPowPrimeSqLePrimePow : w.supportedSet ^ 4 * (w.supportedSet ^ 2 * ((p₀.1.P : ℕ) : ℝ) ^ 2) ≤ (((p₀.1.P : ℕ) ^ e : ℕ) : ℝ) := by
    refine le_trans ?_ hNondeg
    calc w.supportedSet ^ 4 * (w.supportedSet ^ 2 * ((p₀.1.P : ℕ) : ℝ) ^ 2)
        = 1 * (w.supportedSet ^ 4 * (w.supportedSet ^ 2 * ((p₀.1.P : ℕ) : ℝ) ^ 2)) * 1 := by ring
      _ ≤ _ := by gcongr
  obtain ⟨G, hQParam, hGDivE, hGStep, hGN, hGEstimate, hGBound, hGParamAux, hGH, -⟩ :=
    ZeroEstimates.Field.ChainGluingData.exists_nondegenerate_indep (b := w.galoisConjugateBasis 1) (c := w.supportedSet) p₀.1.P e R ⌈sc.T ^ 8⌉₊ B₀ R' π
      (w.supportedSet ^ 2 * ((p₀.1.P : ℕ) : ℝ) ^ 2) hBoxEstimates he1 hOneLeDSqPrimeSq hPiAux hDPowPrimeSqLePrimePow hAvoid hdvd (fun _ : SampleDomain => ()) (FiniteProbability.loc_const ())
  have hOneLeGn : 1 ≤ G.n := hGStep ▸ hRBound
  have hMZeroEq : G.M 0 = (p₀.1.P : ℕ) ^ (2 * e * R) * B₀ := by
    simp only [ChainGluingData.M, hQParam, hGDivE, hGStep, hGEstimate, Nat.sub_zero]
  have hGParamEq : G.topModulus = (p₀.1.P : ℕ) ^ (2 * e * R) * R' := by
    simp only [ChainGluingData.topModulus, hQParam, hGDivE, hGStep, hGBound]
  have hUCastEqPrimePow : ((G.u : ℕ) : ℝ) = (((p₀.1.P : ℕ) ^ e : ℕ) : ℝ) := by
    simp only [ChainGluingData.u, hQParam, hGDivE]
  have hMZeroLeNu : G.M 0 ≤ N₀ * u := hMZeroEq ▸ hSB
  have hIteratedBoundLeMZero : ∀ k, G.stepModulus k ≤ G.M 0 := ScalingConsequences.chain_aux_size_le_initial_size G hOneLeGn
  have hMLeMZero : ∀ k, G.M k ≤ G.M 0 := ScalingConsequences.chain_size_le_initial_size G
  have hBBaseLeIteratedBound : ∀ k, G.B₀ ≤ G.stepModulus k := fun k => Nat.le_mul_of_pos_left _ (pow_pos G.q₀.2.pos _)
  have hBBaseLeM : ∀ k, G.B₀ ≤ G.M k := fun k => Nat.le_mul_of_pos_left _ (pow_pos G.q₀.2.pos _)
  have hMZeroCastEq : ((G.M 0 : ℕ) : ℝ) = (((p₀.1.P : ℕ) ^ (2 * e * R) * B₀ : ℕ) : ℝ) := by rw [hMZeroEq]
  have hWeightedGapLe : 4 * (Fintype.card w.D : ℝ) * g.β * (((N₀ * u : ℕ) : ℝ) - ((G.M 0 : ℕ) : ℝ)) ≤
      ((N₀ * u : ℕ) : ℝ) := by rw [hMZeroCastEq]; exact hGapLe
  have hMZeroCastLeNu : ((G.M 0 : ℕ) : ℝ) ≤ ((N₀ * u : ℕ) : ℝ) := by exact_mod_cast hMZeroLeNu
  have hNuLeTwiceMZero : ((N₀ * u : ℕ) : ℝ) ≤ 2 * ((G.M 0 : ℕ) : ℝ) := by
    have h4 : (4 : ℝ) ≤ 4 * (Fintype.card w.D : ℝ) * g.β := by
      have := one_le_mul_of_one_le_of_one_le hOneLeCardD hOneLeBeta
      linarith only [this]
    have h5 : 0 ≤ ((N₀ * u : ℕ) : ℝ) - ((G.M 0 : ℕ) : ℝ) := by linarith only [hMZeroCastLeNu]
    have hMulRightLe := mul_le_mul_of_nonneg_right h4 h5
    have h7 : (0 : ℝ) ≤ ((G.M 0 : ℕ) : ℝ) := by positivity
    linarith only [hMulRightLe, hWeightedGapLe, h7]
  have hQR : (((p₀.1.P : ℕ) ^ (2 * e * R) * R' : ℕ) : ℝ) = ((G.topModulus : ℕ) : ℝ) := by rw [hGParamEq]
  have hGParamLeBBase : ((G.topModulus : ℕ) : ℝ) ≤ ((G.B₀ : ℕ) : ℝ) := by
    rw [← hQR, hGEstimate]
    have h0 : (0 : ℝ) ≤ (((p₀.1.P : ℕ) ^ (2 * e * R) * R' : ℕ) : ℝ) := by positivity
    exact le_trans (le_mul_of_one_le_left h0 hV1) hAvoid
  have hWeightedYPowBound : 32 * ((R : ℝ) + 1) * (Fintype.card w.D : ℝ) * g.β * sc.Y ^ sc.n *
      (g.β * sc.T ^ 20) ^ (c₁ + aH) ≤ ((G.topModulus : ℕ) : ℝ) := hQR ▸ hW
  have hOneLeBetaTTwenty : 1 ≤ g.β * sc.T ^ 20 := one_le_mul_of_one_le_of_one_le hOneLeBeta hOneLeTTwenty
  have h32 : 1 ≤ 32 * ((R : ℝ) + 1) * (Fintype.card w.D : ℝ) * g.β := by
    have : (1 : ℝ) ≤ 32 * ((R : ℝ) + 1) := by linarith
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le this hOneLeCardD) hOneLeBeta
  have hYPowNonneg : 0 ≤ sc.Y ^ sc.n := by positivity
  have hHeightScaleLeBBase : sc.Y ^ sc.n * (g.β * sc.T ^ a) ^ cH ≤ ((G.B₀ : ℕ) : ℝ) := by
    have h1 : g.β * sc.T ^ a ≤ (g.β * sc.T ^ 20) ^ a := by
      rw [mul_pow, ← pow_mul]
      exact mul_le_mul (le_self_pow₀ hOneLeBeta (by omega)) (pow_le_pow_right₀ hOneLeT (by omega)) (by positivity)
        (by positivity)
    have h2 : (g.β * sc.T ^ a) ^ cH ≤ (g.β * sc.T ^ 20) ^ (c₁ + aH) := by
      calc (g.β * sc.T ^ a) ^ cH ≤ ((g.β * sc.T ^ 20) ^ a) ^ cH := by gcongr
        _ = (g.β * sc.T ^ 20) ^ aH := by rw [← pow_mul, haHEq]
        _ ≤ (g.β * sc.T ^ 20) ^ (c₁ + aH) := pow_le_pow_right₀ hOneLeBetaTTwenty (by omega)
    calc sc.Y ^ sc.n * (g.β * sc.T ^ a) ^ cH ≤ sc.Y ^ sc.n * (g.β * sc.T ^ 20) ^ (c₁ + aH) := by gcongr
      _ = 1 * (sc.Y ^ sc.n * (g.β * sc.T ^ 20) ^ (c₁ + aH)) := by ring
      _ ≤ (32 * ((R : ℝ) + 1) * (Fintype.card w.D : ℝ) * g.β) * (sc.Y ^ sc.n * (g.β * sc.T ^ 20) ^ (c₁ + aH)) := by
          gcongr
      _ = _ := by ring
      _ ≤ _ := hWeightedYPowBound.trans hGParamLeBBase
  have hQIntervalBounds : ∀ q : ℕ, G.B₀ ≤ q → q ≤ G.M 0 →
      sc.Y ^ sc.n * (g.β * sc.T ^ a) ^ cH ≤ (q : ℝ) ∧ (Fintype.card w.D : ℝ) * Real.log q ≤ sc.T := by
    intro q h1 h2
    have hQCastPos : (0 : ℝ) < q := by
      have : 0 < q := lt_of_lt_of_le G.b0_pos h1
      exact_mod_cast this
    refine ⟨hHeightScaleLeBBase.trans (by exact_mod_cast h1), ?_⟩
    have h3 : (q : ℝ) ≤ ((N₀ * u : ℕ) : ℝ) := by
      have : q ≤ N₀ * u := h2.trans hMZeroLeNu
      exact_mod_cast this
    have h4 := Real.log_le_log hQCastPos h3
    have h5 : 0 ≤ (Fintype.card w.D : ℝ) := by positivity
    exact (mul_le_mul_of_nonneg_left h4 h5).trans hLogLt
  have hBetaTPowALe : g.β * sc.T ^ a ≤ (g.β * sc.T) ^ a := ScalingConsequences.defect_eq_sum_eta hOneLeBeta hTPos.le (by omega)
  have hOneLeBetaTPowA : 1 ≤ g.β * sc.T ^ a := one_le_mul_of_one_le_of_one_le hOneLeBeta (hOneLeT.trans hTLeTPowA)
  obtain ⟨hTLeHeightPow, hInvPowLeInvT, hBetaInvBound, hHeightPowLeLambda, hHeightAux⟩ := ScalingConsequences.param_chain_bounds (a := a) (cH := cH) (aH := aH) (c := c)
    hHundredLeT hTPowLeBeta hΛ haHEq (by omega) (by omega) (by omega)
  let scH : InfiniteDepthScaling := ⟨sc.ω, sc.n, sc.T, (sc.T ^ a)⁻¹, g.β⁻¹, (g.β * sc.T ^ a) ^ (cH + 1), sc.lo, sc.Y,
    sc.bounded2, sc.one_le_n, sc.depthBound2, sc.hundred_le_T, hTLeHeightPow, by positivity, hInvPowLeInvT, by positivity, hBetaInvBound, hHeightPowLeLambda⟩
  have hee : sc.e ≤ (sc.T ^ (20 * shiftedExponent))⁻¹ :=
    he.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ hOneLeT (by omega)))
  obtain ⟨hTTwentyLeMax, hInvPowLeInvTwenty, hBetaInvTwenty, hMaxPowLeLambda⟩ := ScalingConsequences.param_chain_bounds_max (G := sc.G) (e := sc.e) (shiftedExponent := shiftedExponent) (combinedExponent := combinedExponent)
    (c := c) hHundredLeT hTPowLeBeta hΛ sc.threshold_le_half sc.tPowInvPos sc.card_le2 hee (by omega) (by omega) (by omega) (by omega)
  let sc' : InfiniteDepthScaling := ⟨sc.ω, sc.n, sc.T ^ 20, (sc.T ^ (20 * shiftedExponent))⁻¹, g.β⁻¹, max sc.G ((g.β * sc.T) ^ combinedExponent), sc.lo,
    sc.Y, sc.bounded2, sc.one_le_n, sc.depthBound2.trans hTLePowTwenty, sc.hundred_le_T.trans hTLePowTwenty, hTTwentyLeMax, by positivity, hInvPowLeInvTwenty, by positivity,
    hBetaInvTwenty, hMaxPowLeLambda⟩
  have hTPowAChLeTC : (sc.T ^ a) ^ cH ≤ sc.T ^ c := by
    rw [← pow_mul, ← haHEq]; exact pow_le_pow_right₀ hOneLeT (by omega)
  have hHeightScaleSpec : w.HasWitnessAtScale cH scH g (sc.T ^ a) := by
    have hBetaTPowChLe : (g.β * sc.T ^ a) ^ cH ≤ (g.β * sc.T) ^ c := by
      calc (g.β * sc.T ^ a) ^ cH ≤ ((g.β * sc.T) ^ a) ^ cH := by gcongr
        _ = (g.β * sc.T) ^ aH := by rw [← pow_mul, haHEq]
        _ ≤ (g.β * sc.T) ^ c := hBetaTPowMono _ (by omega)
    exact ⟨⟨hK.trans hTLeTPowA, hKEta.trans hTLeTPowA, hTPowAChLeTC.trans hTPowLeBeta, hBetaTPowChLe.trans hlo, hBetaTPowChLe.trans hΛ, hScaleSpec,
      ScalingConsequences.mul_pow_le_pow_mul hThin (inv_anti₀ (by positivity) hTPowAChLeTC), hYAux⟩,
      Setup2.HasVanishingLift.mono w (inv_anti₀ (by positivity) hTPowAChLeTC) hActiveAll, hDBound.trans hTLeTPowA⟩
  have hQAutomorphismSpec : ∀ (q : ℕ) [NeZero q] (τ' : L ≃ₐ[ℚ] L) (r : ℕ), sc.Y ^ sc.n * (g.β * sc.T ^ a) ^ cH ≤ (q : ℝ) →
      (Fintype.card w.D : ℝ) * Real.log q ≤ sc.T → Nonempty (w.VanishingWeights scH τ' q (hTauSpec.S r τ').toBoundedStep) := by
    intro q _ τ' r h1 h2
    exact hF w τ' scH g (sc.T ^ a) hTLeTPowA le_rfl hHeightScaleSpec (pow_le_pow_right₀ hOneLeBetaTPowA (by omega))
      (inv_anti₀ (by positivity) (hTPowAChLeTC.trans hTPowLeBeta)) le_rfl _ q (RectangleRepresentation.toBoundedStep_isBounded _ (hTauSpec.bounded9 r τ'))
      (RectangleRepresentation.toBoundedStep_adapted _) (RectangleRepresentation.toBoundedStep_le_one _) h1 h2
  have hIteratedBounds : ∀ k, sc.Y ^ sc.n * (g.β * sc.T ^ a) ^ cH ≤ ((G.stepModulus k : ℕ) : ℝ) ∧
      (Fintype.card w.D : ℝ) * Real.log (G.stepModulus k : ℕ) ≤ sc.T := fun k => hQIntervalBounds _ (hBBaseLeIteratedBound k) (hIteratedBoundLeMZero k)
  have hMk : ∀ k, sc.Y ^ sc.n * (g.β * sc.T ^ a) ^ cH ≤ ((G.M k : ℕ) : ℝ) ∧
      (Fintype.card w.D : ℝ) * Real.log (G.M k : ℕ) ≤ sc.T := fun k => hQIntervalBounds _ (hBBaseLeM k) (hMLeMZero k)
  let iteratedData : ∀ r k (τ' : L ≃ₐ[ℚ] L), w.RationalApproximantFamily sc'.ω τ' (G.stepModulus k) sc'.n (hTauSpec.S r τ').toBoundedStep
      ((g.β * sc.T ^ a) ^ (cH + 1)) ((g.β * sc.T ^ a) ^ (cH + 1)) (sc.T ^ a)⁻¹ sc'.τ (sc.T ^ a)⁻¹ :=
    fun r k τ' => (Classical.choice (hQAutomorphismSpec (G.stepModulus k) τ' r (hIteratedBounds k).1 (hIteratedBounds k).2)).toRationalApproximantFamily
  let levelData5 : ∀ r k (τ' : L ≃ₐ[ℚ] L), w.RationalApproximantFamily sc'.ω τ' (G.M k) sc'.n (hTauSpec.S r τ').toBoundedStep
      ((g.β * sc.T ^ a) ^ (cH + 1)) ((g.β * sc.T ^ a) ^ (cH + 1)) (sc.T ^ a)⁻¹ sc'.τ (sc.T ^ a)⁻¹ :=
    fun r k τ' => (Classical.choice (hQAutomorphismSpec (G.M k) τ' r (hMk k).1 (hMk k).2)).toRationalApproximantFamily
  have hBetaNeZero : g.β ≠ 0 := hBetaPos.ne'
  obtain ⟨hEstimateBase, hEstimateAux, hInvPowEstimate, hErrorBudget, hLogEstimate, hGrowthEstimate, hSquareEstimate, hScaleAux, hScaleEstimate2, hFinalEstimate⟩ :=
    ScalingConsequences.chain_scaling_bounds (T := sc.T) (β := g.β) (Y := sc.Y) (d := (Fintype.card w.D : ℝ)) (supportedSet := w.supportedSet)
      (n := sc.n) (R := R) (a := a) (cH := cH) (aH := aH) (combinedExponent := combinedExponent) (shiftedExponent := shiftedExponent) (c := c) hHundredLeT hOneLeBeta hOneLeCardD hCardDLeT hOneLeD
      hDLeT hRBound hRT hOneLeY (hlo.trans hScBounds.1) sc.one_le_n sc.depthBound2 ha haHEq hCombinedExponentEq (by omega) (by omega)
  have hTPowTwentyCOneLe : (sc.T ^ 20) ^ c₁ ≤ sc.T ^ c := by rw [← pow_mul]; exact pow_le_pow_right₀ hOneLeT (by omega)
  have hBetaTPowTwentyLe : (g.β * sc.T ^ 20) ^ c₁ ≤ (g.β * sc.T) ^ c := by
    calc (g.β * sc.T ^ 20) ^ c₁ ≤ ((g.β * sc.T) ^ 20) ^ c₁ := by
          gcongr; exact ScalingConsequences.defect_eq_sum_eta hOneLeBeta hTPos.le (by norm_num)
      _ = (g.β * sc.T) ^ (20 * c₁) := by rw [← pow_mul]
      _ ≤ (g.β * sc.T) ^ c := hBetaTPowMono _ (by omega)
  have hGnCastEqR : ((G.n : ℕ) : ℝ) = (R : ℝ) := by rw [hGStep]
  have hOneLeBetaTTwentyPow : 1 ≤ (g.β * sc.T ^ 20) ^ (c₁ + aH) := one_le_pow₀ hOneLeBetaTTwenty
  have hWeightedBetaLePrimePow : 8 * ((R : ℝ) + 1) * (Fintype.card w.D : ℝ) * g.β ≤ (((p₀.1.P : ℕ) ^ e : ℕ) : ℝ) := by
    refine le_trans ?_ hNondeg
    calc 8 * ((R : ℝ) + 1) * (Fintype.card w.D : ℝ) * g.β
        = 1 * 1 * (8 * ((R : ℝ) + 1) * (Fintype.card w.D : ℝ) * g.β) := by ring
      _ ≤ _ := by gcongr
  have hTTwentySpec : GridSizeBounds c₁ sc' g (sc.T ^ 20) := ⟨hK.trans hTLePowTwenty, hKEta.trans hTLePowTwenty, hTPowTwentyCOneLe.trans hTPowLeBeta, hBetaTPowTwentyLe.trans hlo,
    hBetaTPowTwentyLe.trans hΛ, hScaleSpec, ScalingConsequences.mul_pow_le_pow_mul hThin (inv_anti₀ (by positivity) hTPowTwentyCOneLe), hYAux⟩
  have hGScaleSpec : G.AdmissibleScale w c₁ sc' g p₀ τ₀ τ₁ ((g.β * sc.T ^ a) ^ (cH + 1)) (sc.T ^ a)⁻¹ (sc.T ^ a)⁻¹ :=
    { compat13 := ⟨⟨⟨by
          show (sc.T ^ (20 * shiftedExponent))⁻¹ ≤ ((sc.T ^ 20) ^ c₁)⁻¹
          rw [← pow_mul]
          exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hOneLeT (by omega)), le_rfl⟩, hTTwentySpec⟩,
        hTTwentySpec, Setup2.HasVanishingLift.mono w (inv_anti₀ (by positivity) hTPowTwentyCOneLe) hActiveAll, hDBound.trans hTLePowTwenty⟩
      hPEqQ := hQParam.symm
      hIotaVanish := by
        intro k hk
        rw [hGStep, hGParamAux]
        exact hPiPowNe k (hGStep ▸ hk)
      hLogQBound5 := by rw [hQParam]; exact hq₀.trans hTLePowTwenty
      levelLe := hGStep ▸ hRStep
      card_le := by rw [hGnCastEqR]; exact hEstimateBase
      hPowerLower5 := by
        show (sc.T ^ 20) ^ c₁ ≤ ((G.u : ℕ) : ℝ)
        rw [hUCastEqPrimePow]
        refine le_trans ?_ hNondeg
        calc (sc.T ^ 20) ^ c₁ ≤ (sc.T ^ 20) ^ (c₁ + aH) := pow_le_pow_right₀ hOneLeTTwenty (by omega)
          _ = (sc.T ^ 20) ^ (c₁ + aH) * 1 * 1 := by ring
          _ ≤ _ := by gcongr
      ratio_le_tau := by
        show 8 * ((G.n : ℝ) + 1) * (Fintype.card w.D : ℝ) / ((G.u : ℕ) : ℝ) ≤ g.β⁻¹
        have hu0 : (0 : ℝ) < ((G.u : ℕ) : ℝ) := by exact_mod_cast pow_pos G.q₀.2.pos _
        rw [hGnCastEqR, div_le_iff₀ hu0, ← div_eq_inv_mul, le_div_iff₀ hBetaPos, hUCastEqPrimePow]
        exact hWeightedBetaLePrimePow
      local_witness := by
        intro P hP
        show 4 * ((G.n : ℝ) + 1) * (Fintype.card w.D : ℝ) * ((P : ℕ) : ℝ) ^ sc.n / ((G.topModulus : ℕ) : ℝ) ≤ g.β⁻¹ / 8
        have hPPowLeYPow : ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n := pow_le_pow_left₀ (by positivity) (sc.bounded2 P hP).2 _
        have h1 : 32 * ((R : ℝ) + 1) * (Fintype.card w.D : ℝ) * g.β * ((P : ℕ) : ℝ) ^ sc.n ≤
            ((G.topModulus : ℕ) : ℝ) := by
          refine le_trans ?_ hWeightedYPowBound
          calc 32 * ((R : ℝ) + 1) * (Fintype.card w.D : ℝ) * g.β * ((P : ℕ) : ℝ) ^ sc.n
              = 32 * ((R : ℝ) + 1) * (Fintype.card w.D : ℝ) * g.β * ((P : ℕ) : ℝ) ^ sc.n * 1 := by ring
            _ ≤ _ := by gcongr
        have hGParamCastPos : (0 : ℝ) < ((G.topModulus : ℕ) : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne G.topModulus)
        rw [hGnCastEqR, div_le_iff₀ hGParamCastPos]
        have h2 : 4 * ((R : ℝ) + 1) * (Fintype.card w.D : ℝ) * ((P : ℕ) : ℝ) ^ sc.n =
            g.β⁻¹ / 8 * (32 * ((R : ℝ) + 1) * (Fintype.card w.D : ℝ) * g.β * ((P : ℕ) : ℝ) ^ sc.n) := by
          field_simp
          ring
        rw [h2]
        exact mul_le_mul_of_nonneg_left h1 (by positivity)
      hScaleLeModulusPow := by
        show sc.Y ^ sc.n * (g.β * sc.T ^ 20) ^ c₁ ≤ ((G.topModulus : ℕ) : ℝ)
        refine le_trans ?_ hWeightedYPowBound
        calc sc.Y ^ sc.n * (g.β * sc.T ^ 20) ^ c₁ = 1 * sc.Y ^ sc.n * (g.β * sc.T ^ 20) ^ c₁ := by ring
          _ ≤ 32 * ((R : ℝ) + 1) * (Fintype.card w.D : ℝ) * g.β * sc.Y ^ sc.n * (g.β * sc.T ^ 20) ^ (c₁ + aH) :=
            mul_le_mul (mul_le_mul_of_nonneg_right h32 hYPowNonneg) (pow_le_pow_right₀ hOneLeBetaTTwenty (by omega))
              (by positivity) (by positivity)
      size_le := by
        show ((G.n : ℝ) + 2) * (Fintype.card w.D : ℝ) * Real.log ((G.S * G.u * G.B₀ * G.topModulus : ℕ) : ℝ) ≤
          sc.T ^ 20
        exact ScalingConsequences.chain_weighted_log_product_le_pow G hHundredLeT (by rw [hGnCastEqR]; exact hRT) (by positivity) hMZeroLeNu
          (by exact_mod_cast hGParamLeBBase) hLogLt
      hEZeroPos := by positivity
      share := by rw [hGnCastEqR]; exact hEstimateAux
      hScaledErrorLe2 := by rw [hGnCastEqR]; exact hInvPowEstimate
      hOneLeGZero := one_le_pow₀ hOneLeBetaTPowA
      hLogRatioLeT2 := hLogEstimate
      hGrowthLeG := by rw [hGnCastEqR]; exact le_max_of_le_right hGrowthEstimate
      hErrorBudget2 := by rw [hGnCastEqR]; exact hErrorBudget
      hSquareGrowthLeG := by rw [hGnCastEqR]; exact le_max_of_le_right hSquareEstimate }
  have hInvTPowLeInvShiftedPow : (sc.T ^ a)⁻¹ ≤ (sc.T ^ (20 * shiftedExponent))⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_right₀ hOneLeT (by omega))
  have hBetaTPowLeMax : (g.β * sc.T ^ a) ^ (cH + 1) ≤ max sc.G ((g.β * sc.T) ^ combinedExponent) :=
    le_max_of_le_right (hHeightAux.trans (pow_le_pow_right₀ hOneLeBetaT (by omega)))
  have hCardYPowLeInvBetaMZero : 10 * (Fintype.card w.D : ℝ) * sc.Y ^ sc.n ≤ g.β⁻¹ * ((G.M 0 : ℕ) : ℝ) := by
    have h1 : 10 * (Fintype.card w.D : ℝ) * sc.Y ^ sc.n * g.β ≤ ((G.M 0 : ℕ) : ℝ) := by
      have hB : ((G.B₀ : ℕ) : ℝ) ≤ ((G.M 0 : ℕ) : ℝ) := by exact_mod_cast hBBaseLeM 0
      refine le_trans ?_ (hWeightedYPowBound.trans (hGParamLeBBase.trans hB))
      have hR' : (10 : ℝ) ≤ 32 * ((R : ℝ) + 1) := by linarith
      calc 10 * (Fintype.card w.D : ℝ) * sc.Y ^ sc.n * g.β
          = 10 * (Fintype.card w.D : ℝ) * g.β * sc.Y ^ sc.n * 1 := by ring
        _ ≤ 32 * ((R : ℝ) + 1) * (Fintype.card w.D : ℝ) * g.β * sc.Y ^ sc.n * (g.β * sc.T ^ 20) ^ (c₁ + aH) := by
          gcongr
    rw [← div_eq_inv_mul, le_div_iff₀ hBetaPos]
    exact h1
  have hJ' : ∀ τ' : L ≃ₐ[ℚ] L, ∃ J' : w.VanishingWeights sc' τ' (G.M 0) (hTauSpec.S R τ').toBoundedStep, J'.Y = (levelData5 G.n 0 τ').Y := by
    intro τ'
    obtain ⟨J₁, hJ₁⟩ := Setup2.VanishingWeights.of_le_params w (sc' := sc')
      (Classical.choice (hQAutomorphismSpec (G.M 0) τ' G.n (hMk 0).1 (hMk 0).2)) rfl rfl rfl rfl hTLePowTwenty hInvTPowLeInvShiftedPow hBetaTPowLeMax le_rfl hCardYPowLeInvBetaMZero
    obtain ⟨J₂, hJSpec⟩ := Setup2.VanishingWeights.exists_of_weights_eq w J₁ (by rw [hGStep])
    exact ⟨J₂, hJSpec.trans hJ₁⟩
  choose J' hYUnchanged using hJ'
  have hN2 : (G.N : ℝ) ≤ 2 * sc.T ^ 8 := by
    rw [hGN]
    have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ sc.T ^ 8 by positivity)
    have hTPowBound4 : (1 : ℝ) ≤ sc.T ^ 8 := one_le_pow₀ hOneLeT
    linarith
  refine ⟨sc', G, hGStep, (g.β * sc.T ^ a) ^ (cH + 1), (sc.T ^ a)⁻¹, (sc.T ^ a)⁻¹, 100 * (sc.T ^ a)⁻¹ * sc.T, iteratedData, levelData5,
    hGScaleSpec, hQParam, hMZeroLeNu, ?_, ?_, rfl, by rw [hGN]; exact Nat.le_ceil _, hN2, hTPowLeBetaOfLe 20 (by omega), hFinalEstimate,
    by positivity, by rw [hGnCastEqR]; exact hScaleAux, hScaleEstimate2, inv_anti₀ (by positivity) (hTPowLeBetaOfLe 40 (by omega)),
    rfl, rfl, rfl, rfl, hTLePowTwenty, hee, le_max_left _ _, hInvBetaLeTau, hCardYPowLeInvBetaMZero, ?_, ?_, ⟨J', hYUnchanged⟩⟩
  · show (Fintype.card w.D : ℝ) * (((N₀ * u : ℕ) : ℝ) - ((G.M 0 : ℕ) : ℝ)) ≤ g.β⁻¹ / 4 * ((N₀ * u : ℕ) : ℝ)
    rw [div_mul_eq_mul_div, le_div_iff₀ (by norm_num : (0 : ℝ) < 4), ← div_eq_inv_mul, le_div_iff₀ hBetaPos]
    linarith only [hWeightedGapLe]
  · refine ⟨((p₀.1.P : ℕ) : ℝ) ^ ((R : ℝ) / (Fintype.card w.D : ℝ)), by positivity, ?_, ?_⟩
    · have hSpanEq : Ideal.span {G.totalLift, (G.S : 𝓞 L)} = Ideal.span {∑ k ∈ Finset.range R,
            (((p₀.1.P : ℕ) : 𝓞 L) ^ (2 * e)) ^ k * ∏ j ∈ Finset.Ico k R, π j,
          (((p₀.1.P : ℕ) : 𝓞 L) ^ (2 * e)) ^ R} := by
        simp only [ChainGluingData.totalLift, ChainGluingData.piSuffixProd, ChainGluingData.s, ChainGluingData.S, hQParam, hGDivE, hGStep, hGParamAux, Nat.cast_pow, ← pow_mul]
      have hA : (((p₀.1.P : ℕ) : ℝ) ^ ((R : ℝ) / (Fintype.card w.D : ℝ))) ^ Fintype.card w.D =
          ((p₀.1.P : ℕ) : ℝ) ^ R := by
        rw [← Real.rpow_natCast _ (Fintype.card w.D), ← Real.rpow_mul (by positivity),
          div_mul_cancel₀ _ (lt_of_lt_of_le one_pos hOneLeCardD).ne', Real.rpow_natCast]
      rw [hSpanEq, hA]
      exact_mod_cast hPiSpec e he1
    · have hDSqLeTSq : w.supportedSet ^ 2 ≤ sc.T ^ 2 := pow_le_pow_left₀ (by linarith) hDLeT 2
      have hFourTFiftyLeTPow : 4 * sc.T ^ 50 ≤ sc.T ^ c := by
        calc 4 * sc.T ^ 50 ≤ sc.T * sc.T ^ 50 := by gcongr; linarith
          _ = sc.T ^ 51 := by ring
          _ ≤ sc.T ^ c := pow_le_pow_right₀ hOneLeT (by omega)
      have hOneLeN0 : (1 : ℝ) ≤ (N₀ : ℝ) := by exact_mod_cast hN₀
      calc (G.N : ℝ) * w.supportedSet ^ 2 * ((p₀.1.P : ℕ) : ℝ) ^ ((R : ℝ) / (Fintype.card w.D : ℝ)) * N₀ * sc.T ^ 40
          ≤ (2 * sc.T ^ 8) * sc.T ^ 2 * ((p₀.1.P : ℕ) : ℝ) ^ ((R : ℝ) / (Fintype.card w.D : ℝ)) * N₀ *
            sc.T ^ 40 := by gcongr
        _ = (4 * sc.T ^ 50) * (((p₀.1.P : ℕ) : ℝ) ^ ((R : ℝ) / (Fintype.card w.D : ℝ)) * N₀) / 2 := by ring
        _ ≤ sc.T ^ c * (((p₀.1.P : ℕ) : ℝ) ^ ((R : ℝ) / (Fintype.card w.D : ℝ)) * N₀) / 2 := by gcongr
        _ = sc.T ^ c * ((p₀.1.P : ℕ) : ℝ) ^ ((R : ℝ) / (Fintype.card w.D : ℝ)) * N₀ / 2 := by ring
        _ ≤ (u : ℝ) * N₀ / 2 := by gcongr
        _ = ((N₀ * u : ℕ) : ℝ) / 2 := by push_cast; ring
        _ ≤ ((G.M 0 : ℕ) : ℝ) := by linarith only [hNuLeTwiceMZero]
  · intro r k τ' X hX
    exact Setup2.VanishingWeights.norm_le_of_boundedBy w (Classical.choice (hQAutomorphismSpec (G.stepModulus k) τ' r (hIteratedBounds k).1 (hIteratedBounds k).2)) hX
  · intro Γ Z hZ hH r k τ' X hX
    rw [inner_comm]
    exact Setup2.VanishingWeights.gram_partition_lower_bound w (Classical.choice (hQAutomorphismSpec (G.M k) τ' r (hMk k).1 (hMk k).2)) hDLeT hX hZ hH

end ZeroEstimates.Field.Quantitative2
