/- Reading edition
Collects elementary power and division inequalities, a bound log ∏Q ≤ T² for primes up to
T, and assembles parameter bounds for composite modulus data.
-/

module
public import P.AuxiliaryBounds.C.CompositeModulusRationalPair
public import P.AuxiliaryBounds.C.CompositeModulusOffsetBounds
public import P.AuxiliaryBounds.F.FieldApproximationBoundTransport
public import P.ZeroEstimates.A.AssembledDensityInequality
public import P.ZeroEstimates.W.WeightedPrimeMassInequality

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroEstimates.Field.Quantitative2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : Setup2 L} {c c₁ k : ℕ} {κ : Type} [Fintype κ]
  [DecidableEq κ] {targetModulus : κ → ℕ} [∀ α, NeZero (targetModulus α)] {commonModulus : ℕ} [NeZero commonModulus]

theorem div_le_three_quarter_div {β T X : ℝ} (hβ : 0 ≤ β) (hT : 0 < T) (hX : 4 * T ≤ X) :
    β / X ≤ 3 * β / T / 4 := by
  have hXPos : 0 < X := by linarith
  rw [div_div, div_le_div_iff₀ hXPos (by positivity)]
  nlinarith

theorem four_mul_le_pow {T : ℝ} (hT : 2 ≤ T) {m : ℕ} (hm : 3 ≤ m) : 4 * T ≤ T ^ m := by
  have h3 : T ^ 3 ≤ T ^ m := pow_le_pow_right₀ (by linarith) hm
  have h4 : 4 ≤ T * T := by nlinarith
  have : 4 * T ≤ T ^ 3 := by
    calc 4 * T ≤ (T * T) * T := by nlinarith
      _ = T ^ 3 := by ring
  linarith

theorem two_mul_sq_le_pow {T : ℝ} (hT : 2 ≤ T) {k : ℕ} (hk : 4 ≤ k) : 2 * T ^ 2 ≤ T ^ k := by
  have h4 : T ^ 4 ≤ T ^ k := pow_le_pow_right₀ (by linarith) hk
  have h2 : 4 ≤ T ^ 2 := by nlinarith
  have e : T ^ 4 = T ^ 2 * T ^ 2 := by ring
  nlinarith

theorem two_hundred_mul_le_of_big {c exponent18 k c₁ : ℕ} (hc : 1000 * (exponent18 + 2) * (k + 2) * (c₁ + 2) ≤ c) : 200 * k ≤ c := by
  have h1 : 1 ≤ (exponent18 + 2) * (c₁ + 2) := by nlinarith
  nlinarith

theorem log_prod_primes_le_sq {Qs : Finset Nat.Primes} {T : ℝ} (hT : 1 ≤ T)
    (hQ : ∀ Q ∈ Qs, ((Q : ℕ) : ℝ) ≤ T) : Real.log ((∏ Q ∈ Qs, (Q : ℕ) : ℕ) : ℝ) ≤ T ^ 2 := by
  have hcard : (Qs.card : ℝ) ≤ T := by
    have h1 : Qs.card ≤ (Finset.Icc 1 ⌊T⌋₊).card := by
      apply Finset.card_le_card_of_injOn (fun Q : Nat.Primes => (Q : ℕ))
      · intro Q hQs
        simp only [Finset.coe_Icc, Set.mem_Icc, Finset.mem_Icc, Finset.mem_coe]
        exact ⟨Q.2.one_lt.le, Nat.le_floor (hQ Q hQs)⟩
      · intro a _ b _ h
        exact Subtype.ext h
    rw [Nat.card_Icc] at h1
    have h2 : (Qs.card : ℝ) ≤ (⌊T⌋₊ : ℝ) := by exact_mod_cast (by omega : Qs.card ≤ ⌊T⌋₊)
    exact h2.trans (Nat.floor_le (by linarith))
  rw [Nat.cast_prod, Real.log_prod (fun Q _ => by exact_mod_cast Q.2.ne_zero)]
  calc ∑ Q ∈ Qs, Real.log ((Q : ℕ) : ℝ) ≤ ∑ _Q ∈ Qs, T := by
        refine Finset.sum_le_sum fun Q hQs => ?_
        have hpos : (0 : ℝ) < ((Q : ℕ) : ℝ) := by exact_mod_cast Q.2.pos
        linarith [Real.log_le_sub_one_of_pos hpos, hQ Q hQs]
    _ = Qs.card * T := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ T * T := mul_le_mul_of_nonneg_right hcard (by linarith)
    _ = T ^ 2 := by ring

namespace CompositeModulusData
variable (D : CompositeModulusData w c c₁ k κ targetModulus commonModulus)

set_option maxHeartbeats 800000 in
open Classical in
theorem composite_modulus_parameter_bounds {exponent18 : ℕ} (hExpLe21 : exponent18 ≤ c₁) (hk : 20 * c₁ + 2 ≤ k) (hc : 1000 * (exponent18 + 2) * (k + 2) * (c₁ + 2) ≤ c)
    {slotDegree B₁ B₂ δ κ' ρ E₀ : ℝ} (hδ : δ = (D.innerScale.T ^ 20)⁻¹) (hκ' : κ' = (D.innerScale.T ^ 20)⁻¹)
    (hρ : D.innerScale.T ^ 10 ≤ ρ) (hBOneNonneg : 0 ≤ B₁) (hB₁ : B₁ ≤ (D.N * D.innerScale.T) ^ (c₁ + 2)) (hB2Nonneg : 0 ≤ B₂)
    (hB₂ : B₂ ≤ (D.N * D.innerScale.T) ^ (c₁ + 2)) (hErrorNonneg12 : 0 ≤ E₀)
    (hDistLeE2 : E₀ ≤ (D.innerScale.T ^ 5)⁻¹ * Real.sqrt (Fintype.card κ * D.N)) (hSlotNe2 : 0 ≤ slotDegree)
    (hSlotLe3 : slotDegree ≤ ∑ p ∈ D.Ps ∪ D.P₂, w.logPrimeWeight p * (min (D.primeWeight3 p) (D.g.β * D.sc.T) *
      Real.sqrt (Fintype.card κ * D.N * D.z)))
    (hG' : Real.log (D.g.β * D.sc'.G) ≤ D.sc'.T)
    (hGap4 : ∀ p ∈ D.P₂, ∀ α, (1 - D.g.η) * (D.g.β * Real.exp (D.tA α * D.g.η) - D.g.β * Real.exp (D.iA α * D.g.η)) ≤
        (D.g.intervalRect (D.iA α) (D.tA α)).cappedRectangleSumAboveCutoff (D.g.β * Real.exp (D.tA α * D.g.η)) (D.hComm4 α p) (p.1.P : ℕ) ∧
      0 ≤ ((D.hConstants2 α).towerRect (D.iA α)).cappedRectangleSumAboveCutoff (D.g.β * Real.exp (D.iA α * D.g.η)) (D.hComm4 α p) (p.1.P : ℕ))
    (hP₂ : ∑ p ∈ D.P₂, w.logPrimeWeight p = Real.log D.N₀) (hdisj : Disjoint D.Ps D.P₂) (hc₁ : 100 ≤ c₁) {upperThreshold baseSubmodule : ℝ}
    (hOneLeRs : 1 ≤ upperThreshold) (hRs : upperThreshold ≤ (D.N * D.R * D.sc'.T) ^ exponent18 + D.innerScale.T ^ (c₁ + 110)) (hTermNonneg26 : 0 ≤ baseSubmodule)
    (hBs : baseSubmodule ≤ D.N * D.sc.G + (D.N * D.R * D.sc'.T) ^ exponent18 + D.g.β * D.innerScale.T ^ c₁) :
    let m₁ := (D.N * D.R * D.sc'.T * Real.log (D.g.β * D.sc'.G)) ^ exponent18
    let E := 4 * w.supportedSet * (D.ε + 1 / D.sc'.T) * Real.sqrt (Fintype.card κ * D.N)
    let R' := 22 * upperThreshold + 56
    let B' := 2 * baseSubmodule + 2 * B₁ + 100 * w.supportedSet * upperThreshold * Real.log (100 * upperThreshold / δ)
    let hi : κ → ℝ := fun α => D.g.β * Real.exp (D.iA α * D.g.η)
    let top : κ → ℝ := fun α => D.g.β * Real.exp (D.tA α * D.g.η)
    let errorRadius : Place2 L → ℝ := fun p => D.g.β / D.sc'.T + 400 * w.supportedSet * D.ε * D.primeWeight3 p * Real.sqrt D.z
    0 ≤ (D.N * (D.heightA - ∑ p ∈ D.Ps ∪ D.P₂, w.logPrimeWeight p * ∑ α,
          ((D.g.intervalRect (D.iA α) (D.tA α)).cappedRectangleSumAboveCutoff (top α) (D.hComm4 α p) (p.1.P : ℕ) - errorRadius p)) + m₁) +
        (D.N * (D.heightB - ∑ p ∈ D.Ps ∪ D.P₂, w.logPrimeWeight p * ∑ α,
          (((D.hConstants2 α).towerRect (D.iA α)).cappedRectangleSumAboveCutoff (hi α) (D.hComm4 α p) (p.1.P : ℕ) - errorRadius p)) + m₁) +
        2 * B₁ + B₂ + 100 * w.supportedSet * upperThreshold * Real.log (100 * upperThreshold / δ) + 30 * δ * slotDegree +
        ∑ p ∈ D.Ps, w.logPrimeWeight p * (∑ i : κ × Fin D.N, (D.s i.1 p * (Real.log (p.1.P : ℕ) + 3 * D.g.η) +
          200 * D.sc.n * Real.log (D.g.β * D.innerScale.T) * hi i.1 / (p.1.P : ℕ)) + D.g.β / D.innerScale.T) +
        ∑ p ∈ D.P₂, w.logPrimeWeight p * (D.a₂ * (Fintype.card κ * D.N / D.innerScale.T + D.innerScale.T ^ 9 / (2 * ρ))) +
        100 * w.supportedSet ^ 3 * R' * Real.log (100 * w.supportedSet * R' * (B' + B₂ + 3) / κ') ^ 2 +
        10 * w.supportedSet * (2 * E + 30 * δ + E₀ + κ') * slotDegree →
    ∑ p ∈ D.Ps, w.logPrimeWeight p * ∑ α,
        ((D.g.intervalRect (D.iA α) (D.tA α)).cappedRectangleSumAboveCutoff (top α) (D.s α p) p.1.P +
          ((D.hConstants2 α).towerRect (D.iA α)).cappedRectangleSumAboveCutoff (hi α) (D.s α p) p.1.P - D.s α p * Real.log (p.1.P : ℕ)) ≤
      D.heightA + D.heightB - (1 - D.g.η) * Real.log (∏ Q ∈ D.Qs, (Q : ℕ) : ℕ) * ∑ α, (top α - hi α) +
        ∑ p ∈ D.Ps, w.logPrimeWeight p * ∑ α, (3 * D.g.β / D.sc.T +
          10 ^ 4 * w.supportedSet ^ 2 * D.ε * D.radius7 p * Real.sqrt D.z + 3 * D.g.η * D.s α p +
          c * D.sc.n * Real.log (D.g.β * D.sc.T) * hi α / (p.1.P : ℕ)) +
        Fintype.card κ * (10 ^ 4 * w.supportedSet ^ 2 * D.ε * D.a₂ * Real.sqrt D.z *
          Real.log (∏ Q ∈ D.Qs, (Q : ℕ) : ℕ) + D.a₂ + 10 * D.g.β) := by
  dsimp only
  subst hδ hκ'
  obtain ⟨-, -, -, -, hT', -, -, -, -, -, hInnerScale2, hBetaMem, -⟩ := D.inner'
  obtain ⟨-, -, -, -, hT'', -, -, -, -, -, -, -, -⟩ := D.hInnerScale
  obtain ⟨⟨-, ⟨-, -, hTPowLeBeta, -⟩⟩, ⟨-, ⟨-, -, m₀, -, -, h0, hm, -⟩, hDLeT⟩⟩ := D.compat13
  have hq₀ : (2 : ℝ) ≤ ((D.q₀ : ℕ) : ℝ) := by exact_mod_cast D.q₀.2.two_le
  have hTwoLeT : (2 : ℝ) ≤ D.sc.T := hq₀.trans D.hLogQBound5
  have hOneLeT2 : (1 : ℝ) ≤ D.sc.T := by linarith
  have hTPos : (0 : ℝ) < D.sc.T := by linarith
  have hOneLeD : (1 : ℝ) ≤ w.supportedSet := by
    have : (1 : ℝ) ≤ m₀ := by exact_mod_cast h0
    linarith
  have hDLeSq : w.supportedSet ≤ w.supportedSet ^ 2 := by nlinarith only [hOneLeD]
  have hOneLeBeta : (1 : ℝ) ≤ D.g.β := (one_le_pow₀ hOneLeT2).trans hTPowLeBeta
  have hBetaPos : (0 : ℝ) < D.g.β := by linarith
  have hN1 : (1 : ℝ) ≤ (D.N : ℝ) := by exact_mod_cast D.hNPos8
  have hNPos : (0 : ℝ) < (D.N : ℝ) := by linarith
  have hFourLeK : 4 ≤ k := by omega
  have hOneLeInnerT : (1 : ℝ) ≤ D.sc'.T := by rw [hT']; exact one_le_pow₀ hOneLeT2
  have hFourTLeInnerT : 4 * D.sc.T ≤ D.sc'.T := by rw [hT']; exact four_mul_le_pow hTwoLeT (by norm_num)
  have hFourTLeBaseT : 4 * D.sc.T ≤ D.innerScale.T := by rw [hT'']; exact four_mul_le_pow hTwoLeT (by omega)
  have hFourTLeCube : 4 * D.sc.T ≤ D.sc.T ^ 3 := four_mul_le_pow hTwoLeT (by norm_num)
  have hBaseTPos : 0 < D.innerScale.T := by linarith
  have hInnerTPos : 0 < D.sc'.T := by linarith
  have hTSqLeInnerT : D.sc.T ^ 2 ≤ D.sc'.T := by rw [hT']; exact pow_le_pow_right₀ hOneLeT2 (by norm_num)
  have hTwoTSqLeBaseT : 2 * D.sc.T ^ 2 ≤ D.innerScale.T := by rw [hT'']; exact two_mul_sq_le_pow hTwoLeT hFourLeK
  have hZNonneg : 0 ≤ D.z := by
    have h1 : (1 : ℝ) ≤ (commonModulus : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne commonModulus)
    have := D.hCardMulLogQLeZ
    have : 0 ≤ (Fintype.card w.D : ℝ) * Real.log commonModulus := mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg h1)
    linarith
  have hwt : ∀ p, 0 ≤ w.logPrimeWeight p := fun p => by
    unfold Ext.logPrimeWeight
    exact div_nonneg (Real.log_nonneg (by exact_mod_cast (p.1.P).2.one_lt.le)) (Nat.cast_nonneg _)
  have hATwoNonneg : 0 ≤ D.a₂ := le_trans (div_nonneg hBetaPos.le hTPos.le) D.hATwoLower
  have hWeightNonneg : ∀ p, 0 ≤ D.primeWeight3 p := fun p => by
    unfold CompositeModulusData.primeWeight3
    split_ifs
    · exact D.hSupWeightNonneg p
    · exact hATwoNonneg
    · exact le_rfl
  have hLogProdLeTSq : Real.log ((∏ Q ∈ D.Qs, (Q : ℕ) : ℕ) : ℝ) ≤ D.sc.T ^ 2 := log_prod_primes_le_sq hOneLeT2 fun Q hQ => (D.hQsSpec Q hQ).2.2.1
  have hLogProdNonneg : 0 ≤ Real.log ((∏ Q ∈ D.Qs, (Q : ℕ) : ℕ) : ℝ) := by
    apply Real.log_nonneg
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun (Q : Nat.Primes) _ => Q.2.ne_zero)
  have hWeightSumEqLogProd : ∑ p ∈ D.P₂, w.logPrimeWeight p = Real.log ((∏ Q ∈ D.Qs, (Q : ℕ) : ℕ) : ℝ) := hP₂
  rcases Nat.eq_zero_or_pos (Fintype.card κ) with hCardZero | hKappaPos2
  · intro _
    haveI : IsEmpty κ := Fintype.card_eq_zero_iff.mp hCardZero
    simp only [Finset.univ_eq_empty, Finset.sum_empty, mul_zero, hCardZero, Nat.cast_zero, zero_mul,
      sub_zero, add_zero, Finset.sum_const_zero, le_refl]
    linarith [CombinedApproxBound.nonneg2 w D.hAControl, CombinedApproxBound.nonneg2 w D.hBControl2]
  have hOneLeCardKappa : (1 : ℝ) ≤ (Fintype.card κ : ℝ) := by exact_mod_cast hKappaPos2
  have hCardKappaNonneg : (0 : ℝ) ≤ (Fintype.card κ : ℝ) := by linarith
  have hOneLeInnerG : 1 ≤ D.sc'.G := (one_le_pow₀ (one_le_mul_of_one_le_of_one_le hOneLeBeta hOneLeInnerT)).trans hBetaMem
  have hGLeInnerG : D.sc.G ≤ D.sc'.G := by
    rcases le_or_gt D.sc.G 0 with h | h
    · linarith
    · have h1 : 1 ≤ D.sc'.T ^ c₁ := one_le_pow₀ hOneLeInnerT
      nlinarith only [h, h1, hInnerScale2]
  have hNLeTPowAddOne : (D.N : ℝ) ≤ (D.sc.T ^ 20) ^ c₁ + 1 := by rw [← hT']; exact D.count_le_pow_add_one
  have hLogBetaInnerGLeTPow : Real.log (D.g.β * D.sc'.G) ≤ D.sc.T ^ 20 := by rw [← hT']; exact hG'
  have hBOneLePow : B₁ ≤ ((D.N : ℝ) * D.sc.T ^ k) ^ (c₁ + 2) := by rw [← hT'']; exact hB₁
  have hBTwoLePow : B₂ ≤ ((D.N : ℝ) * D.sc.T ^ k) ^ (c₁ + 2) := by rw [← hT'']; exact hB₂
  have hOffsetPowerBound : upperThreshold ≤ ((D.N : ℝ) * D.R * D.sc.T ^ 20) ^ exponent18 + (D.sc.T ^ k) ^ (c₁ + 110) := by
    rw [← hT', ← hT'']; exact hRs
  have hInnerGSumBound : baseSubmodule ≤ (D.N : ℝ) * D.sc'.G + ((D.N : ℝ) * D.R * D.sc.T ^ 20) ^ exponent18 + D.g.β * (D.sc.T ^ k) ^ c₁ := by
    have := mul_le_mul_of_nonneg_left hGLeInnerG hNPos.le
    rw [← hT', ← hT'']
    linarith
  have hM := ParameterAssembly2.log_square_terms_le_mul hTwoLeT hOneLeD hDLeT hTPowLeBeta D.one_le_radius2 D.hRPowLeBeta hN1 hNLeTPowAddOne hOneLeInnerG hLogBetaInnerGLeTPow hExpLe21 hk hc
    hc₁ hBOneNonneg hBOneLePow hB2Nonneg hBTwoLePow hOneLeRs hOffsetPowerBound hTermNonneg26 hInnerGSumBound
  rw [← hT'', ← hT'] at hM
  rw [hT''] at hDistLeE2
  have hUnionEstimate := WeightedMassTransfer.weighted_mass_le_profile_sum (D.Ps ∪ D.P₂) w.logPrimeWeight D.primeWeight3 hTwoLeT hOneLeD hDLeT hBetaPos.le hFourLeK hN1 hOneLeCardKappa hZNonneg
    D.hZLeT5 D.hEpsNonneg2 (fun p _ => hwt p) (fun p _ => hWeightNonneg p) hErrorNonneg12 hDistLeE2 hSlotNe2 hSlotLe3
  rw [← hT'', ← hT', Finset.sum_union hdisj] at hUnionEstimate
  have hWeightEqATwo : ∀ p ∈ D.P₂, D.primeWeight3 p = D.a₂ := fun p hp => by
    simp [CompositeModulusData.primeWeight3, hp, Finset.disjoint_right.mp hdisj hp]
  have hAlphaWeightEqATwo : ∀ p ∈ D.P₂, ∀ α, D.hComm4 α p = D.a₂ := fun p hp α => by
    simp [CompositeModulusData.hComm4, hp, Finset.disjoint_right.mp hdisj hp]
  have hWeightedErrorSumEq : (∑ p ∈ D.P₂, w.logPrimeWeight p * ((Fintype.card κ : ℝ) * (80 * w.supportedSet ^ 2 * D.ε * D.primeWeight3 p * Real.sqrt D.z + D.g.β / D.sc.T ^ 3))) = Real.log ((∏ Q ∈ D.Qs, (Q : ℕ) : ℕ) : ℝ) * ((Fintype.card κ : ℝ) * (80 * w.supportedSet ^ 2 * D.ε * D.a₂ * Real.sqrt D.z + D.g.β / D.sc.T ^ 3)) := by
    rw [← hWeightSumEqLogProd, Finset.sum_mul]
    exact Finset.sum_congr rfl fun p hp => by rw [hWeightEqATwo p hp]
  have hLogProdExpDiffEstimate : Real.log ((∏ Q ∈ D.Qs, (Q : ℕ) : ℕ) : ℝ) * ((1 - D.g.η) * ∑ α, ((D.g.β * Real.exp (D.tA α * D.g.η)) - (D.g.β * Real.exp (D.iA α * D.g.η))) - (Fintype.card κ : ℝ) * (D.g.β / D.sc'.T + 400 * w.supportedSet * D.ε * D.a₂ * Real.sqrt D.z)) ≤ (∑ p ∈ D.P₂, w.logPrimeWeight p * (∑ α, ((D.g.intervalRect (D.iA α) (D.tA α)).cappedRectangleSumAboveCutoff (D.g.β * Real.exp (D.tA α * D.g.η)) (D.hComm4 α p) (p.1.P : ℕ) - (D.g.β / D.sc'.T + 400 * w.supportedSet * D.ε * D.primeWeight3 p * Real.sqrt D.z)))) := by
    rw [← hWeightSumEqLogProd, Finset.sum_mul]
    refine Finset.sum_le_sum fun p hp => mul_le_mul_of_nonneg_left ?_ (hwt p)
    rw [hWeightEqATwo p hp]
    calc (1 - D.g.η) * ∑ α, ((D.g.β * Real.exp (D.tA α * D.g.η)) - (D.g.β * Real.exp (D.iA α * D.g.η))) - (Fintype.card κ : ℝ) * (D.g.β / D.sc'.T + 400 * w.supportedSet * D.ε * D.a₂ * Real.sqrt D.z)
        = ∑ α, ((1 - D.g.η) * ((D.g.β * Real.exp (D.tA α * D.g.η)) - (D.g.β * Real.exp (D.iA α * D.g.η))) - (D.g.β / D.sc'.T + 400 * w.supportedSet * D.ε * D.a₂ * Real.sqrt D.z)) := by
          simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum] <;> ring
      _ ≤ ∑ α, ((D.g.intervalRect (D.iA α) (D.tA α)).cappedRectangleSumAboveCutoff (D.g.β * Real.exp (D.tA α * D.g.η)) (D.hComm4 α p) (p.1.P : ℕ) - (D.g.β / D.sc'.T + 400 * w.supportedSet * D.ε * D.a₂ * Real.sqrt D.z)) := Finset.sum_le_sum fun α _ => by
          linarith [(hGap4 p hp α).1]
  have hWeightedSumLower : -(Real.log ((∏ Q ∈ D.Qs, (Q : ℕ) : ℕ) : ℝ) * ((Fintype.card κ : ℝ) * (D.g.β / D.sc'.T + 400 * w.supportedSet * D.ε * D.a₂ * Real.sqrt D.z))) ≤ (∑ p ∈ D.P₂, w.logPrimeWeight p * (∑ α, (((D.hConstants2 α).towerRect (D.iA α)).cappedRectangleSumAboveCutoff (D.g.β * Real.exp (D.iA α * D.g.η)) (D.hComm4 α p) (p.1.P : ℕ) - (D.g.β / D.sc'.T + 400 * w.supportedSet * D.ε * D.primeWeight3 p * Real.sqrt D.z)))) := by
    rw [← hWeightSumEqLogProd, neg_mul_eq_mul_neg, Finset.sum_mul]
    refine Finset.sum_le_sum fun p hp => mul_le_mul_of_nonneg_left ?_ (hwt p)
    rw [hWeightEqATwo p hp]
    calc -((Fintype.card κ : ℝ) * (D.g.β / D.sc'.T + 400 * w.supportedSet * D.ε * D.a₂ * Real.sqrt D.z)) = ∑ α, (0 - (D.g.β / D.sc'.T + 400 * w.supportedSet * D.ε * D.a₂ * Real.sqrt D.z)) := by
          simp only [Finset.sum_sub_distrib, Finset.sum_const_zero, Finset.sum_const, Finset.card_univ,
            nsmul_eq_mul] <;> ring
      _ ≤ ∑ α, (((D.hConstants2 α).towerRect (D.iA α)).cappedRectangleSumAboveCutoff (D.g.β * Real.exp (D.iA α * D.g.η)) (D.hComm4 α p) (p.1.P : ℕ) - (D.g.β / D.sc'.T + 400 * w.supportedSet * D.ε * D.a₂ * Real.sqrt D.z)) := Finset.sum_le_sum fun α _ => by
          linarith [(hGap4 p hp α).2]
  have hNScaledEstimate := mul_le_mul_of_nonneg_left hLogProdExpDiffEstimate hNPos.le
  have hNScaledQRelation := mul_le_mul_of_nonneg_left hWeightedSumLower hNPos.le
  have hWeightedATwoSumLe : (∑ p ∈ D.P₂, w.logPrimeWeight p * (D.a₂ * ((Fintype.card κ : ℝ) * (D.N : ℝ) / D.innerScale.T + D.innerScale.T ^ 9 / (2 * ρ)))) ≤ (D.N : ℝ) * ((Fintype.card κ : ℝ) * D.a₂) := by
    rw [← Finset.sum_mul, hWeightSumEqLogProd]
    have hRhoPos : 0 < ρ := lt_of_lt_of_le (pow_pos hBaseTPos 10) hρ
    have hX1 : (Fintype.card κ : ℝ) * (D.N : ℝ) / D.innerScale.T ≤ (Fintype.card κ : ℝ) * (D.N : ℝ) / (2 * D.sc.T ^ 2) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hTwoTSqLeBaseT
    have hX2 : D.innerScale.T ^ 9 / (2 * ρ) ≤ 1 / (2 * D.sc.T ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hTSqLeBaseT : D.sc.T ^ 2 ≤ D.innerScale.T := by linarith only [hTwoTSqLeBaseT, sq_nonneg D.sc.T]
      have hBaseTPowScaledBound := mul_le_mul_of_nonneg_left hTSqLeBaseT (pow_pos hBaseTPos 9).le
      have e : D.innerScale.T ^ 9 * D.innerScale.T = D.innerScale.T ^ 10 := by ring
      linarith only [hBaseTPowScaledBound, e, hρ]
    have hY : (Fintype.card κ : ℝ) * (D.N : ℝ) / D.innerScale.T + D.innerScale.T ^ 9 / (2 * ρ) ≤ ((Fintype.card κ : ℝ) * (D.N : ℝ) + 1) / (2 * D.sc.T ^ 2) := by
      rw [add_div]; linarith
    have hnN : 1 ≤ (Fintype.card κ : ℝ) * (D.N : ℝ) := one_le_mul_of_one_le_of_one_le hOneLeCardKappa hN1
    calc Real.log ((∏ Q ∈ D.Qs, (Q : ℕ) : ℕ) : ℝ) * (D.a₂ * ((Fintype.card κ : ℝ) * (D.N : ℝ) / D.innerScale.T + D.innerScale.T ^ 9 / (2 * ρ)))
        ≤ D.sc.T ^ 2 * (D.a₂ * (((Fintype.card κ : ℝ) * (D.N : ℝ) + 1) / (2 * D.sc.T ^ 2))) :=
          mul_le_mul hLogProdLeTSq (mul_le_mul_of_nonneg_left hY hATwoNonneg) (mul_nonneg hATwoNonneg (by positivity)) (by positivity)
      _ = D.a₂ * (((Fintype.card κ : ℝ) * (D.N : ℝ) + 1) / 2) := by field_simp
      _ ≤ (D.N : ℝ) * ((Fintype.card κ : ℝ) * D.a₂) := by nlinarith only [hnN, hATwoNonneg]
  have hLogProdErrorEstimate : 2 * (Real.log ((∏ Q ∈ D.Qs, (Q : ℕ) : ℕ) : ℝ) * ((Fintype.card κ : ℝ) * (D.g.β / D.sc'.T + 400 * w.supportedSet * D.ε * D.a₂ * Real.sqrt D.z))) + D.g.β +
      Real.log ((∏ Q ∈ D.Qs, (Q : ℕ) : ℕ) : ℝ) * ((Fintype.card κ : ℝ) * (80 * w.supportedSet ^ 2 * D.ε * D.a₂ * Real.sqrt D.z + D.g.β / D.sc.T ^ 3)) + (Fintype.card κ : ℝ) * D.a₂ ≤
      (Fintype.card κ : ℝ) * (10 ^ 4 * w.supportedSet ^ 2 * D.ε * D.a₂ * Real.sqrt D.z * Real.log ((∏ Q ∈ D.Qs, (Q : ℕ) : ℕ) : ℝ) + D.a₂ + 10 * D.g.β) := by
    have f1 : Real.log ((∏ Q ∈ D.Qs, (Q : ℕ) : ℕ) : ℝ) * (D.g.β / D.sc'.T) ≤ D.g.β := by
      calc Real.log ((∏ Q ∈ D.Qs, (Q : ℕ) : ℕ) : ℝ) * (D.g.β / D.sc'.T) ≤ D.sc'.T * (D.g.β / D.sc'.T) :=
            mul_le_mul_of_nonneg_right (hLogProdLeTSq.trans hTSqLeInnerT) (div_nonneg hBetaPos.le hInnerTPos.le)
        _ = D.g.β := by field_simp
    have f2 : Real.log ((∏ Q ∈ D.Qs, (Q : ℕ) : ℕ) : ℝ) * (D.g.β / D.sc.T ^ 3) ≤ D.g.β := by
      have : D.sc.T ^ 2 ≤ D.sc.T ^ 3 := pow_le_pow_right₀ hOneLeT2 (by norm_num)
      calc Real.log ((∏ Q ∈ D.Qs, (Q : ℕ) : ℕ) : ℝ) * (D.g.β / D.sc.T ^ 3) ≤ D.sc.T ^ 3 * (D.g.β / D.sc.T ^ 3) :=
            mul_le_mul_of_nonneg_right (hLogProdLeTSq.trans this) (div_nonneg hBetaPos.le (by positivity))
        _ = D.g.β := by field_simp
    have hQ : 0 ≤ Real.log ((∏ Q ∈ D.Qs, (Q : ℕ) : ℕ) : ℝ) * (Fintype.card κ : ℝ) * D.ε * D.a₂ * Real.sqrt D.z := by
      have := D.hEpsNonneg2
      positivity
    have hMulQBound := mul_le_mul_of_nonneg_right hDLeSq hQ
    have hCardScaledFirst := mul_le_mul_of_nonneg_left f1 hCardKappaNonneg
    have hCardScaledSecond := mul_le_mul_of_nonneg_left f2 hCardKappaNonneg
    have hBetaLeCardMulBeta : D.g.β ≤ (Fintype.card κ : ℝ) * D.g.β := by
      have := mul_le_mul_of_nonneg_right hOneLeCardKappa hBetaPos.le
      linarith only [this]
    have hCardMulBetaNonneg : 0 ≤ (Fintype.card κ : ℝ) * D.g.β := mul_nonneg hCardKappaNonneg hBetaPos.le
    have hSqWeightedErrorNonneg : 0 ≤ w.supportedSet ^ 2 * (Real.log ((∏ Q ∈ D.Qs, (Q : ℕ) : ℕ) : ℝ) * (Fintype.card κ : ℝ) * D.ε * D.a₂ * Real.sqrt D.z) := mul_nonneg (by positivity) hQ
    linarith only [hMulQBound, hCardScaledFirst, hCardScaledSecond, hBetaLeCardMulBeta, hCardMulBetaNonneg, hSqWeightedErrorNonneg]
  have hNScaledErrorBound := mul_le_mul_of_nonneg_left hLogProdErrorEstimate hNPos.le
  have hper : ∀ p ∈ D.Ps, (D.N : ℝ) * (∑ α, ((D.g.intervalRect (D.iA α) (D.tA α)).cappedRectangleSumAboveCutoff (D.g.β * Real.exp (D.tA α * D.g.η)) (D.s α p) (p.1.P : ℕ) + ((D.hConstants2 α).towerRect (D.iA α)).cappedRectangleSumAboveCutoff (D.g.β * Real.exp (D.iA α * D.g.η)) (D.s α p) (p.1.P : ℕ) - D.s α p * Real.log (p.1.P : ℕ))) + (∑ α, (D.N : ℝ) * (D.s α p * (Real.log (p.1.P : ℕ) + 3 * D.g.η) + 200 * D.sc.n * Real.log (D.g.β * D.innerScale.T) * (D.g.β * Real.exp (D.iA α * D.g.η)) / (p.1.P : ℕ)) + D.g.β / D.innerScale.T) + (D.N : ℝ) * ((Fintype.card κ : ℝ) * (80 * w.supportedSet ^ 2 * D.ε * D.primeWeight3 p * Real.sqrt D.z + D.g.β / D.sc.T ^ 3)) ≤
      (D.N : ℝ) * (∑ α, ((D.g.intervalRect (D.iA α) (D.tA α)).cappedRectangleSumAboveCutoff (D.g.β * Real.exp (D.tA α * D.g.η)) (D.hComm4 α p) (p.1.P : ℕ) - (D.g.β / D.sc'.T + 400 * w.supportedSet * D.ε * D.primeWeight3 p * Real.sqrt D.z))) + (D.N : ℝ) * (∑ α, (((D.hConstants2 α).towerRect (D.iA α)).cappedRectangleSumAboveCutoff (D.g.β * Real.exp (D.iA α * D.g.η)) (D.hComm4 α p) (p.1.P : ℕ) - (D.g.β / D.sc'.T + 400 * w.supportedSet * D.ε * D.primeWeight3 p * Real.sqrt D.z))) + (D.N : ℝ) * (∑ α, (3 * D.g.β / D.sc.T + 10 ^ 4 * w.supportedSet ^ 2 * D.ε * D.radius7 p * Real.sqrt D.z + 3 * D.g.η * D.s α p + c * D.sc.n * Real.log (D.g.β * D.sc.T) * (D.g.β * Real.exp (D.iA α * D.g.η)) / (p.1.P : ℕ))) := by
    intro p hp
    have hAlphaWeightEqS : ∀ α, D.hComm4 α p = D.s α p := fun α => by simp [CompositeModulusData.hComm4, hp]
    have hWeightEqSupWeight : D.primeWeight3 p = D.radius7 p := by simp [CompositeModulusData.primeWeight3, hp]
    simp only [hAlphaWeightEqS, hWeightEqSupWeight]
    have hP0 : (0 : ℝ) < ((p.1.P : ℕ) : ℝ) := by exact_mod_cast (p.1.P).2.pos
    have hBetaQuotientSumLe : 2 * (D.g.β / D.sc'.T) + D.g.β / D.sc.T ^ 3 + D.g.β / D.innerScale.T ≤ 3 * D.g.β / D.sc.T := by
      have a1 := div_le_three_quarter_div hBetaPos.le hTPos hFourTLeInnerT
      have a2 := div_le_three_quarter_div hBetaPos.le hTPos hFourTLeCube
      have a3 := div_le_three_quarter_div hBetaPos.le hTPos hFourTLeBaseT
      linarith
    have hSupWeightErrorLe : 2 * (400 * w.supportedSet * D.ε * D.radius7 p * Real.sqrt D.z) + 80 * w.supportedSet ^ 2 * D.ε * D.radius7 p * Real.sqrt D.z ≤
        10 ^ 4 * w.supportedSet ^ 2 * D.ε * D.radius7 p * Real.sqrt D.z := by
      have hQ : 0 ≤ D.ε * D.radius7 p * Real.sqrt D.z :=
        mul_nonneg (mul_nonneg D.hEpsNonneg2 (D.hSupWeightNonneg p)) (Real.sqrt_nonneg _)
      have := mul_le_mul_of_nonneg_right hDLeSq hQ
      have h2 : 0 ≤ w.supportedSet ^ 2 * (D.ε * D.radius7 p * Real.sqrt D.z) := mul_nonneg (by positivity) hQ
      linarith only [this, h2]
    have hL : 200 * Real.log (D.g.β * D.innerScale.T) ≤ (c : ℝ) * Real.log (D.g.β * D.sc.T) := by
      have hTwoHundredKLeC2 : 200 * k ≤ c := two_hundred_mul_le_of_big hc
      have hTwoHundredKLeCReal : (200 : ℝ) * k ≤ c := by exact_mod_cast hTwoHundredKLeC2
      have hlb : 0 ≤ Real.log D.g.β := Real.log_nonneg hOneLeBeta
      have hLogTNonneg : 0 ≤ Real.log D.sc.T := Real.log_nonneg hOneLeT2
      have hOneLeKCast : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
      rw [hT'', Real.log_mul hBetaPos.ne' (by positivity), Real.log_pow, Real.log_mul hBetaPos.ne' hTPos.ne']
      nlinarith only [hTwoHundredKLeCReal, hlb, hLogTNonneg, hOneLeKCast]
    have hα : ∀ α ∈ (Finset.univ : Finset κ),
        2 * (D.g.β / D.sc'.T + 400 * w.supportedSet * D.ε * D.radius7 p * Real.sqrt D.z) + (80 * w.supportedSet ^ 2 * D.ε * D.radius7 p * Real.sqrt D.z + D.g.β / D.sc.T ^ 3) +
          D.g.β / D.innerScale.T + 3 * D.g.η * D.s α p +
          200 * D.sc.n * Real.log (D.g.β * D.innerScale.T) * (D.g.β * Real.exp (D.iA α * D.g.η)) / (p.1.P : ℕ) ≤
        3 * D.g.β / D.sc.T + 10 ^ 4 * w.supportedSet ^ 2 * D.ε * D.radius7 p * Real.sqrt D.z + 3 * D.g.η * D.s α p +
          c * D.sc.n * Real.log (D.g.β * D.sc.T) * (D.g.β * Real.exp (D.iA α * D.g.η)) / (p.1.P : ℕ) := by
      intro α _
      have hExpQuotientNonneg : 0 ≤ (D.sc.n : ℝ) * (D.g.β * Real.exp (D.iA α * D.g.η)) / ((p.1.P : ℕ) : ℝ) :=
        div_nonneg (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hBetaPos.le (Real.exp_pos _).le)) hP0.le
      have h2 : 200 * D.sc.n * Real.log (D.g.β * D.innerScale.T) * (D.g.β * Real.exp (D.iA α * D.g.η)) / (p.1.P : ℕ) ≤
          c * D.sc.n * Real.log (D.g.β * D.sc.T) * (D.g.β * Real.exp (D.iA α * D.g.η)) / (p.1.P : ℕ) := by
        calc 200 * D.sc.n * Real.log (D.g.β * D.innerScale.T) * (D.g.β * Real.exp (D.iA α * D.g.η)) / (p.1.P : ℕ)
            = (200 * Real.log (D.g.β * D.innerScale.T)) * ((D.sc.n : ℝ) * (D.g.β * Real.exp (D.iA α * D.g.η)) / ((p.1.P : ℕ) : ℝ)) := by ring
          _ ≤ ((c : ℝ) * Real.log (D.g.β * D.sc.T)) * ((D.sc.n : ℝ) * (D.g.β * Real.exp (D.iA α * D.g.η)) / ((p.1.P : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_right hL hExpQuotientNonneg
          _ = c * D.sc.n * Real.log (D.g.β * D.sc.T) * (D.g.β * Real.exp (D.iA α * D.g.η)) / (p.1.P : ℕ) := by ring
      linarith
    have hsum := mul_le_mul_of_nonneg_left (Finset.sum_le_sum hα) hNPos.le
    have hBetaDivBaseTLeScaled : D.g.β / D.innerScale.T ≤ (D.N : ℝ) * ((Fintype.card κ : ℝ) * (D.g.β / D.innerScale.T)) := by
      have hBetaDivBaseTNonneg : 0 ≤ D.g.β / D.innerScale.T := div_nonneg hBetaPos.le hBaseTPos.le
      have : 1 ≤ (D.N : ℝ) * (Fintype.card κ : ℝ) := one_le_mul_of_one_le_of_one_le hN1 hOneLeCardKappa
      nlinarith only [this, hBetaDivBaseTNonneg]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_add, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.sum_div] at hsum ⊢
    linarith only [hsum, hBetaDivBaseTLeScaled]
  have hW := Finset.sum_le_sum fun p hp => mul_le_mul_of_nonneg_left (hper p hp) (hwt p)
  have e1 : (D.N : ℝ) * (∑ p ∈ D.Ps, w.logPrimeWeight p * (∑ α, ((D.g.intervalRect (D.iA α) (D.tA α)).cappedRectangleSumAboveCutoff (D.g.β * Real.exp (D.tA α * D.g.η)) (D.s α p) (p.1.P : ℕ) + ((D.hConstants2 α).towerRect (D.iA α)).cappedRectangleSumAboveCutoff (D.g.β * Real.exp (D.iA α * D.g.η)) (D.s α p) (p.1.P : ℕ) - D.s α p * Real.log (p.1.P : ℕ)))) + (∑ p ∈ D.Ps, w.logPrimeWeight p * (∑ α, (D.N : ℝ) * (D.s α p * (Real.log (p.1.P : ℕ) + 3 * D.g.η) + 200 * D.sc.n * Real.log (D.g.β * D.innerScale.T) * (D.g.β * Real.exp (D.iA α * D.g.η)) / (p.1.P : ℕ)) + D.g.β / D.innerScale.T)) + (D.N : ℝ) * (∑ p ∈ D.Ps, w.logPrimeWeight p * ((Fintype.card κ : ℝ) * (80 * w.supportedSet ^ 2 * D.ε * D.primeWeight3 p * Real.sqrt D.z + D.g.β / D.sc.T ^ 3))) =
      ∑ p ∈ D.Ps, w.logPrimeWeight p * ((D.N : ℝ) * (∑ α, ((D.g.intervalRect (D.iA α) (D.tA α)).cappedRectangleSumAboveCutoff (D.g.β * Real.exp (D.tA α * D.g.η)) (D.s α p) (p.1.P : ℕ) + ((D.hConstants2 α).towerRect (D.iA α)).cappedRectangleSumAboveCutoff (D.g.β * Real.exp (D.iA α * D.g.η)) (D.s α p) (p.1.P : ℕ) - D.s α p * Real.log (p.1.P : ℕ))) + (∑ α, (D.N : ℝ) * (D.s α p * (Real.log (p.1.P : ℕ) + 3 * D.g.η) + 200 * D.sc.n * Real.log (D.g.β * D.innerScale.T) * (D.g.β * Real.exp (D.iA α * D.g.η)) / (p.1.P : ℕ)) + D.g.β / D.innerScale.T) + (D.N : ℝ) * ((Fintype.card κ : ℝ) * (80 * w.supportedSet ^ 2 * D.ε * D.primeWeight3 p * Real.sqrt D.z + D.g.β / D.sc.T ^ 3))) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p _ => by ring
  have e2 : (D.N : ℝ) * (∑ p ∈ D.Ps, w.logPrimeWeight p * (∑ α, ((D.g.intervalRect (D.iA α) (D.tA α)).cappedRectangleSumAboveCutoff (D.g.β * Real.exp (D.tA α * D.g.η)) (D.hComm4 α p) (p.1.P : ℕ) - (D.g.β / D.sc'.T + 400 * w.supportedSet * D.ε * D.primeWeight3 p * Real.sqrt D.z)))) + (D.N : ℝ) * (∑ p ∈ D.Ps, w.logPrimeWeight p * (∑ α, (((D.hConstants2 α).towerRect (D.iA α)).cappedRectangleSumAboveCutoff (D.g.β * Real.exp (D.iA α * D.g.η)) (D.hComm4 α p) (p.1.P : ℕ) - (D.g.β / D.sc'.T + 400 * w.supportedSet * D.ε * D.primeWeight3 p * Real.sqrt D.z)))) + (D.N : ℝ) * (∑ p ∈ D.Ps, w.logPrimeWeight p * (∑ α, (3 * D.g.β / D.sc.T + 10 ^ 4 * w.supportedSet ^ 2 * D.ε * D.radius7 p * Real.sqrt D.z + 3 * D.g.η * D.s α p + c * D.sc.n * Real.log (D.g.β * D.sc.T) * (D.g.β * Real.exp (D.iA α * D.g.η)) / (p.1.P : ℕ)))) =
      ∑ p ∈ D.Ps, w.logPrimeWeight p * ((D.N : ℝ) * (∑ α, ((D.g.intervalRect (D.iA α) (D.tA α)).cappedRectangleSumAboveCutoff (D.g.β * Real.exp (D.tA α * D.g.η)) (D.hComm4 α p) (p.1.P : ℕ) - (D.g.β / D.sc'.T + 400 * w.supportedSet * D.ε * D.primeWeight3 p * Real.sqrt D.z))) + (D.N : ℝ) * (∑ α, (((D.hConstants2 α).towerRect (D.iA α)).cappedRectangleSumAboveCutoff (D.g.β * Real.exp (D.iA α * D.g.η)) (D.hComm4 α p) (p.1.P : ℕ) - (D.g.β / D.sc'.T + 400 * w.supportedSet * D.ε * D.primeWeight3 p * Real.sqrt D.z))) + (D.N : ℝ) * (∑ α, (3 * D.g.β / D.sc.T + 10 ^ 4 * w.supportedSet ^ 2 * D.ε * D.radius7 p * Real.sqrt D.z + 3 * D.g.η * D.s α p + c * D.sc.n * Real.log (D.g.β * D.sc.T) * (D.g.β * Real.exp (D.iA α * D.g.η)) / (p.1.P : ℕ)))) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p _ => by ring
  intro hSumCondition
  simp only [Finset.sum_union hdisj, Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at hSumCondition
  have hNScaledDiffNonneg : 0 ≤ ((D.N : ℝ) * (D.heightA - ((∑ p ∈ D.Ps, w.logPrimeWeight p * (∑ α, ((D.g.intervalRect (D.iA α) (D.tA α)).cappedRectangleSumAboveCutoff (D.g.β * Real.exp (D.tA α * D.g.η)) (D.hComm4 α p) (p.1.P : ℕ) - (D.g.β / D.sc'.T + 400 * w.supportedSet * D.ε * D.primeWeight3 p * Real.sqrt D.z)))) + (∑ p ∈ D.P₂, w.logPrimeWeight p * (∑ α, ((D.g.intervalRect (D.iA α) (D.tA α)).cappedRectangleSumAboveCutoff (D.g.β * Real.exp (D.tA α * D.g.η)) (D.hComm4 α p) (p.1.P : ℕ) - (D.g.β / D.sc'.T + 400 * w.supportedSet * D.ε * D.primeWeight3 p * Real.sqrt D.z)))))) + ((D.N : ℝ) * D.R * D.sc'.T * Real.log (D.g.β * D.sc'.G)) ^ exponent18) +
        ((D.N : ℝ) * (D.heightB - ((∑ p ∈ D.Ps, w.logPrimeWeight p * (∑ α, (((D.hConstants2 α).towerRect (D.iA α)).cappedRectangleSumAboveCutoff (D.g.β * Real.exp (D.iA α * D.g.η)) (D.hComm4 α p) (p.1.P : ℕ) - (D.g.β / D.sc'.T + 400 * w.supportedSet * D.ε * D.primeWeight3 p * Real.sqrt D.z)))) + (∑ p ∈ D.P₂, w.logPrimeWeight p * (∑ α, (((D.hConstants2 α).towerRect (D.iA α)).cappedRectangleSumAboveCutoff (D.g.β * Real.exp (D.iA α * D.g.η)) (D.hComm4 α p) (p.1.P : ℕ) - (D.g.β / D.sc'.T + 400 * w.supportedSet * D.ε * D.primeWeight3 p * Real.sqrt D.z)))))) + ((D.N : ℝ) * D.R * D.sc'.T * Real.log (D.g.β * D.sc'.G)) ^ exponent18) +
        2 * B₁ + B₂ + 100 * w.supportedSet * upperThreshold * Real.log (100 * upperThreshold / (D.innerScale.T ^ 20)⁻¹) + 30 * (D.innerScale.T ^ 20)⁻¹ * slotDegree +
        (∑ p ∈ D.Ps, w.logPrimeWeight p * (∑ α, (D.N : ℝ) * (D.s α p * (Real.log (p.1.P : ℕ) + 3 * D.g.η) + 200 * D.sc.n * Real.log (D.g.β * D.innerScale.T) * (D.g.β * Real.exp (D.iA α * D.g.η)) / (p.1.P : ℕ)) + D.g.β / D.innerScale.T)) + (∑ p ∈ D.P₂, w.logPrimeWeight p * (D.a₂ * ((Fintype.card κ : ℝ) * (D.N : ℝ) / D.innerScale.T + D.innerScale.T ^ 9 / (2 * ρ)))) +
        100 * w.supportedSet ^ 3 * (22 * upperThreshold + 56) * Real.log (100 * w.supportedSet * (22 * upperThreshold + 56) * (2 * baseSubmodule + 2 * B₁ +
          100 * w.supportedSet * upperThreshold * Real.log (100 * upperThreshold / (D.innerScale.T ^ 20)⁻¹) + B₂ + 3) / (D.innerScale.T ^ 20)⁻¹) ^ 2 +
        10 * w.supportedSet * (2 * (4 * w.supportedSet * (D.ε + 1 / D.sc'.T) * Real.sqrt ((Fintype.card κ : ℝ) * (D.N : ℝ))) + 30 * (D.innerScale.T ^ 20)⁻¹ + E₀ + (D.innerScale.T ^ 20)⁻¹) * slotDegree := hSumCondition
  have hM' : 2 * ((D.N : ℝ) * D.R * D.sc'.T * Real.log (D.g.β * D.sc'.G)) ^ exponent18 + 2 * B₁ + B₂ + 100 * w.supportedSet * upperThreshold * Real.log (100 * upperThreshold / (D.innerScale.T ^ 20)⁻¹) +
      100 * w.supportedSet ^ 3 * (22 * upperThreshold + 56) * Real.log (100 * w.supportedSet * (22 * upperThreshold + 56) * (2 * baseSubmodule + 2 * B₁ +
          100 * w.supportedSet * upperThreshold * Real.log (100 * upperThreshold / (D.innerScale.T ^ 20)⁻¹) + B₂ + 3) / (D.innerScale.T ^ 20)⁻¹) ^ 2 ≤ (D.N : ℝ) * D.g.β := hM
  have hCombinedErrorEstimate : 30 * (D.innerScale.T ^ 20)⁻¹ * slotDegree + 10 * w.supportedSet * (2 * (4 * w.supportedSet * (D.ε + 1 / D.sc'.T) * Real.sqrt ((Fintype.card κ : ℝ) * (D.N : ℝ))) +
      30 * (D.innerScale.T ^ 20)⁻¹ + E₀ + (D.innerScale.T ^ 20)⁻¹) * slotDegree ≤ (D.N : ℝ) * ((∑ p ∈ D.Ps, w.logPrimeWeight p * ((Fintype.card κ : ℝ) * (80 * w.supportedSet ^ 2 * D.ε * D.primeWeight3 p * Real.sqrt D.z + D.g.β / D.sc.T ^ 3))) + (∑ p ∈ D.P₂, w.logPrimeWeight p * ((Fintype.card κ : ℝ) * (80 * w.supportedSet ^ 2 * D.ε * D.primeWeight3 p * Real.sqrt D.z + D.g.β / D.sc.T ^ 3)))) := hUnionEstimate
  have hWeightedSSumEstimate : (D.N : ℝ) * (∑ p ∈ D.Ps, w.logPrimeWeight p * (∑ α, ((D.g.intervalRect (D.iA α) (D.tA α)).cappedRectangleSumAboveCutoff (D.g.β * Real.exp (D.tA α * D.g.η)) (D.s α p) (p.1.P : ℕ) + ((D.hConstants2 α).towerRect (D.iA α)).cappedRectangleSumAboveCutoff (D.g.β * Real.exp (D.iA α * D.g.η)) (D.s α p) (p.1.P : ℕ) - D.s α p * Real.log (p.1.P : ℕ)))) ≤ (D.N : ℝ) * (∑ p ∈ D.Ps, w.logPrimeWeight p * (∑ α, ((D.g.intervalRect (D.iA α) (D.tA α)).cappedRectangleSumAboveCutoff (D.g.β * Real.exp (D.tA α * D.g.η)) (D.hComm4 α p) (p.1.P : ℕ) - (D.g.β / D.sc'.T + 400 * w.supportedSet * D.ε * D.primeWeight3 p * Real.sqrt D.z)))) + (D.N : ℝ) * (∑ p ∈ D.Ps, w.logPrimeWeight p * (∑ α, (((D.hConstants2 α).towerRect (D.iA α)).cappedRectangleSumAboveCutoff (D.g.β * Real.exp (D.iA α * D.g.η)) (D.hComm4 α p) (p.1.P : ℕ) - (D.g.β / D.sc'.T + 400 * w.supportedSet * D.ε * D.primeWeight3 p * Real.sqrt D.z)))) + (D.N : ℝ) * (∑ p ∈ D.Ps, w.logPrimeWeight p * (∑ α, (3 * D.g.β / D.sc.T + 10 ^ 4 * w.supportedSet ^ 2 * D.ε * D.radius7 p * Real.sqrt D.z + 3 * D.g.η * D.s α p + c * D.sc.n * Real.log (D.g.β * D.sc.T) * (D.g.β * Real.exp (D.iA α * D.g.η)) / (p.1.P : ℕ)))) -
      (∑ p ∈ D.Ps, w.logPrimeWeight p * (∑ α, (D.N : ℝ) * (D.s α p * (Real.log (p.1.P : ℕ) + 3 * D.g.η) + 200 * D.sc.n * Real.log (D.g.β * D.innerScale.T) * (D.g.β * Real.exp (D.iA α * D.g.η)) / (p.1.P : ℕ)) + D.g.β / D.innerScale.T)) - (D.N : ℝ) * (∑ p ∈ D.Ps, w.logPrimeWeight p * ((Fintype.card κ : ℝ) * (80 * w.supportedSet ^ 2 * D.ε * D.primeWeight3 p * Real.sqrt D.z + D.g.β / D.sc.T ^ 3))) := by linarith only [hW, e1, e2]
  have hWeightedDiffSumEstimate : (D.N : ℝ) * (∑ p ∈ D.Ps, w.logPrimeWeight p * (∑ α, ((D.g.intervalRect (D.iA α) (D.tA α)).cappedRectangleSumAboveCutoff (D.g.β * Real.exp (D.tA α * D.g.η)) (D.hComm4 α p) (p.1.P : ℕ) - (D.g.β / D.sc'.T + 400 * w.supportedSet * D.ε * D.primeWeight3 p * Real.sqrt D.z)))) + (D.N : ℝ) * (∑ p ∈ D.Ps, w.logPrimeWeight p * (∑ α, (((D.hConstants2 α).towerRect (D.iA α)).cappedRectangleSumAboveCutoff (D.g.β * Real.exp (D.iA α * D.g.η)) (D.hComm4 α p) (p.1.P : ℕ) - (D.g.β / D.sc'.T + 400 * w.supportedSet * D.ε * D.primeWeight3 p * Real.sqrt D.z)))) ≤ (D.N : ℝ) * D.heightA + (D.N : ℝ) * D.heightB -
      (D.N : ℝ) * (∑ p ∈ D.P₂, w.logPrimeWeight p * (∑ α, ((D.g.intervalRect (D.iA α) (D.tA α)).cappedRectangleSumAboveCutoff (D.g.β * Real.exp (D.tA α * D.g.η)) (D.hComm4 α p) (p.1.P : ℕ) - (D.g.β / D.sc'.T + 400 * w.supportedSet * D.ε * D.primeWeight3 p * Real.sqrt D.z)))) - (D.N : ℝ) * (∑ p ∈ D.P₂, w.logPrimeWeight p * (∑ α, (((D.hConstants2 α).towerRect (D.iA α)).cappedRectangleSumAboveCutoff (D.g.β * Real.exp (D.iA α * D.g.η)) (D.hComm4 α p) (p.1.P : ℕ) - (D.g.β / D.sc'.T + 400 * w.supportedSet * D.ε * D.primeWeight3 p * Real.sqrt D.z)))) + (2 * ((D.N : ℝ) * D.R * D.sc'.T * Real.log (D.g.β * D.sc'.G)) ^ exponent18 + 2 * B₁ + B₂ + 100 * w.supportedSet * upperThreshold * Real.log (100 * upperThreshold / (D.innerScale.T ^ 20)⁻¹) +
      100 * w.supportedSet ^ 3 * (22 * upperThreshold + 56) * Real.log (100 * w.supportedSet * (22 * upperThreshold + 56) * (2 * baseSubmodule + 2 * B₁ +
          100 * w.supportedSet * upperThreshold * Real.log (100 * upperThreshold / (D.innerScale.T ^ 20)⁻¹) + B₂ + 3) / (D.innerScale.T ^ 20)⁻¹) ^ 2) + (30 * (D.innerScale.T ^ 20)⁻¹ * slotDegree + 10 * w.supportedSet * (2 * (4 * w.supportedSet * (D.ε + 1 / D.sc'.T) * Real.sqrt ((Fintype.card κ : ℝ) * (D.N : ℝ))) +
      30 * (D.innerScale.T ^ 20)⁻¹ + E₀ + (D.innerScale.T ^ 20)⁻¹) * slotDegree) + (∑ p ∈ D.Ps, w.logPrimeWeight p * (∑ α, (D.N : ℝ) * (D.s α p * (Real.log (p.1.P : ℕ) + 3 * D.g.η) + 200 * D.sc.n * Real.log (D.g.β * D.innerScale.T) * (D.g.β * Real.exp (D.iA α * D.g.η)) / (p.1.P : ℕ)) + D.g.β / D.innerScale.T)) + (∑ p ∈ D.P₂, w.logPrimeWeight p * (D.a₂ * ((Fintype.card κ : ℝ) * (D.N : ℝ) / D.innerScale.T + D.innerScale.T ^ 9 / (2 * ρ)))) := by
    linarith only [hNScaledDiffNonneg]
  have step3 : -((D.N : ℝ) * (∑ p ∈ D.P₂, w.logPrimeWeight p * (∑ α, ((D.g.intervalRect (D.iA α) (D.tA α)).cappedRectangleSumAboveCutoff (D.g.β * Real.exp (D.tA α * D.g.η)) (D.hComm4 α p) (p.1.P : ℕ) - (D.g.β / D.sc'.T + 400 * w.supportedSet * D.ε * D.primeWeight3 p * Real.sqrt D.z))))) - (D.N : ℝ) * (∑ p ∈ D.P₂, w.logPrimeWeight p * (∑ α, (((D.hConstants2 α).towerRect (D.iA α)).cappedRectangleSumAboveCutoff (D.g.β * Real.exp (D.iA α * D.g.η)) (D.hComm4 α p) (p.1.P : ℕ) - (D.g.β / D.sc'.T + 400 * w.supportedSet * D.ε * D.primeWeight3 p * Real.sqrt D.z)))) ≤
      -((D.N : ℝ) * (Real.log ((∏ Q ∈ D.Qs, (Q : ℕ) : ℕ) : ℝ) * ((1 - D.g.η) * ∑ α, ((D.g.β * Real.exp (D.tA α * D.g.η)) - (D.g.β * Real.exp (D.iA α * D.g.η)))))) + 2 * ((D.N : ℝ) * (Real.log ((∏ Q ∈ D.Qs, (Q : ℕ) : ℕ) : ℝ) * ((Fintype.card κ : ℝ) * (D.g.β / D.sc'.T + 400 * w.supportedSet * D.ε * D.a₂ * Real.sqrt D.z)))) := by
    linarith only [hNScaledEstimate, hNScaledQRelation]
  refine le_of_mul_le_mul_left ?_ hNPos
  show (D.N : ℝ) * (∑ p ∈ D.Ps, w.logPrimeWeight p * (∑ α, ((D.g.intervalRect (D.iA α) (D.tA α)).cappedRectangleSumAboveCutoff (D.g.β * Real.exp (D.tA α * D.g.η)) (D.s α p) (p.1.P : ℕ) + ((D.hConstants2 α).towerRect (D.iA α)).cappedRectangleSumAboveCutoff (D.g.β * Real.exp (D.iA α * D.g.η)) (D.s α p) (p.1.P : ℕ) - D.s α p * Real.log (p.1.P : ℕ)))) ≤ (D.N : ℝ) * (D.heightA + D.heightB - (1 - D.g.η) * Real.log ((∏ Q ∈ D.Qs, (Q : ℕ) : ℕ) : ℝ) * ∑ α, ((D.g.β * Real.exp (D.tA α * D.g.η)) - (D.g.β * Real.exp (D.iA α * D.g.η))) + (∑ p ∈ D.Ps, w.logPrimeWeight p * (∑ α, (3 * D.g.β / D.sc.T + 10 ^ 4 * w.supportedSet ^ 2 * D.ε * D.radius7 p * Real.sqrt D.z + 3 * D.g.η * D.s α p + c * D.sc.n * Real.log (D.g.β * D.sc.T) * (D.g.β * Real.exp (D.iA α * D.g.η)) / (p.1.P : ℕ)))) +
    (Fintype.card κ : ℝ) * (10 ^ 4 * w.supportedSet ^ 2 * D.ε * D.a₂ * Real.sqrt D.z * Real.log ((∏ Q ∈ D.Qs, (Q : ℕ) : ℕ) : ℝ) + D.a₂ + 10 * D.g.β))
  rw [hWeightedErrorSumEq] at hCombinedErrorEstimate
  linarith only [hWeightedDiffSumEstimate, step3, hM', hCombinedErrorEstimate, hWeightedATwoSumLe, hNScaledErrorBound, hWeightedSSumEstimate]

end CompositeModulusData
end ZeroEstimates.Field.Quantitative2
