/- Reading edition
Proves parameter inequalities for admissible value contexts, then combines chain
contraction estimates and partial transfers to deduce uniform integral group laws and a
final chain contraction conclusion.
-/

import P.NumberFields.P.ProofStepStatementRegistryCopy
import P.NumberFields.A.AdmissibleValueContextInequalitiesPart2
import P.Arithmetic.W.WittCoordinateLawAssemblyPart2

section

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
open AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels MetricCone NumberField HeightElimination
open ArithmeticCore.E (IntegerObservable JointLawApproximation IsAdapted renameFamily2 ModApprox)
open ArithmeticCore.E.InfiniteDepthScaling (scaledCoordWeight)
open ArithmeticCore.G (SignedDigitExpansion IsPlaneNorm)

namespace PrimeSelectionExists

variable {A : LocalExpansionData} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

theorem x_aux_add_margin_le_step {K : ValueContext A n} (hK : K.Admissible6) : K.hXAux + K.S.logP2 ≤ K.L := by
  have h1 := hK.xs2.2.2.1
  have h2 := hK.hundred_mul_div_pow_le hK.j_pos.le (show 13 < 60 by norm_num)
  have h3 : 0 ≤ K.J / (K.Q : ℝ) ^ 60 := div_nonneg hK.j_pos.le (hK.prime_pow_real_pos 60).le
  change _ ≤ K.J / (K.Q : ℝ) ^ 13
  linarith

theorem two_x_aux_le_step {K : ValueContext A n} (hK : K.Admissible6) : 2 * K.hXAux ≤ K.L := by
  have h1 := hK.xs2.2.2.1
  have h2 := hK.hundred_mul_div_pow_le hK.j_pos.le (show 13 < 60 by norm_num)
  have h3 := hK.xs2.2.1
  have h4 : 0 ≤ K.J / (K.Q : ℝ) ^ 60 := div_nonneg hK.j_pos.le (hK.prime_pow_real_pos 60).le
  change _ ≤ K.J / (K.Q : ℝ) ^ 13
  linarith

theorem step_le_J {K : ValueContext A n} (hK : K.Admissible6) : K.L ≤ K.J :=
  div_le_self hK.j_pos.le (hK.one_le_lam_pow 13)

theorem smul_Q_pow_satisfies {K : ValueContext A n} (hK : K.Admissible6) (hAux72 : TowerSandwichLaws K) {c : ℕ} (y : A.M.F)
    (hy : K.HasScaledBounds (K.Q ^ 43) y) (hc : c ≤ 100) : K.S.ActiveKeysBounded (((K.Q ^ c : ℕ) : ℝ≥0) • y) := by
  refine hAux72.low _ _ (hAux72.smul (K.Q ^ c) _ y hy) ?_
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by have := hK.Q_lower_bound; omega) (by omega)

theorem chain_step_contraction (hIntegralRep : IntegralRepresentation) {K : ValueContext A n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
    (hK : K.Admissible6) (hAux72 : ForMostGoodPrimesLaws K.S) (hChainLaws : LayeredChainIndexLaws K dep τ) (R : ReductionData4 K dep τ) (x : ChainLayerIndex K dep) :
    K.S.ForMostGoodPrimes K.μ fun P => (x.2 : ℕ) + 1 ≤ scaledCeiling K τ (G.SignedDigitExpansion.slot x.1) → ∀ m : ℕ,
      m * Real.log (P.1 : ℕ) + budget K dep (chainIndex K dep x.1 x.2) + K.hXAux ≤
        budget K dep (chainIndex K dep x.1 ((x.2 : ℕ) + 1)) → m * Real.log (P.1 : ℕ) ≤ K.J →
      HasSmallDisplacement (X := A.X P.1) R.Z ((A.bracket2 P.1).centeredLift ((m : ℝ≥0) • R.yp))
        (hSumEstimate4 (addCoordinateMultiple (chainIndex K dep x.1 ((x.2 : ℕ) + 1)) (chainIndex K dep x.1 x.2)
          (((P.1 : ℕ) : ℤ) ^ m)))
        (K.π / (K.Q : ℝ) ^ 20) (m * K.invLogPow 59) := by
  by_cases hx : (x.2 : ℕ) + 1 ≤ scaledCeiling K τ (G.SignedDigitExpansion.slot x.1)
  · have hi1 : (x.2 : ℕ) + 1 ≤ K.Q ^ 13 + 1 := hx.trans (hChainLaws.tagBounds (G.SignedDigitExpansion.slot x.1)).2.1
    have hIndexLe : (x.2 : ℕ) ≤ K.Q ^ 13 + 1 := (Nat.le_succ _).trans hi1
    have hNonzero : chainIndex K dep x.1 ((x.2 : ℕ) + 1) ≠ chainIndex K dep x.1 x.2 := by
      intro h
      have := (hChainLaws.chainIndex_inj _ _ _ _ hi1 hIndexLe h).2
      omega
    have hIntEq : IndexIntegrality.int (chainIndex K dep x.1 ((x.2 : ℕ) + 1)) = IndexIntegrality.int (chainIndex K dep x.1 x.2) :=
      (hChainLaws.kind.1 _ _).trans (hChainLaws.kind.1 _ _).symm
    have hBudgetStep : budget K dep (chainIndex K dep x.1 x.2) + 2 * K.hXAux ≤
        budget K dep (chainIndex K dep x.1 ((x.2 : ℕ) + 1)) := by
      rw [hChainLaws.hLevelStep3 _ _ hIndexLe, hChainLaws.hLevelStep3 _ _ hi1]
      have := two_x_aux_le_step hK
      push_cast
      linarith
    have e1 : (fun j => action2 K dep τ (chainIndex K dep x.1 ((x.2 : ℕ) + 1), j)) =
        scaledCoordWeight (G.SignedDigitExpansion.depth3 x.1) ((x.2 : ℕ) + 1) :=
      funext fun j => hChainLaws.chainWeight_eq_scaled _ _ j hx
    have e0 : (fun j => action2 K dep τ (chainIndex K dep x.1 x.2, j)) = scaledCoordWeight (G.SignedDigitExpansion.depth3 x.1) x.2 :=
      funext fun j => hChainLaws.chainWeight_eq_scaled _ _ j (Nat.le_of_succ_le hx)
    have hint : InterlacingTails (fun j => action2 K dep τ (chainIndex K dep x.1 ((x.2 : ℕ) + 1), j))
        (fun j => action2 K dep τ (chainIndex K dep x.1 x.2, j)) := by
      rw [e1, e0]
      exact hChainLaws.scaledWeight_interlacing x.1 x.2
    exact hAux72.mono (hIntegralRep K hK R.Z (budget K dep) _ _ (action2 K dep τ) R.yp R.hCoordFamily
      (fun δ => (hChainLaws.size δ).2) hChainLaws.card.1 hNonzero hIntEq hBudgetStep R.hYp.1 R.hYp.2 hint) le_rfl
      fun P _ h _ => h
  · exact hAux72.mono (hAux72.of_forall (q := fun _ => True) fun _ _ => trivial) hK.mu_nonneg
      fun _ _ _ h => absurd h hx

end PrimeSelectionExists

open PrimeSelectionExists in
theorem uniform_integral_group_laws2 : primeExistenceReduction := by
  intro hSlopeInput transfer hInitialBound8 filtrationLaws hIntegralRep A n ι _ _ K dep τ hN hS R cutSet M hMPos hM hMb
  have hAux72 := hSlopeInput K.S
  have hChainLaws := hInitialBound8 K dep τ hN hS
  have mk := filtrationLaws K hN
  have hμ := hN.mu_nonneg
  have hExceptionalBound := hN.levelBounds3.1
  have hExceptionalLeMu := hN.exceptionalPrimeBound_le_mu
  have hEnergy := hAux72.all (Finset.univ : Finset (ChainLayerIndex K dep)) K.μ _
    fun x _ => chain_step_contraction hIntegralRep hN hAux72 hChainLaws R x
  have hRangeBound := hAux72.all (Finset.range K.j₀) (K.S.levelBounds3 + K.S.levelBounds3)
    (fun l P => A.B.mapVector P.1 (((K.Q ^ 100 : ℕ) : ℝ≥0) • R.U l) (R.h l • R.U l) ≤ K.S.η ∧
      A.B.mapVector P.1 (((K.Q ^ 100 : ℕ) : ℝ≥0) • R.h l • R.U l) (R.U l) ≤ K.S.η)
    fun l hl => by
      have hU := (R.replicate2.2.2 l (Finset.mem_range.1 hl).le).1
      have hMvSpec := (mk.mv (R.h l) (R.U l) hU.1).2.2.1 _ hU
      have hQ : 0 < K.Q := by have := hN.Q_lower_bound; omega
      have hU' := mk.low _ _ hU (Nat.pow_le_pow_right hQ (by norm_num))
      have hLow := mk.low _ _ hMvSpec (Nat.pow_le_pow_right hQ (by norm_num))
      exact hAux72.and
        (hAux72.mono (transfer K.S _ _ (smul_Q_pow_satisfies hN mk _ hU le_rfl) hLow).2.2 le_rfl
          fun _ _ h => h.1)
        (hAux72.mono (transfer K.S _ _ (smul_Q_pow_satisfies hN mk _ hMvSpec le_rfl) hU').2.2 le_rfl
          fun _ _ h => h.1)
  have hy₀ : K.S.ActiveKeysBounded (((K.Q ^ 24 : ℕ) : ℝ≥0) • R.y₀) := by
    have h0 := (R.replicate2.2.2 0 (Nat.zero_le _)).1
    rw [R.replicate2.1] at h0
    exact smul_Q_pow_satisfies hN mk _ h0 (by norm_num)
  have hCutAll := hAux72.all cutSet.toFinset K.S.levelBounds3
    (fun ω P => A.B.mapVector P.1 (((K.Q ^ 24 : ℕ) : ℝ≥0) • R.y₀) (R.Θ ω) ≤ K.S.η)
    fun ω _ => hAux72.mono (transfer K.S _ _ hy₀
      (mk.low 1 _ (R.hNetworkFamily ω).1 (hN.one_le_Q_pow 200))).2.2 le_rfl fun _ _ h => h.1
  have hDepth := hAux72.depth M (K.Q * K.J) hM hMb
  have projectiveStar := hAux72.and (hAux72.and (hAux72.and hEnergy hRangeBound) hCutAll) hDepth
  have hPrimePowPos := hN.prime_pow_real_pos 15
  have hU : ((Finset.univ : Finset (ChainLayerIndex K dep)).card : ℝ) ≤ (K.Q : ℝ) ^ 15 := by
    rw [Finset.card_univ]; exact_mod_cast hChainLaws.card.2.1
  have hQLePowFifteen : (K.Q : ℝ) ≤ (K.Q : ℝ) ^ 15 := by
    simpa using hN.pow_mono2 (show 1 ≤ 15 by norm_num)
  have hQPowBound3 : 2 * (K.Q : ℝ) ^ 2 ≤ (K.Q : ℝ) ^ 15 :=
    le_trans (by linarith [hN.prime_pow_real_pos 2]) (hN.hundred_mul_pow_le_pow (show 2 < 15 by norm_num))
  have hC : (cutSet.toFinset.card : ℝ) ≤ (K.Q : ℝ) ^ 15 :=
    le_trans (by exact_mod_cast (List.toFinset_card_le cutSet).trans hMPos) hQLePowFifteen
  have hR : ((Finset.range K.j₀).card : ℝ) ≤ (K.Q : ℝ) ^ 2 := by
    rw [Finset.card_range]; exact_mod_cast hN.depth.2.2
  have hQJLeMu : (K.Q : ℝ) * K.J ≤ K.μ :=
    (mul_le_mul_of_nonneg_right (by simpa using hN.pow_mono2 (show 1 ≤ 20 by norm_num))
      hN.j_pos.le).trans hN.Q_pow_mul_J_le_mu
  have t1 := mul_le_mul_of_nonneg_right hU hμ
  have t2 := mul_le_mul hC hExceptionalLeMu hExceptionalBound hPrimePowPos.le
  have hRangeCardLe : ((Finset.range K.j₀).card : ℝ) * (K.S.levelBounds3 + K.S.levelBounds3) ≤ (K.Q : ℝ) ^ 15 * K.μ :=
    calc ((Finset.range K.j₀).card : ℝ) * (K.S.levelBounds3 + K.S.levelBounds3)
        ≤ (K.Q : ℝ) ^ 2 * (K.μ + K.μ) :=
          mul_le_mul hR (by linarith) (by linarith) (hN.prime_pow_real_pos 2).le
      _ = 2 * (K.Q : ℝ) ^ 2 * K.μ := by ring
      _ ≤ (K.Q : ℝ) ^ 15 * K.μ := mul_le_mul_of_nonneg_right hQPowBound3 hμ
  have hTwoQJLe : 2 * ((K.Q : ℝ) * K.J) ≤ (K.Q : ℝ) ^ 15 * K.μ :=
    calc 2 * ((K.Q : ℝ) * K.J) ≤ 2 * K.μ := by linarith
      _ ≤ (K.Q : ℝ) ^ 15 * K.μ :=
        mul_le_mul_of_nonneg_right (le_trans (by linarith [hN.hundred_le_Q]) hQLePowFifteen) hμ
  have hPowMono := mul_le_mul_of_nonneg_right (hN.hundred_mul_pow_le_pow (show 15 < 60 by norm_num)) hμ
  obtain ⟨P, hP, ⟨⟨hPs, hPSmall⟩, hPc⟩, hPRest⟩ := hAux72.exists_of_lt_card projectiveStar (hN.lt_card_of_le (by nlinarith))
  have hlq : Real.log (P.1 : ℕ) ≤ K.S.logP2 := (K.S.hP P hP).2
  have hLogPPos : 0 < Real.log (P.1 : ℕ) := Real.log_pos (by exact_mod_cast P.1.2.one_lt)
  have hStepAux := x_aux_add_margin_le_step hN
  have hStepLeJ := step_le_J hN
  have hzJ := hN.xs2.2.2.1
  have hzs := hN.xs2.1
  have hpos : 0 ≤ (K.L - K.hXAux) / Real.log (P.1 : ℕ) := div_nonneg (by linarith) hLogPPos.le
  have hhi : (⌊(K.L - K.hXAux) / Real.log (P.1 : ℕ)⌋₊ : ℝ) * Real.log (P.1 : ℕ) ≤ K.L - K.hXAux :=
    (le_div_iff₀ hLogPPos).1 (Nat.floor_le hpos)
  have hlo : K.L - K.hXAux <
      ((⌊(K.L - K.hXAux) / Real.log (P.1 : ℕ)⌋₊ : ℝ) + 1) * Real.log (P.1 : ℕ) :=
    (div_lt_iff₀ hLogPPos).1 (Nat.lt_floor_add_one _)
  have hFloorPos : 0 < ⌊(K.L - K.hXAux) / Real.log (P.1 : ℕ)⌋₊ :=
    Nat.floor_pos.2 ((one_le_div hLogPPos).2 (by linarith))
  refine ⟨P.1, ⌊(K.L - K.hXAux) / Real.log (P.1 : ℕ)⌋₊,
    ⟨(hN.joinShiftedUnit P hP).2, hFloorPos, by linarith, hhi, fun β i hi => ?_,
      fun l hl => hPSmall l (Finset.mem_range.2 hl)⟩, hPRest,
    fun ω hω => hPc ω (List.mem_toFinset.2 hω)⟩
  have hi1 : i < K.Q ^ 13 + 1 := Nat.lt_of_succ_le (hi.trans (hChainLaws.tagBounds (G.SignedDigitExpansion.slot β)).2.1)
  have hBudgetStep : (⌊(K.L - K.hXAux) / Real.log (P.1 : ℕ)⌋₊ : ℝ) * Real.log (P.1 : ℕ) +
      budget K dep (chainIndex K dep β i) + K.hXAux ≤ budget K dep (chainIndex K dep β (i + 1)) := by
    rw [hChainLaws.hLevelStep3 β i hi1.le, hChainLaws.hLevelStep3 β (i + 1) hi1]
    push_cast
    linarith
  exact hPs ⟨β, ⟨i, hi1⟩⟩ (Finset.mem_univ _) hi _ hBudgetStep (by linarith)

end ArithmeticCore.NumberFields.SlopeEstimates.Bounded2

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
open AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels MetricCone
open ArithmeticCore.E (IntegerObservable)
open ArithmeticCore.G (SignedDigitExpansion IsPlaneNorm)

namespace LayeredContractionConclusion

variable {A : LocalExpansionData} {n : ℕ} {ι : Type}

theorem pointwise_lift_comp {σ τ ρ C : Type} (φ : (σ → ℤ) → τ → ℤ)
    (ψ : (τ → ℤ) → ρ → ℤ) :
    hSumEstimate4 (C := C) (ψ ∘ φ) = hSumEstimate4 ψ ∘ hSumEstimate4 φ := rfl

theorem pointwise_lift_id {σ C : Type} : hSumEstimate4 (C := C) (id : (σ → ℤ) → σ → ℤ) = id := rfl

section
variable (K : ValueContext A n) (dep : ι → ℕ)

def partialShear4 (u : ℤ) (c : SignedDigitExpansion dep → ℕ) (v : LayeredIndex K dep → ℤ) : LayeredIndex K dep → ℤ
  | .inl x => if (x.2 : ℕ) + 1 ≤ c x.1 then
      ∑ k ∈ Finset.range ((x.2 : ℕ) + 2), u ^ ((x.2 : ℕ) + 1 - k) * v (chainIndex K dep x.1 k)
    else v (.inl x)
  | .inr x => v (.inr x)

variable {K dep}

theorem partialShear_zero2 (u : ℤ) : partialShear4 K dep u 0 = id := by
  funext v x
  cases x with
  | inl x => simp [partialShear4]
  | inr x => rfl

theorem partialTransfer_full_eq_chainPowerSum (τ : ι → ℝ≥0) (u : ℤ) :
    partialShear4 K dep u (fun β => scaledCeiling K τ (G.SignedDigitExpansion.slot β)) = chainPowerSum K dep τ u := by
  funext v x
  cases x <;> rfl

theorem chainIndex_succ2 (β : SignedDigitExpansion dep) {i : ℕ} (h : i < K.Q ^ 13 + 1) :
    chainIndex K dep β (i + 1) = .inl (β, ⟨i, h⟩) := by
  change Sum.inl (β, Fin.ofNat _ i) = _
  congr
  exact Fin.ext (by simp [Nat.mod_eq_of_lt h])

theorem partialTransfer_chainIndex (u : ℤ) (c : SignedDigitExpansion dep → ℕ) (v : LayeredIndex K dep → ℤ)
    (β : SignedDigitExpansion dep) {i : ℕ} (hi : i ≤ c β) (hQ : i ≤ K.Q ^ 13 + 1) :
    partialShear4 K dep u c v (chainIndex K dep β i) =
      ∑ k ∈ Finset.range (i + 1), u ^ (i - k) * v (chainIndex K dep β k) := by
  cases i with
  | zero => simp [partialShear4, chainIndex]
  | succ j =>
    rw [chainIndex_succ2 β (by omega)]
    simp only [partialShear4]
    simp only [hi, ↓reduceIte]

theorem partialShear_add_single2 [DecidableEq ι] (u : ℤ) (c : SignedDigitExpansion dep → ℕ) (β : SignedDigitExpansion dep)
    (hc : c β < K.Q ^ 13 + 1) :
    partialShear4 K dep u (c + Pi.single β 1) =
      addCoordinateMultiple (chainIndex K dep β (c β + 1)) (chainIndex K dep β (c β)) u ∘ partialShear4 K dep u c := by
  funext v x
  have hr := chainIndex_succ2 (K := K) β hc
  simp only [Function.comp_apply, addCoordinateMultiple]
  by_cases hx : x = chainIndex K dep β (c β + 1)
  · subst hx
    rw [Function.update_self, partialTransfer_chainIndex u c v β le_rfl hc.le, hr]
    simp only [partialShear4, Pi.add_apply, Pi.single_eq_same, le_refl, ↓reduceIte,
      show ¬ (c β + 1 ≤ c β) from by omega]
    rw [Finset.sum_range_succ, Finset.mul_sum, add_comm, Nat.sub_self, pow_zero, one_mul, ← hr]
    congr 1
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k ≤ c β := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [show c β + 1 - k = (c β - k) + 1 by omega, pow_succ']
    ring
  · rw [Function.update_of_ne hx]
    cases x with
    | inr x => rfl
    | inl x =>
      obtain ⟨β', i'⟩ := x
      have hIff : ((i' : ℕ) + 1 ≤ (c + Pi.single β 1 : SignedDigitExpansion dep → ℕ) β') ↔
          ((i' : ℕ) + 1 ≤ c β') := by
        by_cases hb : β' = β
        · subst hb
          have hNonzero : (i' : ℕ) ≠ c β' := by
            intro he
            apply hx
            rw [hr]
            congr
            exact Fin.ext he
          simp only [Pi.add_apply, Pi.single_eq_same]
          omega
        · simp [hb]
      simp only [partialShear4]
      by_cases h1 : (i' : ℕ) + 1 ≤ c β'
      · simp only [h1, hIff.mpr h1, ↓reduceIte]
      · have h2 := mt hIff.mp h1
        simp only [h1, h2, ↓reduceIte]

end

theorem contraction_of_partialTransfer [Fintype ι] [DecidableEq ι] (hDecomp33 : singleStepContractionLaws) {K : ValueContext A n}
    {dep : ι → ℕ} {τ : ι → ℝ≥0} (additionLawsExistIff : LayeredChainIndexLaws K dep τ) {q : Nat.Primes}
    (Z : LayeredIndex K dep × K.C → IntegerObservable) (pt : A.X q) (u : ℤ)
    {p δ : ℝ} (hDataZ : ∀ α, Loc (Z α))
    (hStepDistLe : ∀ (β : SignedDigitExpansion dep) (i : ℕ), i + 1 ≤ scaledCeiling K τ (G.SignedDigitExpansion.slot β) →
      HasSmallDisplacement Z pt (hSumEstimate4 (addCoordinateMultiple (chainIndex K dep β (i + 1)) (chainIndex K dep β i) u)) p δ) :
    ∀ (N : ℕ) (c : SignedDigitExpansion dep → ℕ), (∀ β, c β ≤ scaledCeiling K τ (G.SignedDigitExpansion.slot β)) → ∑ β, c β = N →
      HasSmallDisplacement Z pt (hSumEstimate4 (partialShear4 K dep u c)) (N * p) (N * δ) := by
  obtain ⟨hMono, -, hcomp, -⟩ := hDecomp33 Z pt hDataZ
  intro N
  induction N with
  | zero =>
    intro c _ hsum
    have hc : c = 0 := funext fun β => (Finset.sum_eq_zero_iff.mp hsum) β (Finset.mem_univ β)
    subst hc
    simpa [partialShear_zero2, pointwise_lift_id] using hMono
  | succ N ih =>
    intro c hle hsum
    obtain ⟨β, hβ⟩ : ∃ β, c β ≠ 0 := by
      by_contra imported_bound_spec
      push Not at imported_bound_spec
      simp [imported_bound_spec] at hsum
    set c₀ := Function.update c β (c β - 1) with hc₀
    have hsplit : c = c₀ + Pi.single β 1 := by
      funext β'
      by_cases hb : β' = β
      · subst hb; simp [c₀]; omega
      · simp [c₀, hb]
    have hSumReduced : ∑ β', c₀ β' = N := by
      have := hsum
      rw [hsplit] at this
      simpa [Pi.add_apply, Finset.sum_add_distrib, Finset.sum_pi_single'] using this
    have hReducedLe : ∀ β', c₀ β' ≤ scaledCeiling K τ (G.SignedDigitExpansion.slot β') := by
      intro β'
      by_cases hb : β' = β
      · subst hb; simp only [c₀, Function.update_self]; exact (Nat.sub_le _ _).trans (hle _)
      · simp only [c₀, Function.update_of_ne hb]; exact hle β'
    have hReducedSuccEq : c₀ β + 1 = c β := by simp [c₀]; omega
    have htop : c₀ β + 1 ≤ scaledCeiling K τ (G.SignedDigitExpansion.slot β) := hReducedSuccEq ▸ hle β
    have hQ : c₀ β < K.Q ^ 13 + 1 := by
      have := (additionLawsExistIff.tagBounds (G.SignedDigitExpansion.slot β)).2.1
      omega
    have hComp38 := hcomp _ _ _ _ _ _ (ih c₀ hReducedLe hSumReduced) (hStepDistLe β (c₀ β) htop)
    rw [← pointwise_lift_comp, ← partialShear_add_single2 u c₀ β hQ, ← hsplit] at hComp38
    convert hComp38 using 1 <;> push_cast <;> ring

end LayeredContractionConclusion

open LayeredContractionConclusion in
theorem layered_contraction_reduction : partialShearReduction := by
  intro hBase hDecomp33 A n ι _ _ K dep τ hTau hDepSpec q Z pt u p δ hDataZ hp hδ hStepDistLe
  have additionLawsExistIff := hBase K dep τ hTau hDepSpec
  obtain ⟨-, hmono, -, -⟩ := hDecomp33 Z pt hDataZ
  have hN : ∑ β : SignedDigitExpansion dep, scaledCeiling K τ (G.SignedDigitExpansion.slot β) ≤ K.Q ^ 15 :=
    calc ∑ β : SignedDigitExpansion dep, scaledCeiling K τ (G.SignedDigitExpansion.slot β) ≤ ∑ _β : SignedDigitExpansion dep, (K.Q ^ 13 + 1) :=
          Finset.sum_le_sum fun β _ => (additionLawsExistIff.tagBounds _).2.1
      _ = Fintype.card (ChainLayerIndex K dep) := by simp [ChainLayerIndex, Fintype.card_prod]
      _ ≤ K.Q ^ 15 := additionLawsExistIff.card.2.1
  have hN' : ((∑ β : SignedDigitExpansion dep, scaledCeiling K τ (G.SignedDigitExpansion.slot β) : ℕ) : ℝ) ≤ (K.Q : ℝ) ^ 15 := by
    exact_mod_cast hN
  have hComp38 := contraction_of_partialTransfer hDecomp33 additionLawsExistIff Z pt u hDataZ (fun β i hi => hStepDistLe β i hi) _
    (fun β => scaledCeiling K τ (G.SignedDigitExpansion.slot β)) (fun _ => le_rfl) rfl
  rw [partialTransfer_full_eq_chainPowerSum] at hComp38
  exact hmono _ _ _ _ _ hComp38 (mul_le_mul_of_nonneg_right hN' hp)
    (mul_le_mul_of_nonneg_right hN' hδ)

end ArithmeticCore.NumberFields.SlopeEstimates.Bounded2

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
open AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels MetricCone NumberField HeightElimination
open ArithmeticCore.E (IntegerObservable JointLawApproximation IsAdapted renameFamily2)
open ArithmeticCore.E.InfiniteDepthScaling (map_mem2)
open ArithmeticCore.G (SignedDigitExpansion IsPlaneNorm)

namespace ChainContractionConclusion

variable {A : LocalExpansionData} {q : Nat.Primes}

theorem dist_nu_nat_smul_le2 (m : ℕ) (y y' : A.M.F) :
    dist ((A.bracket2 q).centeredLift ((m : ℝ≥0) • y)) ((A.bracket2 q).centeredLift ((m : ℝ≥0) • y')) ≤ m * dist y y' := by
  refine ((A.bracket2 q).centeredLift_bounds _ _).1.trans ?_
  rw [Filtration2.centerByFirstMoment_smul, Filtration2.centerByFirstMoment_smul, MetricCone.dist_smul_smul, NNReal.coe_natCast]
  exact mul_le_mul_of_nonneg_left (Filtration2.dist_centerByFirstMoment_le (A.bracket2 q).mass_eq_one y y') (Nat.cast_nonneg m)

theorem dist_smul_nu_self_le (g : finiteRenamingGroup) (m : ℕ) (y : A.M.F) :
    dist (g • (A.bracket2 q).centeredLift ((m : ℝ≥0) • y)) ((A.bracket2 q).centeredLift ((m : ℝ≥0) • y)) ≤ m * dist (g • y) y := by
  have h : g • (A.bracket2 q).centeredLift ((m : ℝ≥0) • y) = (A.bracket2 q).centeredLift ((m : ℝ≥0) • (g • y)) :=
    (A.placeData_actOn q g ((m : ℝ≥0) • y) y ((A.bracket2 q).centeredLift y)).1.symm.trans
      (congrArg (A.bracket2 q).centeredLift (A.toEquivariantModel.actOn_smul g (m : ℝ≥0) y))
  rw [h]
  exact dist_nu_nat_smul_le2 m (g • y) y

end ChainContractionConclusion

open ChainContractionConclusion in
theorem chain_contraction_conclusion : contractionConsequence := by
  intro hInitialBound8 hInitialConsequence firstConsequence hStageReduction secondConsequence extraInput initialExtraConsequence A n ι _ _ K dep τ hK hS R q m hG
  have initialData := hInitialBound8 K dep τ hK hS
  have hInitialResult := hInitialConsequence K dep τ hK hS
  have hloc : ∀ α, Loc (R.Z α) := R.hCoordFamily.1
  have hBudgetLower : ∀ α, K.hXAux ≤ budget K dep α := fun α => (initialData.size α).2
  have hStageTenPi : K.S.StructuralData R.Z ((10 : ℕ) * K.π) :=
    ((hStageReduction K hK).2 R.Z (budget K dep) R.hCoordFamily initialData.card.1).1 hBudgetLower 10 (by norm_num)
  have hc : (1 : ℕ) + 1 ≤ K.Q ^ 59 := by
    have h := hK.hundred_mul_pow_le_pow_nat (i := 0) (j := 59) (by norm_num)
    rw [pow_zero, mul_one] at h
    linarith
  have hOneLeInvLogPow : 1 ≤ K.invLogPow 60 := hK.one_le_invLogPow le_rfl
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  refine ⟨?_, ?_, ?_⟩
  ·
    have hL := initialExtraConsequence K dep τ hK hS q R.Z ((A.bracket2 q).centeredLift ((m : ℝ≥0) • R.yp)) (((q : ℕ) : ℤ) ^ m)
      (K.π / (K.Q : ℝ) ^ 20) (m * K.invLogPow 59) hloc (div_nonneg hK.piBound2.1.le (hK.prime_pow_real_pos 20).le)
      (mul_nonneg hm (hK.errorBound_pos 59).le) hG.step
    have hB := (extraInput R.Z ((A.bracket2 q).centeredLift ((m : ℝ≥0) • R.yp)) hloc).2.2.2 _ _ _ (R.point2 q m) hL
    have h5 := secondConsequence K hK R.Z (K.indexedBlockRow _) (initialWeight2 K dep τ) (action2 K dep τ) R.y₀ R.yp (K.invLogPow 60) (K.invLogPow 60)
      100 100 1 1 hStageTenPi R.hBaseWitness R.hYp.2 (by norm_num) (by norm_num) hc
    have hdist : dist R.yp R.y₀ ≤ 7 / 10 * (K.Q : ℝ) ^ 2 * K.lam + (K.invLogPow 60 + K.invLogPow 60 + 1) := by
      rw [dist_comm]
      linarith [(abs_le.1 h5.1).2, hInitialResult.top_and_neg_decomposition]
    have hd : dist ((A.bracket2 q).centeredLift ((m : ℝ≥0) • R.yp)) (R.point2 q m) ≤
        m * (7 / 10 * (K.Q : ℝ) ^ 2 * K.lam + (K.invLogPow 60 + K.invLogPow 60 + 1)) :=
      (dist_nu_nat_smul_le2 m R.yp R.y₀).trans (mul_le_mul_of_nonneg_left hdist hm)
    have e1 : (K.Q : ℝ) ^ 15 * (m * K.invLogPow 59) = m * K.invLogPow 44 := by
      rw [mul_left_comm, hK.Q_pow_mul_invLogPow (a := 15) (i := 44) (j := 59) (by norm_num)]
    have hQPowBound3 : 100 ≤ (K.Q : ℝ) ^ 2 := by
      have h := hK.hundred_mul_pow_le_pow (i := 0) (j := 2) (by norm_num)
      rwa [pow_zero, mul_one] at h
    have hunit : K.invLogPow 44 + 2 * (7 / 10 * (K.Q : ℝ) ^ 2 * K.lam + (K.invLogPow 60 + K.invLogPow 60 + 1)) ≤
        2 * (K.Q : ℝ) ^ 2 * K.lam := by
      have hInvLogPowLeLam3 : K.invLogPow 44 ≤ K.lam :=
        (hK.errorBound_antitone (i := 0) (j := 44) (by norm_num)).trans_eq ValueContext.Admissible6.invLogPow_zero
      have hInvLogPowLeLam2 : K.invLogPow 60 ≤ K.lam :=
        (hK.errorBound_antitone (i := 0) (j := 60) (by norm_num)).trans_eq ValueContext.Admissible6.invLogPow_zero
      have hQl : 100 * K.lam ≤ (K.Q : ℝ) ^ 2 * K.lam := mul_le_mul_of_nonneg_right hQPowBound3 hK.eventually_lam_pos.le
      linarith [hK.eventually_one_le_lam]
    have hp : (K.Q : ℝ) ^ 15 * (K.π / (K.Q : ℝ) ^ 20) ≤ K.π / 4 := by
      rw [hK.Q_pow_mul_div_pow K.π (a := 15) (i := 5) (j := 20) (by norm_num)]
      have h := hK.hundred_mul_pow_le_pow (i := 0) (j := 5) (by norm_num)
      rw [pow_zero, mul_one] at h
      exact div_le_div_of_nonneg_left hK.piBound2.1.le (by norm_num) (by linarith)
    refine (extraInput R.Z (R.point2 q m) hloc).2.1 _ _ _ _ _ hB hp ?_
    rw [e1]
    have hScaledUnitBound := mul_le_mul_of_nonneg_left hunit hm
    nlinarith [hd, hScaledUnitBound]
  ·
    intro g hoff
    have hLeftBudgetZero : JointLawApproximation (R.Z ∘ Prod.map Sum.inl id) (K.shiftedHeight (budget K dep ∘ Sum.inl)) 0 :=
      ArithmeticCore.E.witt_coordinate_laws.1 R.Z _ 0 R.hCoordFamily
        ⟨Prod.map Sum.inl id, Sum.inl_injective.prodMap Function.injective_id⟩
    have hLeftStageTenPi : K.S.StructuralData (R.Z ∘ Prod.map Sum.inl id) ((10 : ℕ) * K.π) :=
      ((hStageReduction K hK).2 _ (budget K dep ∘ Sum.inl) hLeftBudgetZero initialData.card.2.1).1 (fun α => hBudgetLower _) 10
        (by norm_num)
    have hIdCompatibility : IsRowFormPullback id (K.indexedBlockRow (ChainLayerIndex K dep)) (K.indexedBlockRow (ChainLayerIndex K dep)) :=
      ⟨⟨fun _ _ => rfl, Function.surjective_id⟩, fun _ _ => rfl⟩
    have hLeftMapRelation : IsAdapted (renameFamily2 g (R.Z ∘ Prod.map Sum.inl id)) (map_mem2 id (R.Z ∘ Prod.map Sum.inl id))
        ((1 : ℕ) * K.π) := by
      rw [Nat.cast_one, one_mul]
      exact hoff
    have h2 := (firstConsequence K hK (R.Z ∘ Prod.map Sum.inl id) (K.indexedBlockRow (ChainLayerIndex K dep))).carry
      (R.Z ∘ Prod.map Sum.inl id) id (K.indexedBlockRow (ChainLayerIndex K dep)) g (activeLayerWeight K dep τ) R.y₀ (K.invLogPow 60) 99 1 1
      (fun α => hloc _) hLeftMapRelation hIdCompatibility R.hInitial2
    have h3 := secondConsequence K hK (R.Z ∘ Prod.map Sum.inl id) (K.indexedBlockRow (ChainLayerIndex K dep)) (activeLayerWeight K dep τ) (activeLayerWeight K dep τ)
      (g • R.y₀) R.y₀ (K.invLogPow 60) (K.invLogPow 60) 99 100 1 1 hLeftStageTenPi h2 R.hInitial2 (by norm_num) (by norm_num) hc
    have hy : dist (g • R.y₀) R.y₀ ≤ 3 * K.invLogPow 60 := by
      linarith [(abs_le.1 h3.1).2, h3.2.2.2.2]
    exact (dist_smul_nu_self_le g m R.y₀).trans (mul_le_mul_of_nonneg_left hy hm)
  ·
    have h4 := secondConsequence K hK R.Z (K.indexedBlockRow _) (initialWeight2 K dep τ) (initialWeight2 K dep τ) R.y₀ R.y₀ (K.invLogPow 60) (K.invLogPow 60)
      100 100 1 1 hStageTenPi R.hBaseWitness R.hBaseWitness (by norm_num) (by norm_num) hc
    have hN : 0 ≤ norm2 R.y₀.centerByFirstMoment := by
      have h := dist_nonneg (x := (A.bracket2 q).centeredLift R.y₀) (y := IntegrableChain.o)
      rwa [FiltrationPlace.dist_centeredLift_origin] at h
    have hlu : m * Real.log (q : ℕ) ≤ K.L := by linarith [hG.hi, hK.xs2.1]
    unfold HasBasepointDistanceBound ReductionData4.point2
    rw [FiltrationPlace.dist_centeredLift_origin, Filtration2.centerByFirstMoment_smul, normOf_smul, NNReal.coe_natCast]
    calc Real.log (q : ℕ) * (m * norm2 R.y₀.centerByFirstMoment) = (m * Real.log (q : ℕ)) * norm2 R.y₀.centerByFirstMoment := by ring
      _ ≤ K.L * norm2 R.y₀.centerByFirstMoment := mul_le_mul_of_nonneg_right hlu hN
      _ ≤ K.L * (weightDist K.S (initialWeight2 K dep τ) 0 + K.invLogPow 60) :=
          mul_le_mul_of_nonneg_left (by linarith [(abs_le.1 h4.2.2.1).2]) hK.L_pos.le
      _ = K.L * weightDist K.S (initialWeight2 K dep τ) 0 + K.invLogPow 73 * K.J := by rw [mul_add, ValueContext.Admissible6.L_mul_invLogPow]
      _ ≤ (K.Q : ℝ) ^ 8 * K.lam * K.J := by
          have hInvLogPowLeLam : K.invLogPow 73 ≤ K.lam :=
            (hK.errorBound_antitone (i := 0) (j := 73) (by norm_num)).trans_eq ValueContext.Admissible6.invLogPow_zero
          have hQPowLower := hK.hundred_mul_pow_le_pow (i := 0) (j := 8) (by norm_num)
          rw [pow_zero, mul_one] at hQPowLower
          have hInvLogPowMulJBound : K.invLogPow 73 * K.J ≤ (K.Q : ℝ) ^ 8 * K.lam / 2 * K.J :=
            mul_le_mul_of_nonneg_right (by nlinarith [hK.eventually_lam_pos]) hK.j_pos.le
          linarith [hInitialResult.all]

end ArithmeticCore.NumberFields.SlopeEstimates.Bounded2

end

end
