/- Reading edition
Defines logarithmic scale parameters, proves monotonicity and rescaling of the
finite-place scale predicate, nonnegativity of the base constant, and states the uniform
cone approximation theorem over large parameter ranges.
-/

module

public import P.Zeta.L.LocalRealizabilityBudgets
public import P.Zeta.S.ScaleParameterHypotheses
public import P.Zeta.P.PrimitiveIntegralGenerators
public import P.Zeta.P.ProfileFamilyEnergyBounds
public import P.Zeta.B.BoundedStepVanishingWeights
public import P.Zeta.I.InfiniteDepthScalingAdjustments
public import P.Zeta.C.CutParameterSelection
public import P.Zeta.V.VanishingWeightsExponentChoice

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace ZetaTheory.GridApproximation

open ZeroEstimates ZeroEstimates.Field ZeroEstimates.Field.Quantitative2 AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def binaryPrecision (A x : ℝ) : ℕ := ⌈(2 * A + 7) * Real.logb 2 x⌉₊ + 10

def logHeightBound (w₀ : Setup2 L) (ϖ : 𝓞 L) : ℝ := 100 * Real.log (max (baseAssemblyConstant w₀ ϖ) 4) + 1

theorem ParameterSelection.of_le6 {c c' : ℕ} {B x : ℝ} {sc : InfiniteDepthScaling} {h : ℝ} (hs : FinitePlace2 c B x sc h) (hx : 1 ≤ x)
    (hc : c' ≤ c) : FinitePlace2 c' B x sc h := by
  have hOneLeT5 : (1 : ℝ) ≤ sc.T := by linarith [sc.hundred_le_T]
  have hHLe2 : (1 : ℝ) ≤ h := (one_le_pow₀ hOneLeT5).trans hs.hPowLeH
  have hPowLeH2 : (1 : ℝ) ≤ h * sc.T := one_le_mul_of_one_le_of_one_le hHLe2 hOneLeT5
  have hLower19 : (1 : ℝ) ≤ sc.G := hOneLeT5.trans sc.threshold_le_half
  have hPowLeExp : sc.T ^ c' ≤ sc.T ^ c := pow_le_pow_right₀ hOneLeT5 hc
  have hHTLePow : (h * sc.T) ^ c' ≤ (h * sc.T) ^ c := pow_le_pow_right₀ hPowLeH2 hc
  have hinv : (sc.T ^ c)⁻¹ ≤ (sc.T ^ c')⁻¹ := inv_anti₀ (by positivity) hPowLeExp
  refine ⟨(pow_le_pow_right₀ hx hc).trans hs.hundred_le_T, hs.n_eq, hs.power_bound.trans hinv, hs.hLowScale, hs.hTauBound4,
    hPowLeExp.trans hs.hPowLeH, hHTLePow.trans hs.lamLower, hHTLePow.trans hs.lambdaLe, hs.lowerBound4, fun P hP => ?_, hs.tauLe,
    hs.hLogBound18, hHTLePow.trans hs.scaleCondition, (pow_le_pow_right₀ hLower19 hc).trans hs.lambdaLower⟩
  exact ⟨(hs.thin P hP).1, (hs.thin P hP).2.trans
    (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _))⟩

theorem ParameterSelection.exists_rescaled {c cutBoxAtSix : ℕ} {B x : ℝ} {sc : InfiniteDepthScaling} {h : ℝ} (hs : FinitePlace2 c B x sc h) (hx : 1 ≤ x)
    (hc : 20 * (cutBoxAtSix + 2) ≤ c) : ∃ sc' : InfiniteDepthScaling, sc'.ω = sc.ω ∧ sc'.n = sc.n ∧ sc'.T = sc.T ∧
      sc'.e = (sc.T ^ (cutBoxAtSix + 1))⁻¹ ∧ sc'.τ = sc.τ ∧ sc'.G = sc.G ∧ sc'.lo = sc.lo ∧ sc'.Y = sc.Y ∧
      FinitePlace2 cutBoxAtSix B x sc' h := by
  have hOneLeT5 : (1 : ℝ) ≤ sc.T := by linarith [sc.hundred_le_T]
  have hTPos4 : (0 : ℝ) < sc.T := by linarith
  have hLower19 : (1 : ℝ) ≤ sc.G := hOneLeT5.trans sc.threshold_le_half
  have h0 : 0 < (sc.T ^ (cutBoxAtSix + 1))⁻¹ := by positivity
  have h1 : (sc.T ^ (cutBoxAtSix + 1))⁻¹ ≤ 1 / sc.T := by
    rw [one_div]; exact inv_anti₀ hTPos4 (le_self_pow₀ hOneLeT5 (Nat.succ_ne_zero _))
  have hee : sc.e ≤ (sc.T ^ (cutBoxAtSix + 1))⁻¹ :=
    hs.power_bound.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ hOneLeT5 (by omega)))
  have h2 : sc.τ ≤ ((sc.T ^ (cutBoxAtSix + 1))⁻¹ / sc.T) ^ 4 :=
    sc.tauBound2.trans (pow_le_pow_left₀ (div_nonneg sc.tPowInvPos.le hTPos4.le) (div_le_div_of_nonneg_right hee hTPos4.le) 4)
  have h3 : (sc.G / (sc.T ^ (cutBoxAtSix + 1))⁻¹) ^ 20 ≤ sc.ω.Λ := by
    rw [div_inv_eq_mul]
    calc (sc.G * sc.T ^ (cutBoxAtSix + 1)) ^ 20 ≤ (sc.G * sc.G ^ (cutBoxAtSix + 1)) ^ 20 := by
          gcongr; exact sc.threshold_le_half
      _ = sc.G ^ (20 * (cutBoxAtSix + 2)) := by rw [← pow_succ', ← pow_mul]; ring_nf
      _ ≤ sc.G ^ c := pow_le_pow_right₀ hLower19 hc
      _ ≤ sc.ω.Λ := hs.lambdaLower
  refine ⟨sc.withError _ h0 h1 h2 h3, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    (ParameterSelection.of_le6 hs hx (by omega)).withError _ h0 h1 h2 h3 ?_⟩
  exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hOneLeT5 (Nat.le_succ _))

theorem ParameterSelection.baseAssemblyConstant_nonneg (w₀ : Setup2 L) (ϖ : 𝓞 L) : 0 ≤ baseAssemblyConstant w₀ ϖ := by
  unfold baseAssemblyConstant
  split_ifs with hϖ
  · exact (Classical.choose_spec (exists_uniform_primitive_element_bound w₀ hϖ.1 hϖ.2)).1.le
  · exact le_rfl

open Classical in
set_option maxHeartbeats 800000 in
theorem exists_uniform_cone_approximation (w₀ : Setup2 L) {ϖ : 𝓞 L} (hgen : IntermediateField.adjoin ℚ {((ϖ : 𝓞 L) : L)} = ⊤)
    (hconj : ∀ τ τ' : L ≃ₐ[ℚ] L, τ ≠ τ' → τ • ϖ ≠ τ' • ϖ)
    (hAvoidSmall : ∀ (τ : L ≃ₐ[ℚ] L) (v : ℤ), 1 ≤ v → v ≤ 3 → τ • ϖ ≠ (v : 𝓞 L)) {β₀ : ℝ} (hβ₀ : 0 < β₀)
    (hFrickeTransform : β₀ ≤ 1 / 100) :
    ∀ A a aQ baseBound3 : ℝ, 0 ≤ A → ∃ c₀ : ℝ, baseBound3 ≤ c₀ ∧ 0 < c₀ ∧ ∀ cutBoxAtSix : ℕ, ∃ c : ℕ, cutBoxAtSix ≤ c ∧ ∀ B : ℝ, ∃ x₁ : ℝ, ∀ x : ℝ, x₁ ≤ x →
    ∀ η : ℝ, x ^ (-a) ≤ η → η ≤ x ^ (-(2 * A + 8)) → ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ x ^ (0.9 : ℝ) →
    ∀ (N M : ℕ) (f : Fin N → ℤ → ℕ), 1 ≤ N → 1 ≤ M → ((N * n * M : ℕ) : ℝ) ≤ x ^ aQ →
    (∀ t, isAdmissibleProfile β₀ η n (f t)) →
    ∀ w : Setup2 L, w.toLocalExpansionData = w₀.toLocalExpansionData → ∀ (sc : InfiniteDepthScaling) (h : ℝ), FieldScaleHypotheses w c B x sc h →
    ∀ (q : ℕ) [NeZero q], x ^ 2 ≤ Real.log q → Real.log q ≤ 2 * x ^ 2 →
    ∃ (G m ν : ℝ) (sc' : InfiniteDepthScaling) (_ : NeZero (fullModulus q (binaryPrecision A x) (x ^ c₀) m)),
      GridApproximationConditions w sc h n N M f β₀ η q (binaryPrecision A x) (x ^ c₀) G w₀ ϖ m ∧ h ^ 2 * x ^ (100 * c₀) ≤ G ∧
      (x ^ c₀) ^ 50 ≤ h ∧
      sc'.ω = sc.ω ∧ sc'.n = sc.n ∧ x ^ c₀ ≤ sc'.T ∧ sc'.e ≤ (x ^ c₀)⁻¹ ^ 14 ∧ sc'.τ ≤ tau2 (x ^ c₀) ∧
      FinitePlace2 cutBoxAtSix B x sc' h ∧
      x ^ 2 ≤ Real.log (fullModulus q (binaryPrecision A x) (x ^ c₀) m) ∧ Real.log (fullModulus q (binaryPrecision A x) (x ^ c₀) m) ≤ x ^ 3 ∧
      Real.log (fullModulus q (binaryPrecision A x) (x ^ c₀) m) ≤ Real.log q + logHeightBound w₀ ϖ * n + Real.log x ^ 3 ∧
      Nonempty (∀ α : Fin N × Fin n × Fin M, w.toBase5.VanishingWeights sc' (fullModulus q (binaryPrecision A x) (x ^ c₀) m)
        (WeightSystem.toBoundedStep (WeightSystem.indicatorBelow fun k => f α.1 k - α.2.1) h η)) ∧
      x ^ aQ ≤ (x ^ c₀) ^ 7 ∧ 0 ≤ ν ∧ ν ^ 2 ≤ 2000 * Fintype.card (L ≃ₐ[ℚ] L) * (n : ℝ) ^ 4 ∧ sc.n = ⌈x⌉₊ ∧
      ∀ P ∈ sc.ω.S, ∀ (s : ZMod ((P : ℕ) ^ sc.n))
        (E : ((Fin N × Fin n × Fin M) × Fin (fiftyTimes n + 1)) × (L ≃ₐ[ℚ] L) → SampleDomain → ZMod ((P : ℕ) ^ sc.n)),
        Uniform2 (fun o i => E i o) →
          norm2 (binomialConePoint w P sc.n (fun β i => invSqrtGridCard N n M • profileMonomialTable (n := n) f h η (fiftyTimes n) β i) (fun _ => s) E) ≤ ν := by
  intro A a aQ baseBound3 hA
  have hAuxNonneg : 0 ≤ baseAssemblyConstant w₀ ϖ := ParameterSelection.baseAssemblyConstant_nonneg w₀ ϖ
  obtain ⟨c₀, hC0Prop, hc₀, hc⟩ := ParameterSelection.exists_eventually_grid_parameter_bounds A a aQ baseBound3 (max (assemblyConstant w₀ ϖ) (baseAssemblyConstant w₀ ϖ))
    (baseAssemblyConstant w₀ ϖ) (Fintype.card (L ≃ₐ[ℚ] L)) (Fintype.card w₀.D) hA hAuxNonneg
  refine ⟨c₀, hC0Prop, hc₀, fun cutBoxAtSix => ?_⟩
  obtain ⟨hCardEq, hBound⟩ := ParameterSelection.exists_exponent_vanishing_weights
  obtain ⟨c, hLe, hCoeffBound, hTwentyLeC, hBoxAux2, hBoxCond, hx⟩ := hc cutBoxAtSix hCardEq
  refine ⟨c, hLe, fun B => ?_⟩
  obtain ⟨x₁, hx₁⟩ := hx B
  refine ⟨x₁, fun x hxx η hEtaLe hEtaSmall n hn1 hnx N M f hN hM hFProp hJoin w hw sc h hs q _ hqLower hTwoLe => ?_⟩
  have K : ParameterSelection.GridParameterBounds A a aQ c₀ c cutBoxAtSix hCardEq B (max (assemblyConstant w₀ ϖ) (baseAssemblyConstant w₀ ϖ)) (baseAssemblyConstant w₀ ϖ)
      (Fintype.card (L ≃ₐ[ℚ] L)) (Fintype.card w₀.D) (binaryPrecision A x) x := hx₁ x hxx
  have hx2 : (2 : ℝ) ≤ x := K.two
  have hx1 : (1 : ℝ) ≤ x := by linarith
  have hx0 : (0 : ℝ) < x := by linarith
  have hLogNonneg : 0 ≤ Real.log x := Real.log_nonneg hx1
  have hc1 : 1 ≤ c := by omega
  have hHundredLeT : (100 : ℝ) ≤ sc.T := sc.hundred_le_T
  have hOneLeT5 : (1 : ℝ) ≤ sc.T := by linarith
  have hTPos4 : (0 : ℝ) < sc.T := by linarith
  have hPowLeExp : sc.T ≤ sc.T ^ c := le_self_pow₀ hOneLeT5 (by omega)
  have hXPowLeT3 : x ^ c ≤ sc.T := hs.hundred_le_T
  have hXLeT : x ≤ sc.T := (le_self_pow₀ hx1 (by omega)).trans hXPowLeT3
  have hPowLeH2 : sc.T ^ c ≤ h := hs.hPowLeH
  have hHLe2 : (1 : ℝ) ≤ h := (one_le_pow₀ hOneLeT5).trans hPowLeH2
  have hhPos : (0 : ℝ) < h := by linarith
  have hOneLeHT : (1 : ℝ) ≤ h * sc.T := one_le_mul_of_one_le_of_one_le hHLe2 hOneLeT5
  have hHTLePow : h * sc.T ≤ (h * sc.T) ^ c := le_self_pow₀ hOneLeHT (by omega)
  have hlo : (h * sc.T) ^ c ≤ sc.lo := hs.lamLower
  have hTLeHT : sc.T ≤ h * sc.T := le_mul_of_one_le_left hTPos4.le hHLe2
  obtain ⟨P₀, hP₀⟩ : sc.ω.S.Nonempty :=
    Finset.nonempty_of_sum_ne_zero (by rw [sc.ω.weightSum3]; exact one_ne_zero)
  have hY : (h * sc.T) ^ c ≤ sc.Y := hlo.trans ((sc.bounded2 P₀ hP₀).1.trans (sc.bounded2 P₀ hP₀).2)
  have hYPos : 0 < sc.Y := by linarith
  have hLogYLe : Real.log sc.Y ≤ B * Real.log x := hs.hLogBound18
  have hLogHTLe : Real.log (h * sc.T) ≤ B * Real.log x :=
    calc Real.log (h * sc.T) ≤ Real.log ((h * sc.T) ^ c) := Real.log_le_log (by positivity) hHTLePow
      _ ≤ Real.log sc.Y := Real.log_le_log (by positivity) hY
      _ ≤ _ := hLogYLe
  have hLogMul := Real.log_mul hhPos.ne' hTPos4.ne'
  have hLogTNonneg := Real.log_nonneg hOneLeT5
  have hLogHNonneg := Real.log_nonneg hHLe2
  have hlh : Real.log h ≤ B * Real.log x := by linarith
  have hLogTLe : Real.log sc.T ≤ B * Real.log x := by linarith
  have hPrimeLower : ∀ P ∈ sc.ω.S, sc.lo < ((P : ℕ) : ℝ) := fun P hP => by
    rw [hs.lowerBound4]; exact_mod_cast (hs.thin P hP).1
  have hPrimeLeY : ∀ P ∈ sc.ω.S, ((P : ℕ) : ℝ) ≤ sc.Y := fun P hP => (sc.bounded2 P hP).2
  have hPx : ∀ P ∈ sc.ω.S, x < ((P : ℕ) : ℝ) := fun P hP => by
    linarith [hPrimeLower P hP, hHTLePow, hlo, hTLeHT]
  have hNLeXSucc : (sc.n : ℝ) ≤ x + 1 := by rw [hs.n_eq]; exact (Nat.ceil_lt_add_one hx0.le).le
  have hRpowLeX : x ^ (0.9 : ℝ) ≤ x := by linarith [K.rpow_bound, Real.rpow_nonneg hx0.le (0.9 : ℝ)]
  have hNLeScN : n ≤ sc.n := by
    rw [hs.n_eq]; exact_mod_cast (hnx.trans hRpowLeX).trans (Nat.le_ceil x)
  have hEtaPos : 0 < η := lt_of_lt_of_le (Real.rpow_pos_of_pos hx0 _) hEtaLe
  have hQPos : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hS1 : (1 : ℝ) ≤ x ^ c₀ := Real.one_le_rpow hx1 hc₀.le
  have hPowLeT : ∀ k : ℕ, (k : ℝ) * c₀ ≤ c → (x ^ c₀) ^ k ≤ sc.T := fun k hk => by
    rw [← Real.rpow_mul_natCast hx0.le]
    calc x ^ (c₀ * k) ≤ x ^ (c : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
      _ = x ^ c := Real.rpow_natCast x c
      _ ≤ sc.T := hXPowLeT3
  have hST : x ^ c₀ ≤ sc.T := by
    simpa using hPowLeT 1 (by push_cast; linarith)
  have hPow14LeT : (x ^ c₀) ^ 14 ≤ sc.T := hPowLeT 14 (by push_cast; linarith)
  have hPow20LeT : (x ^ c₀) ^ 20 ≤ sc.T := hPowLeT 20 (by push_cast; linarith)
  have hPow50LeH : (x ^ c₀) ^ 50 ≤ h := (hPowLeT 50 (by push_cast; linarith)).trans (hPowLeExp.trans hPowLeH2)
  have he1 : sc.e ≤ sc.T⁻¹ := hs.power_bound.trans (inv_anti₀ hTPos4 hPowLeExp)
  have hELe : sc.e ≤ (x ^ c₀)⁻¹ ^ 14 := by
    rw [inv_pow]; exact he1.trans (inv_anti₀ (by positivity) hPow14LeT)
  have hTauLePow : sc.τ ≤ tau2 (x ^ c₀) := by
    show sc.τ ≤ (x ^ c₀)⁻¹ ^ 20
    have hEDivTNonneg : 0 ≤ sc.e / sc.T := div_nonneg sc.tPowInvPos.le hTPos4.le
    have hEDivTLe : sc.e / sc.T ≤ 1 := by
      rw [div_le_one hTPos4]; linarith [sc.power_bound, div_le_one_of_le₀ hOneLeT5 hTPos4.le, one_div sc.T]
    calc sc.τ ≤ (sc.e / sc.T) ^ 4 := sc.tauBound2
      _ ≤ sc.e / sc.T := pow_le_of_le_one hEDivTNonneg hEDivTLe (by norm_num)
      _ ≤ sc.e := div_le_self sc.tPowInvPos.le hOneLeT5
      _ ≤ (x ^ c₀)⁻¹ ^ 20 := by rw [inv_pow]; exact he1.trans (inv_anti₀ (by positivity) hPow20LeT)
  have hOneLeXPow : (1 : ℝ) ≤ x ^ (100 * c₀) := Real.one_le_rpow hx1 (by linarith)
  have hHLeSq : h ≤ h ^ 2 := by nlinarith
  have hPow50LeHSq : (x ^ c₀) ^ 50 ≤ h ^ 2 * x ^ (100 * c₀) :=
    hPow50LeH.trans (hHLeSq.trans (le_mul_of_one_le_right (by positivity) hOneLeXPow))
  have hLogLe : Real.log (h ^ 2 * x ^ (100 * c₀)) ≤ x ^ c₀ := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_rpow hx0]
    have := K.log_height_bound _ hlh; push_cast; linarith
  have hPowLeLambda : (h ^ 2 * x ^ (100 * c₀)) ^ 1000 ≤ sc.ω.Λ := by
    set k := ⌈100 * c₀⌉₊ with hk
    have hxk : x ^ (100 * c₀) ≤ sc.T ^ k :=
      calc x ^ (100 * c₀) ≤ x ^ (k : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (Nat.le_ceil _)
        _ = x ^ k := Real.rpow_natCast x k
        _ ≤ sc.T ^ k := pow_le_pow_left₀ hx0.le hXLeT k
    have hLeHTPow : h ^ 2 * x ^ (100 * c₀) ≤ (h * sc.T) ^ (k + 2) := by
      rw [mul_pow]
      exact mul_le_mul (pow_le_pow_right₀ hHLe2 (by omega))
        (hxk.trans (pow_le_pow_right₀ hOneLeT5 (by omega))) (by positivity) (by positivity)
    calc (h ^ 2 * x ^ (100 * c₀)) ^ 1000 ≤ ((h * sc.T) ^ (k + 2)) ^ 1000 :=
          pow_le_pow_left₀ (by positivity) hLeHTPow 1000
      _ = (h * sc.T) ^ (1000 * (k + 2)) := by rw [← pow_mul, Nat.mul_comm (k + 2) 1000]
      _ ≤ (h * sc.T) ^ c := pow_le_pow_right₀ hOneLeHT hBoxCond
      _ ≤ sc.ω.Λ := hs.lambdaLe
  have hWLeT : w.supportedSet ≤ sc.T := by
    by_cases hExpNonneg3 : w.supportedSet ≤ 1
    · linarith
    · push_neg at hExpNonneg3
      have := Real.log_le_sub_one_of_pos hx0
      linarith [le_self_pow₀ hExpNonneg3.le (by norm_num : (10 : ℕ) ≠ 0), hs.scale_le_S]
  have hHDivLe : h / (invSqrtGridCard N n M : ℝ) ≤ h ^ 2 * x ^ (100 * c₀) := by
    have hK0 : (0 : ℝ) ≤ ((N * n * M : ℕ) : ℝ) := Nat.cast_nonneg _
    have ha : (invSqrtGridCard N n M : ℝ) = ((N * n * M : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) :=
      Real.coe_toNNReal _ (Real.rpow_nonneg hK0 _)
    rw [ha, Real.rpow_neg hK0, div_inv_eq_mul, ← Real.sqrt_eq_rpow]
    calc h * Real.sqrt ((N * n * M : ℕ) : ℝ) ≤ h * x ^ (100 * c₀) :=
          mul_le_mul_of_nonneg_left ((Real.sqrt_le_sqrt hFProp).trans K.sqrt_upper) hhPos.le
      _ ≤ h ^ 2 * x ^ (100 * c₀) := mul_le_mul_of_nonneg_right hHLeSq (by positivity)
  set m : ℝ := max (baseAssemblyConstant w₀ ϖ) 4 ^ (50 * n) * (x ^ c₀) ^ 30 with hm
  have h4 : (0 : ℝ) < max (baseAssemblyConstant w₀ ϖ) 4 := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hm0 : 0 < m := mul_pos (pow_pos h4 _) (by positivity)
  have hCeilPowPos : 0 < ⌈(x ^ c₀) ^ 20⌉₊ := Nat.ceil_pos.mpr (by positivity)
  have hCeilMPos : 0 < ⌈m⌉₊ := Nat.ceil_pos.mpr hm0
  haveI instModulusNeZero : NeZero (fullModulus q (binaryPrecision A x) (x ^ c₀) m) :=
    ⟨by unfold fullModulus liftModulus; exact Nat.mul_ne_zero (Nat.mul_ne_zero (Nat.mul_ne_zero (NeZero.ne q)
      (pow_ne_zero _ hCeilPowPos.ne')) hCeilMPos.ne') hCeilMPos.ne'⟩
  have hCeilPowCastPos : (0 : ℝ) < (⌈(x ^ c₀) ^ 20⌉₊ : ℝ) := by exact_mod_cast hCeilPowPos
  have hCeilMCastPos : (0 : ℝ) < (⌈m⌉₊ : ℝ) := by exact_mod_cast hCeilMPos
  have hq3 : Real.log (fullModulus q (binaryPrecision A x) (x ^ c₀) m : ℝ) = Real.log q +
      (2 * (binaryPrecision A x : ℝ) * Real.log (⌈(x ^ c₀) ^ 20⌉₊ : ℝ) + 2 * Real.log (⌈m⌉₊ : ℝ)) := by
    unfold fullModulus liftModulus
    push_cast
    rw [Real.log_mul (by positivity) hCeilMCastPos.ne', Real.log_mul (by positivity) hCeilMCastPos.ne',
      Real.log_mul hQPos.ne' (by positivity), Real.log_pow]
    push_cast; ring
  have hLogSumNonneg : 0 ≤ 2 * (binaryPrecision A x : ℝ) * Real.log (⌈(x ^ c₀) ^ 20⌉₊ : ℝ) + 2 * Real.log (⌈m⌉₊ : ℝ) := by
    have := Real.log_natCast_nonneg ⌈(x ^ c₀) ^ 20⌉₊
    have := Real.log_natCast_nonneg ⌈m⌉₊
    positivity
  have hCongr := K.mod n hn1 hnx (Real.log q) hTwoLe
  have hLogQLe : Real.log (fullModulus q (binaryPrecision A x) (x ^ c₀) m : ℝ) ≤ x ^ 3 := by rw [hq3]; exact hCongr.1
  have hModulusCastPos : (0 : ℝ) < (fullModulus q (binaryPrecision A x) (x ^ c₀) m : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  have hLogQLeLogModulus : Real.log q ≤ Real.log (fullModulus q (binaryPrecision A x) (x ^ c₀) m : ℝ) := by rw [hq3]; linarith
  obtain ⟨sc', hOmega, hn', hT', heBound, hτ', hG', hLo, hY', hsAux⟩ :=
    ParameterSelection.exists_rescaled hs.toFinitePlace2 hx1 hTwentyLeC
  have hRoundLeT : ((levelCount2 β₀ η : ℤ) : ℝ) ≤ sc.T := by
    unfold levelCount2
    have hInvEtaLe : 1 / η ≤ x ^ a := by
      have := one_div_le_one_div_of_le (Real.rpow_pos_of_pos hx0 _) hEtaLe
      rw [Real.rpow_neg hx0.le, one_div (x ^ a)⁻¹, inv_inv] at this; exact this
    have hBetaDivEtaLe : β₀ / η ≤ 1 / η := div_le_div_of_nonneg_right (by linarith) hEtaPos.le
    have := Int.ceil_lt_add_one (β₀ / η)
    have := K.schemeTensor
    linarith
  have hProdLeQ : sc.Y ^ sc.n * (h * sc.T ^ (cutBoxAtSix + 1)) ^ hCardEq ≤ (fullModulus q (binaryPrecision A x) (x ^ c₀) m : ℝ) := by
    rw [← Real.log_le_log_iff (by positivity) hModulusCastPos, Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_mul hhPos.ne' (by positivity), Real.log_pow]
    have := K.spanningFamily _ _ _ hLogYLe hlh hLogTLe sc.n hNLeXSucc
    push_cast
    linarith
  have hQLeExp : (fullModulus q (binaryPrecision A x) (x ^ c₀) m : ℝ) ≤ Real.exp sc.T := by
    calc (fullModulus q (binaryPrecision A x) (x ^ c₀) m : ℝ) = Real.exp (Real.log (fullModulus q (binaryPrecision A x) (x ^ c₀) m : ℝ)) :=
          (Real.exp_log hModulusCastPos).symm
      _ ≤ Real.exp sc.T := Real.exp_le_exp.mpr (by linarith [K.hCubeLePow])
  have hResult := hBound (M := M) cutBoxAtSix c hCoeffBound hTwentyLeC w.toBase5 hs.toFinitePlace2 hOmega hn' hT' heBound hτ' hG' hLo hY' f hβ₀ hFrickeTransform hEtaPos
    (hEtaSmall.trans K.eta_upper) hRoundLeT hJoin hNLeScN (fullModulus q (binaryPrecision A x) (x ^ c₀) m) hProdLeQ hQLeExp
  have hStepData : UnitIntervalModel sc.ω sc.n n f β₀ h η :=
    ⟨hhPos, hEtaPos, sc.one_le_n, hNLeScN, hJoin, hFrickeTransform, hHLe2, fun P hP => by
      linarith [hPrimeLower P hP, hHTLePow, hlo, hTLeHT, hHundredLeT, mul_le_mul_of_nonneg_left hHundredLeT hhPos.le]⟩
  have hD : Fintype.card w.toLocalExpansionData.D = Fintype.card w₀.toLocalExpansionData.D := by rw [hw]
  refine ⟨h ^ 2 * x ^ (100 * c₀), m, Real.sqrt (2000 * Fintype.card (L ≃ₐ[ℚ] L) * (n : ℝ) ^ 4), sc', instModulusNeZero,
    ?_, le_rfl, hPow50LeH, hOmega, hn', hT' ▸ hST, ?_, hτ' ▸ hTauLePow, hsAux,
    hqLower.trans hLogQLeLogModulus, hLogQLe, ?_, hResult, K.scale_lower, Real.sqrt_nonneg _, (Real.sq_sqrt (by positivity)).le,
    hs.n_eq, fun P hP s E hE => (le_abs_self _).trans
      (Real.abs_le_sqrt (normFromZero_binomialConePoint_le w sc f β₀ h η hStepData hN hM P hP s E hE))⟩
  · exact
      { host := hw
        reg := ⟨⟨K.hundred_le_S, hPow50LeHSq, hLogLe, hPowLeLambda⟩, hs.hActive2.2.1, hs.scale_le_S.trans K.regularity_bound⟩
        ST := hST
        hErrorLe10 := hELe
        hTauLe7 := hTauLePow
        hDLeScale := hWLeT
        joinShiftedUnit := hStepData
        hS := (pow_le_pow_right₀ hS1 (by norm_num)).trans hPow50LeH
        hG := hHDivLe
        card := K.card n (N * n * M) hn1 hnx (Nat.mul_pos (Nat.mul_pos hN hn1) hM) hFProp
        baseBound8 := K.baseBound8
        hTenLeG := Nat.le_add_left _ _
        eta_le := hEtaSmall.trans K.eta_le
        hundred_le_lam := fun P hP => by
          have hSevenLeP : (7 : ℝ) ≤ ((P : ℕ) : ℝ) := by exact_mod_cast sc.ω.primeGe P hP
          have hLogPLe : Real.log ((P : ℕ) : ℝ) ≤ B * Real.log x :=
            (Real.log_le_log (by linarith) (hPrimeLeY P hP)).trans hLogYLe
          have := K.hundred_le_lam _ hLogPLe sc.n hNLeXSucc
          rw [← Real.log_le_log_iff (by positivity) hQPos, Real.log_mul (by positivity) (by positivity),
            Real.log_pow, Real.log_pow, Real.log_rpow hx0]
          push_cast
          linarith
        hCardMulLogLe := fun P hP => by
          show (Fintype.card w.toLocalExpansionData.D : ℝ) * _ ≤ _
          rw [hD]
          exact (mul_le_mul_of_nonneg_left hLogQLe (Nat.cast_nonneg _)).trans K.eventually_sizeParams_of_large_radius
        hPrimeLowerBounds := fun P hP => by
          refine ⟨K.hCLeX3.trans (hPx P hP).le, ?_⟩
          have hPrimeGt : ((50 * n : ℕ) : ℝ) < ((P : ℕ) : ℝ) := by
            push_cast; linarith [hPx P hP, K.rpow_bound, hnx]
          exact_mod_cast hPrimeGt
        hPowBoundsLeM := ⟨mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hAuxNonneg (le_max_left _ _) _) (by positivity),
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) (le_max_right _ _) _) (by positivity)⟩
        gen := hgen
        conj := hconj
        node := hAvoidSmall }
  · rw [heBound, inv_pow]
    exact inv_anti₀ (by positivity) (hPow14LeT.trans (le_self_pow₀ hOneLeT5 (Nat.succ_ne_zero _)))
  · rw [hq3]; unfold logHeightBound; linarith [hCongr.2]

end ZetaTheory.GridApproximation
