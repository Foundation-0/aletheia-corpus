/- Reading edition
Constructs scale data satisfying the field hypotheses eventually in x, shows they weaken
under smaller exponents, produces box witnesses from the band approximation property, and
checks admissibility of bounded steps.
-/

module

public import P.Zeta.S.ScaleParameterHypotheses
public import P.Zeta.I.IntegerGridProfiles
public import P.ZeroEstimates.M.MainHypothesesToUnboundedLimitData
public import P.ZeroEstimates.F.FromIntervalToBandApproximants
public import P.ZeroEstimates.G.GaloisConjugateResidueFamilies
public import P.ZeroEstimates.C.ComponentStatementsForMainAssembly
public import P.Zeta.S.ScaleChoiceAuxiliaries
public import P.ZeroEstimates.V.VanishingWeightsFromBandApproximants

@[expose] public section

namespace ZetaTheory.ParameterEstimates

open ZeroEstimates ZeroEstimates.Field.Quantitative2

variable (L : Type) [Field L] [NumberField L] [IsGalois ℚ L]

theorem exists_scale_hypotheses (w₀ : Setup2 L) (c c' : ℕ) (hc : 2 ≤ c) :
    ∃ B : ℝ, ∀ᶠ x : ℝ in Filter.atTop, ∃ (w : Setup2 L) (sc : InfiniteDepthScaling) (h : ℝ),
      w.toLocalExpansionData = w₀.toLocalExpansionData ∧ sc.T = x ^ c ∧ sc.e = (sc.T ^ c)⁻¹ ∧ sc.τ = (sc.e / sc.T) ^ 4 ∧
      1 ≤ h ∧ h ≤ x ^ B ∧ (∀ h' : ℝ, h ≤ h' → h' ≤ h * x → FieldScaleHypotheses w c B x sc h') ∧
      ∀ g : ExtendedGridPoint, h ≤ g.β → g.β ≤ h * x → (g.K : ℝ) ≤ sc.T → Real.exp (g.K * g.η) ≤ sc.T →
        w.HasWitnessAtScale c' sc g sc.T ∧ (g.β * sc.T) ^ c' ≤ sc.G ∧ g.β⁻¹ ≤ sc.τ := by
  exact ScaleChoice.exists_scale_hypotheses L w₀ c c' hc

theorem fieldScaleHypotheses_mono {w : Setup2 L} {c c' : ℕ} {B x : ℝ} {sc : InfiniteDepthScaling} {h : ℝ} (hc : c' ≤ c)
    (hx : 1 ≤ x) (hs : FieldScaleHypotheses w c B x sc h) : FieldScaleHypotheses w c' B x sc h := by
  have hT : (100 : ℝ) ≤ sc.T := sc.hundred_le_T
  have hOneLeT5 : (1 : ℝ) ≤ sc.T := by linarith
  have hTPowLeTPow : sc.T ^ c' ≤ sc.T ^ c := pow_le_pow_right₀ hOneLeT5 hc
  have hinv : (sc.T ^ c)⁻¹ ≤ (sc.T ^ c')⁻¹ := inv_anti₀ (by positivity) hTPowLeTPow
  have hOneLeH : 1 ≤ h := (one_le_pow₀ hOneLeT5).trans hs.hPowLeH
  have hOneLeHT : 1 ≤ h * sc.T := one_le_mul_of_one_le_of_one_le hOneLeH hOneLeT5
  have hp2 : (h * sc.T) ^ c' ≤ (h * sc.T) ^ c := pow_le_pow_right₀ hOneLeHT hc
  have hOneLeG : 1 ≤ sc.G := hOneLeT5.trans sc.threshold_le_half
  refine ⟨⟨(pow_le_pow_right₀ hx hc).trans hs.hundred_le_T, hs.n_eq, hs.power_bound.trans hinv, hs.hLowScale, hs.hTauBound4,
    hTPowLeTPow.trans hs.hPowLeH, hp2.trans hs.lamLower, hp2.trans hs.lambdaLe, hs.lowerBound4, ?_, hs.tauLe, hs.hLogBound18, hp2.trans hs.scaleCondition,
    (pow_le_pow_right₀ hOneLeG hc).trans hs.lambdaLower⟩, ZeroEstimates.Field.Quantitative2.Setup2.HasVanishingLift.mono w hinv hs.hActive2, hs.scale_le_S⟩
  intro P hP
  exact ⟨(hs.thin P hP).1,
    (hs.thin P hP).2.trans (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _))⟩

theorem exists_box_of_band_approximant (hH : BandApproximantExists L) (c₁ : ℕ) : ∃ c' : ℕ, ∀ (w : Setup2 L) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint),
    (sc.T ^ c₁)⁻¹ ≤ sc.e → w.HasWitnessAtScale c' sc g sc.T → (g.β * sc.T) ^ c' ≤ sc.G →
    sc.τ ≤ (sc.T ^ (4 * c₁ + 4))⁻¹ → g.β⁻¹ ≤ sc.τ →
    ∀ (a : (L ≃ₐ[ℚ] L) → ℕ → ℝ → NNReal) (q : ℕ) [NeZero q],
      (∀ τ, IsDecreasingProfile sc.n (a τ)) → (∀ τ, g.IsBandConstant (a τ)) → (∀ τ m μ, a τ m μ ≤ 1) →
      sc.Y ^ sc.n * (g.β * sc.T) ^ c' ≤ q → 10 * (Fintype.card w.D : ℝ) * sc.Y ^ sc.n ≤ sc.τ * q →
      (Fintype.card w.D : ℝ) * Real.log q ≤ sc.T → Nonempty (w.VanishingWeightsFamily sc q a) := by
  obtain ⟨cH, hCH⟩ := hH c₁
  refine ⟨cH + 40, ?_⟩
  intro w sc g hEOverT hW hG hτ hInvBetaLeTau a q _ ha hOn hle hHeightBound hRes hq
  have hHundredLeT : 100 ≤ sc.T := sc.hundred_le_T
  have hOneLeT5 : 1 ≤ sc.T := by linarith
  have hTPos : 0 < sc.T := by linarith
  obtain ⟨⟨hK, hKEta, hBetaLe3, hlo, hΛ, -, -, -⟩, hScaleCond, hCLarge⟩ := id hW
  have hOneLtBeta : 1 < g.β := (one_lt_pow₀ (by linarith : (1 : ℝ) < sc.T) (by omega)).trans_le hBetaLe3
  have hOneLtBetaT : 1 < g.β * sc.T := by nlinarith
  have hBetaTPos : 0 < g.β * sc.T := by linarith
  have hBetaTPowLeHigher : (g.β * sc.T) ^ cH ≤ (g.β * sc.T) ^ (cH + 40) := pow_le_pow_right₀ hOneLtBetaT.le (by omega)
  have hTPowLeHigher : sc.T ^ cH ≤ sc.T ^ (cH + 40) := pow_le_pow_right₀ hOneLeT5 (by omega)
  have hTPowLeBetaTPow : sc.T ^ (cH + 40) ≤ (g.β * sc.T) ^ (cH + 40) :=
    pow_le_pow_left₀ hTPos.le (le_mul_of_one_le_left hTPos.le hOneLtBeta.le) _
  have hOneLeCardD : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.one_le_card_index
  have hQPos : (0 : ℝ) < q := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne q))
  have hLogQNonneg : 0 ≤ Real.log q :=
    Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne q))
  have hLogQLeT : Real.log q ≤ sc.T := le_trans (le_mul_of_one_le_left hLogQNonneg hOneLeCardD) hq
  have hq' : (q : ℝ) ≤ Real.exp sc.T := (Real.log_le_iff_le_exp hQPos).1 hLogQLeT
  obtain ⟨P, hP⟩ := Finset.nonempty_of_sum_ne_zero (s := sc.ω.S) (f := sc.ω.w) (by rw [sc.ω.weightSum3]; norm_num)
  have hY : 0 ≤ sc.Y := le_trans (by positivity) (sc.bounded2 P hP).2
  have hW' : w.HasWitnessAtScale cH sc g sc.T := Setup2.HasWitnessAtScale.antitone_exponent2 w hW hOneLeT5 (by omega)
  have hYPowMulLeQ : sc.Y ^ sc.n * (g.β * sc.T) ^ cH ≤ q :=
    (mul_le_mul_of_nonneg_left hBetaTPowLeHigher (pow_nonneg hY _)).trans hHeightBound
  have hR : sc.T ^ cH ≤ sc.G := hTPowLeHigher.trans (hTPowLeBetaTPow.trans hG)
  have hB : g.β * sc.T ^ cH ≤ sc.G := by
    refine le_trans ?_ hG
    rw [mul_pow]
    exact mul_le_mul (le_self_pow₀ hOneLtBeta.le (by omega)) hTPowLeHigher (by positivity) (by positivity)
  have hSupportedOn : w.Support2 sc.ω := Setup2.HasVanishingLift.supported4 w hScaleCond
  have hsupp : ∀ component2 m μ, a component2 m μ ≠ 0 → 1 < μ ∧ μ < sc.lo := by
    intro component2 m μ hμ
    obtain ⟨i, hi, hMuMem⟩ : ∃ i < g.K, μ ∈ g.schemeTensor i := by
      by_contra hNonzero
      push Not at hNonzero
      exact hμ ((hOn component2).2 m μ hNonzero)
    obtain ⟨hMuLeft, hMuRight⟩ := hMuMem
    have hη := g.etaPos
    have e1 : 1 ≤ Real.exp (i * g.η) := Real.one_le_exp (by positivity)
    have e2 : Real.exp ((i + 1) * g.η) ≤ Real.exp (g.K * g.η) := by
      gcongr
      exact_mod_cast hi
    refine ⟨by nlinarith, ?_⟩
    calc μ ≤ g.β * Real.exp ((i + 1) * g.η) := hMuRight
      _ ≤ g.β * sc.T := by gcongr; exact e2.trans hKEta
      _ < (g.β * sc.T) ^ (cH + 40) := lt_self_pow₀ hOneLtBetaT (by omega)
      _ ≤ sc.lo := hlo
  have hNonemptyAtAut : ∀ component2 : L ≃ₐ[ℚ] L, Nonempty (w.VanishingWeights sc component2 q (a component2)) := by
    intro component2
    obtain ⟨J⟩ := hCH w component2 sc g hW' (a component2) q (ha component2) (hOn component2) (hle component2) hYPowMulLeQ hq'
    obtain ⟨J', -⟩ := Setup2.RationalApproximantFamily.mono w J hR hB hEOverT hτ hEOverT
    exact ⟨⟨J', hSupportedOn, ha component2, hle component2, hsupp component2, hRes, hq⟩⟩
  exact ⟨fun component2 => Classical.choice (hNonemptyAtAut component2)⟩

theorem boundedStep_admissible (g : ExtendedGridPoint) {m : ℕ} (f : ℤ → ℕ) (hfm : ∀ i, f i ≤ m)
    (hf : ∀ i, f i ≠ 0 → 0 ≤ i ∧ i < g.K) :
    IsDecreasingProfile m (WeightSystem.toBoundedStep (WeightSystem.indicatorBelow f) g.β g.η) ∧ g.IsBandConstant (WeightSystem.toBoundedStep (WeightSystem.indicatorBelow f) g.β g.η) ∧
      ∀ j μ, WeightSystem.toBoundedStep (WeightSystem.indicatorBelow f) g.β g.η j μ ≤ 1 := by
  have hβ := g.betaPos
  have hη := g.etaPos
  have hMemIffCeil : ∀ (μ : ℝ), 0 < μ → ∀ i : ℕ,
      μ ∈ g.schemeTensor i ↔ ⌈Real.log (μ / g.β) / g.η⌉ = (i : ℤ) + 1 := by
    intro μ hμ i
    have hq : 0 < μ / g.β := div_pos hμ hβ
    rw [Int.ceil_eq_iff, ExtendedGridPoint.schemeTensor, Set.mem_Ioc]
    push_cast
    rw [add_sub_cancel_right, lt_div_iff₀ hη, div_le_iff₀ hη]
    have e1 : g.β * Real.exp (i * g.η) < μ ↔ (i : ℝ) * g.η < Real.log (μ / g.β) := by
      rw [Real.lt_log_iff_exp_lt hq, lt_div_iff₀ hβ, mul_comm (Real.exp _) g.β]
    have e2 : μ ≤ g.β * Real.exp ((i + 1) * g.η) ↔ Real.log (μ / g.β) ≤ ((i : ℝ) + 1) * g.η := by
      rw [Real.log_le_iff_le_exp hq, div_le_iff₀ hβ, mul_comm (Real.exp _) g.β]
    rw [e1, e2]
  have hMemPos : ∀ i : ℕ, ∀ μ ∈ g.schemeTensor i, 0 < μ := fun i μ hμ =>
    lt_trans (mul_pos hβ (Real.exp_pos _)) hμ.1
  have hStepOnInterval : ∀ j (i : ℕ), ∀ μ ∈ g.schemeTensor i,
      WeightSystem.toBoundedStep (WeightSystem.indicatorBelow f) g.β g.η j μ = if j < f i then 1 else 0 := by
    intro j i μ hμ
    have h0 := hMemPos i μ hμ
    have hc := (hMemIffCeil μ h0 i).1 hμ
    simp only [WeightSystem.toBoundedStep, WeightSystem.indicatorBelow, if_pos h0, hc, add_sub_cancel_right]
  have hStepOutside : ∀ j μ, (∀ i < g.K, μ ∉ g.schemeTensor i) → WeightSystem.toBoundedStep (WeightSystem.indicatorBelow f) g.β g.η j μ = 0 := by
    intro j μ hμ
    unfold WeightSystem.toBoundedStep WeightSystem.indicatorBelow
    split_ifs with h0 hj
    · exfalso
      set k : ℤ := ⌈Real.log (μ / g.β) / g.η⌉ - 1 with hk
      have hFkNeZero : f k ≠ 0 := by omega
      obtain ⟨hKNonneg, hKBound⟩ := hf k hFkNeZero
      have hToNatCastEq : ((k.toNat : ℕ) : ℤ) = k := Int.toNat_of_nonneg hKNonneg
      refine hμ k.toNat (by omega) ((hMemIffCeil μ h0 k.toNat).2 ?_)
      rw [hToNatCastEq, hk]
      ring
    · rfl
    · rfl
  refine ⟨⟨fun j => ?_, ⟨1, fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩, ⟨fun j i _ μ hμ μ' hμ' => ?_,
    fun j μ hμ => hStepOutside j μ hμ⟩, fun j μ => ?_⟩
  · unfold WeightSystem.toBoundedStep WeightSystem.indicatorBelow
    refine Measurable.ite measurableSet_Ioi ?_ measurable_const
    exact (measurable_of_countable (fun k : ℤ => if j < f (k - 1) then (1 : NNReal) else 0)).comp
      (Int.measurable_ceil.comp ((Real.measurable_log.comp (measurable_id.div_const _)).div_const _))
  · unfold WeightSystem.toBoundedStep WeightSystem.indicatorBelow
    split_ifs <;> simp
  · unfold WeightSystem.toBoundedStep WeightSystem.indicatorBelow
    split_ifs <;> first | exact le_rfl | exact zero_le_one | exact zero_le _ | omega
  · funext μ
    unfold WeightSystem.toBoundedStep WeightSystem.indicatorBelow
    split_ifs with h0 hj
    · have := hfm (⌈Real.log (μ / g.β) / g.η⌉ - 1)
      omega
    · rfl
    · rfl
  · rw [hStepOnInterval j i μ hμ, hStepOnInterval j i μ' hμ']
  · unfold WeightSystem.toBoundedStep WeightSystem.indicatorBelow
    split_ifs <;> simp
