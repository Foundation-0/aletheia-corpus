/- Reading edition
Shows only countably many levels fail to be regular, and that symmetric difference
quotients of squared pair scores vanish at non-fixed points and are uniformly bounded,
which enables dominated convergence arguments.
-/

module

public import P.PrimeCoordinates.G.GeometricCeilingPairScoreBounds

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.Closure2
open GaloisWeightFamily
variable {p : ℕ} [Fact p.Prime]

theorem exact_rounding_subset_zpow_orbit {l : ℝ} (hl : 0 < l) :
    {μ | geometricCeil p l μ = l} ⊆ ⋃ n : ℤ, {l * (p : ℝ) ^ n} := by
  intro μ (hμ : geometricCeil p l μ = l)
  rw [geometricCeil_of_pos hl] at hμ
  refine mem_iUnion.2 ⟨-⌈Real.logb p (l / μ)⌉, ?_⟩
  rwa [mem_singleton_iff, zpow_neg,
    eq_mul_inv_iff_mul_eq₀ (zpow_ne_zero _ (one_pos.trans one_lt_prime_cast2).ne')]

theorem countable_irregular_rounding_levels (m : Measure ℝ) [IsFiniteMeasure m] :
    {l : ℝ≥0 | ¬IsRegularRoundingLevel p m l}.Countable := by
  have hS := Measure.countable_meas_level_set_pos (μ := m) measurable_id
  refine ((countable_singleton 0).union (countable_iUnion fun n : ℤ =>
    hS.preimage (f := fun l : ℝ≥0 => (l : ℝ) * (p : ℝ) ^ n) fun a b h =>
      NNReal.coe_injective (mul_right_cancel₀ (zpow_ne_zero _ (one_pos.trans one_lt_prime_cast2).ne') h)))
    |>.mono fun l hl => ?_
  rcases eq_or_ne l 0 with rfl | h0
  · exact .inl rfl
  refine .inr (mem_iUnion.2 (not_forall_not.1 fun hn => hl ⟨pos_iff_ne_zero.2 h0,
    measure_mono_null (exact_rounding_subset_zpow_orbit (NNReal.coe_pos.2 (pos_iff_ne_zero.2 h0)))
      (measure_iUnion_null fun n => by simpa using hn n)⟩))

def symmetricScoreQuotient (p : ℕ) (l g ε : ℝ≥0) (μ : ℝ) : ℝ :=
  (2 * pairScore p (l + ε * g : ℝ≥0) μ ^ 2 + 2 * pairScore p (l - ε * g : ℝ≥0) μ ^ 2 -
    2 * (2 * pairScore p l μ ^ 2)) / ε

theorem tendsto_symmetricScoreQuotient_zero {l : ℝ≥0} (hl : 0 < l) (g : ℝ≥0) {μ : ℝ} (hμ : 0 < μ)
    (h : geometricCeil p l μ ≠ l) :
    Tendsto (fun ε => symmetricScoreQuotient p l g ε μ) (𝓝[>] 0) (𝓝 0) := by
  have hContinuousAtZeroAux : ∀ f : ℝ≥0 → ℝ≥0, Continuous f → f 0 = l →
      ∀ᶠ ε in 𝓝[>] 0, geometricCeil p (f ε) μ = geometricCeil p l μ := fun f hf h0 => by
    have := (NNReal.continuous_coe.comp hf).tendsto 0
    rw [Function.comp_apply, h0] at this
    exact (this.mono_left nhdsWithin_le_nhds).eventually
      (geometricCeil_eventually_eq (NNReal.coe_pos.2 hl) hμ h)
  have hs : ∀ᶠ ε : ℝ≥0 in 𝓝[>] 0, ε * g < l := nhdsWithin_le_nhds <|
    ((continuous_id.mul continuous_const).tendsto' 0 0 (by simp)).eventually (gt_mem_nhds hl)
  have hq : Tendsto (fun ε : ℝ≥0 => ((p : ℝ) + 1) ^ 2 * g ^ 2 * ε) (𝓝[>] 0) (𝓝 0) :=
    ((continuous_const.mul NNReal.continuous_coe).tendsto' 0 0 (by simp)).mono_left
      nhdsWithin_le_nhds
  refine hq.congr' ?_
  have affine_height_linear_forms_le_add_const : ∀ᶠ ε : ℝ≥0 in 𝓝[>] 0, geometricCeil p (l + ε * g : ℝ≥0) μ = geometricCeil p l μ :=
    hContinuousAtZeroAux _ (by fun_prop) (by simp)
  have hdn : ∀ᶠ ε : ℝ≥0 in 𝓝[>] 0, geometricCeil p (l - ε * g : ℝ≥0) μ = geometricCeil p l μ :=
    hContinuousAtZeroAux _ (by fun_prop) (by simp)
  filter_upwards [affine_height_linear_forms_le_add_const, hdn, hs, self_mem_nhdsWithin] with ε affine_height_linear_forms_le_add_const hdn hs hε
  simp only [symmetricScoreQuotient, pair_score_sq]
  rw [affine_height_linear_forms_le_add_const, hdn, NNReal.coe_sub hs.le, NNReal.coe_add, NNReal.coe_mul]
  field_simp [(NNReal.coe_pos.2 (show 0 < ε from hε)).ne']
  ring

theorem abs_symmetricScoreQuotient_le (l : ℝ≥0) {g C ε : ℝ≥0} (hg : g ≤ C) (hε : 0 < ε) (hε₁ : ε ≤ 1)
    {μ : ℝ} (hμ : 0 < μ) :
    |symmetricScoreQuotient p l g ε μ| ≤ 4 * (((p + 1) / 2) ^ 2 * ((2 * l + C) * C)) := by
  have hε' : (0 : ℝ) < ε := NNReal.coe_pos.2 hε
  have hg' : (ε : ℝ) * g ≤ ε * C :=
    mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.2 hg) ε.coe_nonneg
  have hC : (ε : ℝ) * g ≤ C := by
    simpa using NNReal.coe_le_coe.2 (mul_le_mul hε₁ hg zero_le zero_le_one)
  have key : ∀ t : ℝ≥0, (t : ℝ) + l ≤ 2 * l + C → |(t : ℝ) - l| ≤ ε * C →
      |pairScore p t μ ^ 2 - pairScore p l μ ^ 2| ≤ ((p + 1) / 2) ^ 2 * ((2 * l + C) * C) * ε :=
    fun t h₁ h₂ => (abs_sub_pair_score_sq_le l.coe_nonneg t.coe_nonneg hμ).trans <| by
      calc _ ≤ ((p + 1) / 2 : ℝ) ^ 2 * ((2 * l + C) * (ε * C)) := by gcongr
        _ = _ := by ring
  have affine_height_linear_forms_le_add_const := key (l + ε * g) (by push_cast; linarith)
    (by rw [NNReal.coe_add, NNReal.coe_mul, add_sub_cancel_left, abs_of_nonneg (by positivity)]
        exact hg')
  have hv₁ := NNReal.coe_le_coe.2 (tsub_le_self (a := l) (b := ε * g))
  have hv₂ := NNReal.coe_le_coe.2 (le_tsub_add (b := l) (a := ε * g))
  push_cast at hv₂
  have hdn := key (l - ε * g) (by linarith [C.coe_nonneg])
    (abs_le.2 ⟨by linarith, by linarith [hε'.le]⟩)
  rw [symmetricScoreQuotient, abs_div, abs_of_pos hε', div_le_iff₀ hε']
  rw [abs_le] at affine_height_linear_forms_le_add_const hdn ⊢
  constructor <;> linarith [affine_height_linear_forms_le_add_const.1, affine_height_linear_forms_le_add_const.2, hdn.1, hdn.2]

theorem profile_estimate_at_regular_level (m : Measure ℝ) [IsFiniteMeasure m] (h : m (Ico 1 (p : ℝ))ᶜ = 0)
    {l : ℝ≥0} (hl : IsRegularRoundingLevel p m l) (γ : GaloisWeightFamily (p := p)) :
    Tendsto (fun ε : ℝ≥0 => (((const l).add (γ.smul ε)).roundingErrorIntegral m +
      ((const l).weightTruncatedSub (γ.smul ε)).roundingErrorIntegral m - 2 * (const (p := p) l).roundingErrorIntegral m) / ε)
      (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨C, hC⟩ := γ.2.2
  have hint (ε : ℝ≥0) : Integrable (fun μ => symmetricScoreQuotient p l (γ.1 μ) ε μ) m :=
    (((integrable_twice_pair_score_sq h ((const l).add (γ.smul ε))).add
      (integrable_twice_pair_score_sq h ((const l).weightTruncatedSub (γ.smul ε)))).sub
        ((integrable_twice_pair_score_sq h (const l)).const_mul 2)).div_const _
  have hlim := tendsto_integral_filter_of_dominated_convergence (μ := m)
    (l := 𝓝[>] (0 : ℝ≥0))
    (F := fun ε μ => symmetricScoreQuotient p l (γ.1 μ) ε μ) (f := fun _ => 0)
    (fun _ => 4 * (((p + 1) / 2) ^ 2 * ((2 * l + C) * C)))
    (.of_forall fun ε => (hint ε).aestronglyMeasurable)
    ((Eventually.and (self_mem_nhdsWithin : ∀ᶠ ε in 𝓝[>] (0 : ℝ≥0), ε ∈ Ioi 0)
      (nhdsWithin_le_nhds (gt_mem_nhds one_pos))).mono fun ε hε =>
      (show ∀ᵐ μ ∂m, μ ∈ Ico (1 : ℝ) p from h).mono fun μ hμ =>
        abs_symmetricScoreQuotient_le l (hC ⟨μ, hμ, rfl⟩) hε.1 hε.2.le (one_pos.trans_le hμ.1))
    (integrable_const _) (by
      filter_upwards [ae_iff.2 (by simpa using hl.2 : m {μ | ¬geometricCeil p l μ ≠ l} = 0),
        (show ∀ᵐ μ ∂m, μ ∈ Ico (1 : ℝ) p from h)] with μ hk hμ
      exact tendsto_symmetricScoreQuotient_zero hl.1 _ (one_pos.trans_le hμ.1) hk)
  rw [integral_zero] at hlim
  refine hlim.congr fun ε => ?_
  have hScoreIntegrable := integrable_twice_pair_score_sq h ((const l).add (γ.smul ε))
  have hPerturbedIntegrable := integrable_twice_pair_score_sq h ((const l).weightTruncatedSub (γ.smul ε))
  have i₀ := integrable_twice_pair_score_sq h (const (p := p) l)
  simp only [symmetricScoreQuotient]
  rw [integral_div, integral_sub, integral_add]
  all_goals first | exact hScoreIntegrable | exact hPerturbedIntegrable | exact i₀.const_mul 2 | exact hScoreIntegrable.add hPerturbedIntegrable |
    (simp only [rounding_integral_eq_score_integral, integral_const_mul]; rfl)

end AuxiliaryTheory.PrimeCoordinates.Closure2
