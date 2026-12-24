/- Reading edition
Expresses profile mass, logarithmic pairings, and squared distances as integrals of finite
sums and derives boundedness and scaling identities for window weights.
-/

module
public import P.AuxiliaryBounds.D.DecreasingProfilesFromBarrierFunctions
public import P.AuxiliaryBounds.L.LayeredConeProfilesAndPairings
public import P.AuxiliaryBounds.B.BoundedFunctionsAndLogIntegration

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates.WindowProfileIntegrals
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels ProfileSteps Cone LogIntegration

variable {p : ℕ} [Fact p.Prime] {t lam e S : ℝ} {k i₀ n : ℕ} {om : ℕ → ℝ → ℝ≥0}

omit [Fact p.Prime] in
theorem window_pos2 (hw : StandardWindowConventions) {μ : ℝ} (hμ : μ ∈ AuxiliaryTheory.CoordinateModels.admissibleInterval p) : 0 < μ := by
  rw [hw.1 p] at hμ
  exact one_pos.trans hμ.1

omit [Fact p.Prime] in
theorem lt_prime_of_mem_window (hw : StandardWindowConventions) {μ : ℝ} (hμ : μ ∈ AuxiliaryTheory.CoordinateModels.admissibleInterval p) : μ < p := by
  rw [hw.1 p] at hμ
  exact hμ.2


def isBoundedMeasurable2 (γ : ℝ → ℝ≥0) : Prop := Measurable γ ∧ ∃ B : ℝ≥0, ∀ μ, γ μ ≤ B

omit [Fact p.Prime] in
theorem isBoundedMeasurable2.bounded_of_isBounded {γ : ℝ → ℝ≥0} (h : isBoundedMeasurable2 γ) : IsBoundedMeasurable (fun μ => (ZeroEstimates.cut2 p γ μ : ℝ)) :=
  bounded_measurable_cut_weight h.1 fun μ _ => h.2.choose_spec μ

theorem isBoundedMeasurable2.add {f g : ℝ → ℝ≥0} (hf : isBoundedMeasurable2 f) (hg : isBoundedMeasurable2 g) : isBoundedMeasurable2 (fun μ => f μ + g μ) := by
  obtain ⟨hf, B, hB⟩ := hf
  obtain ⟨hg, C, hC⟩ := hg
  exact ⟨hf.add hg, B + C, fun μ => add_le_add (hB μ) (hC μ)⟩

theorem isBoundedMeasurable2.sub2 {f g : ℝ → ℝ≥0} (hf : isBoundedMeasurable2 f) (hg : isBoundedMeasurable2 g) : isBoundedMeasurable2 (fun μ => f μ - g μ) := by
  obtain ⟨hf, B, hB⟩ := hf
  exact ⟨hf.sub hg.1, B, fun μ => tsub_le_self.trans (hB μ)⟩

theorem isBoundedMeasurable2.const_mul2 {f : ℝ → ℝ≥0} (hf : isBoundedMeasurable2 f) (c : ℝ≥0) : isBoundedMeasurable2 (fun μ => c * f μ) := by
  obtain ⟨hf, B, hB⟩ := hf
  exact ⟨measurable_const.mul hf, c * B, fun μ => by have := hB μ; dsimp only; gcongr⟩

theorem isBoundedMeasurable2.toBoundedStep {m : ℕ} {a : ℕ → ℝ → ℝ≥0} (h : IsDecreasingProfile m a) (i : ℕ) : isBoundedMeasurable2 (a i) :=
  ⟨h.1 i, h.2.1.choose, fun μ => h.2.1.choose_spec i μ⟩

theorem isBoundedMeasurable2.rho2 (t : ℝ) : isBoundedMeasurable2 (fun μ => (min μ t).toNNReal) :=
  ⟨(measurable_id.min measurable_const).real_toNNReal, t.toNNReal, fun _ =>
    Real.toNNReal_le_toNNReal (min_le_right _ _)⟩

omit [Fact p.Prime] in
theorem bounded_measurable_cut_id (hw : StandardWindowConventions) : IsBoundedMeasurable (fun μ => (ZeroEstimates.cut2 p (fun μ => μ.toNNReal) μ : ℝ)) :=
  bounded_measurable_cut_weight measurable_id.real_toNNReal (B := (p : ℝ).toNNReal) fun _ hμ =>
    Real.toNNReal_le_toNNReal (lt_prime_of_mem_window hw hμ).le

theorem sum_log_inner_eq_integral {f g : ℕ → ℝ → ℝ≥0} (hf : ∀ i, IsBoundedMeasurable (fun μ => (ZeroEstimates.cut2 p (f i) μ : ℝ)))
    (hg : ∀ i, IsBoundedMeasurable (fun μ => (ZeroEstimates.cut2 p (g i) μ : ℝ))) :
    ∑ i ∈ Finset.range n, weightInner p (ZeroEstimates.cut2 p (f i)) (ZeroEstimates.cut2 p (g i)) =
      ∫ μ, ∑ i ∈ Finset.range n, (ZeroEstimates.cut2 p (f i) μ : ℝ) * ZeroEstimates.cut2 p (g i) μ ∂AuxiliaryTheory.PrimeCoordinates.logMeasure p :=
  sum_log_integrals_eq_integral_sum _ fun i _ => (hf i).mul (hg i)

theorem lattice_unitDim_eq {f : ℕ → ℝ → ℝ≥0} (hf : ∀ i, IsBoundedMeasurable (fun μ => (ZeroEstimates.cut2 p (f i) μ : ℝ))) :
    mass2 p n f = ∫ μ, ∑ i ∈ Finset.range n, (ZeroEstimates.cut2 p (f i) μ : ℝ) ∂AuxiliaryTheory.PrimeCoordinates.logMeasure p :=
  sum_log_integrals_eq_integral_sum _ fun i _ => hf i

theorem profile_dist_sq_eq_integral {f g : ℕ → ℝ → ℝ≥0} (hf : ∀ i, IsBoundedMeasurable (fun μ => (ZeroEstimates.cut2 p (f i) μ : ℝ)))
    (hg : ∀ i, IsBoundedMeasurable (fun μ => (ZeroEstimates.cut2 p (g i) μ : ℝ))) :
    logDistanceSq2 p n f g = ∫ μ, ∑ i ∈ Finset.range n, ((ZeroEstimates.cut2 p (f i) μ : ℝ) - ZeroEstimates.cut2 p (g i) μ) ^ 2
      ∂AuxiliaryTheory.PrimeCoordinates.logMeasure p :=
  sum_log_integrals_eq_integral_sum _ fun i _ => by have := (hf i).sub2 (hg i); simpa only [sq] using this.mul this

theorem start_index_le_depth (h : ProfileHypotheses t lam e S k i₀ n om) : i₀ ≤ n := by
  have h1 := h.hNBound5
  have h2 : 0 < 1 / (2 * e) := by have := h.tPowInvPos; positivity
  exact_mod_cast (by linarith : (i₀ : ℝ) ≤ n)


theorem lam_pos2 (h : ProfileHypotheses t lam e S k i₀ n om) : 0 < lam := by
  have ht := h.t_pos
  have hk : (1 : ℝ) ≤ k := by exact_mod_cast h.k_pos
  rw [h.hLamEq7]
  positivity

theorem t_mul_normalized_cap_eq_min (h : ProfileHypotheses t lam e S k i₀ n om) {μ : ℝ} (hμ : 0 < μ) :
    t * ProfileSteps.tShift t μ = min μ t := by
  have ht := h.t_pos
  unfold ProfileSteps.tShift clippedRamp
  rw [max_eq_left hμ.le]
  rcases le_total μ t with hle | hle
  · rw [min_eq_right ((div_le_one ht).2 hle), min_eq_left hle, mul_div_cancel₀ _ ht.ne']
  · rw [min_eq_left ((one_le_div ht).2 hle), min_eq_right hle, mul_one]

theorem lam_mul_normalized_weight_eq_self (h : ProfileHypotheses t lam e S k i₀ n om) {μ : ℝ} (hμ : 0 < μ) :
    lam * ProfileSteps.lamShift lam μ = μ := by
  unfold ProfileSteps.lamShift positivePartSlope
  rw [max_eq_left hμ.le, mul_div_cancel₀ _ (lam_pos2 h).ne']


omit [Fact p.Prime] in
theorem bounded_measurable_sum_cut_products {f g : ℕ → ℝ → ℝ≥0} (hf : ∀ i, IsBoundedMeasurable (fun μ => (ZeroEstimates.cut2 p (f i) μ : ℝ)))
    (hg : ∀ i, IsBoundedMeasurable (fun μ => (ZeroEstimates.cut2 p (g i) μ : ℝ))) :
    IsBoundedMeasurable (fun μ => ∑ i ∈ Finset.range n, (ZeroEstimates.cut2 p (f i) μ : ℝ) * ZeroEstimates.cut2 p (g i) μ) :=
  IsBoundedMeasurable.sum2 _ fun i _ => (hf i).mul (hg i)

omit [Fact p.Prime] in
theorem bounded_measurable_sum_cut_weights {f : ℕ → ℝ → ℝ≥0} (hf : ∀ i, IsBoundedMeasurable (fun μ => (ZeroEstimates.cut2 p (f i) μ : ℝ))) :
    IsBoundedMeasurable (fun μ => ∑ i ∈ Finset.range n, (ZeroEstimates.cut2 p (f i) μ : ℝ)) :=
  IsBoundedMeasurable.sum2 _ fun i _ => hf i

end ZeroEstimates.WindowProfileIntegrals
