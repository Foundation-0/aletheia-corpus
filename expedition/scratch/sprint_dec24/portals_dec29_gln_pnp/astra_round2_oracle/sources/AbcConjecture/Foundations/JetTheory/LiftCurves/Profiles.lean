module

public import AbcConjecture.Foundations.JetTheory.LiftCurves.TwoGradings

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory.LiftCurves
open HCone Hadamard
variable {p : ℕ} [Fact p.Prime] {M : FiniteLengthSystem.{0} (Kb p)} {η l : ℝ}

theorem windowIndicator_of_mem {μ : ℝ} (hμ : μ ∈ win η l) : windowIndicator η l μ = 1 := Set.indicator_of_mem hμ _
theorem windowIndicator_of_notMem {μ : ℝ} (hμ : μ ∉ win η l) : windowIndicator η l μ = 0 := Set.indicator_of_notMem hμ _
omit [Fact p.Prime] in
theorem lo_pos (h : Par p η l) : 0 < lo η l := mul_pos (by linarith [h.l2]) (by linarith [h.η4])
omit [Fact p.Prime] in
theorem hi_eq (h : Par p η l) : hi η l = lo η l * Real.exp (wd η) := by
  have : 0 < 1 - η / 4 := by linarith [h.η4]
  rw [wd, Real.exp_log (div_pos (by linarith [h.η0]) this), hi, lo, mul_assoc, mul_div_cancel₀ _ this.ne']

section Dist
variable (B : Bands p M) (hm : B.m = logMeasure₂ p) (h : Par p η l) {d : Vec p} (hd : d ≠ 0) {a a' : ℝ → ℝ≥0}
  (ha : IsBoundedBorelProfile p a) (ha' : IsBoundedBorelProfile p a')
private theorem ae_mem : ∀ᵐ μ ∂B.m, μ ∈ Set.Ico (1 : ℝ) p := B.m_supp
private theorem integrable_pow (n : ℕ) : Integrable (fun μ => μ ^ n * (windowIndicator η l μ : ℝ)) B.m := by
  refine Integrable.of_bound (C := p ^ n) (Measurable.aestronglyMeasurable
    ((measurable_id.pow_const n).mul (measurable_coe_nnreal_real.comp (isBoundedBorelProfile_windowIndicator (p := p) η l).1))) ?_
  filter_upwards [ae_mem B] with μ hμ
  have h0 : 0 ≤ μ := zero_le_one.trans hμ.1
  by_cases hw : μ ∈ win η l
  · simpa [windowIndicator_of_mem hw, abs_of_nonneg h0] using pow_le_pow_left₀ h0 hμ.2.le n
  · simp [windowIndicator_of_notMem hw]
include hm h hd ha ha'
theorem dist_F_affine (A b : ℝ) (e : ∀ μ ∈ Set.Ico (1 : ℝ) p, (a μ : ℝ) - a' μ = (A + b * μ) * windowIndicator η l μ) :
    dist (B.F a d) (B.F a' d) ^ 2 =
      A ^ 2 * wd η + 2 * A * b * (hi η l - lo η l) + b ^ 2 * ((hi η l ^ 2 - lo η l ^ 2) / 2) := by
  obtain ⟨i₀, i₁, i₂⟩ := h.integral_windowIndicator_moments
  have n₀ : Integrable (fun μ => (windowIndicator η l μ : ℝ)) B.m := by simpa using integrable_pow (η := η) (l := l) B 0
  have n₁ : Integrable (fun μ => μ * (windowIndicator η l μ : ℝ)) B.m := by simpa using integrable_pow (η := η) (l := l) B 1
  rw [dist_F B ha ha' hd, ← i₀, ← i₁, ← i₂, ← hm, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
    ← integral_add (n₀.const_mul _) (n₁.const_mul _)]
  refine Eq.trans (integral_congr_ae ?_)
    (integral_add ((n₀.const_mul _).add (n₁.const_mul _)) ((integrable_pow B 2).const_mul _))
  filter_upwards [ae_mem B] with μ hμ
  rw [e μ hμ]
  by_cases hw : μ ∈ win η l
  · rw [windowIndicator_of_mem hw, NNReal.coe_one]
    ring
  · simp [windowIndicator_of_notMem hw]
omit ha' in
theorem nrm_F_affine (A b : ℝ) (e : ∀ μ ∈ Set.Ico (1 : ℝ) p, (a μ : ℝ) = (A + b * μ) * windowIndicator η l μ) :
    nrm (B.F a d) ^ 2 = A ^ 2 * wd η + 2 * A * b * (hi η l - lo η l) + b ^ 2 * ((hi η l ^ 2 - lo η l ^ 2) / 2) := by
  rw [nrm, ← F_zero B hd]
  exact dist_F_affine B hm h hd ha isBoundedBorelProfile_zero A b fun μ hμ => by simpa using e μ hμ
theorem dist_F_le {c : ℝ} (hc : 0 ≤ c) (e : ∀ μ ∈ Set.Ico (1 : ℝ) p, |(a μ : ℝ) - a' μ| ≤ c * windowIndicator η l μ) :
    dist (B.F a d) (B.F a' d) ≤ c * √(wd η) := by
  have n₀ : Integrable (fun μ => (windowIndicator η l μ : ℝ)) B.m := by simpa using integrable_pow (η := η) (l := l) B 0
  rw [← Real.sqrt_sq hc, ← Real.sqrt_mul (sq_nonneg c)]
  refine Real.le_sqrt_of_sq_le ?_
  rw [dist_F B ha ha' hd, ← h.integral_windowIndicator_moments.1, ← hm, ← integral_const_mul]
  refine integral_mono_of_nonneg (.of_forall fun μ => sq_nonneg _) (n₀.const_mul _) ?_
  filter_upwards [ae_mem B] with μ hμ
  refine (sq_le_sq.2 ((e μ hμ).trans (le_abs_self _))).trans_eq ?_
  by_cases hw : μ ∈ win η l
  · simp [windowIndicator_of_mem hw]
  · simp [windowIndicator_of_notMem hw]
end Dist

def onLine (k : ℕ) (γ : ℝ → ℝ≥0) : ℝ → ℝ≥0 := fun μ => k * γ μ - μ.toNNReal
def offLine (γ : ℝ → ℝ≥0) : ℝ → ℝ≥0 := {μ | γ μ ≠ 0}.indicator Real.toNNReal
variable {γ : ℝ → ℝ≥0} {k : ℕ} {μ : ℝ}
theorem isBoundedBorelProfile_onLine (hγ : IsBoundedBorelProfile p γ) (k : ℕ) : IsBoundedBorelProfile p (onLine k γ) := (hγ.smul k).sub measurable_real_toNNReal
theorem isBoundedBorelProfile_offLine (hγ : IsBoundedBorelProfile p γ) : IsBoundedBorelProfile p (offLine γ) :=
  IsBoundedBorelProfile.id.indicator (hγ.1 (measurableSet_singleton 0).compl)
theorem lines_of_zero (h : γ μ = 0) : onLine k γ μ = 0 ∧ offLine γ μ = 0 := by simp [onLine, offLine, h]
theorem lines_of_le (h0 : 0 < μ) (h : 2 * μ ≤ k * (γ μ : ℝ)) :
    (onLine k γ μ : ℝ) = k * γ μ - μ ∧ (offLine γ μ : ℝ) = μ := by
  have ne : γ μ ≠ 0 := fun e => by rw [e] at h; simp at h; linarith
  have le : μ.toNNReal ≤ k * γ μ := Real.toNNReal_le_iff_le_coe.2 (by push_cast; linarith)
  rw [onLine, NNReal.coe_sub le, offLine, Set.indicator_of_mem (show μ ∈ {μ | γ μ ≠ 0} from ne),
    Real.coe_toNNReal _ h0.le]
  exact ⟨by push_cast; rfl, rfl⟩

end AbcFoundations.JetTheory.LiftCurves
