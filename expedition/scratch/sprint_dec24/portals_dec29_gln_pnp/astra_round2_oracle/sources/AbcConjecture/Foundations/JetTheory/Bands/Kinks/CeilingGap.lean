module

public import AbcConjecture.Foundations.JetTheory.Bands.BandSystem
public import AbcConjecture.Foundations.Preliminaries.Real.GeometricOrbitInterval

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal
noncomputable section
namespace AbcFoundations.JetTheory.BandKinks
open BoundedBorelProfile
variable {p : ℕ} [Fact p.Prime] {s t μ : ℝ}

theorem one_lt_p : (1 : ℝ) < p := Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt
omit [Fact p.Prime] in
theorem ceilAt_zero (μ : ℝ) : ceilAt p 0 μ = 0 := ite_eq_left rfl
omit [Fact p.Prime] in
theorem ceilAt_of_pos (ht : 0 < t) (μ : ℝ) : ceilAt p t μ = μ * (p : ℝ) ^ ⌈Real.logb p (t / μ)⌉ := ite_eq_right ht.ne'
theorem ceilAt_window (ht : 0 < t) (hμ : 0 < μ) : t ≤ ceilAt p t μ ∧ ceilAt p t μ < p * t :=
  ceilAt_of_pos (p := p) ht μ ▸ ZpowWindow.mem one_lt_p ht hμ
theorem ceilAt_eq (ht : 0 < t) (hμ : 0 < μ) {n : ℤ} (h₁ : t ≤ μ * (p : ℝ) ^ n) (h₂ : μ * (p : ℝ) ^ n < p * t) :
    ceilAt p t μ = μ * (p : ℝ) ^ n := by
  rw [ceilAt_of_pos ht, ZpowWindow.unique one_lt_p hμ (ZpowWindow.mem one_lt_p ht hμ) ⟨h₁, h₂⟩]
theorem ceilAt_eq_self (ht : 0 < t) (h₁ : t ≤ μ) (h₂ : μ < p * t) : ceilAt p t μ = μ := by
  simpa using ceilAt_eq (p := p) ht (ht.trans_le h₁) (n := 0) (by simpa) (by simpa)
theorem ceilAt_p_mul (hμ : 0 < μ) (ht : 0 ≤ t) : ceilAt p t (p * μ) = ceilAt p t μ := by
  rcases ht.eq_or_lt with rfl | ht
  · rw [ceilAt_zero, ceilAt_zero]
  have hp : (0 : ℝ) < p := one_pos.trans one_lt_p
  have e : ∀ n : ℤ, p * μ * (p : ℝ) ^ (n - 1) = μ * (p : ℝ) ^ n := fun n => by
    rw [zpow_sub_one₀ hp.ne']; field_simp
  have h := ZpowWindow.mem (one_lt_p (p := p)) ht hμ
  rw [ceilAt_of_pos ht μ, ← e]
  exact ceilAt_eq ht (mul_pos hp hμ) (e _ ▸ h.1) (e _ ▸ h.2)
theorem ceilAt_eventually_eq (ht : 0 < t) (hμ : 0 < μ) (h : ceilAt p t μ ≠ t) :
    ∀ᶠ s in 𝓝 t, ceilAt p s μ = ceilAt p t μ := by
  have hw := ceilAt_window (p := p) ht hμ
  have h₂ : ∀ᶠ s in 𝓝 t, ceilAt p t μ < p * s :=
    (continuous_const.mul continuous_id).continuousAt.eventually (lt_mem_nhds hw.2)
  filter_upwards [lt_mem_nhds ht, gt_mem_nhds (lt_of_le_of_ne hw.1 h.symm), h₂] with s hs h₁ h₂
  rw [ceilAt_of_pos ht] at h₁ h₂ ⊢
  exact ceilAt_eq hs hμ h₁.le h₂
omit [Fact p.Prime] in
theorem measurable_ceilAt {f : ℝ → ℝ} (hf : Measurable f) : Measurable fun μ => ceilAt p (f μ) μ := by
  refine Measurable.ite (hf (measurableSet_singleton 0)) measurable_const (measurable_id.mul ?_)
  exact (measurable_of_countable fun n : ℤ => (p : ℝ) ^ n).comp (((hf.div measurable_id).log.div_const _).ceil)

def gapAt (p : ℕ) (t μ : ℝ) : ℝ := |(p + 1) * t / 2 - ceilAt p t μ|
omit [Fact p.Prime] in
theorem gapAt_nonneg : 0 ≤ gapAt p t μ := abs_nonneg _
omit [Fact p.Prime] in
theorem gapAt_sq : gapAt p t μ ^ 2 = ((p + 1) * t / 2 - ceilAt p t μ) ^ 2 := sq_abs _
theorem gapAt_le_half (ht : 0 ≤ t) (hμ : 0 < μ) : gapAt p t μ ≤ (p - 1) * t / 2 := by
  rcases ht.eq_or_lt with rfl | ht
  · simp [gapAt, ceilAt_zero]
  have hw := ceilAt_window (p := p) ht hμ
  exact abs_le.2 ⟨by linarith [hw.2], by linarith [hw.1]⟩
theorem gapAt_le (ht : 0 ≤ t) (hμ : 0 < μ) : gapAt p t μ ≤ (p + 1) / 2 * t :=
  (gapAt_le_half ht hμ).trans (by linarith)
theorem gapAt_le_orbit (ht : 0 ≤ t) (hμ : 0 < μ) (n : ℤ) : gapAt p t μ ≤ |(p + 1) * t / 2 - μ * (p : ℝ) ^ n| := by
  rcases ht.eq_or_lt with rfl | ht'
  · exact ((gapAt_le le_rfl hμ).trans_eq (mul_zero _)).trans (abs_nonneg _)
  have h := gapAt_le_half (p := p) ht hμ
  rcases lt_or_ge (μ * (p : ℝ) ^ n) t with h₁ | h₁
  · exact h.trans (le_abs.2 (.inl (by linarith)))
  rcases lt_or_ge (μ * (p : ℝ) ^ n) (p * t) with h₂ | h₂
  · rw [gapAt, ceilAt_eq ht' hμ h₁ h₂]
  · exact h.trans (le_abs.2 (.inr (by linarith)))
theorem gapAt_le_add (hs : 0 ≤ s) (ht : 0 ≤ t) (hμ : 0 < μ) :
    gapAt p t μ ≤ gapAt p s μ + (p + 1) / 2 * |t - s| := by
  rcases hs.eq_or_lt with rfl | hs
  · rw [sub_zero, abs_of_nonneg ht]
    linarith [gapAt_le (p := p) ht hμ, gapAt_nonneg (p := p) (t := 0) (μ := μ)]
  refine (gapAt_le_orbit ht hμ ⌈Real.logb p (s / μ)⌉).trans ?_
  rw [← ceilAt_of_pos hs, gapAt, ← abs_of_pos (show (0 : ℝ) < (p + 1) / 2 by positivity), ← abs_mul]
  refine le_of_eq_of_le ?_ (abs_add_le _ _)
  congr 1
  ring
theorem abs_gapAt_sub_le (hs : 0 ≤ s) (ht : 0 ≤ t) (hμ : 0 < μ) :
    |gapAt p t μ - gapAt p s μ| ≤ (p + 1) / 2 * |t - s| := by
  have h₁ := gapAt_le_add (p := p) hs ht hμ
  have h₂ := gapAt_le_add (p := p) ht hs hμ
  rw [abs_sub_comm s t] at h₂
  exact abs_le.2 ⟨by linarith, by linarith⟩
theorem abs_gapAt_sq_sub_le (hs : 0 ≤ s) (ht : 0 ≤ t) (hμ : 0 < μ) :
    |gapAt p t μ ^ 2 - gapAt p s μ ^ 2| ≤ ((p + 1) / 2) ^ 2 * ((t + s) * |t - s|) := by
  have h : gapAt p t μ + gapAt p s μ ≤ (p + 1) / 2 * (t + s) := by
    linarith [gapAt_le (p := p) ht hμ, gapAt_le (p := p) hs hμ]
  rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg gapAt_nonneg gapAt_nonneg)]
  refine (mul_le_mul h (abs_gapAt_sub_le hs ht hμ) (abs_nonneg _) (by positivity)).trans_eq ?_
  ring
omit [Fact p.Prime] in
theorem gapAt_eq_mul (hμ : 0 < μ) : gapAt p t μ = μ * gapAt p (t / μ) 1 := by
  have h : ceilAt p t μ = μ * ceilAt p (t / μ) 1 := by
    simp only [ceilAt, div_eq_zero_iff, hμ.ne', or_false, div_one, one_mul]
    split_ifs <;> simp
  rw [gapAt, gapAt, h, ← abs_of_pos hμ, ← abs_mul, abs_of_pos hμ]
  congr 1
  field_simp
theorem continuousOn_gapAt (ht : 0 ≤ t) : ContinuousOn (gapAt p t) (Ioi 0) := by
  have h : ContinuousOn (fun s => gapAt p s 1) (Ici 0) :=
    (LipschitzOnWith.of_dist_le_mul (K := (p + 1) / 2) fun x hx y hy => by
      simpa [Real.dist_eq] using abs_gapAt_sub_le (p := p) hy hx one_pos).continuousOn
  refine ContinuousOn.congr (continuousOn_id.mul (h.comp (f := fun μ => t / μ) ?_ ?_)) fun μ hμ => gapAt_eq_mul hμ
  · exact continuousOn_const.div continuousOn_id fun μ hμ => ne_of_gt hμ
  · exact fun μ hμ => div_nonneg ht (le_of_lt hμ)

section Integral
variable {m : Measure ℝ} [IsFiniteMeasure m] (h : m (Ico 1 (p : ℝ))ᶜ = 0)
omit [Fact p.Prime] [IsFiniteMeasure m] in
theorem profileDefectIntegral_eq_gap (γ : BoundedBorelProfile (p := p)) : γ.profileDefectIntegral m = ∫ μ, 2 * gapAt p (γ.1 μ) μ ^ 2 ∂m := by
  simp only [profileDefectIntegral, gapAt_sq]
include h
omit [Fact p.Prime] in
theorem integrable_of_bound {f : ℝ → ℝ} (hf : Measurable f) (C : ℝ) (hC : ∀ μ ∈ Ico (1 : ℝ) p, |f μ| ≤ C) :
    Integrable f m :=
  .of_bound hf.aestronglyMeasurable C ((show ∀ᵐ μ ∂m, μ ∈ Ico (1 : ℝ) p from h).mono hC)
theorem integrable_gap_sq (γ : BoundedBorelProfile (p := p)) : Integrable (fun μ => 2 * gapAt p (γ.1 μ) μ ^ 2) m := by
  obtain ⟨C, hC⟩ := γ.2.2
  have hγ : Measurable fun μ => (γ.1 μ : ℝ) := γ.2.1.coe_nnreal_real
  refine (integrable_of_bound h ?_ (((p + 1) / 2 * C) ^ 2) fun μ hμ => ?_).const_mul 2
  · exact (((hγ.const_mul _).div_const 2).sub (measurable_ceilAt hγ)).abs.pow_const 2
  · have hle : (γ.1 μ : ℝ) ≤ C := hC ⟨μ, hμ, rfl⟩
    rw [abs_of_nonneg (sq_nonneg _)]
    refine pow_le_pow_left₀ gapAt_nonneg ((gapAt_le (γ.1 μ).2 (one_pos.trans_le hμ.1)).trans ?_) 2
    exact mul_le_mul_of_nonneg_left hle (by positivity)
end Integral

end AbcFoundations.JetTheory.BandKinks
