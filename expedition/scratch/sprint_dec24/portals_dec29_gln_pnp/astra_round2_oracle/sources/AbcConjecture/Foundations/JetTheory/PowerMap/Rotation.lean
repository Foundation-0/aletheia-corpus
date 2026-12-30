module

public import AbcConjecture.Foundations.JetTheory.BandUniqueness

@[expose] public section

open MeasureTheory
open scoped NNReal
noncomputable section
namespace AbcFoundations.JetTheory

def rot (p : ℕ) (c μ : ℝ) : ℝ := c * μ / (p : ℝ) ^ ⌊Real.logb p (c * μ)⌋

namespace PowerMap
variable {p : ℕ} [hp : Fact p.Prime] {c μ : ℝ}

theorem one_lt_p : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt

omit hp in
theorem measurable_rot (c : ℝ) : Measurable (rot p c) := by
  have h : Measurable fun n : ℤ => (p : ℝ) ^ n := measurable_from_top
  have h' : Measurable fun μ : ℝ => ⌊Real.logb p (c * μ)⌋ := by unfold Real.logb; fun_prop
  exact (measurable_const_mul c).div (h.comp h')

theorem log_rot (h : 0 < c * μ) :
    Real.log (rot p c μ) = Real.log (c * μ) - ⌊Real.logb p (c * μ)⌋ * Real.log p := by
  have := one_lt_p (p := p)
  rw [rot, Real.log_div h.ne' (by positivity), Real.log_zpow]

theorem rot_mem (h : 0 < c * μ) : rot p c μ ∈ Set.Ico (1 : ℝ) p := by
  have h1 := one_lt_p (p := p)
  have h0 : (0 : ℝ) < p := by positivity
  have lo : (p : ℝ) ^ ⌊Real.logb p (c * μ)⌋ ≤ c * μ := by
    rw [← Real.rpow_intCast, ← Real.le_logb_iff_rpow_le h1 h]
    exact Int.floor_le _
  have hi : c * μ < (p : ℝ) ^ (⌊Real.logb p (c * μ)⌋ + 1) := by
    rw [← Real.rpow_intCast, ← Real.logb_lt_iff_lt_rpow h1 h, Int.cast_add, Int.cast_one]
    exact Int.lt_floor_add_one _
  rw [zpow_add_one₀ h0.ne', mul_comm _ (p : ℝ)] at hi
  exact ⟨(one_le_div (by positivity)).2 lo, (div_lt_iff₀ (by positivity)).2 hi⟩

theorem rot_mem_of_mem (hc : 0 < c) (h : μ ∈ Set.Ico (1 : ℝ) p) : rot p c μ ∈ Set.Ico (1 : ℝ) p :=
  rot_mem (mul_pos hc (one_pos.trans_le h.1))

theorem isProfile₂_rot {γ : ℝ → ℝ≥0} (h : IsBoundedBorelProfile p γ) (hc : 0 < c) : IsBoundedBorelProfile p (γ ∘ rot p c) :=
  ⟨h.1.comp (measurable_rot c), h.2.mono (by
    rintro _ ⟨μ, hμ, rfl⟩
    exact ⟨_, rot_mem_of_mem hc hμ, rfl⟩)⟩

theorem map_rot_compl {m : Measure ℝ} (h : m (Set.Ico 1 (p : ℝ))ᶜ = 0) (hc : 0 < c) :
    m.map (rot p c) (Set.Ico 1 (p : ℝ))ᶜ = 0 := by
  rw [Measure.map_apply (measurable_rot c) measurableSet_Ico.compl]
  exact measure_mono_null (fun μ hμ h' => hμ (rot_mem_of_mem hc h')) h

theorem integrable_mul {m : Measure ℝ} [IsFiniteMeasure m] (h : m (Set.Ico 1 (p : ℝ))ᶜ = 0) {γ γ' : ℝ → ℝ≥0}
    (hγ : IsBoundedBorelProfile p γ) (hγ' : IsBoundedBorelProfile p γ') : Integrable (fun μ => (γ μ * γ' μ : ℝ)) m := by
  obtain ⟨meas, C, hC⟩ := hγ.mul hγ'
  refine Integrable.of_bound (C := C) (measurable_coe_nnreal_real.comp meas).aestronglyMeasurable ?_
  filter_upwards [h] with μ hμ
  rw [Real.norm_of_nonneg (by positivity)]
  exact_mod_cast hC ⟨μ, hμ, rfl⟩

end PowerMap
end AbcFoundations.JetTheory
