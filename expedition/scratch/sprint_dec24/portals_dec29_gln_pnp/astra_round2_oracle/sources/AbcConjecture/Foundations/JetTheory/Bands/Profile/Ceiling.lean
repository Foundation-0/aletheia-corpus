module

public import AbcConjecture.Foundations.JetTheory.Bands.BandSystem
import AbcConjecture.Foundations.Preliminaries.Real.GeometricOrbitInterval

@[expose] public section

open scoped NNReal
noncomputable section
namespace AbcFoundations.JetTheory.BoundedBorelProfile
variable {p : ℕ}

theorem on_measurable_bddAbove (γ : BoundedBorelProfile (p := p)) {A : Set ℝ} (hA : MeasurableSet A) :
    Measurable (A.indicator γ.1) ∧ BddAbove (A.indicator γ.1 '' Set.Ico 1 p) := by
  obtain ⟨C, hC⟩ := γ.2.2
  refine ⟨γ.2.1.indicator hA, C, ?_⟩
  rintro _ ⟨μ, hμ, rfl⟩
  exact (Set.indicator_le_self A γ.1 μ).trans (hC ⟨μ, hμ, rfl⟩)
def on (γ : BoundedBorelProfile (p := p)) {A : Set ℝ} (hA : MeasurableSet A) : BoundedBorelProfile (p := p) := ⟨_, on_measurable_bddAbove γ hA⟩
theorem toNNReal_measurable_bddAbove : Measurable Real.toNNReal ∧ BddAbove (Real.toNNReal '' Set.Ico 1 (p : ℝ)) := by
  refine ⟨measurable_real_toNNReal, p, ?_⟩
  rintro _ ⟨μ, hμ, rfl⟩
  exact Real.toNNReal_le_iff_le_coe.2 hμ.2.le
protected def id : BoundedBorelProfile (p := p) := ⟨_, toNNReal_measurable_bddAbove⟩
def cls (γ : BoundedBorelProfile (p := p)) (n : ℤ) : Set ℝ := {μ | γ.1 μ = μ * (p : ℝ) ^ n}
theorem measurableSet_cls (γ : BoundedBorelProfile (p := p)) (n : ℤ) : MeasurableSet (γ.cls n) :=
  measurableSet_eq_fun γ.2.1.coe_nnreal_real (measurable_id.mul_const _)

variable [Fact p.Prime] {t μ : ℝ}
theorem one_lt_p : (1 : ℝ) < p := Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt
theorem ceilAt_mem (ht : 0 < t) (hμ : 0 < μ) : t ≤ ceilAt p t μ ∧ ceilAt p t μ < p * t := by
  rw [ceilAt, ite_eq_right ht.ne']
  exact ZpowWindow.mem one_lt_p ht hμ
theorem ceilAt_bounds (ht : 0 ≤ t) (hμ : 0 < μ) : t ≤ ceilAt p t μ ∧ ceilAt p t μ ≤ p * t := by
  rcases ht.eq_or_lt with rfl | ht
  · simp [ceilAt]
  · exact ⟨(ceilAt_mem ht hμ).1, (ceilAt_mem ht hμ).2.le⟩
theorem ceilAt_eq (ht : 0 < t) (hμ : 0 < μ) {n : ℤ} (h : t ≤ μ * (p : ℝ) ^ n ∧ μ * (p : ℝ) ^ n < p * t) :
    ceilAt p t μ = μ * (p : ℝ) ^ n := by
  rw [ceilAt, ite_eq_right ht.ne', ZpowWindow.unique one_lt_p hμ (ZpowWindow.mem one_lt_p ht hμ) h]
theorem ceilAt_ceilAt (ht : 0 < t) (hμ : 0 < μ) : ceilAt p (ceilAt p t μ) μ = ceilAt p t μ := by
  have h := ht.trans_le (ceilAt_mem (p := p) ht hμ).1
  rw [ceilAt, ite_eq_right ht.ne'] at h
  nth_rw 2 3 [ceilAt]
  rw [ite_eq_right ht.ne']
  exact ceilAt_eq h hμ ⟨le_rfl, lt_mul_of_one_lt_left h one_lt_p⟩
theorem ceilAt_of_lt {t' : ℝ} (ht : 0 < t) (hμ : 0 < μ) (h : t < t') (h' : t' < p * t) :
    ceilAt p t' μ = ceilAt p t μ ∨ ceilAt p t' μ = p * ceilAt p t μ := by
  have hp := one_lt_p (p := p)
  obtain ⟨h₁, h₂⟩ := ceilAt_mem (p := p) ht hμ
  obtain ⟨n, hn⟩ : ∃ n : ℤ, ceilAt p t μ = μ * (p : ℝ) ^ n := ⟨_, ite_eq_right ht.ne'⟩
  rw [hn] at h₁ h₂ ⊢
  rcases le_or_gt t' (μ * (p : ℝ) ^ n) with h₃ | h₃
  · exact .inl (ceilAt_eq (ht.trans h) hμ ⟨h₃, by nlinarith⟩)
  · have e : p * (μ * (p : ℝ) ^ n) = μ * (p : ℝ) ^ (n + 1) := by rw [zpow_add_one₀ (by linarith)]; ring
    exact .inr ((ceilAt_eq (ht.trans h) hμ (by rw [← e]; constructor <;> nlinarith)).trans e.symm)

variable (γ : BoundedBorelProfile (p := p)) (hμ : μ ∈ Set.Ico (1 : ℝ) p)
include hμ
theorem coe_ceil : (γ.ceil.1 μ : ℝ) = ceilAt p (γ.1 μ) μ :=
  Real.coe_toNNReal _ ((γ.1 μ).2.trans (ceilAt_bounds (γ.1 μ).2 (one_pos.trans_le hμ.1)).1)
theorem le_ceil : γ.1 μ ≤ γ.ceil.1 μ := by
  rw [← NNReal.coe_le_coe, γ.coe_ceil hμ]
  exact (ceilAt_bounds (γ.1 μ).2 (one_pos.trans_le hμ.1)).1
theorem ceil_le : γ.ceil.1 μ ≤ p * γ.1 μ := by
  rw [← NNReal.coe_le_coe, γ.coe_ceil hμ]
  exact (ceilAt_bounds (γ.1 μ).2 (one_pos.trans_le hμ.1)).2
theorem ceil_zpow : γ.ceil.1 μ = 0 ∨ ∃ n : ℤ, γ.ceil.1 μ = μ * (p : ℝ) ^ n := by
  rw [← NNReal.coe_eq_zero, γ.coe_ceil hμ, ceilAt]
  split_ifs
  exacts [.inl rfl, .inr ⟨_, rfl⟩]
theorem coe_defectPos : (γ.omP.1 μ : ℝ) = max (ceilAt p (γ.1 μ) μ - (p + 1) * γ.1 μ / 2) 0 := by
  rw [← γ.coe_ceil hμ]
  refine NNReal.coe_sub_def.trans ?_
  change max (_ - ((((p : ℝ≥0) + 1) / 2 * γ.1 μ : ℝ≥0) : ℝ)) 0 = _
  push_cast
  rw [div_mul_eq_mul_div]
theorem coe_defectNeg : (γ.omM.1 μ : ℝ) = max ((p + 1) * γ.1 μ / 2 - ceilAt p (γ.1 μ) μ) 0 := by
  rw [← γ.coe_ceil hμ]
  refine NNReal.coe_sub_def.trans ?_
  change max (((((p : ℝ≥0) + 1) / 2 * γ.1 μ : ℝ≥0) : ℝ) - _) 0 = _
  push_cast
  rw [div_mul_eq_mul_div]
theorem defectNeg_sub_defectPos : (γ.omM.1 μ - γ.omP.1 μ : ℝ) = (p + 1) * γ.1 μ / 2 - ceilAt p (γ.1 μ) μ := by
  rw [γ.coe_defectNeg hμ, γ.coe_defectPos hμ, ← neg_sub ((p + 1) * (γ.1 μ : ℝ) / 2), max_zero_sub_max_neg_zero_eq_self]
omit hμ in
theorem defectNeg_mul_defectPos (μ : ℝ) : γ.omM.1 μ * γ.omP.1 μ = 0 := by
  rcases le_total ((γ.smul ((p + 1) / 2)).1 μ) (γ.ceil.1 μ) with h | h
  · exact mul_eq_zero_of_left (tsub_eq_zero_of_le h) _
  · exact mul_eq_zero_of_right _ (tsub_eq_zero_of_le h)
theorem defectPos_add_defectNeg_sq : (γ.omP.1 μ + γ.omM.1 μ : ℝ) ^ 2 = ((p + 1) * γ.1 μ / 2 - ceilAt p (γ.1 μ) μ) ^ 2 := by
  have h : (γ.omM.1 μ * γ.omP.1 μ : ℝ) = 0 := by exact_mod_cast γ.defectNeg_mul_defectPos μ
  rw [← γ.defectNeg_sub_defectPos hμ]
  linarith
theorem parts : ((p : ℝ≥0) + 1) * γ.1 μ + 2 * γ.omP.1 μ = 2 * γ.ceil.1 μ + 2 * γ.omM.1 μ := by
  have h := γ.defectNeg_sub_defectPos hμ
  rw [← γ.coe_ceil hμ] at h
  apply NNReal.coe_injective
  push_cast
  linarith
omit hμ in
theorem two_mul_defectPos_le (μ : ℝ) : 2 * γ.omP.1 μ ≤ ((p : ℝ≥0) + 2) * γ.ceil.1 μ :=
  mul_le_mul' le_add_self tsub_le_self
theorem two_mul_defectNeg_le : 2 * γ.omM.1 μ ≤ ((p : ℝ≥0) + 2) * γ.ceil.1 μ :=
  calc 2 * γ.omM.1 μ ≤ 2 * (((p : ℝ≥0) + 1) / 2 * γ.1 μ) := mul_le_mul' le_rfl tsub_le_self
    _ = ((p : ℝ≥0) + 1) * γ.1 μ := by field_simp
    _ ≤ _ := mul_le_mul' (by gcongr; exact one_le_two) (γ.le_ceil hμ)

end AbcFoundations.JetTheory.BoundedBorelProfile
