module

public import AbcConjecture.Foundations.JetTheory.BandUniqueness
import AbcConjecture.Foundations.JetTheory.ProfileCurves.Main

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
set_option linter.unusedSectionVars false
noncomputable section
namespace AbcFoundations.JetTheory
open HCone Hadamard

def lo (η l : ℝ) : ℝ := l * (1 - η / 4)
def hi (η l : ℝ) : ℝ := l * (1 + η / 2)
def wd (η : ℝ) : ℝ := Real.log ((1 + η / 2) / (1 - η / 4))
def win (η l : ℝ) : Set ℝ := Set.Ioo (lo η l) (hi η l)
def theta (η l : ℝ) : ℝ≥0 := (l * (2 - η / 2)).toNNReal
def WindowUpperEndNNReal (η l : ℝ) : ℝ≥0 := (hi η l).toNNReal
def psi (η l : ℝ) (μ : ℝ) : ℝ≥0 := (min (hi η l - μ) (2 * μ - 2 * lo η l)).toNNReal
def windowIndicator (η l : ℝ) : ℝ → ℝ≥0 := (win η l).indicator 1
structure Par (p : ℕ) (η l : ℝ) : Prop where
  p7 : 7 ≤ p
  η0 : 0 < η
  η4 : η < 1 / 4
  l2 : 2 ≤ l
  lp : 2 * l ≤ p

variable {p : ℕ} [Fact p.Prime]
private theorem Par.lo_ge {η l : ℝ} (h : Par p η l) : 15 / 16 * l ≤ lo η l := by
  rw [lo]; nlinarith [h.η4, h.l2]
private theorem Par.lo_lt_hi {η l : ℝ} (h : Par p η l) : lo η l < hi η l := by
  rw [lo, hi]; nlinarith [h.η0, h.l2]
private theorem Par.hi_le {η l : ℝ} (h : Par p η l) : hi η l ≤ 9 / 8 * l := by
  rw [hi]; nlinarith [h.η4, h.l2]
theorem Par.window_subset_Ico {η l : ℝ} (h : Par p η l) : win η l ⊆ Set.Ico 1 (p : ℝ) := fun _ hμ =>
  ⟨by linarith [hμ.1, h.lo_ge, h.l2], by linarith [hμ.2, h.hi_le, h.l2, h.lp]⟩
theorem isBoundedBorelProfile_windowIndicator (η l : ℝ) : IsBoundedBorelProfile p (windowIndicator η l) := (IsBoundedBorelProfile.const 1).indicator measurableSet_Ioo
theorem isBoundedBorelProfile_psi (η l : ℝ) : IsBoundedBorelProfile p (psi η l) := by
  refine ⟨by unfold psi; fun_prop, (hi η l).toNNReal, ?_⟩
  rintro _ ⟨μ, hμ, rfl⟩
  exact Real.toNNReal_mono ((min_le_left _ _).trans (by linarith [hμ.1]))
private theorem Par.setIntegral_window_eq {η l : ℝ} (h : Par p η l) (f : ℝ → ℝ) :
    ∫ μ in win η l, f μ ∂logMeasure₂ p = ∫ μ in lo η l..hi η l, μ⁻¹ * f μ := by
  have meas : MeasurableSet (win η l) := measurableSet_Ioo
  rw [logMeasure₂, setIntegral_withDensity_eq_setIntegral_toReal_smul (by fun_prop) (by simp) _ meas,
    Measure.restrict_restrict meas, Set.inter_eq_left.2 h.window_subset_Ico, intervalIntegral.integral_of_le h.lo_lt_hi.le,
    integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun meas fun μ hμ => ?_
  rw [ENNReal.toReal_ofReal (inv_nonneg.2 (zero_le_one.trans (h.window_subset_Ico hμ).1)), smul_eq_mul]
private theorem Par.integral_pow_mul_windowIndicator {η l : ℝ} (h : Par p η l) (n : ℕ) :
    ∫ μ, μ ^ (n + 1) * (windowIndicator η l μ : ℝ) ∂logMeasure₂ p = (hi η l ^ (n + 1) - lo η l ^ (n + 1)) / (n + 1) := by
  have ind : (fun μ => μ ^ (n + 1) * (windowIndicator η l μ : ℝ)) = (win η l).indicator fun μ => μ ^ (n + 1) := by
    funext μ
    by_cases hμ : μ ∈ win η l <;> simp [windowIndicator, hμ]
  rw [ind, integral_indicator (s := win η l) measurableSet_Ioo, h.setIntegral_window_eq, ← integral_pow]
  refine intervalIntegral.integral_congr fun μ hμ => ?_
  rw [Set.uIcc_of_le h.lo_lt_hi.le] at hμ
  have : μ ≠ 0 := by linarith [hμ.1, h.lo_ge, h.l2]
  rw [pow_succ', inv_mul_cancel_left₀ this]
theorem Par.integral_windowIndicator_moments {η l : ℝ} (h : Par p η l) : ∫ μ, (windowIndicator η l μ : ℝ) ∂logMeasure₂ p = wd η ∧
    ∫ μ, μ * (windowIndicator η l μ : ℝ) ∂logMeasure₂ p = hi η l - lo η l ∧
    ∫ μ, μ ^ 2 * (windowIndicator η l μ : ℝ) ∂logMeasure₂ p = (hi η l ^ 2 - lo η l ^ 2) / 2 := by
  refine ⟨?_, by simpa using h.integral_pow_mul_windowIndicator 0, by simpa [one_add_one_eq_two] using h.integral_pow_mul_windowIndicator 1⟩
  have ind : (fun μ => (windowIndicator η l μ : ℝ)) = (win η l).indicator fun _ => 1 := by
    funext μ
    by_cases hμ : μ ∈ win η l <;> simp [windowIndicator, hμ]
  have pos : 0 < lo η l := by linarith [h.lo_ge, h.l2]
  rw [ind, integral_indicator (s := win η l) measurableSet_Ioo, h.setIntegral_window_eq]
  simp only [mul_one]
  rw [integral_inv_of_pos pos (pos.trans h.lo_lt_hi), hi, lo, mul_div_mul_left _ _ (by linarith [h.l2]), wd]
theorem Par.psi_le {η l : ℝ} (h : Par p η l) (μ : ℝ) :
    (psi η l μ : ℝ) ≤ η * l / 2 ∧ (0 < psi η l μ ↔ μ ∈ win η l) := by
  constructor
  · have h₁ := min_le_left (hi η l - μ) (2 * μ - 2 * lo η l)
    have h₂ := min_le_right (hi η l - μ) (2 * μ - 2 * lo η l)
    rw [psi, Real.coe_toNNReal']
    refine max_le ?_ (by nlinarith [h.η0, h.l2])
    simp only [hi, lo] at h₁ h₂ ⊢
    linarith
  · rw [psi, Real.toNNReal_pos, lt_min_iff]
    exact ⟨fun e => ⟨by linarith [e.2], by linarith [e.1]⟩, fun e => ⟨by linarith [e.2], by linarith [e.1]⟩⟩
theorem Par.wd_le {η l : ℝ} (h : Par p η l) : η / 2 ≤ wd η ∧ wd η ≤ η ∧ Real.exp (wd η) ≤ 1 + η := by
  have h₀ := h.η0
  have h₁ : 0 < 1 - η / 4 := by linarith [h.η4]
  have pos : 0 < (1 + η / 2) / (1 - η / 4) := by positivity
  have le : (1 + η / 2) / (1 - η / 4) ≤ 1 + η := by rw [div_le_iff₀ h₁]; nlinarith [h.η4]
  refine ⟨le_trans ?_ (Real.one_sub_inv_le_log_of_pos pos), (Real.log_le_sub_one_of_pos pos).trans (by linarith),
    by rwa [wd, Real.exp_log pos]⟩
  rw [inv_div, le_sub_comm, div_le_iff₀ (by positivity)]
  nlinarith [h.η4]
private theorem sq_max_le {l x : ℝ} (hl : 0 < l) : (max (l - x) 0) ^ 2 ≤ l ^ 2 * Real.exp (-2 * x / l) := by
  have h₁ : l - x ≤ l * Real.exp (-x / l) := by
    have := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-x / l)) hl.le
    rwa [mul_add, mul_div_cancel₀ _ hl.ne', mul_one, neg_add_eq_sub] at this
  rw [show -2 * x / l = (2 : ℕ) * (-x / l) by push_cast; ring, Real.exp_nat_mul, ← mul_pow]
  exact pow_le_pow_left₀ (le_max_right _ _) (max_le h₁ (by positivity)) 2
theorem Par.int_psi {η l : ℝ} (h : Par p η l) {ρ : ℝ} (hρ : 1 ≤ ρ) :
    ∫ μ in win η l, (max (l - ρ * psi η l μ) 0) ^ 2 ∂logMeasure₂ p ≤ l ^ 2 / ρ := by
  have hl : 0 < l := by linarith [h.l2]
  have hlo : 0 < lo η l := by linarith [h.lo_ge]
  have hρ' : 0 < ρ := zero_lt_one.trans_le hρ
  let E₁ : ℝ → ℝ := fun μ => Real.exp (-2 * (ρ * (hi η l - μ)) / l)
  let E₂ : ℝ → ℝ := fun μ => Real.exp (-2 * (ρ * (2 * μ - 2 * lo η l)) / l)
  have deriv : ∀ μ, HasDerivAt (fun μ => l / (2 * ρ) * E₁ μ - l / (4 * ρ) * E₂ μ) (E₁ μ + E₂ μ) μ := fun μ => by
    have d₁ := (((((hasDerivAt_id μ).const_sub (hi η l)).const_mul ρ).const_mul (-2)).div_const l).exp
    have d₂ := ((((((hasDerivAt_id μ).const_mul 2).sub_const (2 * lo η l)).const_mul ρ).const_mul (-2)).div_const
      l).exp
    refine ((d₁.const_mul (l / (2 * ρ))).sub (d₂.const_mul (l / (4 * ρ)))).congr_deriv ?_
    simp only [E₁, E₂, id]
    field_simp
    ring
  have cont : Continuous fun μ => E₁ μ + E₂ μ := by fun_prop
  have bound : ∀ μ ∈ Set.Icc (lo η l) (hi η l),
      μ⁻¹ * (max (l - ρ * psi η l μ) 0) ^ 2 ≤ (lo η l)⁻¹ * l ^ 2 * (E₁ μ + E₂ μ) := fun μ hμ => by
    rw [mul_assoc]
    refine mul_le_mul (inv_anti₀ hlo hμ.1) ((sq_max_le hl).trans ?_) (sq_nonneg _) (by positivity)
    rw [psi, Real.coe_toNNReal _ (le_min (by linarith [hμ.2]) (by linarith [hμ.1]))]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg l)
    rcases min_choice (hi η l - μ) (2 * μ - 2 * lo η l) with e | e <;> rw [e]
    exacts [le_add_of_nonneg_right (Real.exp_pos _).le, le_add_of_nonneg_left (Real.exp_pos _).le]
  have int : IntervalIntegrable (fun μ => μ⁻¹ * (max (l - ρ * psi η l μ) 0) ^ 2) volume (lo η l) (hi η l) := by
    refine (ContinuousOn.mul (continuousOn_inv₀.mono fun μ hμ => ?_) (by unfold psi; fun_prop)).intervalIntegrable
    rw [Set.uIcc_of_le h.lo_lt_hi.le] at hμ
    exact (hlo.trans_le hμ.1).ne'
  rw [h.setIntegral_window_eq]
  refine (intervalIntegral.integral_mono_on h.lo_lt_hi.le int
    ((cont.const_mul _).intervalIntegrable _ _) bound).trans ?_
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun μ _ => deriv μ)
    (cont.intervalIntegrable _ _)]
  have e₁ : E₁ (hi η l) = 1 := by simp [E₁]
  have e₂ : E₂ (lo η l) = 1 := by simp [E₂]
  have p₁ : 0 ≤ l / (2 * ρ) * E₁ (lo η l) := by positivity
  have p₂ : 0 ≤ l / (4 * ρ) * E₂ (hi η l) := by positivity
  calc _ ≤ (lo η l)⁻¹ * l ^ 2 * (l / (2 * ρ) + l / (4 * ρ)) := by
        rw [e₁, e₂]; exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = l ^ 2 / ρ * (3 / 4 * l / lo η l) := by field_simp; ring
    _ ≤ l ^ 2 / ρ := mul_le_of_le_one_right (by positivity) ((div_le_one hlo).2 (by linarith [h.lo_ge]))

namespace Bands
variable {M : FiniteLengthSystem.{0} (Kb p)} (B : Bands p M) {d d' : Vec p} (hd : LinearIndependent (ZMod p) ![d, d'])
  {γ : ℝ → ℝ≥0} (hγ : IsBoundedBorelProfile p γ)
include hd hγ
theorem curve_formula (N : Finset (OnePoint (ZMod p))) (y : OnePoint (ZMod p) → M.F) (hy : ∀ v ∈ N, B.KeptAll (y v)) (s) :
    hR p N (fun v => B.F γ (planeLine₂ p d d' v) ⊞₂ y v) s = hR p N (fun v => B.F γ (planeLine₂ p d d' v)) s ⊞₂ hR p N y s ∧
    ip (hR p N (fun v => B.F γ (planeLine₂ p d d' v)) s) (hR p N y s) = 0 := by
  obtain ⟨B', -, kept, e⟩ := ProfileCurves.exists_plane B hd
  have hy' := fun v hv => kept _ (hy v hv)
  simp only [e γ hγ]
  rw [ProfileCurves.rationalNodeFiber_lin_eq_chi B' N s hγ, coneInner_comm]
  exact ⟨ProfileCurves.formula B' N s hy' hγ, (ProfileCurves.fits N s hγ).inner_field_eq_zero_of_keptAll B' (B'.fibCone_keptAll.fib N y s hy')⟩
theorem curve_formula_add {γ' : ℝ → ℝ≥0} (hγ' : IsBoundedBorelProfile p γ') (h0 : ∀ μ, γ μ * γ' μ = 0) (N : Finset (OnePoint (ZMod p))) (s) :
    hR p N (fun v => B.F (γ + γ') (planeLine₂ p d d' v)) s =
      hR p N (fun v => B.F γ (planeLine₂ p d d' v)) s ⊞₂ hR p N (fun v => B.F γ' (planeLine₂ p d d' v)) s := by
  obtain ⟨B', -, -, e⟩ := ProfileCurves.exists_plane B hd
  simp only [e γ hγ, e γ' hγ', e _ (hγ.add hγ')]
  rw [ProfileCurves.rationalNodeFiber_lin_eq_chi B' N s hγ, ProfileCurves.rationalNodeFiber_lin_eq_chi B' N s hγ', ProfileCurves.rationalNodeFiber_lin_eq_chi B' N s (hγ.add hγ'), ProfileCurves.chi_add B' N s hγ hγ' h0]
theorem curve_small_weight (N : Finset (OnePoint (ZMod p)))
    (h : ∀ μ ∈ Set.Ico (1 : ℝ) p, γ μ = 0 ∨ 2 * μ ≤ N.card * (γ μ : ℝ) ∧ (γ μ : ℝ) ≤ μ) {s t} (hst : s ≠ t) :
    hR p N (fun v => B.F γ (planeLine₂ p d d' v)) s =
      B.F (fun μ => N.card * γ μ - μ.toNNReal) (planeLine₂ p d d' s) ⊞₂
        B.F ({μ | γ μ ≠ 0}.indicator Real.toNNReal) (planeLine₂ p d d' t) := by
  obtain ⟨B', -, -, e⟩ := ProfileCurves.exists_plane B hd
  have fits := ProfileCurves.fits N s hγ
  have r := fun μ (hμ : μ ∈ Set.Ico (1 : ℝ) p) => ProfileCurves.hom_of_small_weight N s hμ.1 (h μ hμ)
  have h₁ : IsBoundedBorelProfile p fun μ => N.card * γ μ - μ.toNNReal := (hγ.smul N.card).sub measurable_real_toNNReal
  have h₂ : IsBoundedBorelProfile p ({μ | γ μ ≠ 0}.indicator Real.toNNReal) :=
    IsBoundedBorelProfile.id.indicator (hγ.1 (measurableSet_singleton 0).compl)
  simp only [e γ hγ]
  rw [e _ h₁, e _ h₂, ProfileCurves.rationalNodeFiber_lin_eq_chi B' N s hγ, ProfileCurves.chi, fits.field_two B' hst fun u hu _ μ hμ => (r μ hμ).2.1 u hu]
  congr 1
  · exact ProfileCurves.F_congr B' (fits.base.add (fits.gap s)) h₁ (vecAt_ne_zero s) fun μ hμ => (r μ hμ).2.2
  · exact ProfileCurves.F_congr B' (fits.base.add (fits.gap t)) h₂ (vecAt_ne_zero t) fun μ hμ => by
      rw [Pi.add_apply, (r μ hμ).1, (r μ hμ).2.1 t hst.symm, add_zero]
end Bands
theorem curve_formula_nrm (N : Finset (OnePoint (ZMod p))) : ∃ Q : ℝ → ℝ≥0 → ℝ, (∀ μ, Q μ 0 = 0) ∧
    (∀ γ, IsBoundedBorelProfile p γ → ∀ m : Measure ℝ, IsFiniteMeasure m → m (Set.Ico 1 (p : ℝ))ᶜ = 0 →
      Integrable (fun μ => Q μ (γ μ)) m) ∧
    ∀ (M : FiniteLengthSystem.{0} (Kb p)) (B : Bands p M) (d d' : Vec p), LinearIndependent (ZMod p) ![d, d'] →
      ∀ γ, IsBoundedBorelProfile p γ → ∀ s, nrm (hR p N (fun v => B.F γ (planeLine₂ p d d' v)) s) ^ 2 = ∫ μ, Q μ (γ μ) ∂B.m := by
  refine ⟨fun μ τ => ProfileCurves.density (ProfileCurves.hom (ProfileCurves.base N) (fun _ => τ) μ)
    fun t => ProfileCurves.hom (ProfileCurves.gap N OnePoint.infty t) (fun _ => τ) μ, fun μ => ?_,
    fun γ hγ m _ hm => (ProfileCurves.fits N _ hγ).integrable_density hm, fun M B d d' hd γ hγ s => ?_⟩
  · simp [ProfileCurves.density, (ProfileCurves.lipschitzVanishingAtZero_base N).hom_zero, (ProfileCurves.lipschitzVanishingAtZero_gap N _ _).hom_zero]
  · obtain ⟨B', hm, -, e⟩ := ProfileCurves.exists_plane B hd
    simp only [e γ hγ]
    rw [ProfileCurves.norm_strongFiber_eq N s OnePoint.infty, ProfileCurves.rationalNodeFiber_lin_eq_chi B' N _ hγ, ProfileCurves.chi, (ProfileCurves.fits N _ hγ).nrm_field_sq, hm]
    rfl
private theorem Par.weights {η l : ℝ} (h : Par p η l) {μ : ℝ} (hμ : μ ∈ Set.Ico (1 : ℝ) p) {x g₆ g₂ : ℝ≥0}
    (hx : x = ProfileCurves.hom (ProfileCurves.base (NodesZeroTwoThree p)) (fun _ => l.toNNReal) μ)
    (h₆ : g₆ = ProfileCurves.hom (ProfileCurves.gap (NodesZeroTwoThree p) (6 : ZMod p) (6 : ZMod p)) (fun _ => l.toNNReal) μ)
    (h₂ : g₂ = ProfileCurves.hom (ProfileCurves.gap (NodesZeroTwoThree p) (6 : ZMod p) (2 : ZMod p)) (fun _ => l.toNNReal) μ) :
    x + g₂ ≤ theta η l ∧ x + g₆ - theta η l = psi η l μ ∧ (x + g₆ + (x + g₂) : ℝ) = 3 * l := by
  have hl : 0 < l := by linarith [h.l2]
  have pos : 0 < μ := zero_lt_one.trans_le hμ.1
  set ω : ℝ≥0 := l.toNNReal / μ.toNNReal
  have hω : μ * ω = l := by rw [ProfileCurves.coe_weight pos.le, Real.coe_toNNReal l hl.le]; field_simp
  have hθ : (theta η l : ℝ) = 3 * l - hi η l := by
    rw [theta, Real.coe_toNNReal _ (by nlinarith [h.η4]), hi]; ring
  have hθ' : (theta η l : ℝ) = 2 * lo η l := by rw [hθ, hi, lo]; ring
  have ex : (x : ℝ) = (3 * l - μ * deltaStar (NodesZeroTwoThree p) ω) / 2 := by
    rw [hx, ProfileCurves.coe_hom pos.le, ProfileCurves.coe_base, ProfileCurves.card_nodesZeroTwoThree h.p7]
    change μ * (((3 : ℕ) * ω - deltaStar (NodesZeroTwoThree p) ω) / 2) = _
    push_cast
    linarith
  have eg : (g₆ + g₂ : ℝ) = μ * deltaStar (NodesZeroTwoThree p) ω := by
    rw [h₆, h₂, ProfileCurves.coe_hom pos.le, ProfileCurves.coe_hom pos.le, ← mul_add, ← NNReal.coe_add, (ProfileCurves.gap_six h.p7 ω).1]
  have hlo := h.lo_ge
  have hhi := h.hi_le
  have nn : 0 ≤ μ * deltaStar (NodesZeroTwoThree p) ω := by positivity
  rw [← NNReal.coe_le_coe, ← NNReal.coe_inj, psi, Real.coe_toNNReal', NNReal.coe_sub_def, NNReal.coe_add,
    NNReal.coe_add]
  refine and_assoc.1 ⟨?_, by linarith⟩
  by_cases win : 2 < 3 * (ω : ℝ) ∧ 3 * (ω : ℝ) < 4
  · have w := ProfileCurves.window h.p7 win.1 win.2 (6 : ZMod p)
    have e₂ : (g₂ : ℝ) = 0 := by
      simp [h₂, ProfileCurves.hom, ω, (ProfileCurves.gap_of_phi _ _ _ fun _ => w.2).2 _ (ProfileCurves.six_ne_two h.p7).symm]
    have gp : μ * deltaStar (NodesZeroTwoThree p) ω = min (3 * l - 2 * μ) (4 * μ - 3 * l) := by
      rw [w.1, mul_min_of_nonneg _ _ pos.le, ← hω]
      congr 1 <;> ring
    refine ⟨by linarith, congrArg (max · 0) ?_⟩
    rcases le_total (3 * l - 2 * μ) (4 * μ - 3 * l) with c | c
    · rw [min_eq_left c] at gp
      rw [min_eq_left (by linarith)]
      linarith
    · rw [min_eq_right c] at gp
      rw [min_eq_right (by linarith)]
      linarith
  · have w := ProfileCurves.off_window h.p7 (ω := ω) (by nlinarith [hμ.2, h.l2, ω.coe_nonneg])
      (by nlinarith [hμ.1, h.lp, ω.coe_nonneg]) win
    have gp : 5 * (μ * deltaStar (NodesZeroTwoThree p) ω) ≤ 3 * l := by nlinarith
    refine ⟨by linarith [g₆.coe_nonneg], ?_⟩
    rw [max_eq_right (by linarith [g₂.coe_nonneg]), max_eq_right]
    rcases not_and_or.1 win with c | c
    · exact (min_le_left _ _).trans (by nlinarith [not_lt.1 c])
    · exact (min_le_right _ _).trans (by nlinarith [not_lt.1 c])
theorem curve_six_profiles {η l : ℝ} (h : Par p η l) : ∃ γp γm : ℝ → ℝ≥0, IsBoundedBorelProfile p γp ∧ IsBoundedBorelProfile p γm ∧
    (∀ μ ∈ Set.Ico (1 : ℝ) p, γm μ ≤ theta η l ∧ γp μ - theta η l = psi η l μ ∧ (γp μ + γm μ : ℝ) = 3 * l) ∧
    ∀ (M : FiniteLengthSystem.{0} (Kb p)) (B : Bands p M) (d d' : Vec p), LinearIndependent (ZMod p) ![d, d'] →
      ∀ S : Set ℝ, MeasurableSet S →
        hR p (NodesZeroTwoThree p) (fun v => B.F (S.indicator fun _ => l.toNNReal) (planeLine₂ p d d' v)) (6 : ZMod p) =
          B.F (S.indicator γp) (planeLine₂ p d d' (6 : ZMod p)) ⊞₂ B.F (S.indicator γm) (planeLine₂ p d d' (2 : ZMod p)) := by
  have hc : IsBoundedBorelProfile p fun _ => l.toNNReal := .const _
  have fits := ProfileCurves.fits (NodesZeroTwoThree p) (6 : ZMod p) hc
  have hp := fits.base.add (fits.gap (6 : ZMod p))
  have hm := fits.base.add (fits.gap (2 : ZMod p))
  refine ⟨_, _, hp, hm, fun μ hμ => h.weights hμ rfl rfl rfl, fun M B d d' hd S hS => ?_⟩
  obtain ⟨B', -, -, e⟩ := ProfileCurves.exists_plane B hd
  simp only [e _ (hc.indicator hS)]
  rw [e _ (hp.indicator hS), e _ (hm.indicator hS), ProfileCurves.rationalNodeFiber_lin_eq_chi B' _ _ (hc.indicator hS), ProfileCurves.chi,
    (ProfileCurves.fits _ _ (hc.indicator hS)).field_two B' (ProfileCurves.six_ne_two h.p7)
      fun u h₆ h₂ μ _ => by simp [ProfileCurves.hom, (ProfileCurves.gap_six h.p7 _).2 u h₆ h₂]]
  simp only [(ProfileCurves.lipschitzVanishingAtZero_base _).hom_indicator, (ProfileCurves.lipschitzVanishingAtZero_gap _ _ _).hom_indicator, ← Set.indicator_add']

end AbcFoundations.JetTheory
