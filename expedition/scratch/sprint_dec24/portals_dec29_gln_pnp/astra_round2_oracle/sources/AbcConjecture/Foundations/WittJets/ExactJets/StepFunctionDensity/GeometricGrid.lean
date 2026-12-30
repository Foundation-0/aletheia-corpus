module
public import AbcConjecture.Foundations.JetTheory.WindowJets.FlatCone
public import AbcConjecture.Foundations.Heights.LiftSum.Tiling
import AbcConjecture.Foundations.JetTheory.PowerMap.HaarMeasure

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.WittJets.Tiles
open JetTheory hiding ratio
open Heights.LiftSum

variable {p : ℕ} {U : Set ℝ} {η l μ : ℝ} {g : ℝ → ℝ≥0}

instance finite_logM : IsFiniteMeasure (logMeasure₂ p) := by
  refine isFiniteMeasure_withDensity (ne_top_of_le_ne_top (b := ∫⁻ _ in Set.Ico (1 : ℝ) p, 1) (by simp) ?_)
  refine setLIntegral_mono' measurableSet_Ico fun μ hμ => ?_
  exact ENNReal.ofReal_le_one.2 (inv_le_one_of_one_le₀ hμ.1)
theorem logMeasure_compl_Ico : logMeasure₂ p (Set.Ico 1 (p : ℝ))ᶜ = 0 := PowerMap.logMeasure_compl
theorem ae_notMem {s : Set ℝ} (hs : s.Countable) : ∀ᵐ μ ∂logMeasure₂ p, μ ∉ s :=
  (withDensity_absolutelyContinuous _ _).ae_le (hs.ae_notMem _)

theorem lo_lt_hi (hη : 0 < η) (hl : 0 < l) : lo η l < hi η l := by
  rw [lo, hi]
  nlinarith
theorem two_le_lo_and_hi_le_of_window_subset (hη : 0 < η) (hl : 0 < l) (h : win η l ⊆ Set.Ioo 2 (p / 2 : ℝ)) :
    2 ≤ lo η l ∧ hi η l ≤ p / 2 := (Set.Ioo_subset_Ioo_iff (lo_lt_hi hη hl)).1 h
theorem par_of_ends (hp : 7 ≤ p) (hη : 0 < η) (hη' : η < 1 / 4) (hl : 0 < l) (h : 2 ≤ lo η l ∧ hi η l ≤ p / 2) :
    Par p η l := by
  rw [lo, hi] at h
  exact ⟨hp, hη, hη', by nlinarith [h.1], by nlinarith [h.2]⟩

theorem sum_windowIndicator_of_mem {Λ : Finset ℝ} (hd : ∀ l ∈ Λ, ∀ l' ∈ Λ, l < l' → hi η l ≤ lo η l') (c : ℝ → ℝ≥0)
    (hl : l ∈ Λ) (hμ : μ ∈ win η l) : (∑ l ∈ Λ, c l • windowIndicator η l) μ = c l := by
  rw [Finset.sum_apply, Finset.sum_eq_single_of_mem l hl fun l' hl' e => by
    simp [windowIndicator, Set.indicator_of_notMem fun hμ' => e (WindowJets.eq_of_mem_window_of_mem_window hd hl' hl hμ' hμ)]]
  simp [windowIndicator, hμ]
theorem sum_windowIndicator_of_notMem {Λ : Finset ℝ} (c : ℝ → ℝ≥0) (hμ : ∀ l ∈ Λ, μ ∉ win η l) :
    (∑ l ∈ Λ, c l • windowIndicator η l) μ = 0 := by
  rw [Finset.sum_apply]
  exact Finset.sum_eq_zero fun l hl => by simp [windowIndicator, hμ l hl]

def num (p : ℕ) (η : ℝ) : ℕ := ⌈p / (ratio η - 1)⌉₊
open Classical in
def cells (p : ℕ) (U : Set ℝ) (η : ℝ) : Finset ℝ :=
  ((Finset.range (num p η)).image (centre 1 η 2)).filter fun l => win η l ⊆ U
def step (p : ℕ) (U : Set ℝ) (η : ℝ) (g : ℝ → ℝ≥0) : ℝ → ℝ≥0 := ∑ l ∈ cells p U η, g (lo η l) • windowIndicator η l

theorem window_subset_of_mem_cells (hl : l ∈ cells p U η) : win η l ⊆ U := by
  classical exact (Finset.mem_filter.1 hl).2
theorem exists_centre (hl : l ∈ cells p U η) : ∃ k, centre 1 η 2 k = l := by
  classical
  obtain ⟨k, -, e⟩ := Finset.mem_image.1 (Finset.mem_filter.1 hl).1
  exact ⟨k, e⟩
theorem step_of_notMem (hμ : μ ∉ U) : step p U η g μ = 0 :=
  sum_windowIndicator_of_notMem _ fun _ hl h => hμ (window_subset_of_mem_cells hl h)

section Mesh
variable (hη : 0 < η) (hη' : η < 1 / 4)
include hη hη'

theorem pos_of_mem (hl : l ∈ cells p U η) : 0 < l := by
  obtain ⟨k, rfl⟩ := exists_centre hl
  have := one_pos.trans (ratio_bounds hη hη').1
  exact div_pos (by positivity) (by linarith)
theorem cells_disj : ∀ l ∈ cells p U η, ∀ l' ∈ cells p U η, l < l' → hi η l ≤ lo η l' := by
  intro l hl l' hl' h
  obtain ⟨k, rfl⟩ := exists_centre hl
  obtain ⟨k', rfl⟩ := exists_centre hl'
  rw [hi_centre, lo_centre hη']
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (ratio_bounds hη hη').1.le
    ((centre_strictMono (by norm_num) hη hη' two_pos).lt_iff_lt.1 h)) (by norm_num)
theorem wins_cells (hp : 7 ≤ p) (hU : U ⊆ Set.Ioo 2 (p / 2 : ℝ)) : WindowJets.Wins p η (cells p U η) :=
  ⟨fun _ hl => par_of_ends hp hη hη' (pos_of_mem hη hη' hl)
    (two_le_lo_and_hi_le_of_window_subset hη (pos_of_mem hη hη' hl) ((window_subset_of_mem_cells hl).trans hU)), cells_disj hη hη'⟩

theorem le_pow_num : (p : ℝ) ≤ ratio η ^ num p η := by
  have r := (ratio_bounds hη hη').1
  have many : p / (ratio η - 1) ≤ num p η := Nat.le_ceil _
  rw [div_le_iff₀ (by linarith)] at many
  linarith [one_add_mul_sub_le_pow (a := ratio η) (by linarith) (num p η)]

theorem step_near (hμ : μ ∈ Set.Ioo 2 (p / 2 : ℝ)) (off : ∀ k : ℕ, μ ≠ 2 * ratio η ^ k)
    (ball : Metric.closedBall μ (η * μ) ⊆ U) : ∃ x, dist x μ ≤ η * μ ∧ step p U η g μ = g x := by
  classical
  obtain ⟨r₁, r₂, -⟩ := ratio_bounds hη hη'
  obtain ⟨k, low, high⟩ := exists_nat_pow_near (x := μ / 2) (by linarith [hμ.1]) r₁
  have pos : 0 < ratio η ^ k := by positivity
  have elo : lo η (centre 1 η 2 k) = 2 * ratio η ^ k := by rw [lo_centre hη', one_mul]
  have ehi : hi η (centre 1 η 2 k) = 2 * ratio η ^ (k + 1) := by rw [hi_centre, one_mul]
  have mem : μ ∈ win η (centre 1 η 2 k) := by
    rw [win, elo, ehi]
    exact ⟨lt_of_le_of_ne (by linarith) (off k).symm, by linarith⟩
  have short : 2 * ratio η ^ (k + 1) - 2 * ratio η ^ k ≤ η * μ := by
    rw [pow_succ]
    nlinarith [mul_le_mul_of_nonneg_left r₂ pos.le, mul_le_mul_of_nonneg_left low hη.le]
  have lt : k < num p η := by
    refine (pow_lt_pow_iff_right₀ r₁).1 (lt_of_lt_of_le ?_ (le_pow_num hη hη'))
    linarith [hμ.1, hμ.2]
  have sub : win η (centre 1 η 2 k) ⊆ U := fun x hx => ball (by
    rw [win, elo, ehi] at hx
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
    constructor <;> linarith [hx.1, hx.2])
  refine ⟨_, ?_, sum_windowIndicator_of_mem (cells_disj hη hη') _
    (Finset.mem_filter.2 ⟨Finset.mem_image_of_mem _ (Finset.mem_range.2 lt), sub⟩) mem⟩
  rw [elo, Real.dist_eq, abs_le]
  constructor <;> nlinarith [hμ.1]

theorem step_le (hU : U ⊆ Set.Ioo 2 (p / 2 : ℝ)) {C : ℝ≥0} (hC : ∀ x ∈ Set.Ico (1 : ℝ) p, g x ≤ C) (μ : ℝ) :
    step p U η g μ ≤ C := by
  by_cases hμ : ∃ l ∈ cells p U η, μ ∈ win η l
  · obtain ⟨l, hl, hμ⟩ := hμ
    obtain ⟨low, high⟩ := two_le_lo_and_hi_le_of_window_subset hη (pos_of_mem hη hη' hl) ((window_subset_of_mem_cells hl).trans hU)
    refine (sum_windowIndicator_of_mem (cells_disj hη hη') _ hl hμ).trans_le (hC _ ⟨by linarith, ?_⟩)
    linarith [hμ.1, hμ.2]
  · exact (sum_windowIndicator_of_notMem _ fun l hl h => hμ ⟨l, hl, h⟩).trans_le zero_le
end Mesh

def mesh (n : ℕ) : ℝ := 1 / (n + 1) / 5
theorem mesh_pos (n : ℕ) : 0 < mesh n := by unfold mesh; positivity
theorem mesh_lt (n : ℕ) : mesh n < 1 / 4 := by
  have : 1 / (n + 1 : ℝ) ≤ 1 := div_le_one_of_le₀ (by simp) (by positivity)
  rw [mesh]
  linarith
theorem tendsto_mesh : Tendsto mesh atTop (𝓝 0) := by
  have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).div_const 5
  rwa [zero_div] at this

theorem tendsto_step (hU : IsOpen U) (hU' : U ⊆ Set.Ioo 2 (p / 2 : ℝ)) (hg : Continuous g)
    (off : ∀ n k : ℕ, μ ≠ 2 * ratio (mesh n) ^ k) :
    Tendsto (fun n => step p U (mesh n) g μ) atTop (𝓝 (U.indicator g μ)) := by
  by_cases hμ : μ ∈ U
  · rw [Set.indicator_of_mem hμ]
    refine tendsto_def.2 fun V hV => ?_
    obtain ⟨r, hr, sub⟩ := Metric.nhds_basis_closedBall.mem_iff.1
      (inter_mem (hU.mem_nhds hμ) (hg.continuousAt.preimage_mem_nhds hV))
    have small : Tendsto (fun n => mesh n * μ) atTop (𝓝 0) := by simpa using tendsto_mesh.mul_const μ
    filter_upwards [small.eventually_le_const hr] with n hn
    obtain ⟨x, hx, e⟩ := step_near (g := g) (mesh_pos n) (mesh_lt n) (hU' hμ) (off n)
      ((Metric.closedBall_subset_closedBall hn).trans (sub.trans Set.inter_subset_left))
    rw [Set.mem_preimage, e]
    exact (sub (hx.trans hn)).2
  · simp only [step_of_notMem hμ, Set.indicator_of_notMem hμ, tendsto_const_nhds]

variable [Fact p.Prime]
theorem isBoundedBorelProfile_step : IsBoundedBorelProfile p (step p U η g) := WindowJets.isBoundedBorelProfile_sum fun l _ => (isBoundedBorelProfile_windowIndicator η l).smul _

theorem tendsto_integral_step (hU : IsOpen U) (hU' : U ⊆ Set.Ioo 2 (p / 2 : ℝ)) (hg : Continuous g)
    (hg' : IsBoundedBorelProfile p g) :
    Tendsto (fun n => ∫ μ, ((U.indicator g μ : ℝ≥0) - step p U (mesh n) g μ : ℝ) ^ 2 ∂logMeasure₂ p) atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := hg'.2
  have hC' : ∀ x ∈ Set.Ico (1 : ℝ) p, g x ≤ C := fun x hx => hC ⟨x, hx, rfl⟩
  have lim := tendsto_integral_of_dominated_convergence (μ := logMeasure₂ p) (f := fun _ => (0 : ℝ))
    (F := fun n μ => ((U.indicator g μ : ℝ≥0) - step p U (mesh n) g μ : ℝ) ^ 2) (fun _ => (C : ℝ) ^ 2)
    (fun n => ?_) (integrable_const _) (fun n => ?_) ?_
  · simpa using lim
  · exact (((hg'.1.indicator hU.measurableSet).coe_nnreal_real.sub
      isBoundedBorelProfile_step.1.coe_nnreal_real).pow_const 2).aestronglyMeasurable
  · filter_upwards [mem_ae_iff.2 (logMeasure_compl_Ico (p := p))] with μ hμ
    have h₁ : ((U.indicator g μ : ℝ≥0) : ℝ) ≤ C := (Set.indicator_le_self U g μ).trans (hC' μ hμ)
    have h₂ : (step p U (mesh n) g μ : ℝ) ≤ C := step_le (mesh_pos n) (mesh_lt n) hU' hC' μ
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    refine sq_le_sq' ?_ ?_ <;> linarith [(U.indicator g μ).coe_nonneg, (step p U (mesh n) g μ).coe_nonneg]
  · filter_upwards [ae_notMem (p := p)
      (Set.countable_range fun q : ℕ × ℕ => 2 * ratio (mesh q.1) ^ q.2)] with μ hμ
    have := NNReal.tendsto_coe.2 (tendsto_step hU hU' hg fun n k e => hμ ⟨(n, k), e.symm⟩)
    simpa using (this.const_sub ((U.indicator g μ : ℝ≥0) : ℝ)).pow 2

theorem exists_cells (hp : 7 ≤ p) (hU : IsOpen U) (hU' : U ⊆ Set.Ioo 2 (p / 2 : ℝ)) (hg : Continuous g)
    (hg' : IsBoundedBorelProfile p g) {ε : ℝ} (hε : 0 < ε) :
    ∃ (η : ℝ) (Λ : Finset ℝ), η < ε ∧ WindowJets.Wins p η Λ ∧ (∀ l ∈ Λ, win η l ⊆ U) ∧
      ∫ μ, ((U.indicator g μ : ℝ≥0) - (∑ l ∈ Λ, g (lo η l) • windowIndicator η l) μ : ℝ) ^ 2 ∂logMeasure₂ p < ε := by
  obtain ⟨n, fine, close⟩ := ((tendsto_mesh.eventually_lt_const hε).and
    ((tendsto_integral_step hU hU' hg hg').eventually_lt_const hε)).exists
  exact ⟨mesh n, cells p U (mesh n), fine, wins_cells (mesh_pos n) (mesh_lt n) hp hU',
    fun _ => window_subset_of_mem_cells, close⟩

end AbcFoundations.WittJets.Tiles
