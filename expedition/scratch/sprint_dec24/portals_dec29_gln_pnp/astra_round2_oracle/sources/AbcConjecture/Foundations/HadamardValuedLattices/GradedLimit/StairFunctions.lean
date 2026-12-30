module

public import AbcConjecture.Foundations.Preliminaries.Filtrations.Associativity

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
namespace Fil
open HCone
variable {L : Type*} [RkLat L]

theorem Lev.of_bounded {φ : ℝ → ℝ} (mono : Monotone φ) {C : ℝ} (h : ∀ a, |φ a| ≤ C) : Lev φ :=
  ⟨mono, C, fun a => (h a).trans (le_mul_of_one_le_right ((abs_nonneg _).trans (h a)) (by simp))⟩

theorem lev_const_mul (t : ℝ≥0) : Lev fun a => (t : ℝ) * a :=
  ⟨fun _ _ h => mul_le_mul_of_nonneg_left h t.2, t, fun a => by
    rw [abs_mul, NNReal.abs_eq]; exact mul_le_mul_of_nonneg_left (by simp) t.2⟩

theorem box_ray_assoc (x V : Fil L) (s t : ℝ≥0) : x ⊞₂ s • V ⊞₂ t • V = x ⊞₂ (s + t) • V := by
  have e : ((fun a => (t : ℝ) * a) + fun a => (s : ℝ) * a) = fun a => ((s + t : ℝ≥0) : ℝ) * a := by
    funext a; simp only [Pi.add_apply, NNReal.coe_add]; ring
  rw [box_comm, box_comm x, box_comm x, smul_eq_comp t (lev_const_mul t), smul_eq_comp s (lev_const_mul s),
    comp_box_assoc _ _ _ _ (e ▸ lev_const_mul (s + t)), smul_eq_comp (s + t) (lev_const_mul _)]
  simp only [e]

theorem dist_ray_le_comp {φ : ℝ → ℝ} (hφ : Lev φ) {K : ℝ≥0} (h : Monotone fun a => K * a - φ a) (V x y : Fil L) :
    dist (x ⊞₂ K • V) (y ⊞₂ K • V) ≤ dist (x ⊞₂ comp φ hφ V) (y ⊞₂ comp φ hφ V) := by
  have hρ : Lev fun a => K * a - φ a := by
    obtain ⟨C, hC⟩ := hφ.growth
    obtain ⟨C', hC'⟩ := (lev_const_mul K).growth
    exact ⟨h, C' + C, fun a => (abs_sub _ _).trans (by linarith [hC a, hC' a])⟩
  have e : (fun a => K * a - φ a) + φ = fun a => (K : ℝ) * a := by funext a; simp
  have split : ∀ z : Fil L, z ⊞₂ K • V = comp _ hρ V ⊞₂ (z ⊞₂ comp φ hφ V) := fun z => by
    rw [box_comm z (comp φ hφ V), comp_box_assoc _ _ _ _ (e ▸ lev_const_mul K), box_comm z,
      smul_eq_comp K (lev_const_mul K)]
    simp only [e]
  rw [split x, split y]
  simpa only [dist_self, zero_add] using dist_box (comp _ hρ V) _ (comp _ hρ V) _

def stair (s : Finset ℝ) (ρ : ℝ≥0) (a : ℝ) : ℝ := ∑ g ∈ s, if g ≤ a then (ρ : ℝ) else 0
def rampedStairFunction (s : Finset ℝ) (ρ : ℝ≥0) (n : ℕ) (a : ℝ) : ℝ := ∑ g ∈ s, ρ * max 0 (min 1 (n * (a - g) + 1))

variable (s : Finset ℝ) (ρ : ℝ≥0)

theorem stair_mono : Monotone (stair s ρ) := fun a b h => Finset.sum_le_sum fun g _ => by
  split_ifs with h₁ h₂ <;> first | rfl | exact absurd (h₁.trans h) h₂ | exact ρ.2

theorem abs_stair_le (a : ℝ) : |stair s ρ a| ≤ s.card * ρ := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ (ρ : ℝ) fun g _ => ?_).trans_eq (by simp))
  split_ifs <;> simp

theorem lev_stair : Lev (stair s ρ) := .of_bounded (stair_mono s ρ) (abs_stair_le s ρ)

theorem stair_add_le {g a : ℝ} (hg : g ∈ s) (h : a < g) : stair s ρ a + ρ ≤ stair s ρ g := by
  classical
  rw [stair, stair, ← Finset.add_sum_erase s _ hg, ← Finset.add_sum_erase s _ hg, ite_eq_right h.not_ge,
    ite_eq_left le_rfl]
  have := stair_mono (s.erase g) ρ h.le
  simp only [stair] at this
  linarith

theorem abs_ramp_le_card_mul (n : ℕ) (a : ℝ) : |rampedStairFunction s ρ n a| ≤ s.card * ρ := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ (ρ : ℝ) fun g _ => ?_).trans_eq (by simp))
  rw [abs_of_nonneg (by positivity)]
  exact mul_le_of_le_one_right ρ.2 (max_le zero_le_one (min_le_left _ _))

theorem ramp_isLev (n : ℕ) : Lev (rampedStairFunction s ρ n) :=
  .of_bounded (fun a b h => Finset.sum_le_sum fun g _ => by gcongr) (abs_ramp_le_card_mul s ρ n)

theorem monotone_mul_sub_ramp (n : ℕ) : Monotone fun a => ((s.card * (ρ * n) : ℝ≥0) : ℝ) * a - rampedStairFunction s ρ n a := by
  intro a b h
  have clamp : ∀ u v : ℝ, u ≤ v → max 0 (min 1 v) - max 0 (min 1 u) ≤ v - u := fun u v huv => by
    simp only [max_def, min_def]; split_ifs <;> linarith
  have : rampedStairFunction s ρ n b - rampedStairFunction s ρ n a ≤ ∑ _g ∈ s, (ρ : ℝ) * (n * (b - a)) := by
    rw [rampedStairFunction, rampedStairFunction, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun g _ => ?_
    rw [← mul_sub]
    exact mul_le_mul_of_nonneg_left ((clamp _ _ (by gcongr)).trans_eq (by ring)) ρ.2
  simp only [Finset.sum_const, nsmul_eq_mul] at this
  push_cast
  linarith

theorem tendsto_rampedStairFunction (a : ℝ) : Tendsto (fun n => rampedStairFunction s ρ n a) atTop (𝓝 (stair s ρ a)) := by
  refine tendsto_finsetSum s fun g _ => tendsto_const_nhds.congr' ?_
  split_ifs with h
  · refine .of_forall fun n => ?_
    have : (0 : ℝ) ≤ n * (a - g) := by have := sub_nonneg.2 h; positivity
    simp only
    rw [min_eq_left (by linarith), max_eq_right zero_le_one, mul_one]
  · have neg : a - g < 0 := by linarith
    filter_upwards [(tendsto_natCast_atTop_atTop.atTop_mul_const_of_neg neg).eventually_le_atBot (-1)] with n hn
    rw [max_eq_left ((min_le_right _ _).trans (by linarith)), mul_zero]

theorem tendsto_comp_ramp_comp_stair (V : Fil L) :
    Tendsto (fun n => comp _ (ramp_isLev s ρ n) V) atTop (𝓝 (comp _ (lev_stair s ρ) V)) := by
  have lim : Tendsto (fun n => ∫ a, (rampedStairFunction s ρ n a - stair s ρ a) ^ 2 ∂V.law) atTop (𝓝 (∫ _, (0 : ℝ) ∂V.law)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => (2 * (s.card * ρ)) ^ 2) (fun n => ?_)
      (integrable_const _) (fun n => .of_forall fun a => ?_) (.of_forall fun a => ?_)
    · exact (((ramp_isLev s ρ n).mono.measurable.sub (stair_mono s ρ).measurable).pow_const 2).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _)
        ((abs_sub _ _).trans (by linarith [abs_ramp_le_card_mul s ρ n a, abs_stair_le s ρ a])) 2
    · simpa using ((tendsto_rampedStairFunction s ρ a).sub_const (stair s ρ a)).pow 2
  refine tendsto_iff_dist_tendsto_zero.2 ?_
  simp only [← dist_comp_sq _ _ (ramp_isLev s ρ _) (lev_stair s ρ), integral_zero] at lim
  simpa only [Real.sqrt_sq dist_nonneg, Real.sqrt_zero] using lim.sqrt

private theorem _root_.Filter.Tendsto.const_box {X : Type*} [MetricSpace X] [HCone X] [Hadamard X] {W : ℕ → X}
    {W₀ : X} (h : Tendsto W atTop (𝓝 W₀)) (z : X) : Tendsto (fun n => z ⊞₂ W n) atTop (𝓝 (z ⊞₂ W₀)) :=
  ((continuous_box.comp (Continuous.prodMk_right z)).tendsto W₀).comp h

theorem iInf_ray_le_stair (V x y : Fil L) : ⨅ t : ℝ≥0, dist (x ⊞₂ t • V) (y ⊞₂ t • V) ≤
    dist (x ⊞₂ comp _ (lev_stair s ρ) V) (y ⊞₂ comp _ (lev_stair s ρ) V) := by
  refine ge_of_tendsto' (((tendsto_comp_ramp_comp_stair s ρ V).const_box x).dist ((tendsto_comp_ramp_comp_stair s ρ V).const_box y))
    fun n => ?_
  exact ciInf_le_of_le ⟨0, by rintro _ ⟨t, rfl⟩; exact dist_nonneg⟩ _
    (dist_ray_le_comp _ (monotone_mul_sub_ramp s ρ n) V x y)

theorem step_le_comp_step {φ : ℝ → ℝ} (hφ : Lev φ) (V : Fil L) (g : ℝ) : V.step g ≤ (comp φ hφ V).step (φ g) :=
  le_iSup₂_of_le (f := fun b (_ : b ∈ {b | φ g ≤ φ b}) => V.step b) g (le_refl (φ g)) le_rfl

theorem comp_step_le {φ : ℝ → ℝ} (hφ : Lev φ) (V : Fil L) {g a : ℝ} (h : ∀ b < g, φ b < a) :
    (comp φ hφ V).step a ≤ V.step g :=
  iSup₂_le fun b hb => V.anti (not_lt.1 fun l => (h b l).not_ge hb)

theorem comp_step_comparable {φ : ℝ → ℝ} (hφ : Lev φ) (V : Fil L) (g a : ℝ) :
    V.step g ≤ (comp φ hφ V).step a ∨ (comp φ hφ V).step a ≤ V.step g :=
  (le_or_gt a (φ g)).imp (fun h => (step_le_comp_step hφ V g).trans ((comp φ hφ V).anti h))
    fun h => comp_step_le hφ V fun _ hb => (hφ.mono hb.le).trans_lt h

theorem box_step_comparable {x Z : Fil L} {A α β : ℝ} (hx : Within x A) {c : L} (hβ : c ≤ Z.step β)
    (hα : ∀ a > α, Z.step a ≤ c) (gap : α + 2 * A ≤ β) (t : ℝ) : c ≤ (x ⊞₂ Z).step t ∨ (x ⊞₂ Z).step t ≤ c := by
  refine (le_or_gt t (-A + β)).imp (fun h => ?_) fun h => ?_
  · refine le_trans ?_ ((inf_le_box_step x Z (-A) β).trans ((x ⊞₂ Z).anti h))
    rwa [hx.low _ le_rfl, top_inf_eq]
  · obtain ⟨t', h₁, h₂⟩ := exists_between h
    rw [box_step]
    refine iInf₂_le_of_le t' h₂ (iSup_le fun a => ?_)
    rcases le_or_gt a A with ha | ha
    · exact inf_le_right.trans (hα _ (by linarith))
    · rw [hx.high a ha, bot_inf_eq]; exact bot_le

theorem box_stair_comparable {x : Fil L} {A : ℝ≥0} (hx : Within x A) (V : Fil L) {g : ℝ} (hg : g ∈ s) (t : ℝ) :
    V.step g ≤ (x ⊞₂ comp _ (lev_stair s (2 * A)) V).step t ∨
      (x ⊞₂ comp _ (lev_stair s (2 * A)) V).step t ≤ V.step g := by
  refine box_step_comparable hx (α := stair s (2 * A) g - 2 * A) (step_le_comp_step _ V g)
    (fun a ha => comp_step_le _ V fun b hb => ?_) (by simp) t
  have := stair_add_le s (2 * A) hg hb
  push_cast at this
  linarith
end Fil

end AbcFoundations
