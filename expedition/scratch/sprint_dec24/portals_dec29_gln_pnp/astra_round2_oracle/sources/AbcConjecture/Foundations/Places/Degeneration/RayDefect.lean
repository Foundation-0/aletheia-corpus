module

public import AbcConjecture.Foundations.Places.Degeneration.Level
public import AbcConjecture.Foundations.Places.JoinDegree.Basic
import AbcConjecture.Foundations.Preliminaries.Filtrations.Associativity

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.Degeneration
open HCone JoinSpan FiniteLengthSystem
universe u

section Steps
variable {L : Type*} [RkLat L] {Z y : Fil L} {ξ : ℝ}

theorem step_le_box_step (hy : y.Within ξ) (b : ℝ) : Z.step (b + ξ) ≤ (Z ⊞₂ y).step b := by
  have h := Fil.inf_le_box_step Z y (b + ξ) (-ξ)
  rwa [hy.low _ le_rfl, inf_top_eq, add_neg_cancel_right] at h

theorem box_step_le_step (hy : y.Within ξ) (b : ℝ) : (Z ⊞₂ y).step b ≤ Z.step (b - ξ) := by
  refine Fil.box_step_le (z := Z.addConst ξ) (fun a c => ?_) b
  rcases le_or_gt c ξ with h | h
  · exact inf_le_left.trans (Z.anti (by linarith))
  · rw [hy.high c h, inf_bot_eq]
    exact bot_le

def spread (z : Fil L) (g r : ℝ) : ℝ := val (z.step (g - r)) - val (z.step (g + r))

theorem spread_nonneg (z : Fil L) (g : ℝ) {r : ℝ} (hr : 0 ≤ r) : 0 ≤ spread z g r :=
  sub_nonneg.2 (Fil.val_mono (z.anti (by linarith)))

theorem tendsto_spread {z : Fil L} {g : ℝ} (na : z.law {g} = 0) : Tendsto (spread z g) (𝓝 0) (𝓝 0) := by
  have cont := (z.continuousAt_val_step na).tendsto
  have low : Tendsto (fun r : ℝ => g - r) (𝓝 0) (𝓝 g) := Continuous.tendsto' (by fun_prop) _ _ (sub_zero g)
  have high : Tendsto (fun r : ℝ => g + r) (𝓝 0) (𝓝 g) := Continuous.tendsto' (by fun_prop) _ _ (add_zero g)
  have lim := (cont.comp low).sub (cont.comp high)
  rwa [sub_self] at lim
end Steps

variable {K : Type} [Field K] {M : FiniteLengthSystem.{u} K} {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ]
  {v : Matrix ρ κ ℤ} (C : M.FChain) {z : M.F} {g : Fin (C.n + 1) → ℝ}
  (hg : ∀ j, C.c j = ⊤ ∨ C.c j = ⊥ ∨ C.c j = z.step (g j)) {y : κ → M.F} {ξ : ℝ} (hy : ∀ i, (y i).Within ξ)
  {ϱ : ℝ≥0} (hϱ : ϱ ≠ 0)
include hg hy hϱ

omit [Fintype κ] in
theorem side_of_far {b : ℝ} (j : Fin (C.n + 1)) (far : b ∉ Ioo (ϱ * g j - ξ) (ϱ * g j + ξ)) :
    (∀ i, C.c j ≤ (ϱ • z ⊞₂ y i).step b) ∨ ∀ i, (ϱ • z ⊞₂ y i).step b ≤ C.c j := by
  have cut : z.step (g j) = (ϱ • z).step (ϱ * g j) := by
    rw [Fil.smul_step hϱ, mul_div_cancel_left₀ _ (NNReal.coe_ne_zero.2 hϱ)]
  rcases hg j with e | e | e <;> rw [e]
  · exact .inr fun _ => le_top
  · exact .inl fun _ => bot_le
  rw [cut]
  rcases le_or_gt b (ϱ * g j - ξ) with h | h
  · exact .inl fun i => ((ϱ • z).anti (by linarith)).trans (step_le_box_step (hy i) b)
  · have h' : ϱ * g j + ξ ≤ b := not_lt.1 fun l => far ⟨h, l⟩
    exact .inr fun i => (box_step_le_step (hy i) b).trans ((ϱ • z).anti (by linarith))

theorem length_sub_gr_le_indicator_spread (hv : HasUnits v) (hξ : 0 ≤ ξ) (b : ℝ) :
    lg (colSpan v fun i => (ϱ • z ⊞₂ y i).step b) - lg (colSpan v fun i => C.grMap Unit ((ϱ • z ⊞₂ y i).step b)) ≤
      ∑ j, (Ioo (ϱ * g j - ξ) (ϱ * g j + ξ)).indicator (fun _ => Fintype.card κ * spread z (g j) (2 * ξ / ϱ)) b := by
  have pos : (0 : ℝ) < ϱ := NNReal.coe_pos.2 hϱ.bot_lt
  have nonneg : ∀ j, 0 ≤ (Ioo (ϱ * g j - ξ) (ϱ * g j + ξ)).indicator
      (fun _ => Fintype.card κ * spread z (g j) (2 * ξ / ϱ)) b := fun j =>
    indicator_nonneg (fun _ _ => mul_nonneg (Nat.cast_nonneg _) (spread_nonneg z _ (by positivity))) b
  by_cases near : ∃ j, b ∈ Ioo (ϱ * g j - ξ) (ϱ * g j + ξ)
  · obtain ⟨j, hj⟩ := near
    refine le_trans ?_ (Finset.single_le_sum (fun j _ => nonneg j) (Finset.mem_univ j))
    rw [indicator_of_mem hj]
    refine length_colSpan_sub_grMap_le hv C (fun i => le_trans ?_ (step_le_box_step (hy i) b))
      (fun i => (box_step_le_step (hy i) b).trans ?_) fun k => ?_
    · rw [Fil.smul_step hϱ]
      refine z.anti ?_
      rw [div_le_iff₀ pos, add_mul, div_mul_cancel₀ _ pos.ne']
      linarith [hj.2]
    · rw [Fil.smul_step hϱ]
      refine z.anti ?_
      rw [le_div_iff₀ pos, sub_mul, div_mul_cancel₀ _ pos.ne']
      linarith [hj.1]
    · rcases hg k with e | e | e <;> rw [e]
      exacts [.inr le_top, .inl bot_le, (le_total _ _).imp (z.anti ·) (z.anti ·)]
  · rw [length_colSpan_grMap hv C fun j => side_of_far C hg hy hϱ j fun hj => near ⟨j, hj⟩, sub_self]
    exact Finset.sum_nonneg fun j _ => nonneg j

theorem joinDegree_sub_gr_le_sum_spread (hm : M.mass = 1) (hv : HasUnits v) (hξ : 0 ≤ ξ) :
    jd v (fun i => ϱ • z ⊞₂ y i) 0 - jd v (fun i => C.grFil (ϱ • z ⊞₂ y i)) 0 ≤
      ∑ j, 2 * ξ * (Fintype.card κ * spread z (g j) (2 * ξ / ϱ)) := by
  have int := integrable_joinDegreeIntegrand hm hv (fun i => ϱ • z ⊞₂ y i) 0
  have int' := integrable_joinDegreeIntegrand (C.degen.mass.trans hm) hv (fun i => C.grFil (ϱ • z ⊞₂ y i)) 0
  have bump : ∀ j, Integrable ((Ioo (ϱ * g j - ξ) (ϱ * g j + ξ)).indicator
      fun _ => Fintype.card κ * spread z (g j) (2 * ξ / ϱ)) := fun j =>
    (integrableOn_const measure_Ioo_lt_top.ne).integrable_indicator measurableSet_Ioo
  rw [jd, jd, ← integral_sub int int']
  refine le_of_le_of_eq (integral_mono (int.sub int') (integrable_finsetSum Finset.univ fun j _ => bump j)
    fun b => ?_) ?_
  · refine (sub_sub_sub_cancel_right _ _ _).trans_le ?_
    simp only [Pi.zero_apply, sub_zero]
    exact length_sub_gr_le_indicator_spread C hg hy hϱ hv hξ b
  · rw [integral_finsetSum _ fun j _ => bump j]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_indicator_const _ measurableSet_Ioo, Real.volume_real_Ioo_of_le (by linarith), smul_eq_mul]
    ring

omit hg hy hϱ [Fintype ρ] [DecidableEq ρ] in
theorem tendsto_loss (na : ∀ a, z.law {a} = 0) :
    Tendsto (fun ϱ : ℝ≥0 => ∑ j, 2 * ξ * (Fintype.card κ * spread z (g j) (2 * ξ / ϱ))) atTop (𝓝 0) := by
  have radius : Tendsto (fun ϱ : ℝ≥0 => 2 * ξ / ϱ) atTop (𝓝 0) :=
    (NNReal.tendsto_coe_atTop.2 tendsto_id).const_div_atTop _
  simpa using tendsto_finsetSum Finset.univ fun j _ =>
    (((tendsto_spread (na (g j))).comp radius).const_mul (Fintype.card κ : ℝ)).const_mul (2 * ξ)

end AbcFoundations.Degeneration
