module

public import AbcConjecture.Foundations.Tiling.GaussianLevels
public import AbcConjecture.Foundations.Preliminaries.DefinableSubmodules.ApproximateInclusion

@[expose] public section

open Filter Topology Set
open scoped NNReal ENNReal
noncomputable section
namespace AbcFoundations.Tiling.RayCharts
open ProbabilityTheory MeasureTheory

section lattice
variable {L : Type*} [Lattice L] [IsModularLattice L] {U V K T : L}

theorem sup_inf_trace_le : (U ⊔ K ⊓ T) ⊓ T ≤ U ⊓ T ⊔ K := by
  rw [sup_comm U, sup_inf_assoc_of_le U inf_le_right, sup_comm]
  exact sup_le_sup_left inf_le_left _

theorem inf_trace_le (h : K ⊓ (U ⊔ V) ≤ T) : (U ⊔ K) ⊓ (V ⊓ T ⊔ K) ≤ U ⊓ T ⊔ K := by
  rw [inf_comm, sup_comm (V ⊓ T), sup_inf_assoc_of_le _ le_sup_right]
  refine sup_le le_sup_right (le_trans (le_inf ?_ (inf_le_left.trans inf_le_right)) sup_inf_trace_le)
  calc V ⊓ T ⊓ (U ⊔ K) ≤ (U ⊔ K) ⊓ (U ⊔ V) := le_inf inf_le_right (inf_le_left.trans (inf_le_left.trans le_sup_right))
    _ = U ⊔ K ⊓ (U ⊔ V) := sup_inf_assoc_of_le K le_sup_left
    _ ≤ U ⊔ K ⊓ T := sup_le_sup_left (le_inf inf_le_left h) U
end lattice

section len
variable (M : PreLen.{0} ℚ) {X Y K T : M.toPP.Sub Unit}

theorem rel_le_sub (hK : K ≤ X) (hX : X ≤ Y) {s t : ℝ} (hY : M.rel Y K ≤ ENNReal.ofReal s) (ht : 0 ≤ t)
    (hX' : M.rel X K = ENNReal.ofReal t) : M.rel Y X ≤ ENNReal.ofReal (s - t) := by
  rw [M.rel_add hK hX, hX'] at hY
  rw [ENNReal.ofReal_sub _ ht]
  exact ENNReal.le_sub_of_add_le_right ENNReal.ofReal_ne_top hY

theorem rel_eq_add_trace (h : K ⊓ X ≤ T) : M.rel X K = M.rel X T + M.rel (X ⊓ T) K := by
  have trace : M.rel (X ⊓ T) (X ⊓ K) = M.rel (X ⊓ T) K :=
    M.rel_congr (by rw [← inf_assoc, inf_eq_left.2 inf_le_left])
  rw [← M.rel_inf X K, M.rel_add (B := X ⊓ T) (le_inf inf_le_left ((inf_comm X K).le.trans h)) inf_le_left, M.rel_inf,
    trace]
end len

theorem one_nonneg {C R : Type} (r : HeightedRankFunction C R) (τ : Tag R) (u : Tag C) : 0 ≤ r.one τ u := NNReal.coe_nonneg _

theorem one_shift {C R : Type} {r : HeightedRankFunction C R} (hs : r.Shifts) (τ : R) (u : C) (c d : ℝ) :
    r.one ⟨τ, d⟩ ⟨u, c⟩ = Real.exp (c - d) * r.one ⟨τ, 0⟩ ⟨u, 0⟩ := by
  have hc := hs.col (fun _ : Unit => (⟨τ, d⟩ : Tag R)) (fun _ : Unit => (⟨u, 0⟩ : Tag C)) 1 c
  have hr := hs.row (fun _ : Unit => (⟨τ, 0⟩ : Tag R)) (fun _ : Unit => (⟨u, 0⟩ : Tag C)) 1 d
  simp only [Function.comp_def, Tag.up, zero_add] at hc hr
  rw [TwoSided.one, hc, hr, sub_eq_add_neg, Real.exp_add, mul_assoc]
  rfl

theorem near_of_one_le {C R : Type} {r : HeightedRankFunction C R} (ρ : LengthRealization r) {u : ℝ → Tag C} {τ : ℝ → Tag R} {c δ : ℝ}
    (hδ : 0 < δ) (h : ∀ y ≥ (0 : ℝ), r.one (τ y) (u y) ≤ Real.exp (c - y * δ)) :
    ρ.M.Near atTop (fun y => ρ.U (u y)) fun y => ρ.K (τ y) := by
  have lim : Tendsto (fun y : ℝ => c - y * δ) atTop atBot :=
    tendsto_atBot_add_const_left _ c (tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_mul_const hδ))
  refine .of_rel_le (by simpa using ENNReal.tendsto_ofReal (Real.tendsto_exp_atBot.comp lim))
    ((eventually_ge_atTop 0).mono fun y hy => ?_)
  rw [ρ.rel_one]
  exact ENNReal.ofReal_le_ofReal (h y hy)

theorem gaussianTail_nonneg (σ b : ℝ) : 0 ≤ gaussianTail σ b := measureReal_nonneg

theorem tendsto_gaussianTail {σ : ℝ} (hσ : 0 < σ) (b : ℝ) : Tendsto (gaussianTail σ) (𝓝[>] b) (𝓝 (gaussianTail σ b)) := by
  have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
  have tail : ∀ b, gaussianTail σ b = 1 - cdf (gaussianReal 0 1) (b / σ) := fun b => by
    have e : {z | b ≤ σ * z} = (Iio (b / σ))ᶜ := by
      ext z
      simp [div_le_iff₀' hσ]
    rw [gaussianTail, e, probReal_compl_eq_one_sub measurableSet_Iio, cdf_eq_real, measureReal_congr Iio_ae_eq_Iic]
  have right : ContinuousWithinAt (fun x => cdf (gaussianReal 0 1) (x / σ)) (Ioi b) b :=
    ((cdf (gaussianReal 0 1)).right_continuous (b / σ)).comp (f := fun x => x / σ) (by fun_prop)
      fun x hx => div_le_div_of_nonneg_right (le_of_lt hx) hσ.le
  simp only [funext tail]
  exact right.tendsto.const_sub 1

end AbcFoundations.Tiling.RayCharts
