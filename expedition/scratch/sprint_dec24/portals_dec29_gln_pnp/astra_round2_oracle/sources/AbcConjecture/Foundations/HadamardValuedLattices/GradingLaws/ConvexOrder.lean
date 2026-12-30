module

public import AbcConjecture.Foundations.HadamardValuedLattices.GradingLaws.LayerCake
public import AbcConjecture.Foundations.HadamardValuedLattices.ProjectionLemmas

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations.Fil.GradingLaws
open HCone
variable {L : Type*} [RkLat L]

theorem inner_indicator_supermodular (x : Fil L) (S T : L) :
    ip (ind S) x + ip (ind T) x ≤ ip (ind (S ⊔ T)) x + ip (ind (S ⊓ T)) x := by
  have int := fun U => integrable_val_inf_step U x
  simp only [inner_indicator_eq_integral]
  rw [← integral_add (int _) (int _), ← integral_add (int _) (int _)]
  refine integral_mono ((int _).add (int _)) ((int _).add (int _)) fun a => ?_
  have h₁ := ValLat.val_inf_supermodular (x.step a) S T
  have h₂ := ValLat.modular S T
  simp only [inf_comm (x.step a)] at h₁
  dsimp only
  split_ifs <;> linarith

theorem dist_ind (S T : L) : dist (ind S) (ind T) = √(ValLat.d1 S T) := by
  rw [← dist_ind_sq, Real.sqrt_sq dist_nonneg]

theorem abs_inner_indicator_sub_le (S T : L) (x : Fil L) :
    |ip (ind S) x - ip (ind T) x| ≤ nrm x * √(ValLat.d1 S T) := by
  rw [coneInner_comm _ x, coneInner_comm _ x, ← dist_ind]
  exact abs_coneInner_sub_le x _ _

private theorem layer_mono (S : L) {x y : Fil L} (h : x ≤ y) (a : ℝ) :
    val (S ⊓ x.step a) - (if a ≤ 0 then val S else 0) ≤ val (S ⊓ y.step a) - if a ≤ 0 then val S else 0 :=
  sub_le_sub_right (val_mono (inf_le_inf_left S (h a))) _

theorem inner_indicator_mono (S : L) {x y : Fil L} (h : x ≤ y) : ip (ind S) x ≤ ip (ind S) y := by
  rw [inner_indicator_eq_integral, inner_indicator_eq_integral]
  exact integral_mono (integrable_val_inf_step S x) (integrable_val_inf_step S y) (layer_mono S h)

theorem eq_of_le_of_mean {x y : Fil L} (h : x ≤ y) (hm : y.mean ≤ x.mean) : x = y := by
  rw [← inner_indicator_top₂, ← inner_indicator_top₂, inner_indicator_eq_integral, inner_indicator_eq_integral] at hm
  have ae := ae_eq_of_integral_le (integrable_val_inf_step ⊤ x) (integrable_val_inf_step ⊤ y)
    (.of_forall (layer_mono ⊤ h)) hm
  refine ext_dense (Measure.dense_of_ae ae) fun a ha => ValLat.eq_of_le_of_val_le (h a) ?_
  have : val (⊤ ⊓ x.step a) = val (⊤ ⊓ y.step a) := sub_left_injective ha
  simpa only [top_inf_eq] using this.ge

private theorem product_ind_le_step_zero (x : Fil L) (S : L) : ip (ind S) x ≤ ip (ind (x.step 0)) x ∧
    (ip (ind (x.step 0)) x ≤ ip (ind S) x → S ≤ x.step 0) := by
  have int := fun U => integrable_val_inf_step U x
  have low : ∀ a ≤ 0, x.step 0 ⊓ x.step a = x.step 0 := fun a ha => inf_eq_left.2 (x.anti ha)
  have le : ∀ a, val (S ⊓ x.step a) - (if a ≤ 0 then val S else 0) ≤
      val (x.step 0 ⊓ x.step a) - if a ≤ 0 then val (x.step 0) else 0 := fun a => by
    split_ifs with ha
    · rw [low a ha, sub_self]
      exact sub_nonpos.2 (val_mono inf_le_left)
    · rw [inf_eq_right.2 (x.anti (not_le.1 ha).le)]
      exact sub_le_sub_right (val_mono inf_le_right) _
  simp only [inner_indicator_eq_integral]
  refine ⟨integral_mono (int _) (int _) le, fun h => ?_⟩
  have ae := ae_eq_of_integral_le (int _) (int _) (.of_forall le) h
  rw [x.left]
  refine le_iInf₂ fun b hb => ?_
  obtain ⟨c, hc, hbc, hc₀⟩ := (Measure.dense_of_ae ae).exists_between (mem_Iio.1 hb)
  have e : val (S ⊓ x.step c) - val S = 0 := by simpa [hc₀.le, low c hc₀.le] using hc
  exact (ValLat.le_of_rel (by rw [ValLat.rel]; linarith)).trans (x.anti hbc.le)

theorem inner_indicator_sub_le_step (x : Fil L) (a : ℝ) (S : L) :
    ip (ind S) x - a * val S ≤ ip (ind (x.step a)) x - a * val (x.step a) ∧
    (ip (ind (x.step a)) x - a * val (x.step a) ≤ ip (ind S) x - a * val S → S ≤ x.step a) := by
  simpa only [inner_addConst_right, mean_ind, addConst_step, zero_sub, neg_neg, neg_mul, ← sub_eq_add_neg] using
    product_ind_le_step_zero (x.addConst (-a)) S

theorem convex_order {x y : Fil L} (h : ∀ a, 0 ≤ ip (ind (x.step a)) y) (c : ℝ) :
    ∫ a, max (a - c) 0 ∂x.law ≤ ∫ a, max (a - c) 0 ∂(x ⊞₂ y).law := by
  have int₁ : Integrable (fun p : ℝ × ℝ => max (p.1 - c) 0) (law2 x y) :=
    ((integrable_fst x y).sub (integrable_const c)).pos_part
  have int₂ : Integrable (fun p : ℝ × ℝ => if c ≤ p.1 then p.2 else 0) (law2 x y) :=
    ((integrable_snd x y).indicator (measurableSet_le (f := fun _ => c) measurable_const measurable_fst)).congr
      (.of_forall fun p => by simp [indicator])
  have int₃ : Integrable (fun p : ℝ × ℝ => max (p.1 + p.2 - c) 0) (law2 x y) :=
    (((integrable_fst x y).add (integrable_snd x y)).sub (integrable_const c)).pos_part
  rw [law_box, ← map_fst_jointLaw x y, integral_map (by fun_prop) (by fun_prop), integral_map (by fun_prop) (by fun_prop)]
  refine (le_add_of_nonneg_right (h c)).trans ?_
  rw [inner_indicator_step_eq_integral, ← integral_add int₁ int₂]
  refine integral_mono (int₁.add int₂) int₃ fun p => ?_
  dsimp only
  split_ifs with hp
  · rw [max_eq_left (sub_nonneg.2 hp)]
    exact le_max_of_le_left (by linarith)
  · rw [max_eq_right (sub_nonpos.2 (not_le.1 hp).le), add_zero]
    exact le_max_right _ _

end AbcFoundations.Fil.GradingLaws
