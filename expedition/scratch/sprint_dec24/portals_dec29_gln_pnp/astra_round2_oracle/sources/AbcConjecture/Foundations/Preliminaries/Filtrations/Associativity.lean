module

public import AbcConjecture.Foundations.Preliminaries.Filtrations.Domination
public import AbcConjecture.Foundations.Preliminaries.Filtrations.StepAdditivity

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
namespace Fil
open HCone
variable {L : Type*} [RkLat L]

theorem inf_le_box_step (x y : Fil L) (a b : ℝ) : x.step a ⊓ y.step b ≤ (x ⊞₂ y).step (a + b) := by
  rw [box_step]
  exact le_iInf₂ fun c hc => le_iSup_of_le a (inf_le_inf_left _ (y.anti (by linarith [mem_Iio.1 hc])))

theorem eq_of_step_le_of_mean {x y : Fil L} (h : ∀ a, x.step a ≤ y.step a) (hm : y.mean ≤ x.mean) : x = y := by
  ext a
  exact ValLat.eq_of_le_of_val_le (h a) (by rw [← law_Ici, ← law_Ici, law_eq_of_step_le h hm])

theorem box_eq_of_levels {x y z : Fil L} (h : ∀ a b, x.step a ⊓ y.step b ≤ z.step (a + b))
    (hm : z.mean ≤ x.mean + y.mean) : x ⊞₂ y = z :=
  eq_of_step_le_of_mean (box_step_le h) (by rwa [mean_box])

theorem box_assoc_of_distrib {x y z : Fil L} (hd : ∀ (s : Finset ℝ) (c t : ℝ),
      (s.sup fun a => x.step a ⊓ y.step (c - a)) ⊓ z.step t ≤ s.sup fun a => x.step a ⊓ y.step (c - a) ⊓ z.step t) :
    x ⊞₂ y ⊞₂ z = x ⊞₂ (y ⊞₂ z) := by
  refine box_eq_of_levels (fun s t => ?_) (by simp only [mean_box, add_assoc, le_refl])
  rw [(x ⊞₂ (y ⊞₂ z)).left]
  refine le_iInf₂ fun c hc => ?_
  have h₁ : (x ⊞₂ y).step s ≤ ⨆ u : Finset ℝ, u.sup fun a => x.step a ⊓ y.step (c - t - a) := by
    rw [box_step]
    refine iInf₂_le_of_le (c - t) (by simpa [sub_lt_iff_lt_add] using hc) (iSup_le fun a => ?_)
    exact le_iSup_of_le {a} (by simp)
  refine (inf_le_inf_right _ h₁).trans ?_
  rw [inf_comm, RkLat.inf_iSup_of_directed (Monotone.directed_le fun u u' h => Finset.sup_mono h)]
  refine iSup_le fun u => ?_
  rw [inf_comm]
  refine (hd u _ t).trans (Finset.sup_le fun a _ => ?_)
  have h₂ := inf_le_box_step y z (c - t - a) t
  have h₃ := inf_le_box_step x (y ⊞₂ z) a (c - t - a + t)
  rw [show a + (c - t - a + t) = c by ring] at h₃
  rw [inf_assoc]
  exact (inf_le_inf_left _ h₂).trans h₃

theorem tendsto_val_step_atTop (y : Fil L) : Tendsto (fun a => val (y.step a)) atTop (𝓝 0) := by
  have := RkLat.tendsto_val_iInf y.anti
  rwa [y.bot, RkLat.val_bot] at this

theorem isFil_of_dominated {L' J : Type*} [RkLat L'] [Fintype J] (y : J → Fil L') {s : ℝ → L} (anti : Antitone s)
    (inc : ∀ a b, a ≤ b → val (s a) - val (s b) ≤ ∑ j, (val ((y j).step a) - val ((y j).step b)))
    (hi : ∀ a, val (s a) ≤ ∑ j, val ((y j).step a))
    (lo : ∀ a, mass L - val (s a) ≤ ∑ j, (mass L' - val ((y j).step a))) : IsFil s := by
  have hv : Antitone fun a => val (s a) := fun a b h => val_mono (anti h)
  refine ⟨anti, fun a => ?_, ?_, ?_, ?_, ?_⟩
  · refine ValLat.eq_of_le_of_val_le (le_iInf₂ fun b hb => anti (le_of_lt hb)) ?_
    have lim : Tendsto (fun b => val (s a) + ∑ j, (val ((y j).step b) - val ((y j).step a))) (𝓝[<] a)
        (𝓝 (val (s a))) := by
      simpa using (tendsto_finsetSum Finset.univ fun j _ =>
        (tendsto_val_step_left (y j) a).sub_const (val ((y j).step a))).const_add (val (s a))
    refine ge_of_tendsto lim ?_
    filter_upwards [self_mem_nhdsWithin] with b hb
    have := val_mono (iInf₂_le (f := fun b (_ : b ∈ Iio a) => s b) b hb)
    linarith [inc b a (le_of_lt hb)]
  · refine RkLat.eq_top_of_val ?_
    have lim : Tendsto (fun n : ℕ => mass L - ∑ j, (mass L' - val ((y j).step (-n)))) atTop (𝓝 (mass L)) := by
      simpa using (tendsto_finsetSum Finset.univ fun j _ =>
        (tendsto_val_step (y j)).const_sub (mass L')).const_sub (mass L)
    refine le_of_tendsto' lim fun n => ?_
    have := val_mono (le_iSup s (-n))
    linarith [lo (-n)]
  · refine RkLat.eq_bot_of_val ?_
    have lim : Tendsto (fun a => ∑ j, val ((y j).step a)) atTop (𝓝 0) := by
      simpa using tendsto_finsetSum Finset.univ fun j _ => tendsto_val_step_atTop (y j)
    exact ge_of_tendsto' lim fun a => (val_mono (iInf_le s a)).trans (hi a)
  · refine Integrable.mono' (integrable_finsetSum Finset.univ fun j _ => (y j).sqPos)
      (measurable_id.mul hv.measurable).aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ioi fun a ha => ?_)
    rw [← Finset.mul_sum, Real.norm_of_nonneg (mul_nonneg (le_of_lt ha) (val_nonneg _))]
    exact mul_le_mul_of_nonneg_left (hi a) (le_of_lt ha)
  · refine Integrable.mono' (integrable_finsetSum Finset.univ fun j _ => (y j).sqNeg).neg
      (measurable_id.mul (measurable_const.sub hv.measurable)).aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Iio fun a ha => ?_)
    rw [Pi.neg_apply, ← Finset.mul_sum,
      Real.norm_of_nonpos (mul_nonpos_of_nonpos_of_nonneg (le_of_lt ha) (sub_nonneg.2 (val_le_mass _)))]
    exact neg_le_neg (mul_le_mul_of_nonpos_left (lo a) (le_of_lt ha))

theorem mean_eq_integral_step (x : Fil L) : x.mean = ∫ a, (val (x.step a) - if a ≤ 0 then mass L else 0) := by
  simpa [ind_top, inner_const_left, mass] using inner_ind_eq_integral₂ ⊤ x

theorem abs_mean_le_nrm (hm : mass L = 1) (x : Fil L) : |x.mean| ≤ nrm x := by
  have h := abs_coneInner_le (ind (⊤ : L)) x
  have h₁ : nrm (ind (⊤ : L)) = 1 :=
    (sq_eq_sq₀ (nrm_nonneg _) zero_le_one).1 (by rw [nrm_ind_sq, one_pow]; exact hm)
  rwa [h₁, ind_top, inner_const_left, one_mul, one_mul] at h

end Fil
end AbcFoundations
