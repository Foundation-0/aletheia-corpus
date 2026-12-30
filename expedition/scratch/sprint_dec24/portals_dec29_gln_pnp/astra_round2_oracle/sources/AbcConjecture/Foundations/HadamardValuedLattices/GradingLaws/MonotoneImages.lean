module

public import AbcConjecture.Foundations.HadamardValuedLattices.GradingLaws.ConvexOrder

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations.Fil.GradingLaws
open HCone
variable {L : Type*} [RkLat L]

section MapVal
variable {L' : Type*} [RkLat L'] (f : L →o L') (hv : ∀ a, val (f a) = val a) (ht : f ⊤ = ⊤)

include hv in
private theorem val_inf_le (S T : L) : val (S ⊓ T) ≤ val (f S ⊓ f T) :=
  (hv _).ge.trans (val_mono (f.mono.map_inf_le S T))

include hv in
private theorem layer_le (S : L) (y : Fil L) (b : ℝ) : val (S ⊓ y.step b) - (if b ≤ 0 then val S else 0) ≤
    val (f S ⊓ f (y.step b)) - if b ≤ 0 then val (f S) else 0 := by
  rw [hv S]
  exact sub_le_sub_right (val_inf_le f hv _ _) _

private theorem inner_indicator_le_mapVal (S : L) (y : Fil L) : ip (ind S) y ≤ ip (ind (f S)) (mapVal f hv ht y) := by
  rw [inner_indicator_eq_integral, inner_indicator_eq_integral]
  exact integral_mono (integrable_val_inf_step _ _) (integrable_val_inf_step _ _) (layer_le f hv S y)

private theorem layer_inner_le_mapVal (x y : Fil L) (a : ℝ) : ip (ind (x.step a)) y - (if a ≤ 0 then y.mean else 0) ≤
    ip (ind (f (x.step a))) (mapVal f hv ht y) - if a ≤ 0 then (mapVal f hv ht y).mean else 0 := by
  rw [mean_mapVal]
  exact sub_le_sub_right (inner_indicator_le_mapVal f hv ht _ y) _

theorem inner_le_mapVal_and_norm_eq (x y : Fil L) :
    ip x y ≤ ip (mapVal f hv ht x) (mapVal f hv ht y) ∧ nrm (mapVal f hv ht x) = nrm x := by
  refine ⟨?_, (sq_eq_sq₀ (nrm_nonneg _) (nrm_nonneg _)).1 (by rw [nrm_sq_eq, nrm_sq_eq, law_mapVal])⟩
  rw [inner_eq_integral_steps, inner_eq_integral_steps]
  exact integral_mono (integrable_layer _ _) (integrable_layer _ _) (layer_inner_le_mapVal f hv ht x y)

private theorem val_inf_eq_of_inner_le {S : L} {y : Fil L} (h : ip (ind (f S)) (mapVal f hv ht y) ≤ ip (ind S) y) (b : ℝ) :
    val (S ⊓ y.step b) = val (f S ⊓ f (y.step b)) := by
  rw [inner_indicator_eq_integral, inner_indicator_eq_integral] at h
  have ae := ae_eq_of_integral_le (integrable_val_inf_step S y) (integrable_val_inf_step (f S) (mapVal f hv ht y))
    (.of_forall (layer_le f hv S y)) h
  refine eq_of_ae_of_left (ae.mono fun c hc => ?_) (tendsto_val_inf_step_left S y b)
    (tendsto_val_inf_step_left (f S) (mapVal f hv ht y) b)
  simpa only [hv S, sub_left_inj] using hc

theorem jointLaw_mapVal_of_inner_le {x y : Fil L} (h : ip (mapVal f hv ht x) (mapVal f hv ht y) ≤ ip x y) :
    law2 (mapVal f hv ht x) (mapVal f hv ht y) = law2 x y := by
  rw [inner_eq_integral_steps, inner_eq_integral_steps] at h
  have ae := ae_eq_of_integral_le (integrable_layer x y) (integrable_layer (mapVal f hv ht x) (mapVal f hv ht y))
    (.of_forall (layer_inner_le_mapVal f hv ht x y)) h
  refine jointLaw_unique _ _ fun a b => ?_
  rw [jointLaw_Ici_prod_Ici]
  refine val_inf_eq_of_inner_le f hv ht (eq_of_ae_of_left (ae.mono fun c hc => ?_) (tendsto_inner_indicator_step_left x y a)
    (tendsto_inner_indicator_step_left (mapVal f hv ht x) (mapVal f hv ht y) a)).ge b
  simpa only [mean_mapVal, sub_left_inj] using hc

variable (hi : ∀ a b, f (a ⊓ b) = f a ⊓ f b)
include hv hi in
private theorem le_of_map_le {a b : L} (h : f a ≤ f b) : a ≤ b :=
  ValLat.le_of_rel (by rw [ValLat.rel, ← hv, ← hv (a ⊓ b), hi, inf_eq_left.2 h, sub_self])

include hi in
theorem range_mapVal : range (mapVal f hv ht) = {y | ∀ a, y.step a ∈ range f} := by
  refine Subset.antisymm (by rintro _ ⟨x, rfl⟩ a; exact ⟨_, rfl⟩) fun y hy => ?_
  choose s hs using hy
  have inj : Function.Injective f := fun a b e => (le_of_map_le f hv hi e.le).antisymm (le_of_map_le f hv hi e.ge)
  have anti : Antitone s := fun a b hab => le_of_map_le f hv hi (by rw [hs, hs]; exact y.anti hab)
  have lip : ∀ A B : L, B ≤ A → val (f A) - val (f B) ≤ 1 * (val A - val B) :=
    fun A B _ => by rw [hv, hv, one_mul]
  have val_s : ∀ a, val (s a) = val (y.step a) := fun a => by rw [← hs, hv]
  have mass_eq : mass L = mass L' := by rw [mass, mass, ← hv, ht]
  refine ⟨⟨s, anti, fun a => inj ?_, inj ?_, inj ?_, ?_, ?_⟩, Fil.ext (funext hs)⟩
  · have : Nonempty (Iio a) := ⟨⟨a - 1, by simp⟩⟩
    have dir : Directed (· ≥ ·) fun b : Iio a => s b := (anti.comp_monotone (Subtype.mono_coe _)).directed_ge
    rw [hs, y.left, iInf_subtype', iInf_subtype', RkLat.map_iInf_of_directed f.mono lip dir]
    simp only [hs]
  · rw [RkLat.map_iSup_of_directed f.mono lip anti.directed_le, ht]
    simpa only [hs] using y.top
  · rw [RkLat.map_iInf_of_directed f.mono lip anti.directed_ge, map_bot_of_val f hv]
    simpa only [hs] using y.bot
  · simpa only [val_s] using y.sqPos
  · simpa only [val_s, mass_eq] using y.sqNeg
end MapVal

section MapLip
variable {L' : Type*} [RkLat L'] (f : L →o L') (C : ℝ)
  (hv : ∀ a b, b ≤ a → val (f a) - val (f b) ≤ C * (val a - val b)) (ht : f ⊤ = ⊤) (hb : f ⊥ = ⊥)

private theorem ell_mapLip_le (x y : Fil L) {r : ℝ} (hr : 0 ≤ r) :
    ell (mapLip f C hv ht hb x) (mapLip f C hv ht hb y) r ≤ C * ell x y r := by
  rw [ell, ell, ← integral_const_mul]
  refine integral_mono (integrable_rel _ _ r hr) ((integrable_rel x y r hr).const_mul C) fun a => ?_
  exact (sub_le_sub_left (val_mono (f.mono.map_inf_le _ _)) _).trans (hv _ _ inf_le_left)

theorem dist_mapLip_le (x y : Fil L) : dist (mapLip f C hv ht hb x) (mapLip f C hv ht hb y) ≤ √C * dist x y := by
  have pos : 0 ≤ 2 * ∫ r in Ioi (0 : ℝ), (ell x y r + ell y x r) :=
    mul_nonneg zero_le_two (integral_nonneg fun r => add_nonneg
      (integral_nonneg fun _ => ValLat.rel_nonneg _ _) (integral_nonneg fun _ => ValLat.rel_nonneg _ _))
  rw [dist_def, dist_def, ← Real.sqrt_mul' _ pos, mul_left_comm, ← integral_const_mul C]
  refine Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left ?_ zero_le_two)
  refine setIntegral_mono_on ((integrableOn_ell _ _).add (integrableOn_ell _ _))
    (((integrableOn_ell x y).add (integrableOn_ell y x)).const_mul C) measurableSet_Ioi fun r hr => ?_
  rw [mul_add]
  exact add_le_add (ell_mapLip_le f C hv ht hb x y (le_of_lt hr)) (ell_mapLip_le f C hv ht hb y x (le_of_lt hr))

end MapLip

end AbcFoundations.Fil.GradingLaws
