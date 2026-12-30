module

public import AbcConjecture.Foundations.Preliminaries.Filtrations.Associativity
public import AbcConjecture.Foundations.Preliminaries.Filtrations.Finite
public import AbcConjecture.Foundations.Preliminaries.Filtrations.MeanIntegral

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
namespace Fil
open HCone ValLat
variable {L : Type*} [RkLat L] {x x' n n' y : Fil L} {S T : L}

theorem Opp.keeps_swap (hx : Opp x x') (hn : Opp n n') (h : Keeps n n' x) (h' : Keeps n n' x') :
    Keeps x x' n ∧ Keeps x x' n' := by
  rw [hn.keeps_iff, coneInner_comm x, coneInner_comm x] at h
  rw [hn.keeps_iff, coneInner_comm x', coneInner_comm x'] at h'
  rw [hx.keeps_iff, hx.keeps_iff]
  constructor <;> linarith [hx.ip_add_ip_nonpos n, hx.ip_add_ip_nonpos n']

theorem Opp.keepsSub_sup_inf (h : Opp x x') (hS : KeepsSub x x' S) (hT : KeepsSub x x' T) :
    KeepsSub x x' (S ⊔ T) ∧ KeepsSub x x' (S ⊓ T) := by
  unfold KeepsSub at *
  constructor <;> linarith [h.ip_add_ip_nonpos (ind (S ⊔ T)), h.ip_add_ip_nonpos (ind (S ⊓ T)), inner_ind_supermodular x S T,
    inner_ind_supermodular x' S T]

theorem keepsSub_bot (x x' : Fil L) : KeepsSub x x' ⊥ := by simp [KeepsSub, ind_bot]

theorem Opp.mean_add (h : Opp x x') : x.mean + x'.mean = 0 := by rw [← mean_box, h, mean_zero]

theorem Opp.keepsSub_top (h : Opp x x') : KeepsSub x x' ⊤ := by
  simpa [KeepsSub, ind_top, inner_const_left] using h.mean_add

theorem Opp.keepsSub_finsetSup (h : Opp x x') {J : Type*} (s : Finset J) {A : J → L}
    (hA : ∀ j ∈ s, KeepsSub x x' (A j)) : KeepsSub x x' (s.sup A) :=
  Finset.sup_induction (keepsSub_bot x x') (fun _ a _ b => (h.keepsSub_sup_inf a b).1) hA

theorem KeepsSub.smul (h : KeepsSub x x' S) (c : ℝ≥0) : KeepsSub (c • x) (c • x') S := by
  rw [KeepsSub, coneInner_smul_right, coneInner_smul_right, ← mul_add, h, mul_zero]

theorem Opp.eq_of_keeps (h : Opp x x') (h' : Opp x y) (hy : Keeps x x' y) : y = x' :=
  h.cancel hy h.keeps_right (Eq.trans h'.symm (Eq.symm h.symm))

theorem Opp.inf_step (h : Opp x x') {a b : ℝ} (hab : 0 < a + b) : x.step a ⊓ x'.step b = ⊥ := by
  have := inf_le_box_step x x' a b
  rwa [h, zero_def, const_step_of_lt hab, le_bot_iff] at this

theorem opp_of_inf_step (h : ∀ a b, 0 < a + b → x.step a ⊓ x'.step b = ⊥) (hm : 0 ≤ x.mean + x'.mean) : Opp x x' := by
  refine box_eq_of_levels (fun a b => ?_) (by rwa [mean_zero])
  rcases le_or_gt (a + b) 0 with hab | hab
  · rw [zero_def, const_step_of_le hab]; exact le_top
  · rw [h a b hab]; exact bot_le

theorem Opp.addConst (h : Opp x x') (c : ℝ) : Opp (x.addConst c) (x'.addConst (-c)) :=
  opp_of_inf_step (fun a b hab => h.inf_step (by linarith))
    (by rw [mean_addConst, mean_addConst]; linarith [h.mean_add])

theorem Opp.dist_eq (hx : Opp x x') (hn : Opp n n') (h : Keeps n n' x') (h' : Keeps x x' n) :
    dist x' n' = dist x n := by
  rw [hn.keeps_iff] at h
  rw [hx.keeps_iff, coneInner_comm n, coneInner_comm n] at h'
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, dist_sq_eq, dist_sq_eq, (opp_nrm hx).1, (opp_nrm hn).1]
  linarith

theorem smul_clip {c : ℝ≥0} (hc : c ≠ 0) (A : ℝ≥0) (x : Fil L) : (c • x).clip (c * A) = c • x.clip A := by
  have hc' : (0 : ℝ) < c := by positivity
  ext a
  rw [step_clip_eq_ite, smul_step hc, smul_step hc, step_clip_eq_ite]
  refine if_congr ?_ rfl (if_congr ?_ rfl rfl) <;> rw [div_le_iff₀' hc', NNReal.coe_mul]
  rw [mul_neg]

theorem dist_le_of_within_of_d1 {R η : ℝ} (hR : 0 ≤ R) (hx : Within x R) (hy : Within y R)
    (h : ∀ a, d1 (x.step a) (y.step a) ≤ η) : dist x y ≤ 2 * R * √η := by
  have hη : 0 ≤ η := (d1_nonneg _ _).trans (h 0)
  have int : Integrable (fun p : ℝ × ℝ => p.1 - p.2) (law2 x y) := (integrable_fst x y).sub (integrable_snd x y)
  have int' : Integrable (fun p : ℝ × ℝ => p.2 - p.1) (law2 x y) := (integrable_snd x y).sub (integrable_fst x y)
  have swap : ∫ p, max (p.2 - p.1) 0 ∂law2 x y = ∫ a, rel (y.step a) (x.step a) := by
    rw [← integral_posPart_sub, jointLaw_swap x y, integral_map measurable_swap.aemeasurable (by fun_prop)]
    rfl
  have abs : ∫ p, |p.1 - p.2| ∂law2 x y = ∫ a, d1 (x.step a) (y.step a) := by
    simp only [d1_eq]
    rw [integral_add (integrable_rel_step x y) (integrable_rel_step y x), ← swap, ← integral_posPart_sub,
      ← integral_add int.pos_part int'.pos_part]
    congr 1
    ext p
    rw [← neg_sub p.1 p.2, max_zero_add_max_neg_zero_eq_abs_self]
  have bound : ∫ a, d1 (x.step a) (y.step a) ≤ 2 * R * η := by
    have e : ∫ a, (Ioc (-R) R).indicator (fun _ => η) a = 2 * R * η := by
      rw [integral_indicator measurableSet_Ioc, setIntegral_const, Real.volume_real_Ioc_of_le (by linarith),
        smul_eq_mul]
      ring
    rw [← e]
    refine integral_mono_of_nonneg (ae_of_all _ fun a => d1_nonneg _ _)
      ((integrable_indicator_iff measurableSet_Ioc).2 (by simp)) (ae_of_all _ fun a => ?_)
    by_cases ha : a ∈ Ioc (-R) R
    · simpa only [indicator_of_mem ha] using h a
    · simp only [indicator_of_notMem ha]
      rcases not_and_or.1 ha with l | l
      · rw [hx.low a (not_lt.1 l), hy.low a (not_lt.1 l), d1_self]
      · rw [hx.high a (not_le.1 l), hy.high a (not_le.1 l), d1_self]
  refine (sq_le_sq₀ dist_nonneg (by positivity)).1 ((dist_sq_le_of_within hx hy).1.trans ?_)
  rw [abs, mul_pow, Real.sq_sqrt hη, sq, mul_assoc (2 * R)]
  exact mul_le_mul_of_nonneg_left bound (by positivity)

theorem dist_le_dist_clip_add_of_d1_step_le {η : ℝ} (h : ∀ a, d1 (x.step a) (y.step a) ≤ η) (A : ℝ≥0) :
    dist x y ≤ dist x (x.clip A) + dist y (y.clip A) + 2 * A * √η := by
  have near : dist (x.clip A) (y.clip A) ≤ 2 * A * √η :=
    dist_le_of_within_of_d1 A.2 (within_clip_self x A) (within_clip_self y A) fun a => by
      rw [step_clip_eq_ite, step_clip_eq_ite]
      split_ifs
      exacts [(d1_self _).trans_le ((d1_nonneg _ _).trans (h a)), h a,
        (d1_self _).trans_le ((d1_nonneg _ _).trans (h a))]
  linarith [dist_triangle4 x (x.clip A) (y.clip A) y, dist_comm y (y.clip A)]

theorem dist_clip_eq_of_law_eq₂ {L' : Type*} [RkLat L'] {y : Fil L'} (h : x.law = y.law) (A : ℝ≥0) :
    dist x (x.clip A) = dist y (y.clip A) := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, dist_clip_sq, dist_clip_sq, h]

section Map
variable {L' : Type*} [RkLat L'] (f : L →o L') (hv : ∀ a, val (f a) = val a) (ht : f ⊤ = ⊤)

theorem inner_indicator_step_mapVal {V : Fil L} (h : ip (mapVal f hv ht V) (mapVal f hv ht y) ≤ ip V y) (a : ℝ) :
    ip (ind (f (V.step a))) (mapVal f hv ht y) = ip (ind (V.step a)) y := by
  rw [← mapVal_step f hv ht, inner_indicator_step_eq_integral, inner_indicator_step_eq_integral, law2_mapVal_of_inner f hv ht h]

theorem inner_mapVal_of_steps {V : Fil L} (h : ip (mapVal f hv ht V) (mapVal f hv ht y) ≤ ip V y)
    (hx : ∀ a, x.step a = ⊤ ∨ x.step a = ⊥ ∨ ∃ b, x.step a = V.step b) :
    ip (mapVal f hv ht x) (mapVal f hv ht y) = ip x y := by
  rw [inner_eq_integral_steps₂, inner_eq_integral_steps₂ x y, mean_mapVal]
  congr 1
  ext a
  congr 1
  rcases hx a with e | e | ⟨b, e⟩ <;> rw [mapVal_step, e]
  · rw [ht, ind_top, ind_top, inner_const_left, inner_const_left, mean_mapVal]
  · rw [map_bot_of_val f hv, ind_bot, ind_bot, coneInner_zero_left, coneInner_zero_left]
  · exact inner_indicator_step_mapVal f hv ht h b
end Map

end Fil
end AbcFoundations
