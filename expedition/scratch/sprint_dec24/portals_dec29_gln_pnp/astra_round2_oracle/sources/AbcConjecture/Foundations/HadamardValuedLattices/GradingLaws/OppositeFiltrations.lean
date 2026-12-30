module

public import AbcConjecture.Foundations.HadamardValuedLattices.GradingLaws.ConvexOrder
public import AbcConjecture.Foundations.HadamardValuedLattices.ConeOpposite

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations.Fil.GradingLaws
open HCone
variable {L : Type*} [RkLat L]

variable {x x' : Fil L}

theorem opp_iff_ae : Opp x x' ↔ ∀ᵐ p ∂law2 x x', p.1 + p.2 = 0 := by
  constructor
  · intro h
    have zero : ∀ᵐ a ∂(0 : Fil L).law, a ∈ Icc (-0 : ℝ) 0 :=
      ae_mem_range (const_step_of_le (by simp)) fun a ha => const_step_of_lt ha
    rw [← h, law_box] at zero
    filter_upwards [ae_of_ae_map (by fun_prop) zero] with p hp using by simpa using hp
  · intro h
    refine nrm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 ?_)
    rw [nrm_sq_eq, law_box, integral_map (by fun_prop) (by fun_prop)]
    exact integral_eq_zero_of_ae (h.mono fun p hp => by simp [hp])

theorem jointLaw_of_opposite (h : Opp x x') : law2 x x' = x.law.map fun a => (a, -a) := by
  rw [← map_fst_jointLaw x x', Measure.map_map (by fun_prop) measurable_fst]
  refine Measure.map_id.symm.trans (Measure.map_congr ?_)
  filter_upwards [opp_iff_ae.1 h] with p hp using Prod.ext rfl (eq_neg_of_add_eq_zero_right hp)

theorem opp_law (h : Opp x x') : x'.law = x.law.map Neg.neg := by
  rw [← map_snd_jointLaw x x', jointLaw_of_opposite h, Measure.map_map measurable_snd (by fun_prop)]
  rfl

theorem opp_mean (h : Opp x x') : x'.mean = -x.mean := by
  rw [mean, opp_law h, integral_map (by fun_prop) (by fun_prop), integral_neg, mean]

theorem opp_val_inf (h : Opp x x') (a b : ℝ) : val (x.step a ⊓ x'.step (-b)) = x.law.real (Icc a b) := by
  rw [← jointLaw_Ici_prod_Ici, jointLaw_of_opposite h, map_measureReal_apply (by fun_prop) (measurableSet_Ici.prod measurableSet_Ici)]
  congr 1
  ext s
  simp [Prod.le_def]

theorem opp_mass_le (h : Opp x x') (a : ℝ) : mass L ≤ val (x.step a) + val (x'.step (-a)) := by
  have e : val (x'.step (-a)) = x.law.real (Iic a) := by
    rw [← law_Ici, opp_law h, map_measureReal_apply (by fun_prop) measurableSet_Ici]
    congr 1
    ext s
    simp
  have := measureReal_mono (μ := x.law) (Iio_subset_Iic_self (a := a))
  rw [law_Iio] at this
  linarith

theorem opp_disjoint (h : Opp x x') {a b : ℝ} (hab : x.law (Icc a b) = 0) : x.step a ⊓ x'.step (-b) = ⊥ :=
  RkLat.eq_bot_of_val (by rw [opp_val_inf h, Measure.real, hab, ENNReal.toReal_zero])

private theorem val_sup_of_disjoint {S T : L} (h : S ⊓ T = ⊥) : val (S ⊔ T) = val S + val T := by
  rw [← ValLat.modular, h, RkLat.val_bot, add_zero]

theorem opp_isCompl (h : Opp x x') {a : ℝ} (ha : x.law {a} = 0) : IsCompl (x.step a) (x'.step (-a)) := by
  have dis := opp_disjoint h (a := a) (b := a) (by rwa [Icc_self])
  exact .of_eq dis (RkLat.eq_top_of_val (by rw [val_sup_of_disjoint dis]; exact opp_mass_le h a))

theorem opp_isCompl' (h : Opp x x') (a : ℝ) : IsCompl (x.step a) (⨆ b ∈ Ioi (-a), x'.step b) := by
  have dis : ∀ c < a, x.step a ⊓ x'.step (-c) = ⊥ := fun c hc =>
    opp_disjoint h (by rw [Icc_eq_empty hc.not_ge, measure_empty])
  refine .of_eq ?_ (RkLat.eq_top_of_val ?_)
  · have : Nonempty (Ioi (-a)) := ⟨⟨-a + 1, by simp⟩⟩
    have dir : Directed (· ≤ ·) fun b : Ioi (-a) => x'.step b :=
      (x'.anti.comp_monotone (Subtype.mono_coe _)).directed_le
    rw [iSup_subtype', RkLat.inf_iSup_of_directed dir]
    exact iSup_eq_bot.2 fun b => by simpa using dis (-b) (neg_lt.1 b.2)
  · rw [← add_le_add_iff_right (val (x.step a))]
    refine le_of_ae_of_left (f := fun _ => mass L + val (x.step a)) (.of_forall fun c hc => ?_) tendsto_const_nhds
      ((tendsto_val_step_left x a).const_add _)
    have h₁ := val_sup_of_disjoint (dis c hc)
    have h₂ := val_mono (sup_le_sup_left
      (le_iSup₂ (f := fun b (_ : b ∈ Ioi (-a)) => x'.step b) (-c) (neg_lt_neg hc)) (x.step a))
    linarith [opp_mass_le h c]

private theorem ae_xor {a b : ℝ} (h : IsCompl (x.step a) (x'.step b)) :
    ∀ᵐ p ∂law2 x x', ¬(a ≤ p.1 ∧ b ≤ p.2) ∧ (a ≤ p.1 ∨ b ≤ p.2) := by
  have meet : (law2 x x').real (Ici a ×ˢ Ici b) = 0 := by rw [jointLaw_Ici_prod_Ici, h.inf_eq_bot, RkLat.val_bot]
  have m₁ : MeasurableSet (Ici a ×ˢ (univ : Set ℝ)) := measurableSet_Ici.prod .univ
  have m₂ : MeasurableSet ((univ : Set ℝ) ×ˢ Ici b) := .prod .univ measurableSet_Ici
  have join : (law2 x x').real (Ici a ×ˢ univ ∪ univ ×ˢ Ici b)ᶜ = 0 := by
    have e := measureReal_union_add_inter (μ := law2 x x') (s := Ici a ×ˢ univ) m₂
    rw [prod_inter_prod, inter_univ, univ_inter, meet, jointLaw_Ici_prod_univ, jointLaw_univ_prod_Ici,
      ← val_sup_of_disjoint h.inf_eq_bot, h.sup_eq_top, add_zero] at e
    rw [measureReal_compl (m₁.union m₂), e, jointLaw_univ, mass, sub_self]
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 ((measureReal_eq_zero_iff).1 meet),
    measure_eq_zero_iff_ae_notMem.1 ((measureReal_eq_zero_iff).1 join)] with p h₁ h₂
  exact ⟨h₁, (not_not.1 h₂).imp And.left And.right⟩

theorem opp_of_isCompl {D : Set ℝ} (hD : Dense D) (h : ∀ a ∈ D, IsCompl (x.step a) (x'.step (-a))) : Opp x x' := by
  obtain ⟨E, sub, count, hE⟩ := hD.exists_countable_dense_subset
  refine opp_iff_ae.2 ?_
  filter_upwards [(ae_ball_iff count).2 fun a ha => ae_xor (h a (sub ha))] with p hp
  rcases lt_trichotomy (-p.2) p.1 with hlt | heq | hlt
  · obtain ⟨a, ha, h₁, h₂⟩ := hE.exists_between hlt
    exact absurd ⟨h₂.le, by linarith⟩ (hp a ha).1
  · linarith
  · obtain ⟨a, ha, h₁, h₂⟩ := hE.exists_between hlt
    rcases (hp a ha).2 with h₃ | h₃ <;> linarith

theorem opp_comp (h : Opp x x') (φ : ℝ → ℝ) (hφ : Lev φ) (hφ' : Lev fun a => -φ (-a)) :
    Opp (comp φ hφ x) (comp _ hφ' x') := by
  have meas : Measurable fun p : ℝ × ℝ => (φ p.1, -φ (-p.2)) :=
    (hφ.mono.measurable.comp measurable_fst).prodMk (hφ'.mono.measurable.comp measurable_snd)
  rw [opp_iff_ae, law2_comp, ae_map_iff meas.aemeasurable (measurableSet_eq_fun (by fun_prop) measurable_const)]
  filter_upwards [opp_iff_ae.1 h] with p hp
  rw [neg_eq_of_add_eq_zero_left hp, add_neg_cancel]

theorem ae_law_singleton (x : Fil L) : ∀ᵐ a, x.law {a} = 0 := by
  have count : {a | 0 < x.law {a}}.Countable :=
    Measure.countable_meas_pos_of_disjoint_iUnion (fun a => measurableSet_singleton a)
      fun _ _ h => disjoint_singleton.2 h
  filter_upwards [count.ae_notMem volume] with a ha using nonpos_iff_eq_zero.1 (not_lt.1 ha)

end AbcFoundations.Fil.GradingLaws
