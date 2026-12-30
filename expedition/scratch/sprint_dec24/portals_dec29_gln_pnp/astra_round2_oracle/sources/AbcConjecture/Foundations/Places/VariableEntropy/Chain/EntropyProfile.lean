module

public import AbcConjecture.Foundations.Preliminaries.Filtrations.JointLaws

@[expose] public section

open MeasureTheory Set
noncomputable section
namespace AbcFoundations.LeveledPartitionPartyLevels

structure Profile (E : ℝ) (e : ℝ → ℝ) : Prop where
  anti : Antitone e
  left : ∀ t, ∃ ε > 0, ∀ s ∈ Ioc (t - ε) t, e s = e t
  low : ∃ a, ∀ t ≤ a, e t = E
  high : ∃ b, ∀ t, b ≤ t → e t = 0

def profileQuantile (e : ℝ → ℝ) (h : ℝ) : ℝ := sSup {t | h ≤ e t}

theorem profileQuantile_eq {e : ℝ → ℝ} {h a : ℝ} (ha : ∀ t, h ≤ e t ↔ t ≤ a) : profileQuantile e h = a := by
  rw [profileQuantile, show {t | h ≤ e t} = Iic a from Set.ext ha, csSup_Iic]

namespace Profile
variable {E F G : ℝ} {e e' f f' g g' : ℝ → ℝ}

theorem le (p : Profile E e) (t : ℝ) : e t ≤ E :=
  let ⟨a, ha⟩ := p.low
  (p.anti (min_le_left t a)).trans_eq (ha _ (min_le_right t a))

theorem nonneg (p : Profile E e) (t : ℝ) : 0 ≤ e t :=
  let ⟨b, hb⟩ := p.high
  (hb _ (le_max_right t b)).ge.trans (p.anti (le_max_left t b))

theorem total_nonneg (p : Profile E e) : 0 ≤ E := (p.nonneg 0).trans (p.le 0)

theorem le_profileQuantile_iff (p : Profile E e) {h : ℝ} (hh : h ∈ Ioc 0 E) (t : ℝ) : t ≤ profileQuantile e h ↔ h ≤ e t := by
  obtain ⟨a, ha⟩ := p.low
  obtain ⟨b, hb⟩ := p.high
  have bdd : BddAbove {t | h ≤ e t} := ⟨b, fun s hs => le_of_not_gt fun hbs =>
    hh.1.not_ge (le_of_le_of_eq hs (hb s hbs.le))⟩
  have ne : {t | h ≤ e t}.Nonempty := ⟨a, hh.2.trans_eq (ha a le_rfl).symm⟩
  refine ⟨fun ht => ?_, fun ht => le_csSup bdd ht⟩
  obtain ⟨ε, hε, near⟩ := p.left (profileQuantile e h)
  obtain ⟨s, hs, lt⟩ := exists_lt_of_lt_csSup ne (sub_lt_self (profileQuantile e h) hε)
  exact (le_of_le_of_eq hs (near s ⟨lt, le_csSup bdd hs⟩)).trans (p.anti ht)

theorem antitoneOn_profileQuantile (p : Profile E e) : AntitoneOn (profileQuantile e) (Ioc 0 E) := fun _ h₁ _ h₂ le =>
  (p.le_profileQuantile_iff h₁ _).2 (le.trans ((p.le_profileQuantile_iff h₂ _).1 le_rfl))

theorem aemeasurable_profileQuantile (p : Profile E e) : AEMeasurable (profileQuantile e) (volume.restrict (Ioc 0 E)) :=
  aemeasurable_restrict_of_antitoneOn measurableSet_Ioc p.antitoneOn_profileQuantile

theorem exists_bound (p : Profile E e) : ∃ C, ∀ h ∈ Ioc 0 E, |profileQuantile e h| ≤ C := by
  obtain ⟨a, ha⟩ := p.low
  obtain ⟨b, hb⟩ := p.high
  refine ⟨max |a| |b|, fun h hh => abs_le_max_abs_abs ?_ ?_⟩
  · exact (p.le_profileQuantile_iff hh a).2 (hh.2.trans_eq (ha a le_rfl).symm)
  · exact le_of_not_ge fun le => hh.1.not_ge (((p.le_profileQuantile_iff hh b).1 le).trans_eq (hb b le_rfl))

theorem integrableOn_mul (p : Profile E e) (p' : Profile E e') :
    IntegrableOn (fun h => profileQuantile e h * profileQuantile e' h) (Ioc 0 E) := by
  obtain ⟨C, hC⟩ := p.exists_bound
  obtain ⟨C', hC'⟩ := p'.exists_bound
  refine (integrable_const (C * C')).mono' (p.aemeasurable_profileQuantile.mul p'.aemeasurable_profileQuantile).aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_Ioc fun h hh => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul (hC h hh) (hC' h hh) (abs_nonneg _) ((abs_nonneg _).trans (hC h hh))

theorem intervalIntegrable_mul (p : Profile E e) (p' : Profile E e') :
    IntervalIntegrable (fun h => profileQuantile e h * profileQuantile e' h) volume 0 E :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le p.total_nonneg).2 (p.integrableOn_mul p')

def law (E : ℝ) (e e' : ℝ → ℝ) : Measure (ℝ × ℝ) :=
  (volume.restrict (Ioc 0 E)).map fun h => (profileQuantile e h, profileQuantile e' h)

instance : IsFiniteMeasure (law E e e') := by unfold law; infer_instance

theorem law_quadrant (p : Profile E e) (p' : Profile E e') (s t : ℝ) :
    (law E e e').real (Ici s ×ˢ Ici t) = min (e s) (e' t) := by
  have quad : MeasurableSet (Ici s ×ˢ Ici t) := measurableSet_Ici.prod measurableSet_Ici
  have pre : (fun h => (profileQuantile e h, profileQuantile e' h)) ⁻¹' (Ici s ×ˢ Ici t) ∩ Ioc 0 E = Ioc 0 (min (e s) (e' t)) := by
    ext h
    simp only [mem_inter_iff, mem_preimage, mem_prod, mem_Ici, mem_Ioc, le_min_iff]
    constructor
    · rintro ⟨⟨h₁, h₂⟩, hh⟩
      exact ⟨hh.1, (p.le_profileQuantile_iff hh s).1 h₁, (p'.le_profileQuantile_iff hh t).1 h₂⟩
    · rintro ⟨h₀, h₁, h₂⟩
      have hh : h ∈ Ioc 0 E := ⟨h₀, h₁.trans (p.le s)⟩
      exact ⟨⟨(p.le_profileQuantile_iff hh s).2 h₁, (p'.le_profileQuantile_iff hh t).2 h₂⟩, hh⟩
  rw [measureReal_def, law, Measure.map_apply_of_aemeasurable (p.aemeasurable_profileQuantile.prodMk p'.aemeasurable_profileQuantile) quad,
    Measure.restrict_apply' measurableSet_Ioc, pre, Real.volume_Ioc, sub_zero,
    ENNReal.toReal_ofReal (le_min (p.nonneg s) (p'.nonneg t))]

theorem integrable_law (p : Profile E e) (p' : Profile E e') :
    Integrable (fun z : ℝ × ℝ => z.1 * z.2) (law E e e') :=
  (integrable_map_measure (by fun_prop) (p.aemeasurable_profileQuantile.prodMk p'.aemeasurable_profileQuantile)).2 (p.integrableOn_mul p')

theorem integral_law (p : Profile E e) (p' : Profile E e') :
    ∫ z, z.1 * z.2 ∂law E e e' = ∫ h in (0 : ℝ)..E, profileQuantile e h * profileQuantile e' h := by
  rw [law, integral_map (p.aemeasurable_profileQuantile.prodMk p'.aemeasurable_profileQuantile) (by fun_prop),
    intervalIntegral.integral_of_le p.total_nonneg]

theorem integral_add (pe : Profile E e) (pe' : Profile E e') (pf : Profile F f) (pf' : Profile F f')
    (pg : Profile G g) (pg' : Profile G g') (h : ∀ s t, min (g s) (g' t) = min (e s) (e' t) + min (f s) (f' t)) :
    ∫ h in (0 : ℝ)..G, profileQuantile g h * profileQuantile g' h =
      (∫ h in (0 : ℝ)..E, profileQuantile e h * profileQuantile e' h) + ∫ h in (0 : ℝ)..F, profileQuantile f h * profileQuantile f' h := by
  have sum : law G g g' = law E e e' + law F f f' := Fil.measure_ext_quadrant fun s t => by
    rw [measureReal_add_apply, pg.law_quadrant pg', pe.law_quadrant pe', pf.law_quadrant pf', h]
  rw [← pg.integral_law pg', ← pe.integral_law pe', ← pf.integral_law pf', sum,
    integral_add_measure (pe.integrable_law pe') (pf.integrable_law pf')]

theorem integral_sq_add (pe : Profile E e) (pf : Profile F f) (pg : Profile G g) (h : ∀ t, g t = e t + f t) :
    ∫ h in (0 : ℝ)..G, profileQuantile g h * profileQuantile g h =
      (∫ h in (0 : ℝ)..E, profileQuantile e h * profileQuantile e h) + ∫ h in (0 : ℝ)..F, profileQuantile f h * profileQuantile f h := by
  refine integral_add pe pe pf pf pg pg fun s t => ?_
  rcases le_total s t with st | st
  · rw [min_eq_right (pg.anti st), min_eq_right (pe.anti st), min_eq_right (pf.anti st), h]
  · rw [min_eq_left (pg.anti st), min_eq_left (pe.anti st), min_eq_left (pf.anti st), h]

theorem eq_of_integral_sq_eq_zero (p : Profile E e) (h : ∫ h in (0 : ℝ)..E, profileQuantile e h * profileQuantile e h = 0) :
    (∀ t, 0 < t → e t = 0) ∧ ∀ t ≤ 0, e t = E := by
  rw [intervalIntegral.integral_of_le p.total_nonneg, setIntegral_eq_zero_iff_of_nonneg_ae
    (.of_forall fun _ => mul_self_nonneg _) (p.integrableOn_mul p)] at h
  have null : ∀ a b, 0 ≤ a → b ≤ E → (∀ r ∈ Ioc a b, profileQuantile e r ≠ 0) → b ≤ a := fun a b ha hb ne => by
    have : volume (Ioc a b) = 0 := by
      refine measure_mono_null (fun r hr => ?_) ((ae_restrict_iff' measurableSet_Ioc).1 h)
      exact fun zero => ne r hr (mul_self_eq_zero.1 (zero ⟨ha.trans_lt hr.1, hr.2.trans hb⟩))
    rw [Real.volume_Ioc, ENNReal.ofReal_eq_zero] at this
    linarith
  refine ⟨fun t ht => le_antisymm (null 0 _ le_rfl (p.le t) fun r hr => ?_) (p.nonneg t), fun t ht => ?_⟩
  · exact (ht.trans_le ((p.le_profileQuantile_iff ⟨hr.1, hr.2.trans (p.le t)⟩ t).2 hr.2)).ne'
  · obtain ⟨ε, hε, near⟩ := p.left t
    rw [← near (t - ε / 2) ⟨by linarith, by linarith⟩]
    refine le_antisymm (p.le _) (null _ _ (p.nonneg _) le_rfl fun r hr zero => hr.1.not_ge ?_)
    exact (p.le_profileQuantile_iff ⟨(p.nonneg _).trans_lt hr.1, hr.2⟩ _).1 (by rw [zero]; linarith)

theorem integral_sub_sq (p : Profile E e) (p' : Profile E e') (c : ℝ) :
    ∫ h in (0 : ℝ)..E, (c * profileQuantile e h - profileQuantile e' h) ^ 2 = c ^ 2 * (∫ h in (0 : ℝ)..E, profileQuantile e h * profileQuantile e h) +
      (∫ h in (0 : ℝ)..E, profileQuantile e' h * profileQuantile e' h) - 2 * c * ∫ h in (0 : ℝ)..E, profileQuantile e h * profileQuantile e' h := by
  have i₁ := (p.intervalIntegrable_mul p).const_mul (c ^ 2)
  have i₂ := p'.intervalIntegrable_mul p'
  have i₃ := (p.intervalIntegrable_mul p').const_mul (2 * c)
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add i₁ i₂, ← intervalIntegral.integral_sub (i₁.add i₂) i₃]
  exact intervalIntegral.integral_congr fun h _ => by ring

theorem integral_mul_sq_le (p : Profile E e) (p' : Profile E e') :
    (∫ h in (0 : ℝ)..E, profileQuantile e h * profileQuantile e' h) ^ 2 ≤
      (∫ h in (0 : ℝ)..E, profileQuantile e h * profileQuantile e h) * ∫ h in (0 : ℝ)..E, profileQuantile e' h * profileQuantile e' h := by
  have := discrim_le_zero (a := ∫ h in (0 : ℝ)..E, profileQuantile e h * profileQuantile e h)
    (b := -2 * ∫ h in (0 : ℝ)..E, profileQuantile e h * profileQuantile e' h) (c := ∫ h in (0 : ℝ)..E, profileQuantile e' h * profileQuantile e' h)
    fun c => by
      have nonneg : 0 ≤ ∫ h in (0 : ℝ)..E, (c * profileQuantile e h - profileQuantile e' h) ^ 2 :=
        intervalIntegral.integral_nonneg p.total_nonneg fun _ _ => sq_nonneg _
      rw [p.integral_sub_sq p'] at nonneg
      linarith
  rw [discrim] at this
  linarith

end Profile
end AbcFoundations.LeveledPartitionPartyLevels
