module

public import AbcConjecture.Foundations.HadamardValuedLattices.Filtration

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal
noncomputable section
namespace AbcFoundations.FilConstructors
open ValLat RkLat

structure Tail (w : ℝ → ℝ) : Prop where
  lim : Tendsto w atTop (𝓝 0)
  int : ∃ r, IntegrableOn (fun a => a * w a) (Ioi r)

theorem Tail.zero : Tail fun _ => 0 := ⟨tendsto_const_nhds, 0, by simp⟩

theorem Tail.add {u w : ℝ → ℝ} (hu : Tail u) (hw : Tail w) : Tail fun a => u a + w a := by
  obtain ⟨r, hr⟩ := hu.int
  obtain ⟨t, ht⟩ := hw.int
  refine ⟨by simpa using hu.lim.add hw.lim, max r t, ?_⟩
  simp only [mul_add]
  exact (hr.mono_set (Ioi_subset_Ioi (le_max_left r t))).add (ht.mono_set (Ioi_subset_Ioi (le_max_right r t)))

theorem Tail.const_mul {w : ℝ → ℝ} (hw : Tail w) (C : ℝ) : Tail fun a => C * w a := by
  obtain ⟨r, hr⟩ := hw.int
  refine ⟨by simpa using hw.lim.const_mul C, r, ?_⟩
  simp only [mul_left_comm _ C]
  exact hr.const_mul C

theorem Tail.div {w : ℝ → ℝ} (hw : Tail w) {k : ℝ} (hk : 0 < k) : Tail fun a => w (a / k) := by
  obtain ⟨r, hr⟩ := hw.int
  refine ⟨hw.lim.comp (tendsto_id.atTop_div_const hk), r * k, ?_⟩
  have h := (integrableOn_Ioi_comp_mul_right_iff (fun a => a * w a) (r * k) (inv_pos.2 hk)).2
    (by rwa [mul_inv_cancel_right₀ hk.ne'])
  refine IntegrableOn.congr_fun (h.const_mul k) (fun a _ => ?_) measurableSet_Ioi
  simp only [div_eq_mul_inv]
  field_simp

theorem Tail.integrableOn_of_le {v w : ℝ → ℝ} (hw : Tail w) (anti : Antitone v) (nonneg : ∀ a, 0 ≤ v a)
    (le : ∀ᶠ a in atTop, v a ≤ w a) : IntegrableOn (fun a => a * v a) (Ioi 0) := by
  obtain ⟨r, hr⟩ := hw.int
  obtain ⟨t, ht⟩ := eventually_atTop.1 le
  set R := max 0 (max r t)
  have hR : 0 ≤ R := le_max_left _ _
  have hrR : r ≤ R := (le_max_left _ _).trans (le_max_right _ _)
  have htR : t ≤ R := (le_max_right _ _).trans (le_max_right _ _)
  have near : IntegrableOn (fun a => a * v a) (Icc 0 R) :=
    ((anti.antitoneOn _).integrableOn_isCompact isCompact_Icc).continuousOn_mul continuousOn_id isCompact_Icc
  have far : IntegrableOn (fun a => a * v a) (Ioi R) := by
    refine Integrable.mono' (hr.mono_set (Ioi_subset_Ioi hrR))
      (measurable_id.mul anti.measurable).aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ioi fun a ha => ?_)
    have ha₀ : 0 ≤ a := hR.trans (le_of_lt ha)
    rw [Real.norm_of_nonneg (mul_nonneg ha₀ (nonneg a))]
    exact mul_le_mul_of_nonneg_left (ht a (htR.trans (le_of_lt ha))) ha₀
  refine (near.union far).mono_set fun a ha => ?_
  rcases le_or_gt a R with h | h
  · exact Or.inl ⟨le_of_lt ha, h⟩
  · exact Or.inr h

variable {L : Type*} [RkLat L]

theorem integrableOn_neg_iff (v : ℝ → ℝ) :
    IntegrableOn (fun a => a * v a) (Iio 0) ↔ IntegrableOn (fun a => a * v (-a)) (Ioi 0) := by
  constructor
  · intro h
    rw [← neg_zero] at h
    simpa using h.comp_neg_Ioi.neg
  · intro h
    rw [← neg_zero] at h
    simpa using h.comp_neg_Iio.neg

theorem tail_hi (x : Fil L) : Tail fun a => val (x.step a) := by
  refine ⟨?_, 0, x.sqPos⟩
  have := tendsto_val_iInf x.anti
  rwa [x.bot, val_bot] at this

theorem tail_lo (x : Fil L) : Tail fun a => mass L - val (x.step (-a)) := by
  refine ⟨?_, 0, (integrableOn_neg_iff _).1 x.sqNeg⟩
  have mono : Monotone fun a => x.step (-a) := fun a b h => x.anti (neg_le_neg h)
  have top : ⨆ a, x.step (-a) = ⊤ := by rw [← x.top]; exact neg_surjective.iSup_comp x.step
  have := (tendsto_val_iSup mono).const_sub (mass L)
  rwa [top, mass, sub_self] at this

def LeftCont (s : ℝ → L) : Prop := ∀ a, ⨅ b ∈ Iio a, s b ≤ s a

theorem isFil_of_tails {s : ℝ → L} (anti : Antitone s) (left : LeftCont s) {u w : ℝ → ℝ} (hu : Tail u)
    (hw : Tail w) (hi : ∀ᶠ a in atTop, val (s a) ≤ u a) (lo : ∀ᶠ a in atTop, mass L - val (s (-a)) ≤ w a) :
    IsFil s where
  anti := anti
  left a := le_antisymm (le_iInf₂ fun _ hb => anti (le_of_lt hb)) (left a)
  top := by
    refine eq_top_of_val (sub_nonpos.1 (ge_of_tendsto hw.lim (lo.mono fun a ha => le_trans ?_ ha)))
    exact sub_le_sub_left (val_mono (le_iSup s (-a))) _
  bot := eq_bot_of_val (ge_of_tendsto hu.lim (hi.mono fun a ha => (val_mono (iInf_le s a)).trans ha))
  sqPos := hu.integrableOn_of_le (fun _ _ h => val_mono (anti h)) (fun _ => val_nonneg _) hi
  sqNeg := (integrableOn_neg_iff fun a => mass L - val (s a)).2 <|
    hw.integrableOn_of_le (fun _ _ h => sub_le_sub_left (val_mono (anti (neg_le_neg h))) _)
      (fun _ => sub_nonneg.2 (val_le_mass _)) lo

theorem isFil_of_squeeze {s : ℝ → L} (anti : Antitone s) (left : LeftCont s) (x y : Fil L) {k : ℝ} (hk : 0 < k)
    (hi : ∀ᶠ a in atTop, s a ≤ x.step (a / k)) (lo : ∀ᶠ a in atTop, y.step (-(a / k)) ≤ s (-a)) : IsFil s :=
  isFil_of_tails anti left ((tail_hi x).div hk) ((tail_lo y).div hk) (hi.mono fun _ h => val_mono h)
    (lo.mono fun _ h => sub_le_sub_left (val_mono h) _)

theorem isFil_of_bounded {s : ℝ → L} (anti : Antitone s) (left : LeftCont s)
    (hi : ∀ᶠ a in atTop, s a = ⊥) (lo : ∀ᶠ a in atTop, s (-a) = ⊤) : IsFil s :=
  isFil_of_tails anti left .zero .zero (hi.mono fun _ h => by rw [h, val_bot])
    (lo.mono fun _ h => by rw [h, mass, sub_self])

theorem leftCont_of_eventually {s : ℝ → L} (h : ∀ a, ∀ᶠ b in 𝓝[<] a, s b ≤ s a) : LeftCont s := fun a => by
  obtain ⟨b, hb, hba⟩ := ((h a).and self_mem_nhdsWithin).exists
  exact iInf₂_le_of_le b hba hb

theorem eventually_le_iff (a c : ℝ) : ∀ᶠ b in 𝓝[<] a, b ≤ c ↔ a ≤ c := by
  rcases le_or_gt a c with h | h
  · filter_upwards [self_mem_nhdsWithin] with b hb
    exact iff_of_true ((le_of_lt hb).trans h) h
  · filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds h)] with b hb
    exact iff_of_false (not_le.2 hb) h.not_ge

theorem le_step (x : Fil L) {S : L} {a : ℝ} (h : ∀ b < a, S ≤ x.step b) : S ≤ x.step a := by
  rw [x.left a]
  exact le_iInf₂ h

theorem directed_Iio (x : Fil L) (a : ℝ) : Directed (· ≥ ·) fun b : Iio a => x.step b :=
  Antitone.directed_ge fun _ _ h => x.anti h

theorem step_eq_iInf_Iio (x : Fil L) (a : ℝ) : x.step a = ⨅ b : Iio a, x.step b := by
  rw [x.left a, iInf_subtype']

theorem isFil_relevel (x : Fil L) {g : ℝ → ℝ} (mono : Monotone g) (left : ∀ a, ∀ b < g a, ∃ c < a, b ≤ g c)
    {k : ℝ} (hk : 0 < k) (hi : ∀ᶠ a in atTop, a / k ≤ g a) (lo : ∀ᶠ a in atTop, g (-a) ≤ -(a / k)) :
    IsFil fun a => x.step (g a) := by
  refine isFil_of_squeeze (x.anti.comp_monotone mono) (fun a => le_step x fun b hb => ?_) x x hk
    (hi.mono fun _ h => x.anti h) (lo.mono fun _ h => x.anti h)
  obtain ⟨c, hc, hbc⟩ := left a b hb
  exact iInf₂_le_of_le c hc (x.anti hbc)

end AbcFoundations.FilConstructors
