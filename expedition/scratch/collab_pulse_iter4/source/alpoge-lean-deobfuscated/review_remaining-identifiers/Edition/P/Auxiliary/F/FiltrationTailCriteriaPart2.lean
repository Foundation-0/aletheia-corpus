/- Reading edition
Defines integrable vanishing tails and left-infimum continuity for real-indexed lattice
families, proving that antitone left-continuous families with controlled tails are
filtrations, plus reparametrization criteria.
-/

module

public import P.Auxiliary.F.FiltrationsOnValuedLattices

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal
noncomputable section
namespace AuxiliaryTheory.RealFiltrations
open ValuedLattice CompleteValuedLattice

structure HasVanishingBaseTail (w : ℝ → ℝ) : Prop where
  lim : Tendsto w atTop (𝓝 0)
  int : ∃ r, IntegrableOn (fun a => a * w a) (Ioi r)

theorem HasVanishingBaseTail.topPath : HasVanishingBaseTail fun _ => 0 := ⟨tendsto_const_nhds, 0, by simp⟩

theorem HasVanishingBaseTail.add {u w : ℝ → ℝ} (hu : HasVanishingBaseTail u) (hw : HasVanishingBaseTail w) : HasVanishingBaseTail fun a => u a + w a := by
  obtain ⟨r, hr⟩ := hu.int
  obtain ⟨r', hr'⟩ := hw.int
  refine ⟨by simpa using hu.lim.add hw.lim, max r r', ?_⟩
  simp only [mul_add]
  exact (hr.mono_set (Ioi_subset_Ioi (le_max_left r r'))).add
    (hr'.mono_set (Ioi_subset_Ioi (le_max_right r r')))

theorem HasVanishingBaseTail.const_mul2 {w : ℝ → ℝ} (hw : HasVanishingBaseTail w) (C : ℝ) : HasVanishingBaseTail fun a => C * w a := by
  obtain ⟨r, hr⟩ := hw.int
  exact ⟨by simpa using hw.lim.const_mul C, r, by simp only [mul_left_comm]; exact hr.const_mul C⟩

theorem HasVanishingBaseTail.isBetweenAt_of_affine {w : ℝ → ℝ} (hw : HasVanishingBaseTail w) {k : ℝ} (hk : 0 < k) : HasVanishingBaseTail fun a => w (a / k) := by
  obtain ⟨r, hr⟩ := hw.int
  refine ⟨hw.lim.comp (tendsto_id.atTop_div_const hk), r * k, ?_⟩
  have h := (integrableOn_Ioi_comp_mul_right_iff (fun t => t * w t) (r * k) (inv_pos.2 hk)).2
    (by rwa [mul_inv_cancel_right₀ hk.ne'])
  refine IntegrableOn.congr_fun (h.const_mul k) (fun a _ => ?_) measurableSet_Ioi
  field_simp

theorem HasVanishingBaseTail.integrable_on_of_bound {v w : ℝ → ℝ} (hw : HasVanishingBaseTail w) (anti : Antitone v)
    (nonneg : ∀ a, 0 ≤ v a) (le : ∀ᶠ a in atTop, v a ≤ w a) :
    IntegrableOn (fun a => a * v a) (Ioi 0) := by
  obtain ⟨r, hr⟩ := hw.int
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.1 le
  obtain ⟨R, hrR, hR0Le, hR⟩ : ∃ R, r ≤ R ∧ R₀ ≤ R ∧ 0 ≤ R := ⟨max r (max R₀ 0), by simp⟩
  rw [← Ioc_union_Ioi_eq_Ioi hR]
  refine IntegrableOn.union (IntegrableOn.mono_set ?_ Ioc_subset_Icc_self) ?_
  · exact (anti.locallyIntegrable.integrableOn_isCompact isCompact_Icc).continuousOn_mul
      continuousOn_id isCompact_Icc
  refine Integrable.mono' (hr.mono_set (Ioi_subset_Ioi hrR))
    (measurable_id.mul anti.measurable).aestronglyMeasurable.restrict
    (ae_restrict_of_forall_mem measurableSet_Ioi fun a ha => ?_)
  have ha0 : 0 ≤ a := hR.trans ha.le
  rw [Real.norm_of_nonneg (mul_nonneg ha0 (nonneg a))]
  exact mul_le_mul_of_nonneg_left (hR₀ a (hR0Le.trans ha.le)) ha0

variable {L : Type*} [CompleteValuedLattice L]

theorem integrableOn_neg_iff_reflect (v : ℝ → ℝ) :
    IntegrableOn (fun a => a * v a) (Iio 0) ↔ IntegrableOn (fun a => a * v (-a)) (Ioi 0) := by
  have e := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
    (MeasurableEquiv.neg ℝ).measurableEmbedding (f := fun a => a * v a) (s := Iio 0)
  rw [show Neg.neg ⁻¹' Iio (0 : ℝ) = Ioi 0 by ext; simp] at e
  simpa [Function.comp_def, neg_mul, IntegrableOn] using e.symm

theorem has_vanishing_tail_val_step (x : Filtration2 L) : HasVanishingBaseTail fun a => val (x.step a) :=
  ⟨by simpa [x.bot, CompleteValuedLattice.val_bot] using CompleteValuedLattice.tendsto_val_iInf x.anti, 0, x.stepCondition2⟩

theorem has_vanishing_tail_mass_sub_val (x : Filtration2 L) : HasVanishingBaseTail fun a => mass2 L - val (x.step (-a)) := by
  have h := (CompleteValuedLattice.tendsto_val_iSup fun a b h => x.anti (neg_le_neg h)).const_sub (mass2 L)
  rw [neg_surjective.iSup_comp x.step, x.top] at h
  exact ⟨by simpa [mass2] using h, 0,
    (integrableOn_neg_iff_reflect fun a => mass2 L - val (x.step a)).1 x.massCondition⟩

def LeftInfBound (s : ℝ → L) : Prop := ∀ a, ⨅ b ∈ Iio a, s b ≤ s a

theorem filtration_condition_of_tail_bounds {s : ℝ → L} (anti : Antitone s) (left : LeftInfBound s) {u w : ℝ → ℝ}
    (hu : HasVanishingBaseTail u) (hw : HasVanishingBaseTail w) (hi : ∀ᶠ a in atTop, val (s a) ≤ u a)
    (lo : ∀ᶠ a in atTop, mass2 L - val (s (-a)) ≤ w a) : IsFiltration s := by
  refine ⟨anti, fun a => le_antisymm (le_iInf₂ fun b hb => anti (le_of_lt hb)) (left a), ?_, ?_,
    hu.integrable_on_of_bound (fun a b h => val_mono (anti h)) (fun a => val_nonneg _) hi, ?_⟩
  · refine eq_top_of_total_le (le_of_tendsto (f := fun a => mass2 L - w a)
      (by simpa using hw.lim.const_sub (mass2 L)) (lo.mono fun a h => ?_))
    linarith [val_mono (le_iSup s (-a))]
  · exact eq_bot_of_val_nonpos (ge_of_tendsto hu.lim (hi.mono fun a h => (val_mono (iInf_le s a)).trans h))
  · exact (integrableOn_neg_iff_reflect fun a => mass2 L - val (s a)).2
      (hw.integrable_on_of_bound (fun a b h => sub_le_sub_left (val_mono (anti (neg_le_neg h))) _)
        (fun a => sub_nonneg.2 (val_le_total _)) lo)

theorem is_filtration_of_scaled_bounds {s : ℝ → L} (anti : Antitone s) (left : LeftInfBound s) (x y : Filtration2 L) {k : ℝ}
    (hk : 0 < k) (hi : ∀ᶠ a in atTop, s a ≤ x.step (a / k))
    (lo : ∀ᶠ a in atTop, y.step (-(a / k)) ≤ s (-a)) : IsFiltration s :=
  filtration_condition_of_tail_bounds anti left ((has_vanishing_tail_val_step x).isBetweenAt_of_affine hk) ((has_vanishing_tail_mass_sub_val y).isBetweenAt_of_affine hk)
    (hi.mono fun _ h => val_mono h) (lo.mono fun _ h => sub_le_sub_left (val_mono h) _)

theorem is_filtration_of_eventually_extreme {s : ℝ → L} (anti : Antitone s) (left : LeftInfBound s)
    (hi : ∀ᶠ a in atTop, s a = ⊥) (lo : ∀ᶠ a in atTop, s (-a) = ⊤) : IsFiltration s :=
  filtration_condition_of_tail_bounds anti left HasVanishingBaseTail.topPath HasVanishingBaseTail.topPath (hi.mono fun _ h => by simp [h, CompleteValuedLattice.val_bot])
    (lo.mono fun _ h => by simp [h, mass2])

theorem left_inf_bound_of_eventually_le {s : ℝ → L} (h : ∀ a, ∀ᶠ b in 𝓝[<] a, s b ≤ s a) : LeftInfBound s := by
  intro a
  obtain ⟨b, hb, hb'⟩ := ((h a).and eventually_mem_nhdsWithin).exists
  exact (iInf₂_le b hb').trans hb

theorem eventually_le_iff_left (a c : ℝ) : ∀ᶠ b in 𝓝[<] a, b ≤ c ↔ a ≤ c := by
  rcases le_or_gt a c with h | h
  · exact eventually_mem_nhdsWithin.mono fun b hb => iff_of_true ((le_of_lt hb).trans h) h
  · exact Eventually.mono (Ioo_mem_nhdsLT h) fun b hb =>
      iff_of_false (not_le.2 hb.1) (not_le.2 h)

theorem le_pointInsertion (x : Filtration2 L) {S : L} {a : ℝ} (h : ∀ b < a, S ≤ x.step b) : S ≤ x.step a := by
  rw [x.left a]
  exact le_iInf₂ h

theorem directed_ge_steps_below (x : Filtration2 L) (a : ℝ) : Directed (· ≥ ·) fun b : Iio a => x.step b :=
  fun i j => ⟨⟨max (i : ℝ) j, max_lt i.2 j.2⟩, x.anti (le_max_left _ _), x.anti (le_max_right _ _)⟩

theorem step_eq_iInf_subtype (x : Filtration2 L) (a : ℝ) : x.step a = ⨅ b : Iio a, x.step b := by
  rw [x.left a, iInf_subtype']

theorem is_filtration_reparametrize (x : Filtration2 L) {g : ℝ → ℝ} (mono : Monotone g)
    (left : ∀ a, ∀ b < g a, ∃ c < a, b ≤ g c) {k : ℝ} (hk : 0 < k)
    (hi : ∀ᶠ a in atTop, a / k ≤ g a) (lo : ∀ᶠ a in atTop, g (-a) ≤ -(a / k)) :
    IsFiltration fun a => x.step (g a) := by
  refine is_filtration_of_scaled_bounds (fun a b h => x.anti (mono h)) (fun a => le_pointInsertion x fun b hb => ?_) x x hk
    (hi.mono fun _ h => x.anti h) (lo.mono fun _ h => x.anti h)
  obtain ⟨c, hc, hbc⟩ := left a b hb
  exact (iInf₂_le c hc).trans (x.anti hbc)

end AuxiliaryTheory.RealFiltrations
