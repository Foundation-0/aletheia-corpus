module

public import AbcConjecture.Foundations.Places.PureIndexFunction.Index

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ENNReal
noncomputable section
namespace AbcFoundations.BSub
open PP PP.Sub Closed
variable {T : Closed} {n : T.toPP.Sub Unit}

theorem integrableOn_of_antitone {f : ℝ → ℝ} (hf : Antitone f) {a : ℝ} (h : ∀ r, a ≤ r → f r = 0) :
    IntegrableOn f (Ioi 0) := by
  have h₁ : IntegrableOn f (Icc 0 a) := (hf.antitoneOn _).integrableOn_isCompact isCompact_Icc
  have h₂ : IntegrableOn f (Ici a) := (integrableOn_congr_fun h measurableSet_Ici).2 integrableOn_zero
  exact (h₁.union h₂).mono_set fun r hr => (le_total r a).imp (fun hra => ⟨le_of_lt hr, hra⟩) id

def drop (A B : T.toPP.Sub Unit) (r : ℝ) : ℝ := (T.rel A (T.pw (-r) B)).toReal

theorem drop_nonneg (A B : T.toPP.Sub Unit) (r : ℝ) : 0 ≤ drop A B r := ENNReal.toReal_nonneg

theorem valRel_shift (A B : T.L Unit) (r : ℝ) : ValLat.rel A (ShiftLat.shift r B) = drop A.1 B.1 r := by
  have e : (ShiftLat.shift r B).1 = T.pw (-r) B.1 := by rw [T.power_eq_shift, neg_neg]; rfl
  rw [drop, ← e, ← T.rel_inf, ← idx_of_ge inf_le_left]
  exact (idx_eq_vol A.2 (A ⊓ ShiftLat.shift r B).2).symm

theorem ell_eq (x x' : T.toNormSys.X) (r : ℝ) : Chain.ell x x' r = drop x.pt.1 x'.pt.1 r := valRel_shift _ _ r

theorem base_eq : (ShiftLat.base : T.L Unit).1 = T.o := PP.Sub.pow_unit T.o

variable {A A' B B' : T.toPP.Sub Unit}

theorem drop_zero (hB : B ∈ T.L Unit) : drop A B 0 = (T.rel A B).toReal := by
  rw [drop, neg_zero, uniformizerPow_zero (T.L_le _ hB)]

theorem antitone_drop (hA : A ∈ T.L Unit) (hB : B ∈ T.L Unit) : Antitone (drop A B) := fun r _ h =>
  ENNReal.toReal_mono (rel_ne_top (T.L_le _ hA) (uniformizerPow_mem_L (-r) hB))
    (T.rel_anti_right A (uniformizerPow_anti (neg_le_neg h) (T.L_le _ hB)))

theorem drop_eq_zero (hB : B ∈ T.L Unit) {a b r : ℝ} (h : A ≤ T.pw (-a) T.o) (h' : T.pw b T.o ≤ B)
    (hr : a + b ≤ r) : drop A B r = 0 := by
  have ho := T.L_le _ (o_mem_L (T := T))
  have : A ≤ T.pw (-r) B :=
    calc A ≤ T.pw (-r + b) T.o := h.trans (uniformizerPow_anti (by linarith) ho)
      _ ≤ T.pw (-r) B := by
        rw [uniformizerPow_add _ _ ho]
        exact (uniformizerPow_le_uniformizerPow_iff _ (T.power_mem_aux _ _ ho) (T.L_le _ hB)).2 h'
  rw [drop, T.rel_of_le this, ENNReal.toReal_zero]

def point (hn : n ∈ T.L Unit) {φ : ℝ} (h : T.pw φ T.o ≤ n) (h' : n ≤ T.pw (-φ) T.o) : T.toNormSys.X where
  pt := ⟨n, hn⟩
  chain s hs := by
    have := T.power_eq_shift (-s) (⟨n, hn⟩ : T.L Unit)
    rw [neg_neg] at this
    exact ((uniformizerPow_zero (T.L_le _ hn)).ge.trans (uniformizerPow_anti (neg_nonpos.2 hs) (T.L_le _ hn))).trans this.le
  fin₁ := by
    simp only [valRel_shift, base_eq]
    exact integrableOn_of_antitone (antitone_drop hn o_mem_L) (a := φ + 0) fun r =>
      drop_eq_zero o_mem_L h' (uniformizerPow_zero (T.L_le _ o_mem_L)).le
  fin₂ := by
    simp only [valRel_shift, base_eq]
    refine integrableOn_of_antitone (antitone_drop o_mem_L hn) (a := 0 + φ) fun r => drop_eq_zero hn ?_ h
    rw [neg_zero, uniformizerPow_zero (T.L_le _ o_mem_L)]

theorem rel_le_dist (x x' : T.toNormSys.X) : (T.rel x.pt.1 x'.pt.1).toReal ≤ dist x x' := by
  rcases (dist_nonneg (x := x) (y := x')).eq_or_lt with h | h
  · rw [← h, dist_eq_zero.1 h.symm, T.rel_self, ENNReal.toReal_zero]
  obtain ⟨μ, hμ, hell, -, hd⟩ := Chain.exists_law x x'
  have : IsProbabilityMeasure μ := ⟨hμ.trans (by change ENNReal.ofReal (Fintype.card Unit) = 1; simp)⟩
  have hint : Integrable (fun a => a ^ 2) μ := Integrable.of_integral_ne_zero (hd ▸ (pow_pos h 2).ne')
  set d := dist x x'
  calc (T.rel x.pt.1 x'.pt.1).toReal = ∫ a, max (a - 0) 0 ∂μ := by rw [← hell, ell_eq, drop_zero x'.pt.2]
    _ ≤ ∫ a, (a ^ 2 / (2 * d) + d / 2) ∂μ := by
      refine integral_mono_of_nonneg (.of_forall fun a => le_max_right _ _)
        ((hint.div_const _).add (integrable_const _)) (.of_forall fun a => max_le ?_ (by positivity))
      rw [sub_zero, ← sub_nonneg, show a ^ 2 / (2 * d) + d / 2 - a = (a - d) ^ 2 / (2 * d) by field_simp; ring]
      positivity
    _ = d := by
      rw [integral_add (hint.div_const _) (integrable_const _), integral_div, ← hd]
      simp only [integral_const, probReal_univ, one_smul]
      field_simp
      ring

theorem dist_eq (x x' : T.toNormSys.X) :
    dist x x' = √(2 * ∫ r in Ioi (0 : ℝ), (drop x.pt.1 x'.pt.1 r + drop x'.pt.1 x.pt.1 r)) := by
  simp only [Chain.dist_def, ell_eq]

theorem dist_sq_le (x x' : T.toNormSys.X) {φ : ℝ} (h₁ : T.pw φ T.o ≤ x.pt.1) (h₂ : x.pt.1 ≤ T.pw (-φ) T.o)
    (h₁' : T.pw φ T.o ≤ x'.pt.1) (h₂' : x'.pt.1 ≤ T.pw (-φ) T.o) :
    dist x x' ^ 2 ≤ 4 * φ * ((T.rel x.pt.1 x'.pt.1).toReal + (T.rel x'.pt.1 x.pt.1).toReal) := by
  have hφ := nonneg_of_uniformizerPow_le (h₁.trans h₂)
  set c := (T.rel x.pt.1 x'.pt.1).toReal + (T.rel x'.pt.1 x.pt.1).toReal with hc
  have hpos : ∀ r, 0 ≤ drop x.pt.1 x'.pt.1 r + drop x'.pt.1 x.pt.1 r := fun r =>
    add_nonneg (drop_nonneg _ _ r) (drop_nonneg _ _ r)
  have hle : ∫ r in Ioi (0 : ℝ), (drop x.pt.1 x'.pt.1 r + drop x'.pt.1 x.pt.1 r) ≤
      ∫ r in Ioi (0 : ℝ), (Iic (2 * φ)).indicator (fun _ => c) r := by
    refine integral_mono_of_nonneg (.of_forall hpos) ?_ ?_
    · rw [integrable_indicator_iff measurableSet_Iic, IntegrableOn, Measure.restrict_restrict measurableSet_Iic,
        Iic_inter_Ioi]
      exact integrableOn_const measure_Ioc_lt_top.ne
    · refine (ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun r hr => ?_)
      by_cases hr' : r ≤ 2 * φ
      · rw [indicator_of_mem (mem_Iic.2 hr'), hc, ← drop_zero x'.pt.2, ← drop_zero x.pt.2]
        exact add_le_add (antitone_drop x.pt.2 x'.pt.2 (le_of_lt hr)) (antitone_drop x'.pt.2 x.pt.2 (le_of_lt hr))
      · have hr'' : φ + φ ≤ r := by linarith [not_le.1 hr']
        simp only [indicator_of_notMem (show r ∉ Iic (2 * φ) from hr'), drop_eq_zero x'.pt.2 h₂ h₁' hr'',
          drop_eq_zero x.pt.2 h₂' h₁ hr'', add_zero, le_refl]
  rw [integral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic, Iic_inter_Ioi,
    setIntegral_const, Real.volume_real_Ioc_of_le (by positivity), smul_eq_mul] at hle
  rw [dist_eq, Real.sq_sqrt (mul_nonneg zero_le_two (integral_nonneg hpos))]
  linarith

def trunc (x : T.toNormSys.X) (φ : ℕ) : T.toNormSys.X :=
  point (n := x.pt.1 ⊓ T.pw (-(φ : ℝ)) T.o ⊔ T.pw φ T.o) (φ := φ)
    ((T.L Unit).sup_mem ((T.L Unit).inf_mem x.pt.2 (uniformizerPow_mem_L _ o_mem_L)) (uniformizerPow_mem_L _ o_mem_L)) le_sup_right
    (sup_le inf_le_right (uniformizerPow_anti (neg_le_self φ.cast_nonneg) (T.L_le _ o_mem_L)))

theorem trunc_pt (x : T.toNormSys.X) (φ : ℕ) :
    (trunc x φ).pt.1 = x.pt.1 ⊓ T.pw (-(φ : ℝ)) T.o ⊔ T.pw φ T.o := rfl

theorem tendsto_rel_trunc (x : T.toNormSys.X) :
    Tendsto (fun φ => T.rel (trunc x φ).pt.1 x.pt.1 + T.rel x.pt.1 (trunc x φ).pt.1) atTop (𝓝 0) := by
  have h := (T.tails x.pt.1 x.pt.2).comp tendsto_natCast_atTop_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le) fun φ => ?_
  simp only [Function.comp, PP.Sub.pow_unit, trunc_pt]
  rw [add_comm, T.rel_sup_of_le inf_le_left]
  exact add_le_add ((T.rel_anti_right _ le_sup_left).trans_eq (T.rel_inf _ _)) le_rfl

theorem drop_trunc_le (x : T.toNormSys.X) (φ : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    drop (trunc x φ).pt.1 x.pt.1 r + drop x.pt.1 (trunc x φ).pt.1 r ≤ drop T.o x.pt.1 r + drop x.pt.1 T.o r := by
  have ho := T.L_le _ (o_mem_L (T := T))
  have hx := T.L_le _ x.pt.2
  have hxr : x.pt.1 ≤ T.pw (-r) x.pt.1 := (uniformizerPow_zero hx).ge.trans (uniformizerPow_anti (neg_nonpos.2 hr) hx)
  refine add_le_add (ENNReal.toReal_mono (rel_ne_top ho (uniformizerPow_mem_L _ x.pt.2)) ?_)
    (ENNReal.toReal_mono (rel_ne_top hx (uniformizerPow_mem_L _ o_mem_L)) ?_)
  · rw [trunc_pt, T.rel_sup_of_le (inf_le_left.trans hxr)]
    exact T.rel_mono_left (T.powUniformizerLe _ φ.cast_nonneg _ ho) _
  · rw [← T.rel_inf x.pt.1 (T.pw (-r) T.o)]
    refine T.rel_anti_right _ ?_
    rw [trunc_pt, uniformizerPow_sup _ ((T.C _).inf_mem hx (T.power_mem_aux _ _ ho)) (T.power_mem_aux _ _ ho), uniformizerPow_inf _ hx (T.power_mem_aux _ _ ho),
      ← uniformizerPow_add _ _ ho]
    exact le_sup_of_le_left (inf_le_inf hxr (uniformizerPow_anti (add_le_of_nonpos_right (neg_nonpos.2 φ.cast_nonneg)) ho))

theorem tendsto_trunc (x : T.toNormSys.X) : Tendsto (trunc x) atTop (𝓝 x) := by
  have hdom : IntegrableOn (fun r => drop T.o x.pt.1 r + drop x.pt.1 T.o r) (Ioi 0) := by
    have h₁ := x.fin₁
    have h₂ := x.fin₂
    simp only [valRel_shift, base_eq] at h₁ h₂
    exact h₂.add h₁
  have hanti : ∀ φ, Antitone fun r => drop (trunc x φ).pt.1 x.pt.1 r + drop x.pt.1 (trunc x φ).pt.1 r := fun φ =>
    (antitone_drop (trunc x φ).pt.2 x.pt.2).add (antitone_drop x.pt.2 (trunc x φ).pt.2)
  have hpos : ∀ φ r, 0 ≤ drop (trunc x φ).pt.1 x.pt.1 r + drop x.pt.1 (trunc x φ).pt.1 r := fun φ r =>
    add_nonneg (drop_nonneg _ _ r) (drop_nonneg _ _ r)
  have hzero : Tendsto (fun φ => drop (trunc x φ).pt.1 x.pt.1 0 + drop x.pt.1 (trunc x φ).pt.1 0) atTop (𝓝 0) := by
    refine ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (tendsto_rel_trunc x)).congr fun φ => ?_
    rw [drop_zero x.pt.2, drop_zero (trunc x φ).pt.2, Function.comp, ENNReal.toReal_add
      (rel_ne_top (T.L_le _ (trunc x φ).pt.2) x.pt.2) (rel_ne_top (T.L_le _ x.pt.2) (trunc x φ).pt.2)]
  have hint := tendsto_integral_of_dominated_convergence (f := fun _ => (0 : ℝ)) _
    (fun φ => (hanti φ).measurable.aestronglyMeasurable) hdom
    (fun φ => (ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun r hr => by
      rw [Real.norm_of_nonneg (hpos φ r)]
      exact drop_trunc_le x φ (le_of_lt hr)))
    ((ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun r hr =>
      squeeze_zero (hpos · r) (fun φ => hanti φ (le_of_lt hr)) hzero))
  rw [tendsto_iff_dist_tendsto_zero]
  simpa only [dist_eq, integral_zero, mul_zero, Real.sqrt_zero] using (hint.const_mul 2).sqrt

end AbcFoundations.BSub
