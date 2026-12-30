module

public import AbcConjecture.Foundations.WittJets.LiouvillePoints.Defs
public import AbcConjecture.Foundations.Preliminaries.Filtrations.StepAdditivity
import AbcConjecture.Foundations.Preliminaries.Filtrations.Associativity
import AbcConjecture.Foundations.Heights.TameOperations.RoundingAndShifts
import AbcConjecture.Foundations.Heights.TameOperations.Scale

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace AbcFoundations.Fil
open HCone
variable {L : Type*} [RkLat L] {T K : L} {x : Fil L} {c : ℝ}

theorem inner_ind_sub_le_mul_val_sub (h : K ≤ T) (hc : T ⊓ x.step c ≤ K) :
    ip (ind T) x - ip (ind K) x ≤ c * (val T - val K) := by
  have : Fact (K ≤ T) := ⟨h⟩
  have le : res K T x ≤ const c := fun a => by
    rcases le_or_gt a c with ha | ha
    · rw [const_step_of_le ha]; exact le_top
    · rw [const_step_of_lt ha]
      change x.step a ⊓ T ⊔ K ≤ K
      exact sup_le ((le_inf inf_le_right (inf_le_left.trans (x.anti ha.le))).trans hc) le_rfl
  have mean := mean_mono le
  rwa [mean_res, mean_const] at mean

theorem mul_val_sub_le_ip_ind_sub (h : K ≤ T) (hc : T ≤ x.step c) : c * (val T - val K) ≤ ip (ind T) x - ip (ind K) x := by
  have : Fact (K ≤ T) := ⟨h⟩
  have le : const c ≤ res K T x := fun a => by
    rcases le_or_gt a c with ha | ha
    · rw [const_step_of_le ha]
      change T ≤ x.step a ⊓ T ⊔ K
      exact le_sup_of_le_left (le_inf (hc.trans (x.anti ha)) le_rfl)
    · rw [const_step_of_lt ha]; exact bot_le
  have mean := mean_mono le
  rwa [mean_res, mean_const] at mean

private theorem ind_inf_ind_le (T K : L) {a b : ℝ} (h : b ≤ a) :
    (ind T).step a ⊓ (ind K).step b ≤ (ind (T ⊔ K)).step a ⊓ (ind (T ⊓ K)).step b := by
  refine le_inf (inf_le_left.trans ?_) ((inf_le_inf_right _ ((ind T).anti h)).trans ?_)
  · simp only [ind_step]
    split_ifs <;> simp
  · simp only [ind_step]
    split_ifs <;> simp

theorem ind_box_ind (T K : L) : ind T ⊞₂ ind K = ind (T ⊔ K) ⊞₂ ind (T ⊓ K) := by
  refine eq_of_le_of_mean (fun c => ?_) ?_
  · rw [box_step, box_step]
    refine iInf₂_mono fun c' _ => iSup_le fun a => ?_
    rcases le_total (c' - a) a with h | h
    · exact le_iSup_of_le a (ind_inf_ind_le T K h)
    · refine le_iSup_of_le (c' - a) ?_
      rw [inf_comm, sup_comm T, inf_comm T, sub_sub_cancel]
      exact ind_inf_ind_le K T h
  · simp only [mean_box, mean_ind, ValLat.modular, le_refl]

theorem inf_step_le_box (x y : Fil L) (a b : ℝ) : x.step a ⊓ y.step b ≤ (x ⊞₂ y).step (a + b) :=
  inf_le_box_step x y a b

end AbcFoundations.Fil

namespace AbcFoundations.Heights
open HCone ValLat

namespace Setup
variable {R : Regime} {S : Setup R} {x x' z : S.X} {y y' : ℕ → S.A.M.F} {T T' T'' : S.SubobjectSeq}

theorem mass_subobjectUltraproduct : AbcFoundations.mass S.SubobjectUltraproduct = 1 :=
  tendsto_nhds_unique S.ultra.tendsto_mass (by simpa only [TameOperations.mass_one] using tendsto_const_nhds)

private theorem dist_rescale_eq_div (y y' : ℕ → S.A.M.F) (i : ℕ) :
    dist (S.divByLambda y i) (S.divByLambda y' i) = dist (y i) (y' i) / S.lam i := by
  rw [divByLambda, divByLambda, HCone.dist_smul, NNReal.coe_inv, NNReal.coe_natCast, inv_mul_eq_div]

private theorem inner_ovl_eq_div_lam_sq (y y' : ℕ → S.A.M.F) (i : ℕ) :
    HCone.ip (S.divByLambda y i) (S.divByLambda y' i) = HCone.ip (y i) (y' i) / (S.lam i : ℝ) ^ 2 := by
  rw [divByLambda, divByLambda, coneInner_smul_left, coneInner_smul_right, NNReal.coe_inv, NNReal.coe_natCast]
  ring

private theorem mean_rescale_eq_div (y : ℕ → S.A.M.F) (i : ℕ) : (S.divByLambda y i).mean = (y i).mean / S.lam i := by
  rw [divByLambda, Fil.mean_smul, NNReal.coe_inv, NNReal.coe_natCast, inv_mul_eq_div]

private theorem step_ovl_eq_step_mul (y : ℕ → S.A.M.F) {i : ℕ} (hi : (1 : ℝ) ≤ S.lam i) (a : ℝ) :
    (S.divByLambda y i).step a = (y i).step (a * S.lam i) := by
  have ne : (S.lam i : ℝ≥0)⁻¹ ≠ 0 := inv_ne_zero (NNReal.coe_ne_zero.1 (by rw [NNReal.coe_natCast]; linarith))
  rw [divByLambda, Fil.smul_step ne, NNReal.coe_inv, NNReal.coe_natCast, div_inv_eq_mul]

private theorem ui_ovl_of_bounded_range {a : ℝ≥0} (h : ∀ᶠ i in (R.U : Filter ℕ), HarderNarasimhan.IsIntegerLabel (y i) ⌈(a : ℝ) * S.lam i⌉₊) :
    Fil.UniformlySquareIntegrable R.U (S.divByLambda y) := by
  refine .of_bounded (a + 1) ?_
  filter_upwards [h, S.one_le_lam] with i hi h₁
  refine ((hi.within.smul _).mono ?_).clip_eq_self
  have ceil := Nat.ceil_lt_add_one (show 0 ≤ (a : ℝ) * S.lam i by positivity)
  push_cast
  rw [inv_mul_le_iff₀ (by linarith)]
  linarith

private theorem Rep.ui (h : S.Rep y x.1) : Fil.UniformlySquareIntegrable R.U (S.divByLambda y) := by
  refine .of_near fun ε hε => ?_
  obtain ⟨w, hw, close⟩ := Metric.mem_closure_iff.1 x.2.2 ε hε
  obtain ⟨a, y', rep, lab⟩ := Set.mem_iUnion.1 hw
  refine ⟨S.divByLambda y', ui_ovl_of_bounded_range lab, ?_⟩
  simp only [dist_rescale_eq_div]
  exact (h.tendsto_dist rep).eventually_le_const close

theorem Rep.lim_over (h : S.Rep y x.1) : Fil.UniformlySquareIntegrable R.U (S.divByLambda y) ∧ S.ultra.lim (S.divByLambda y) = S.emb x := by
  refine ⟨h.ui, dist_eq_zero.1 ?_⟩
  have lim := S.ultra.tendsto_dist h.ui (Rep.ui (S.rep_rep x))
  simp only [dist_rescale_eq_div] at lim
  exact (tendsto_nhds_unique lim (h.tendsto_dist (S.rep_rep x))).trans (dist_self _)

theorem emb_preservesConeInner : PreservesConeInner S.emb := by
  refine ⟨fun x z => ?_⟩
  have lim := S.ultra.tendsto_inner_lim (Rep.ui (S.rep_rep x)) (Rep.ui (S.rep_rep z))
  simp only [inner_ovl_eq_div_lam_sq] at lim
  exact tendsto_nhds_unique lim (Rep.tendsto_inner_rep_div (S.rep_rep x) (S.rep_rep z))

theorem emb_mean (x : S.X) : (S.emb x).mean = 0 := by
  have lim := S.ultra.tendsto_mean (Rep.ui (S.rep_rep x))
  simp only [mean_rescale_eq_div] at lim
  exact tendsto_nhds_unique lim (S.rep_rep x).1.mean.tendsto_div_nhds_zero

theorem emb_injective : Function.Injective S.emb := fun x z h =>
  dist_eq_zero.1 (by rw [← emb_preservesConeInner.dist, h, dist_self])

private theorem cls_mono (h : ∀ᶠ i in (R.U : Filter ℕ), T i ≤ T' i) : S.cls T ≤ S.cls T' :=
  S.ultra.cls_le_cls.2 (tendsto_const_nhds.congr' (h.mono fun _ hi => (rel_of_le hi).symm))

theorem Rep.cls_step_le (h : S.Rep y x.1) {b : ℕ → ℝ} {β β' : ℝ}
    (hb : Tendsto (fun i => b i / S.lam i) (R.U : Filter ℕ) (𝓝 β')) (le : β ≤ β') :
    S.cls (fun i => (y i).step (b i)) ≤ (S.emb x).step β := by
  rw [← h.lim_over.2, S.ultra.lim_step h.ui]
  refine le_iInf₂ fun c hc => cls_mono ?_
  filter_upwards [hb.eventually_const_le (lt_of_lt_of_le hc le), S.one_le_lam] with i hi h₁
  rw [step_ovl_eq_step_mul y h₁]
  exact (y i).anti ((le_div_iff₀ (by linarith)).1 hi)

theorem Rep.step_le_cls (h : S.Rep y x.1) {b : ℕ → ℝ} {β β' : ℝ}
    (hb : Tendsto (fun i => b i / S.lam i) (R.U : Filter ℕ) (𝓝 β')) (lt : β' < β) :
    (S.emb x).step β ≤ S.cls fun i => (y i).step (b i) := by
  obtain ⟨c, hc, hc'⟩ := exists_between lt
  rw [← h.lim_over.2, S.ultra.lim_step h.ui]
  refine (iInf₂_le c hc').trans (cls_mono ?_)
  filter_upwards [hb.eventually_le_const hc, S.one_le_lam] with i hi h₁
  rw [step_ovl_eq_step_mul y h₁]
  exact (y i).anti ((div_le_iff₀ (by linarith)).1 hi)

private theorem le_lam_mul_J (c : ℝ) : ∀ᶠ i in (R.U : Filter ℕ), c ≤ S.lam i * R.J i :=
  (S.lam_tendsto.atTop_mul_atTop₀ Regime.tendsto_J).eventually_ge_atTop c

private theorem Tm.deg_sup_add_inf (h : S.Tm T) (h' : S.Tm T') : ∃ C : ℝ, ∀ᶠ i in (R.U : Filter ℕ),
    -(C * (S.lam i * R.J i)) ≤ S.d.deg (T i ⊔ T' i) + S.d.deg (T i ⊓ T' i) := by
  obtain ⟨C, hC⟩ := h.deg
  obtain ⟨C', hC'⟩ := h'.deg
  refine ⟨C + C' + 1, ?_⟩
  filter_upwards [hC, hC', le_lam_mul_J (S := S) 4] with i hi hi' four
  have main := S.d.sup_le (h.word i) (h'.word i)
  have defect : 0 ≤ ∑' ℓ : Nat.Primes, Real.log ℓ * S.A.supDef ℓ (T i) (T' i) :=
    tsum_nonneg fun ℓ => mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
  rw [Fintype.card_unit, Nat.cast_one] at main
  linarith

theorem Tm.sup (h : S.Tm T) (h' : S.Tm T') : S.Tm (T ⊔ T') :=
  ⟨fun i => Arith.word_sup (h.word i) (h'.word i), (h.deg_sup_add_inf h').imp fun _ hC => hC.mono fun i hi =>
    hi.trans (add_le_of_nonpos_right (S.d.nonpos _ (Arith.word_inf (h.word i) (h'.word i))))⟩

theorem Tm.inf (h : S.Tm T) (h' : S.Tm T') : S.Tm (T ⊓ T') :=
  ⟨fun i => Arith.word_inf (h.word i) (h'.word i), (h.deg_sup_add_inf h').imp fun _ hC => hC.mono fun i hi =>
    hi.trans (add_le_of_nonpos_left (S.d.nonpos _ (Arith.word_sup (h.word i) (h'.word i))))⟩

private theorem Tm.abs_deg_le (h : S.Tm T) :
    ∃ C : ℝ, ∀ᶠ i in (R.U : Filter ℕ), |S.d.deg (T i)| ≤ C * (S.lam i * R.J i) :=
  h.deg.imp fun _ hC => hC.mono fun i hi => by
    rw [abs_of_nonpos (S.d.nonpos _ (h.word i))]
    linarith

theorem Tm.tendsto_deg_div_limitDeg (h : S.Tm T) :
    Tendsto (fun i => S.d.deg (T i) / (S.lam i * R.J i)) (R.U : Filter ℕ) (𝓝 (S.dg T)) := by
  obtain ⟨C, hC⟩ := h.abs_deg_le
  refine tendsto_ultralimit_of_bounded R.U (C := C) ?_
  filter_upwards [hC, le_lam_mul_J (S := S) 1] with i hi h₁
  rwa [abs_div, abs_of_pos (one_pos.trans_le h₁), div_le_iff₀ (one_pos.trans_le h₁)]

private theorem intLab_ind (U : S.A.M.Sub Unit) : HarderNarasimhan.IsIntegerLabel (Fil.ind U) 1 := by
  refine ⟨fun a => ?_, Fil.ind_step_of_nonpos U (by simp), Fil.ind_step_of_one_lt U (by simp)⟩
  have low : ((⌈a⌉ : ℤ) : ℝ) ≤ 0 ↔ a ≤ 0 := by exact_mod_cast Int.ceil_le (z := 0)
  have high : ((⌈a⌉ : ℤ) : ℝ) ≤ 1 ↔ a ≤ 1 := by exact_mod_cast Int.ceil_le (z := 1)
  simp only [Fil.ind_step, low, high]

private theorem shift_mem (T : S.SubobjectSeq) (i : ℕ) :
    ((⌊(S.lam i : ℝ) * FiniteLengthSystem.lg (T i)⌋ : ℤ) : ℝ) ∈ Set.Icc (0 : ℝ) (S.lam i) := by
  have h₀ : 0 ≤ FiniteLengthSystem.lg (T i) := RkLat.val_nonneg (T i)
  have h₁ : FiniteLengthSystem.lg (T i) ≤ 1 := (RkLat.val_le_mass (T i)).trans_eq (TameOperations.mass_one S.A)
  exact ⟨by exact_mod_cast Int.floor_nonneg.2 (by positivity),
    (Int.floor_le _).trans (mul_le_of_le_one_right (Nat.cast_nonneg _) h₁)⟩

theorem isIntegerLabel_centeredIndicator (T : S.SubobjectSeq) (i : ℕ) : HarderNarasimhan.IsIntegerLabel (S.centeredIndicator T i) (S.lam i) := by
  have lab := (intLab_ind (T i)).smul (S.lam i)
  have shift := shift_mem T i
  refine ⟨?_, ?_, lab.within.high _ ?_⟩
  · simpa only [centeredIndicator, Int.cast_neg] using (lab.addConst (-⌊(S.lam i : ℝ) * FiniteLengthSystem.lg (T i)⌋)).1
  · rw [centeredIndicator, Fil.addConst_step, Fil.smul_def, Fil.scale_step]
    split_ifs
    · exact Fil.const_step_of_le (by linarith [shift.2])
    · exact Fil.ind_step_of_nonpos _ (div_nonpos_of_nonpos_of_nonneg (by linarith [shift.2]) (NNReal.coe_nonneg _))
  · push_cast
    linarith [shift.1]

private theorem mean_centeredIndicator (T : S.SubobjectSeq) (i : ℕ) : (S.centeredIndicator T i).mean = Int.fract (S.lam i * FiniteLengthSystem.lg (T i)) := by
  rw [centeredIndicator, Fil.mean_addConst, Fil.mean_smul, Fil.mean_ind, TameOperations.mass_one, Int.fract, FiniteLengthSystem.val_eq_length,
    NNReal.coe_natCast]
  ring

private theorem D_centeredIndicator (T : S.SubobjectSeq) (i : ℕ) : S.d.D (S.centeredIndicator T i) = -(S.lam i * S.d.deg (T i)) := by
  rw [centeredIndicator, S.d.D_smul, S.d.D_ind, NNReal.coe_natCast, mul_neg]

private theorem Tm.adm_centeredIndicator (h : S.Tm T) : S.Adm (S.centeredIndicator T) := by
  refine ⟨fun i => ((Arith.Fin'.ind (h.word i)).smul _).addConst _, ⟨S.lam, isIntegerLabel_centeredIndicator T, TameOperations.lam_isBigO_range S⟩,
    TameOperations.isLittleO_lam S (TameOperations.tendsto_div_lam S (c := 1) (.of_forall fun i => ?_)), ?_⟩
  · rw [mean_centeredIndicator, abs_of_nonneg (Int.fract_nonneg _)]
    exact (Int.fract_lt_one _).le
  · obtain ⟨C, hC⟩ := h.abs_deg_le
    refine .of_bound C ?_
    filter_upwards [hC, TameOperations.scale_pos S] with i hi pos
    rw [D_centeredIndicator, Real.norm_of_nonneg pos.le, norm_neg, norm_mul, Real.norm_natCast]
    exact (mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg _)).trans_eq (by ring)

theorem Tm.rep_cl (h : S.Tm T) : S.Rep (S.centeredIndicator T) (S.cl T).1 := by
  obtain ⟨w, hw⟩ := h.adm_centeredIndicator.exists_rep ⟨1, .of_forall fun i => by
    simpa only [one_mul] using (isIntegerLabel_centeredIndicator T i).within.nrm_le (Nat.cast_nonneg _) (TameOperations.mass_one S.A).le⟩
  have bdd : w ∈ S.Bdd 1 := ⟨_, hw, .of_forall fun i => by simpa using isIntegerLabel_centeredIndicator T i⟩
  have ex : ∃ x : S.X, S.Rep (S.centeredIndicator T) x.1 := ⟨⟨w, Bdd.tame bdd⟩, hw⟩
  rw [cl, dite_eq_left ex]
  exact ex.choose_spec

theorem Tm.height_centeredIndicator (h : S.Tm T) : S.ht (S.centeredIndicator T) = -S.dg T := by
  refine ultralimit_eq_of_tendsto₂ (h.tendsto_deg_div_limitDeg.neg.congr' ?_)
  filter_upwards [S.one_le_lam] with i h₁
  rw [D_centeredIndicator, sq, mul_assoc, neg_div, mul_div_mul_left _ _ (by linarith)]

theorem Tm.D_cl_le (h : S.Tm T) : S.D (S.cl T) ≤ -S.dg T := (S.D_le_ht h.rep_cl).trans_eq h.height_centeredIndicator

private theorem rescale_centeredIndicator (T : S.SubobjectSeq) {i : ℕ} (hi : (1 : ℝ) ≤ S.lam i) : S.divByLambda (S.centeredIndicator T) i =
    (Fil.ind (T i)).addConst (-(((⌊(S.lam i : ℝ) * FiniteLengthSystem.lg (T i)⌋ : ℤ) : ℝ) / S.lam i)) := by
  have ne : (S.lam i : ℝ≥0) ≠ 0 := NNReal.coe_ne_zero.1 (by rw [NNReal.coe_natCast]; linarith)
  refine Fil.ext (funext fun a => ?_)
  rw [step_ovl_eq_step_mul _ hi, centeredIndicator, Fil.addConst_step, Fil.addConst_step, Fil.smul_step ne, NNReal.coe_natCast]
  congr 1
  field_simp

private theorem tendsto_shift (T : S.SubobjectSeq) : Tendsto (fun i => ((⌊(S.lam i : ℝ) * FiniteLengthSystem.lg (T i)⌋ : ℤ) : ℝ) / S.lam i)
    (R.U : Filter ℕ) (𝓝 (val (S.cls T))) := by
  have small := TameOperations.tendsto_div_lam S (f := fun i => Int.fract (S.lam i * FiniteLengthSystem.lg (T i))) (c := 1)
    (.of_forall fun i => (abs_of_nonneg (Int.fract_nonneg _)).trans_le (Int.fract_lt_one _).le)
  have lim := (S.ultra.tendsto_val T).sub small
  rw [sub_zero] at lim
  refine lim.congr' ?_
  filter_upwards [S.one_le_lam] with i h₁
  rw [Int.fract, FiniteLengthSystem.val_eq_length]
  field_simp
  ring

theorem Tm.emb_cl (h : S.Tm T) : S.emb (S.cl T) = (Fil.ind (S.cls T)).ctr := by
  rw [← h.rep_cl.lim_over.2, S.ultra.lim_congr (S.one_le_lam.mono fun _ => rescale_centeredIndicator T),
    (S.ultra.lim_addConst (S.ultra.lim_ind T).1 (tendsto_shift T).neg).2, (S.ultra.lim_ind T).2, Fil.ctr,
    Fil.mean_ind]

theorem Tm.inner_class_eq_inner_ind_emb (h : S.Tm T) (x : S.X) : BoxCone.ip (S.cl T) x = HCone.ip (Fil.ind (S.cls T)) (S.emb x) := by
  rw [← emb_preservesConeInner.ip, h.emb_cl, Fil.ctr, Fil.inner_addConst_left, emb_mean, mul_zero, add_zero]

theorem Tm.dist_cl_sq (h : S.Tm T) (h' : S.Tm T') : dist (S.cl T) (S.cl T') ^ 2 ≤ d1 (S.cls T) (S.cls T') := by
  rw [← emb_preservesConeInner.dist, h.emb_cl, h'.emb_cl, ← Fil.dist_ind_sq]
  exact pow_le_pow_left₀ dist_nonneg (Fil.dist_centered_le₂ mass_subobjectUltraproduct _ _) 2

private theorem center_box_center {L : Type*} [RkLat L] (u v : Fil L) : u.ctr ⊞₂ v.ctr = (u ⊞₂ v).ctr := by
  rw [Fil.ctr, Fil.ctr, Fil.ctr, Fil.addConst_box, HCone.box_comm, Fil.addConst_box, HCone.box_comm,
    Fil.addConst_addConst, Fil.mean_box, neg_add_rev]

theorem Tm.cl_box (h : S.Tm T) (h' : S.Tm T') :
    (S.cl T ⊞ S.cl T' : S.X) = S.cl (T ⊔ T') ⊞ S.cl (T ⊓ T') := by
  refine emb_injective ?_
  rw [emb_preservesConeInner.box, emb_preservesConeInner.box, h.emb_cl, h'.emb_cl, (h.sup h').emb_cl, (h.inf h').emb_cl, center_box_center, center_box_center,
    S.cls_sup, S.cls_inf, Fil.ind_box_ind]

end Setup
end AbcFoundations.Heights
