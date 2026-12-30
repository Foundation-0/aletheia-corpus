import GaussianModel.Foundations.Existence.Flags.Defs

noncomputable section
namespace GaussianFoundations.Existence.Flags
open _root_.GaussianFoundations.Flag Galois MeasureTheory Set Filter Topology
variable {α β : Type*} [Lattice α] [BoundedOrder α] [RankLattice α] [Lattice β] [BoundedOrder β] [RankLattice β]
  {y y' z z' v w : Flag α} {a a' b b' c c' s t : ℝ} {A : α}

theorem const_le_iff : const a ≤ y ↔ y a = ⊤ :=
  ⟨fun h => by simpa [const_apply] using h a, fun h => le_def.2 fun t => by rw [const_apply]; split_ifs with l; exacts [h ▸ y.antitone l, bot_le]⟩

theorem le_const_iff : y ≤ const b ↔ ∀ t > b, y t = ⊥ := forall_congr' fun t => by
  show y t ≤ const b t ↔ _; rw [const_apply]; split_ifs with l; exacts [by simp [l.not_gt], by simp [not_le.1 l]]

theorem lawSupportedIn_Icc_iff₃ : y.LawSupportedIn (Icc a b) ↔ const a ≤ y ∧ y ≤ const b := by rw [lawSupportedIn_Icc_iff, const_le_iff, le_const_iff]

@[gcongr] theorem const_mono (h : a ≤ b) : (const a : Flag α) ≤ const b := by simp [const_le_iff, const_apply, h]

theorem step_eq_top (h : 0 ≤ y) (l : t ≤ 0) : y t = ⊤ := const_le_iff.1 ((const_mono l).trans h)

theorem nonneg_iff : 0 ≤ y ↔ y.LawSupportedIn (Ici 0) := const_le_iff.trans lawSupportedIn_Ici_iff.symm

theorem le_of_pos_steps (h : 0 ≤ z) (l : ∀ t > 0, y t ≤ z t) : y ≤ z := fun t => (le_or_gt t 0).elim (fun k => le_top.trans (step_eq_top h k).ge) (l t)

theorem ext_pos (h : 0 ≤ y) (k : 0 ≤ z) (e : ∀ t > 0, y t = z t) : y = z :=
  (le_of_pos_steps k fun t p => (e t p).le).antisymm (le_of_pos_steps h fun t p => (e t p).ge)

@[gcongr] theorem fsmul_mono (c : ℝ) (h : y ≤ z) : c • y ≤ c • z := comp_mono _ h

@[gcongr] theorem shift_mono (h : y ≤ z) (l : a ≤ b) : y.shift a ≤ z.shift b := (comp_mono _ h).trans (comp_le_comp _ _ _ (by simpa))

@[simp] theorem fsmul_const (h : 0 ≤ c) : c • (const a : Flag α) = const (c * a) := by rw [smul_eq _ h, const_comp]

theorem fsmul_nonneg (c : ℝ) (h : 0 ≤ y) : 0 ≤ c • y := by simpa using fsmul_mono c h

theorem fsmul_le_fsmul (h : 0 ≤ y) (p : 0 ≤ c) (l : c ≤ c') : c • y ≤ c' • y := by
  obtain rfl | p := p.eq_or_lt; · simpa using fsmul_nonneg c' h
  refine le_of_pos_steps (fsmul_nonneg _ h) fun t k => ?_
  rw [y.smul_apply p, y.smul_apply (p.trans_le l)]; gcongr

theorem mean_nonneg (h : 0 ≤ y) : 0 ≤ y.mean := by simpa using mean_mono h

theorem lawSupportedIn_const : (const a : Flag α).LawSupportedIn (Icc a a) := lawSupportedIn_Icc_iff₃.2 ⟨le_rfl, le_rfl⟩

theorem lawSupportedIn_Icc_smul (h : y.LawSupportedIn (Icc a b)) (p : 0 ≤ c) : (c • y).LawSupportedIn (Icc (c * a) (c * b)) := by
  simp only [lawSupportedIn_Icc_iff₃, ← fsmul_const p] at *; exact ⟨fsmul_mono _ h.1, fsmul_mono _ h.2⟩

theorem lawSupportedIn_Icc_shift (h : y.LawSupportedIn (Icc a b)) (c) : (y.shift c).LawSupportedIn (Icc (a + c) (b + c)) := h.comp _ measurableSet_Icc (by simp [MapsTo])

theorem lawSupportedIn_inf (h : y.LawSupportedIn (Icc a b)) (k : z.LawSupportedIn (Icc a b)) : (y ⊓ z).LawSupportedIn (Icc a b) := by
  rw [lawSupportedIn_Icc_iff₃] at *; exact ⟨le_inf h.1 k.1, inf_le_of_left_le h.2⟩

theorem lawSupportedIn_sup (h : y.LawSupportedIn (Icc a b)) (k : z.LawSupportedIn (Icc a b)) : (y ⊔ z).LawSupportedIn (Icc a b) := by
  rw [lawSupportedIn_Icc_iff₃] at *; exact ⟨le_sup_of_le_left h.1, sup_le h.2 k.2⟩

theorem lawSupportedIn_Icc_add [CompleteSpace α] (h : y.LawSupportedIn (Icc a b)) (k : z.LawSupportedIn (Icc a' b')) : (y + z).LawSupportedIn (Icc (a + a') (b + b')) := by
  rw [lawSupportedIn_Icc_iff₃] at *; exact ⟨by simpa using add_le_add h.1 k.1, by simpa using add_le_add h.2 k.2⟩

namespace Bdd
theorem eventually (h : Bdd y) : ∀ᶠ c in atTop, y.LawSupportedIn (Icc (-c) c) :=
  let ⟨a, b, h⟩ := h; (eventually_ge_atTop (max (-a) b)).mono fun _ _ => h.mono (by grind)

theorem common (h : Bdd y) (k : Bdd z) : ∃ c, y.LawSupportedIn (Icc (-c) c) ∧ z.LawSupportedIn (Icc (-c) c) := (h.eventually.and k.eventually).exists
protected theorem const (c : ℝ) : Bdd (const c : Flag α) := ⟨_, _, lawSupportedIn_const⟩
protected theorem zero : Bdd (0 : Flag α) := .const 0
protected theorem ind (A : α) : Bdd (ind A) := ⟨_, Nullstellensatz.IsWeight.ind A⟩
protected theorem map (h : Bdd y) (f : Map α β) : Bdd (y.map f) := let ⟨_, _, h⟩ := h; ⟨_, _, h.map f⟩
protected theorem comp (h : Bdd y) {φ} (k : Score φ) : Bdd (y.comp φ k) := let ⟨_, _, h⟩ := h; ⟨_, _, h.comp k measurableSet_Icc k.mono.mapsTo_Icc⟩
protected theorem smul (h : Bdd y) (c : ℝ) : Bdd (c • y) := h.comp _
protected theorem shift (h : Bdd y) (c : ℝ) : Bdd (y.shift c) := h.comp _
protected theorem inf (h : Bdd y) (k : Bdd z) : Bdd (y ⊓ z) := let ⟨_, h, k⟩ := h.common k; ⟨_, _, lawSupportedIn_inf h k⟩
protected theorem sup (h : Bdd y) (k : Bdd z) : Bdd (y ⊔ z) := let ⟨_, h, k⟩ := h.common k; ⟨_, _, lawSupportedIn_sup h k⟩
protected theorem add [CompleteSpace α] (h : Bdd y) (k : Bdd z) : Bdd (y + z) := let ⟨_, h, k⟩ := h.common k; ⟨_, _, lawSupportedIn_Icc_add h k⟩

theorem integrable (h : Bdd y) {f : ℝ → ℝ} (c : Continuous f := by fun_prop) : Integrable f y.law := let ⟨_, _, h⟩ := h; h.integrable c

theorem integrable_joint (h : Bdd y) (k : Bdd z) {f : ℝ × ℝ → ℝ} (c : Continuous f := by fun_prop) : Integrable f (joint y z) :=
  let ⟨_, h, k⟩ := h.common k; Nullstellensatz.Shadow.integrable_bounded h k c

theorem isWeight (h : Bdd y) (p : 0 ≤ y) : IsWeight y := let ⟨_, b, h⟩ := h; ⟨b, lawSupportedIn_Icc_iff₃.2 ⟨p, (lawSupportedIn_Icc_iff₃.1 h).2⟩⟩
end Bdd

theorem weight_bdd (h : IsWeight y) : Bdd y := ⟨0, h⟩
theorem weight_nonneg (h : IsWeight y) : 0 ≤ y := (lawSupportedIn_Icc_iff₃.1 h.choose_spec).1
theorem weight_of_le (h : IsWeight z) (p : 0 ≤ y) (l : y ≤ z) : IsWeight y := ⟨_, lawSupportedIn_Icc_iff₃.2 ⟨p, l.trans (lawSupportedIn_Icc_iff₃.1 h.choose_spec).2⟩⟩
theorem weight_smul (h : IsWeight y) (c : ℝ) : IsWeight (c • y) := ((weight_bdd h).smul c).isWeight (fsmul_nonneg c (weight_nonneg h))
theorem weight_inf (h : IsWeight y) (k : IsWeight z) : IsWeight (y ⊓ z) := weight_of_le h (le_inf (weight_nonneg h) (weight_nonneg k)) inf_le_left
theorem weight_sup (h : IsWeight y) (k : IsWeight z) : IsWeight (y ⊔ z) := ((weight_bdd h).sup (weight_bdd k)).isWeight (le_sup_of_le_left (weight_nonneg h))
theorem weight_add [CompleteSpace α] (h : IsWeight y) (k : IsWeight z) : IsWeight (y + z) := ⟨_, add_zero (0 : ℝ) ▸ lawSupportedIn_Icc_add h.choose_spec k.choose_spec⟩

theorem mean_eq_layers (h : 0 ≤ y) : IntegrableOn (fun t => rk (y t)) (Ioi 0) ∧ ∫ t in Ioi 0, rk (y t) = y.mean :=
  y.integrates_mean.on measurableSet_Ioi fun t => by split_ifs with l <;> simp [l, step_eq_top h, not_le.1]

theorem pair_eq_layers (h : 0 ≤ y) (z : Flag α) : IntegrableOn (fun t => z.meanOn (y t)) (Ioi 0) ∧ ∫ t in Ioi 0, z.meanOn (y t) = pair y z :=
  z.pair_comm y ▸ (z.integrates_pair y).on measurableSet_Ioi fun t => by split_ifs with l <;> simp [l, step_eq_top h, not_le.1]

theorem dist_eq_layers (h : 0 ≤ y) (k : 0 ≤ z) : IntegrableOn (fun t => dist (y t) (z t)) (Ioi 0) ∧ ∫ t in Ioi 0, dist (y t) (z t) = dist y z :=
  (y.integrates_dist z).on measurableSet_Ioi fun t => by by_cases l : t ≤ 0 <;> simp [l, step_eq_top h, step_eq_top k, not_le.1]

theorem dist_le_mul_mean (h : 0 ≤ y) (k : 0 ≤ z) (p : 0 ≤ w) (l : ∀ t > 0, dist (y t) (z t) ≤ c * rk (w t)) : dist y z ≤ c * w.mean :=
  (y.integrates_dist z).le (w.integrates_mean.mul c) fun t => by
    split_ifs with m; exacts [by simp [step_eq_top, *], by simpa using l t (not_le.1 m)]

theorem dist_eq_mean (y z : Flag α) : dist y z = (y ⊔ z).mean - (y ⊓ z).mean := (y.integrates_dist z).unique (integrates_rk_sub ..) fun _ => dist_eq_rk ..

theorem dist_le_of_between (h : v ≤ y) (h' : v ≤ z) (k : y ≤ w) (k' : z ≤ w) : dist y z ≤ w.mean - v.mean := by
  rw [dist_eq_mean]; gcongr; exacts [sup_le k k', le_inf h h']

theorem dist_add_add [CompleteSpace α] (y z y' z' : Flag α) : dist (y + z) (y' + z') ≤ dist y y' + dist z z' :=
  (dist_triangle _ (y' + z) _).trans (add_le_add (dist_add_le ..) (by simpa only [add_comm y'] using dist_add_le z z' y'))

instance instContinuousAddFlag [CompleteSpace α] : ContinuousAdd (Flag α) :=
  ⟨(LipschitzWith.uncurry (f := fun y z : Flag α => y + z) (fun z => .mk_one (dist_add_le · · z)) fun y => .mk_one fun z z' => by
    simpa using dist_add_add y z y z').continuous⟩

theorem pair_sub_mono (h : y ≤ y') (k : z ≤ z') : pair y' z - pair y z ≤ pair y' z' - pair y z' := by
  have := ((y.integrates_pair z').sub (y.integrates_pair z)).le ((y'.integrates_pair z').sub (y'.integrates_pair z)) fun t => by
    linarith [Nullstellensatz.Shadow.meanOn_sub_mono h (le_def.1 k t)]
  linarith

theorem pair_le_left (h : y ≤ y') (k : 0 ≤ z) : pair y z ≤ pair y' z := by simpa using pair_sub_mono h k

theorem pair_le_right (h : 0 ≤ y) (k : z ≤ z') : pair y z ≤ pair y z' := by simpa using pair_sub_mono h k

theorem pair_nonneg (h : 0 ≤ y) (k : 0 ≤ z) : 0 ≤ pair y z := by simpa using pair_le_left h k

theorem abs_pair_sub (h : z.LawSupportedIn (Icc (-c) c)) (y y' : Flag α) : |pair y z - pair y' z| ≤ c * dist y y' := by
  have (y y' : Flag α) : pair y z - pair y' z ≤ c * dist y y' := by
    have p := pair_sub_mono (inf_le_left (a := y) (b := y')) (lawSupportedIn_Icc_iff₃.1 h).2
    have q := pair_sub_mono (inf_le_right (a := y) (b := y')) (lawSupportedIn_Icc_iff₃.1 h).1
    simp only [pair_const_right, dist_eq_inf] at *; linarith
  exact abs_sub_le_iff.2 ⟨this .., dist_comm y y' ▸ this ..⟩

theorem Bdd.continuous_pair (h : Bdd z) : Continuous (pair · z) := let ⟨_, h⟩ := h.eventually.exists; (LipschitzWith.of_dist_le' (abs_pair_sub h)).continuous

@[fun_prop] theorem continuous_mean : Continuous (mean : Flag α → ℝ) := (LipschitzWith.mk_one abs_mean_sub_le).continuous

theorem dist_fsmul_fsmul (y : Flag α) (c c' : ℝ) : dist (c • y) (c' • y) = |max c 0 - max c' 0| * ∫ x, |x| ∂y.law := by
  simp only [dist_def, Flag.smul_def, integral_joint_comp_self y _ _ fun p => |p.1 - p.2|, ← sub_mul, abs_mul, integral_const_mul]

theorem dist_fsmul_of_nonneg (h : 0 ≤ y) (p : 0 ≤ c) (q : 0 ≤ c') : dist (c • y) (c' • y) = |c - c'| * y.mean := by
  rw [dist_fsmul_fsmul, max_eq_left p, max_eq_left q, integral_congr_ae (Eventually.mono (nonneg_iff.1 h) fun x => abs_of_nonneg (a := x))]; rfl

instance : ContinuousSMul ℝ (Flag α) := ⟨continuous_iff_continuousAt.2 fun p => tendsto_iff_dist_tendsto_zero.2 <| by
  refine squeeze_zero (fun _ => dist_nonneg) (fun q => dist_triangle _ (q.1 • p.2) _) ?_
  have (c : ℝ) (y z : Flag α) : dist (c • y) (c • z) = max c 0 * dist y z := by rw [← y.dist_smul z (le_max_right ..)]; simp [Flag.smul_def]
  simp only [this, dist_fsmul_fsmul]; exact Continuous.tendsto' (by fun_prop) _ _ (by simp)⟩

theorem dist_normal_le (h : 0 ≤ z) (p : 0 < y.mean) (q : 0 < z.mean) : dist (y.mean⁻¹ • y) (z.mean⁻¹ • z) ≤ 2 * dist y z / y.mean := by
  refine (dist_triangle _ (y.mean⁻¹ • z) _).trans ?_
  rw [y.dist_smul z (by positivity), dist_fsmul_of_nonneg h (by positivity) (by positivity), inv_sub_inv p.ne' q.ne', abs_div, abs_of_pos (mul_pos p q), abs_sub_comm]
  field_simp; linarith [abs_mean_sub_le y z]

theorem add_induction [CompleteSpace α] {p : α → Prop} (closed : IsClosed {X | p X}) (bot : p ⊥) (sup : ∀ X Y, p X → p Y → p (X ⊔ Y)) (l : s < t)
    (h : ∀ a b, s ≤ a + b → p (y a ⊓ z b)) : p ((y + z) t) := by
  let Y (c : ℝ) := lub fun q : ℚ => y q ⊓ z (c - q)
  have le c : Y c ≤ (y + z) c := lub_le fun q => inf_le_add y z (by simp)
  have ge c (k : c < t) : rk ((y + z) t) ≤ rk (Y c) := by
    have := tendsto_real (l := atTop) (joint y z) (S := fun A : Finset ℚ => {p | ∃ a ∈ A, a ≤ p.1 ∧ c - a ≤ p.2}) (T := {p | ∃ a : ℚ, a ≤ p.1 ∧ c - a ≤ p.2})
      (fun _ => measurableSet_setOfPred.2 (by fun_prop)) fun x => by
        by_cases e : ∃ a : ℚ, a ≤ x.1 ∧ c - a ≤ x.2
        · exact (eventually_mem_finset e.choose).mono fun A m => iff_of_true ⟨_, m, e.choose_spec⟩ e
        · exact .of_forall fun A => iff_of_false (fun ⟨a, _, m⟩ => e ⟨a, m⟩) e
    simp only [joint_finsetSup] at this
    rw [rk_add, tendsto_nhds_unique (tendsto_rk (tendsto_lub _)) this]
    exact measureReal_mono fun x (m : t ≤ _) => (exists_rat_btwn (x := c - x.2) (y := x.1) (by linarith)).imp fun a h => by grind
  refine closed.mem_of_tendsto (b := 𝓝[<] t) (f := Y) (((y + z).tendsto_lt t).congr_dist (squeeze_zero' (.of_forall fun _ => dist_nonneg)
    (eventually_nhdsWithin_of_forall fun c k => ?_) (tendsto_sub_nhds_zero_iff.2 (tendsto_rk ((y + z).tendsto_lt t))))) ?_
  · rw [dist_comm, GaussianFoundations.dist_of_le (le c)]; linarith [ge c k]
  · filter_upwards [Ioo_mem_nhdsLT l] with c k
    exact closed.mem_of_tendsto (tendsto_lub _) (.of_forall fun _ => Finset.sup_induction bot (fun _ x _ => sup _ _ x) fun _ _ => h _ _ (by linarith [k.1]))

theorem times_smul [CompleteSpace α] (h : IsWeight y) (k : IsWeight z) (p : 0 < c) : times (c • y) z = c • times y z :=
  Nullstellensatz.times_eq (weight_smul h c) k (fun a a0 b b0 => by
    rw [Flag.smul_apply _ p, Flag.smul_apply _ p]; exact Nullstellensatz.inf_le_times h k (by positivity) b0 (le_of_eq (by ring)))
    (by rw [mean_smul _ p.le, pair_smul_left _ _ p.le, Nullstellensatz.mean_times h k])

theorem smul_times_smul [CompleteSpace α] (h : IsWeight y) (k : IsWeight z) (p : 0 < c) (q : 0 < c') : times (c • y) (c' • z) = (c * c') • times y z := by
  rw [times_smul h (weight_smul k _) p, Nullstellensatz.times_comm h (weight_smul k _), times_smul k h q, Nullstellensatz.times_comm k h, Flag.smul_smul _ p.le q.le]

open Real Nullstellensatz.Shadow

theorem flagExp_eq_comp (h : y.LawSupportedIn (Icc a b)) : flagExp y = y.comp _ (score_exp_min_sub b 0) :=
  comp_congr (S := Icc a b ∩ Iic _) (Eventually.and h (Classical.epsilon_spec (p := fun b => y.LawSupportedIn (Iic b)) ⟨b, h.mono Icc_subset_Iic_self⟩))
    fun x m => by rw [min_eq_left m.1.2, min_eq_left m.2]

theorem isWeight_flagExp (y : Flag α) : IsWeight (flagExp y) :=
  ⟨_, y.lawSupportedIn_comp _ measurableSet_Icc fun _ => ⟨exp_nonneg _, exp_monotone (sub_le_sub_right (min_le_right ..) _)⟩⟩

theorem flagExp_nonneg (y : Flag α) : 0 ≤ flagExp y := weight_nonneg (isWeight_flagExp y)

theorem in_flagExp {P : α → Prop} (h : y.In P) (bot : P ⊥) (top : P ⊤) : (flagExp y).In P := in_comp h bot top _

theorem Bdd.flagExp_apply_exp (h : Bdd y) (t : ℝ) : flagExp y (exp t) = y t := by
  obtain ⟨c, h, l⟩ := (h.eventually.and (eventually_ge_atTop t)).exists
  rw [flagExp_eq_comp h]; exact y.comp_apply _ (by simp [l])

theorem Bdd.flagExp_apply (h : Bdd y) (p : 0 < t) : flagExp y t = y (log t) := by rw [← h.flagExp_apply_exp, exp_log p]

theorem Bdd.eq_flagExp (h : Bdd y) (p : 0 ≤ z) (e : ∀ t, z (exp t) = y t) : z = flagExp y := ext_pos p (flagExp_nonneg y) fun t p => by rw [h.flagExp_apply p, ← e, exp_log p]

@[simp] theorem flagExp_const (c : ℝ) : flagExp (const c : Flag α) = const (exp c) := ((Bdd.const c).eq_flagExp (const_mono (exp_nonneg c)) (by simp [const_apply])).symm

theorem Bdd.flagExp_mono (h : Bdd y) (k : Bdd z) (l : y ≤ z) : flagExp y ≤ flagExp z := le_of_pos_steps (flagExp_nonneg z) fun t p => by rw [h.flagExp_apply p, k.flagExp_apply p]; exact l _

theorem lawSupportedIn_flagExp (h : y.LawSupportedIn (Icc a b)) : (flagExp y).LawSupportedIn (Icc (exp a) (exp b)) := by
  have k : Bdd y := ⟨_, _, h⟩
  simp only [lawSupportedIn_Icc_iff₃, ← flagExp_const] at *; exact ⟨(Bdd.const _).flagExp_mono k h.1, k.flagExp_mono (.const _) h.2⟩

theorem Bdd.flagExp_shift (h : Bdd y) (c : ℝ) : flagExp (y.shift c) = exp c • flagExp y :=
  ((h.shift c).eq_flagExp (fsmul_nonneg _ (flagExp_nonneg y)) (by simp [Flag.smul_apply _ (exp_pos c), ← exp_sub, h.flagExp_apply_exp])).symm

theorem Bdd.map_flagExp (h : Bdd y) (f : Map α β) : (flagExp y).map f = flagExp (y.map f) := (h.map f).eq_flagExp (weight_nonneg ((isWeight_flagExp y).map f)) (by simp [h.flagExp_apply_exp])

theorem Bdd.integral_flagExp (h : Bdd y) (f : ℝ → ℝ) (m : Measurable f := by fun_prop) : ∫ x, f x ∂(flagExp y).law = ∫ x, f (exp x) ∂y.law := by
  obtain ⟨a, b, h⟩ := h; rw [flagExp_eq_comp h, y.integral_comp _ f]; exact integral_congr_ae (Eventually.mono h fun x m => by simp [m.2])

theorem Bdd.mean_flagExp (h : Bdd y) : (flagExp y).mean = ∫ x, exp x ∂y.law := h.integral_flagExp _

theorem Bdd.integral_flagExp_left (h : Bdd y) (z : Flag α) (f : ℝ × ℝ → ℝ) (m : Measurable f := by fun_prop) :
    ∫ p, f p ∂joint (flagExp y) z = ∫ p, f (exp p.1, p.2) ∂joint y z := by
  obtain ⟨a, b, h⟩ := h; rw [flagExp_eq_comp h, ← z.comp_id .id, integral_joint_comp _ _ _ _ f, z.comp_id]
  exact integral_congr_ae ((ae_fst y z h).mono fun x m => by simp [m.2])

theorem Bdd.integral_flagExp_right (h : Bdd z) (y : Flag α) (f : ℝ × ℝ → ℝ) (m : Measurable f := by fun_prop) :
    ∫ p, f p ∂joint y (flagExp z) = ∫ p, f (p.1, exp p.2) ∂joint y z := by rw [integral_swap, h.integral_flagExp_left y _, integral_swap]

theorem Bdd.flagExp_add [CompleteSpace α] (h : Bdd y) (k : Bdd z) : flagExp (y + z) = times (flagExp y) (flagExp z) := by
  refine (Nullstellensatz.times_eq (isWeight_flagExp y) (isWeight_flagExp z) (fun a p b q => ?_) ?_).symm
  · obtain l | l := le_or_gt (a * b) 0; · simp [step_eq_top (flagExp_nonneg _) l]
    have p' := pos_of_mul_pos_left l q; have q' := pos_of_mul_pos_right l p
    rw [h.flagExp_apply p', k.flagExp_apply q', (h.add k).flagExp_apply l]; exact inf_le_add _ _ (log_mul p'.ne' q'.ne').le
  · rw [(h.add k).mean_flagExp, integral_law_add _ _ _, pair, h.integral_flagExp_left _ _, k.integral_flagExp_right _ _]; simp [exp_add]

theorem Bdd.boltzmannNormalizedExp_eq [Nontrivial α] (h : Bdd y) : boltzmannNormalizedExp y = (flagExp y).mean⁻¹ • flagExp y := by
  have ⟨a, b, k⟩ := h
  rw [h.mean_flagExp, ← Nullstellensatz.exp_logMeanExp k, Nullstellensatz.boltzmannNormalizedExp_eq k, flagExp_eq_comp k, smul_eq _ (by positivity), comp_comp]
  simp [exp_sub, div_eq_inv_mul]

theorem flagLog_apply (h : y.LawSupportedIn (Icc a b)) (p : 0 < a) (t : ℝ) : flagLog y t = y (exp t) := by
  have := lawSupportedIn_Ici_iff.1 (Classical.epsilon_spec (p := fun a => y.LawSupportedIn (Ici (exp a))) ⟨log a, (exp_log p).symm ▸ h.mono Icc_subset_Ici_self⟩)
  set c := Classical.epsilon fun a => y.LawSupportedIn (Ici (exp a))
  show y.comp _ (score_log_max (exp_pos c)) t = _
  have e x : t ≤ log (max x (exp c)) ↔ exp t ≤ x ∨ t ≤ c := by rw [le_log_iff_exp_le (by positivity)]; simp
  by_cases l : t ≤ c
  · exact (y.comp_apply_top _ (by simp [e, l])).trans (top_unique (this ▸ y.antitone (exp_monotone l))).symm
  · exact y.comp_apply _ (by simp [e, l])

theorem lawSupportedIn_flagLog (h : y.LawSupportedIn (Icc a b)) (p : 0 < a) : (flagLog y).LawSupportedIn (Icc (log a) (log b)) := by
  simp only [lawSupportedIn_Icc_iff, flagLog_apply h p, exp_log p]
  exact (lawSupportedIn_Icc_iff.1 h).imp_right fun k t l => k _ ((le_exp_log b).trans_lt (exp_lt_exp.2 l))

theorem flagExp_flagLog (h : y.LawSupportedIn (Icc a b)) (p : 0 < a) : flagExp (flagLog y) = y :=
  (Bdd.eq_flagExp ⟨_, _, lawSupportedIn_flagLog h p⟩ ((const_mono p.le).trans (lawSupportedIn_Icc_iff₃.1 h).1) fun t => (flagLog_apply h p t).symm).symm

theorem Bdd.flagLog_flagExp (h : Bdd y) : flagLog (flagExp y) = y := let ⟨_, _, k⟩ := h; Flag.ext fun t => by rw [flagLog_apply (lawSupportedIn_flagExp k) (exp_pos _), h.flagExp_apply_exp]

theorem Bdd.jensen (h : Bdd y) (l : c * rk A ≤ y.meanOn A) : rk A * exp c ≤ (flagExp y).mean := by
  have := integral_mono_ae (μ := joint y (ind A)) (f := fun p => exp c * (p.1 - c + 1) * p.2) (g := fun p => exp p.1) (h.integrable_joint (.ind A))
    (h.integrable_joint (.ind A)) <| (ae_snd _ _ ((lawSupportedIn_Icc_iff (a := 0) (b := 1)).2 (by simp only [ind_apply]; grind))).mono fun p m => by
      refine le_trans ?_ (mul_le_of_le_one_right (exp_nonneg _) m.2); have := m.1; dsimp only
      grw [add_one_le_exp, ← exp_add, add_sub_cancel]
  rw [Flag.integral_fst _ _ exp, ← h.mean_flagExp, integral_quad _ _ 0 (exp c) 0 0 (exp c * (1 - c)) 0, pair_ind, mean_ind] at this
  nlinarith [exp_pos c]

end GaussianFoundations.Existence.Flags
