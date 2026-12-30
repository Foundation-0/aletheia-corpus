module
public import AbcConjecture.Foundations.WittJets.Definitions.ExactModules
import AbcConjecture.Foundations.WittJets.ExactJets.Submodules.BoxModules

@[expose] public section
open Filter
open scoped BigOperators
set_option linter.unusedSectionVars false
noncomputable section
namespace AbcFoundations.WittJets
open JetTheory
variable {p m : ℕ}

def low (p m d : ℕ) : Sm p m := Finsupp.supported _ _ (Set.Iio d)

def IsUnimodularVector (a : AA p m) : Prop := ∃ g : FinitaryGLZModPow p m, JetTheory.fr g 0 = a

variable [Fact p.Prime] {A A' N N' C C' : Sm p m} {g g' : FinitaryGLZModPow p m} {d : ℕ} {j : Fin d → ℕ}

theorem fg_iff_finite : N.FG ↔ Finite N := by
  rw [← Module.Finite.iff_fg]
  exact ⟨fun _ => Module.finite_of_finite (ZMod (p ^ (m + 1))), fun _ => Module.Finite.of_finite⟩

theorem fg_iff_le_low : N.FG ↔ ∃ d, N ≤ low p m d := by
  refine ⟨fun ⟨s, hs⟩ => ?_, fun ⟨d, le⟩ => ?_⟩
  · refine ⟨s.sup (fun a => a.support.sup id) + 1, hs ▸ Submodule.span_le.2 fun a ha l hl => ?_⟩
    exact Nat.lt_succ_of_le ((Finset.le_sup (f := id) hl).trans (Finset.le_sup (f := fun a => a.support.sup id) ha))
  · have : Finite (low p m d) := Finite.of_equiv _ (Finsupp.supportedEquivFinsupp (Set.Iio d)).symm.toEquiv
    exact fg_iff_finite.2 (Finite.of_injective _ (Submodule.inclusion_injective le))

theorem Cof.not_fg (h : Cof N) : ¬ N.FG := fun fg => by
  obtain ⟨d, le⟩ := fg_iff_le_low.1 fg
  obtain ⟨l, mem, big⟩ := (Eventually.and h (eventually_ge_atTop d)).exists
  have : l ∈ (eA l : AA p m).support := by simpa using ModBox.one_ne_zero'
  exact absurd (le mem this) (not_lt.2 big)

theorem Cof.mono (h : Cof N) (le : N ≤ N') : Cof N' := Eventually.mono h fun _ hl => le hl
theorem Cof.inf (h : Cof N) (h' : Cof N') : Cof (N ⊓ N') := h.and h'
theorem cof_top : Cof (⊤ : Sm p m) := .of_forall fun _ => trivial
theorem cof_far (g : FinitaryGLZModPow p m) (d : ℕ) : Cof (far g d) := by
  filter_upwards [g.2, eventually_ge_atTop d] with l fixed big
  exact Submodule.subset_span ⟨l, big, fixed⟩

theorem cof_hyp (g : FinitaryGLZModPow p m) (l : ℕ) : Cof (hyp g l) := by
  filter_upwards [g.2, eventually_ne_atTop l] with k fixed ne
  exact Submodule.subset_span ⟨k, ne, fixed⟩

theorem fg_line (a : AA p m) (i : ℕ) : (ln a i).FG := Submodule.fg_span_singleton _
theorem fg_diag (g : FinitaryGLZModPow p m) (j : Fin d → ℕ) : (diag g j).FG := Submodule.fg_iSup _ fun _ => fg_line _ _
theorem fg_low (d : ℕ) : (low p m d).FG := fg_iff_le_low.2 ⟨d, le_rfl⟩
theorem fg_of_le (h : N'.FG) (le : N ≤ N') : N.FG := by
  obtain ⟨d, le'⟩ := fg_iff_le_low.1 h
  exact fg_iff_le_low.2 ⟨d, le.trans le'⟩

theorem IsAdmissibleModule.sup (h : IsAdmissibleModule N) (h' : IsAdmissibleModule N') : IsAdmissibleModule (N ⊔ N') := by
  rcases h with h | h
  · exact h'.imp h.sup fun h' => h'.mono le_sup_right
  · exact .inr (h.mono le_sup_left)

theorem IsAdmissibleModule.inf (h : IsAdmissibleModule N) (h' : IsAdmissibleModule N') : IsAdmissibleModule (N ⊓ N') := by
  rcases h with h | h
  · exact .inl (fg_of_le h inf_le_left)
  · exact h'.imp (fun h' => fg_of_le h' inf_le_right) h.inf

theorem Split.adms (h : Split g N) : IsAdmissibleModule N := by
  obtain ⟨d, j, -, rfl | rfl⟩ := h
  · exact .inl (fg_diag g j)
  · exact .inr ((cof_far g d).mono le_sup_right)

theorem LivesOffFrameVector.adms {l : ℕ} (h : LivesOffFrameVector g l N) : IsAdmissibleModule N := h.imp And.left And.left
private theorem low_eq_diag (d : ℕ) : low p m d = diag 1 fun _ : Fin d => m + 1 := by
  rw [ModBox.diag_top_eq_span, low, Finsupp.supported_eq_span_single]
  rfl

private theorem diag_far (g : FinitaryGLZModPow p m) (d : ℕ) : IsCompl (diag g fun _ : Fin d => m + 1) (far g d) := by
  simpa only [ModBox.diag_top_eq_span, far, Set.compl_Iio] using ModBox.isCompl_span g (Set.Iio d)

private theorem low_far (d : ℕ) : IsCompl (low p m d) (far 1 d) := low_eq_diag (p := p) (m := m) d ▸ diag_far 1 d

theorem cof_eq (h : ∀ l, d ≤ l → eA l ∈ C) : C = C ⊓ low p m d ⊔ far 1 d := by
  have le : far 1 d ≤ C := Submodule.span_le.2 (by rintro _ ⟨l, hl, rfl⟩; exact h l hl)
  rw [inf_sup_assoc_of_le _ le, (low_far d).sup_eq_top, inf_top_eq]

theorem isCompl_low_far (d : ℕ) : IsCompl (low p m d) (far 1 d) :=
  low_far d

theorem isCompl_hyp (g : FinitaryGLZModPow p m) (l : ℕ) : IsCompl (.span _ {JetTheory.fr g l}) (hyp g l) := by
  simpa only [hyp, Set.image_singleton] using ModBox.isCompl_span g {l}

theorem isCompl_diag_far (g : FinitaryGLZModPow p m) (d : ℕ) : IsCompl (diag g fun _ : Fin d => m + 1) (far g d) :=
  diag_far g d

theorem mv_one (N : Sm p m) : mv 1 N = N :=
  Submodule.map_id N

theorem mv_mul (g g' : FinitaryGLZModPow p m) (N : Sm p m) : mv (g * g') N = mv g (mv g' N) :=
  Submodule.map_comp _ _ N

theorem mv_sup : mv g (N ⊔ N') = mv g N ⊔ mv g N' := Submodule.map_sup _ _ _
theorem mv_inf : mv g (N ⊓ N') = mv g N ⊓ mv g N' := Submodule.map_inf _ g.1.injective
theorem mv_bot : mv g (⊥ : Sm p m) = ⊥ := Submodule.map_bot _

theorem mv_span (s : Set (AA p m)) : mv g (.span _ s) = .span _ (g.1 '' s) :=
  Submodule.map_span _ s

theorem map_line₂ (a : AA p m) (i : ℕ) : mv g (ln a i) = ln (g.1 a) i := by
  rw [ln, mv_span, Set.image_singleton, map_smul, ln]

theorem mv_diag : mv g (diag g' j) = diag (g * g') j := by
  rw [diag, mv, Submodule.map_iSup]
  exact iSup_congr fun l => map_line₂ _ _

theorem mv_hyp (l : ℕ) : mv g (hyp g' l) = hyp (g * g') l := by
  rw [hyp, mv_span, ← Set.image_comp]
  rfl

theorem fg_mv : (mv g N).FG ↔ N.FG := by
  refine ⟨fun h => ?_, fun h => h.map _⟩
  rw [← mv_one N, ← inv_mul_cancel g, mv_mul]
  exact h.map _

theorem cof_mv : Cof (mv g N) ↔ Cof N := by
  refine eventually_congr (Eventually.mono g.2 fun l fixed => ⟨?_, fun h => ⟨_, h, fixed⟩⟩)
  rintro ⟨a, ha, e⟩
  obtain rfl : a = eA l := g.1.injective (e.trans fixed.symm)
  exact ha

theorem IsAdmissibleModule.mv (h : IsAdmissibleModule N) (g : FinitaryGLZModPow p m) : IsAdmissibleModule (mv g N) := h.imp fg_mv.2 cof_mv.2

theorem LivesOffFrameVector.mv {l : ℕ} (h : LivesOffFrameVector g' l N) (g : FinitaryGLZModPow p m) : LivesOffFrameVector (g * g') l (mv g N) := by
  refine h.imp (fun h => ⟨fg_mv.2 h.1, ?_⟩) fun h => ⟨cof_mv.2 h.1, _, h.2, rfl⟩
  rw [← mv_hyp]
  exact Submodule.map_mono h.2

private theorem mv_low_le (h : FinitaryGLRing.MemFiniteLevel g d) : mv g (low p m d) ≤ low p m d := by
  conv_lhs => rw [low, Finsupp.supported_eq_span_single, mv_span]
  refine Submodule.span_le.2 ?_
  rintro _ ⟨_, ⟨l, hl, rfl⟩, rfl⟩ k hk
  exact Finset.mem_range.1 (h.2 l hl hk)

theorem eventually_mv_low (g : FinitaryGLZModPow p m) : ∀ᶠ d in atTop,
    mv g (low p m d) = low p m d ∧ far g d = far 1 d ∧ (diag g fun _ : Fin d => m + 1) = low p m d := by
  filter_upwards [FinitaryGLRing.eventually_in g, FinitaryGLRing.eventually_in g⁻¹] with d h h'
  have keeps : mv g (low p m d) = low p m d := by
    refine le_antisymm (mv_low_le h) ?_
    conv_lhs => rw [← mv_one (low p m d), ← mul_inv_cancel g, mv_mul]
    exact Submodule.map_mono (mv_low_le h')
  refine ⟨keeps, congrArg (Submodule.span _) (Set.image_congr h.1), ?_⟩
  rw [← keeps, low_eq_diag, mv_diag, mul_one]

theorem line_top (a : AA p m) : ln a (m + 1) = .span _ {a} := by simp [ln]
theorem line_zero₂ (a : AA p m) : ln a 0 = ⊥ := by
  rw [ln, ModBox.pow_eq_zero (Nat.sub_zero _).ge, zero_smul, Submodule.span_zero_singleton]

theorem line_mono₂ (a : AA p m) {i i' : ℕ} (h : i ≤ i') : ln a i ≤ ln a i' := by
  obtain ⟨c, hc⟩ := pow_dvd_pow (p : ZMod (p ^ (m + 1))) (Nat.sub_le_sub_left h (m + 1))
  rw [ln, Submodule.span_singleton_le_iff_mem, hc, mul_comm, mul_smul]
  exact Submodule.smul_mem _ c (Submodule.mem_span_singleton_self _)

private theorem reduceVecModP_fr_ne_zero (g : FinitaryGLZModPow p m) (l : ℕ) : reduceVecModP (JetTheory.fr g l) ≠ 0 := fun zero => by
  have killed : (p : ZMod (p ^ (m + 1))) ^ m • JetTheory.fr g l = 0 := Finsupp.ext fun k => by
    obtain ⟨c, hc⟩ := ModBox.digit_zero_eq_zero_iff_dvd.1 (DFunLike.congr_fun zero k)
    rw [Finsupp.smul_apply, hc, smul_eq_mul, ← mul_assoc, ← pow_succ, ModBox.pow_eq_zero le_rfl, zero_mul]
    rfl
  rw [← map_smul, map_eq_zero_iff _ g.1.injective, Finsupp.smul_single, smul_eq_mul, mul_one,
    Finsupp.single_eq_zero] at killed
  exact ModBox.pow_ne_zero_of_le le_rfl killed

theorem isUnimodularVector_iff_reduceVecModP_ne_zero {a : AA p m} : IsUnimodularVector a ↔ reduceVecModP a ≠ 0 := by
  refine ⟨fun ⟨g, e⟩ => e ▸ reduceVecModP_fr_ne_zero g 0, fun h => ?_⟩
  obtain ⟨g, hg⟩ := exists_frame (fun _ : Fin 1 => a) (linearIndependent_unique_iff.2 h) Fin.valEmbedding
  exact ⟨g, hg 0⟩

theorem isUnimodularVector_frameVector (g : FinitaryGLZModPow p m) (l : ℕ) : IsUnimodularVector (JetTheory.fr g l) :=
  isUnimodularVector_iff_reduceVecModP_ne_zero.2 (reduceVecModP_fr_ne_zero g l)

set_option linter.unusedVariables false in
theorem mem_diag (hj : ∀ l, j l ≤ m + 1) {a : AA p m} : a ∈ diag g j ↔
    (∀ l : Fin d, (p : ZMod (p ^ (m + 1))) ^ (m + 1 - j l) ∣ g.1.symm a l) ∧ ∀ l, d ≤ l → g.1.symm a l = 0 := by
  rw [ModBox.diag_eq_box, ModBox.mem_box]
  refine ⟨fun h => ⟨fun l => ?_, fun l hl => ?_⟩, fun h l => ?_⟩
  · simpa only [dite_eq_left l.2] using h l
  · simpa only [dite_eq_right (not_lt.2 hl), ModBox.pow_top_dvd] using h l
  · by_cases hl : l < d
    · simpa only [dite_eq_left hl] using h.1 ⟨l, hl⟩
    · simpa only [dite_eq_right hl, ModBox.pow_top_dvd] using h.2 l (not_lt.1 hl)

theorem ln_le_diag_iff_pow_dvd_coords (hj : ∀ l, j l ≤ m + 1) {a : AA p m} {i : ℕ} (hi : i ≤ m + 1) : ln a i ≤ diag g j ↔
    (∀ l : Fin d, (p : ZMod (p ^ (m + 1))) ^ (i - j l) ∣ g.1.symm a l) ∧
      ∀ l, d ≤ l → (p : ZMod (p ^ (m + 1))) ^ i ∣ g.1.symm a l := by
  rw [ln, Submodule.span_singleton_le_iff_mem, mem_diag hj]
  simp only [map_smul, Finsupp.smul_apply, smul_eq_mul]
  refine and_congr (forall_congr' fun l => ?_) (forall₂_congr fun l _ => ?_)
  · have := hj l
    rw [ModBox.pow_dvd_pow_mul (Nat.sub_le _ _), show m + 1 - j l - (m + 1 - i) = i - j l by omega]
  · rw [← ModBox.pow_top_dvd, ModBox.pow_dvd_pow_mul le_rfl, Nat.sub_sub_self hi]

theorem diag_extend {d' : ℕ} (h : d ≤ d') :
    diag g j = diag g fun l : Fin d' => if hl : (l : ℕ) < d then j ⟨l, hl⟩ else 0 := by
  rw [ModBox.diag_eq_box, ModBox.diag_eq_box]
  refine congrArg _ (funext fun l => ?_)
  by_cases hl : l < d
  · simp [hl, hl.trans_le h]
  · simp [hl]

theorem diag_far_extend {d' : ℕ} (h : d ≤ d') : diag g j ⊔ far g d =
    (diag g fun l : Fin d' => if hl : (l : ℕ) < d then j ⟨l, hl⟩ else m + 1) ⊔ far g d' := by
  rw [ModBox.diag_eq_box, ModBox.diag_eq_box, ModBox.far_eq_box, ModBox.far_eq_box, ModBox.box_sup, ModBox.box_sup]
  refine congrArg _ (funext fun l => ?_)
  by_cases hl : l < d
  · simp [hl, hl.trans_le h]
  · by_cases hl' : l < d' <;> simp [hl, hl']

theorem diag_far_inf (hj : ∀ l, j l ≤ m + 1) :
    (diag g j ⊔ far g d) ⊓ (diag g fun _ : Fin d => m + 1) = diag g j := by
  have le : diag g j ≤ diag g fun _ : Fin d => m + 1 := iSup_mono fun l => line_mono₂ _ (hj l)
  rw [sup_inf_assoc_of_le _ le, (diag_far g d).symm.inf_eq_bot, sup_bot_eq]

private theorem diag_succ (j : Fin (d + 1) → ℕ) :
    diag g j = (diag g fun l : Fin d => j l.castSucc) ⊔ ln (JetTheory.fr g d) (j (Fin.last d)) := by
  refine le_antisymm (iSup_le fun l => ?_) (sup_le (iSup_le fun l => ?_) ?_)
  · induction l using Fin.lastCases with
    | last => exact le_sup_right
    | cast l => exact le_sup_of_le_left (le_iSup (fun l : Fin d => ln (JetTheory.fr g l) (j l.castSucc)) l)
  · exact le_iSup (fun l : Fin (d + 1) => ln (JetTheory.fr g l) (j l)) l.castSucc
  · exact le_iSup (fun l : Fin (d + 1) => ln (JetTheory.fr g l) (j l)) (Fin.last d)

private theorem diag_two (i i' : ℕ) : diag g ![i, i'] = ln (JetTheory.fr g 0) i ⊔ ln (JetTheory.fr g 1) i' := by
  refine le_antisymm (iSup_le fun l => ?_) (sup_le (le_iSup_of_le 0 le_rfl) (le_iSup_of_le 1 le_rfl))
  induction l using Fin.cases with
  | zero => exact le_sup_left
  | succ l => exact Subsingleton.elim 0 l ▸ le_sup_right

theorem exists_slopeSubmodule_eq_diag (g : FinitaryGLZModPow p m) (s) : ∃ g' : FinitaryGLZModPow p m, JetTheory.fr g' 0 = JetTheory.fr g 0 + s • JetTheory.fr g 1 ∧
    (∀ l, l ≠ 0 → JetTheory.fr g' l = JetTheory.fr g l) ∧ slopeSubmodule g s = diag g' ![m + 1, m] := by
  obtain ⟨t, zero, off⟩ := ModBox.exists_move (p := p) (m := m) s
  have zero' : JetTheory.fr (g * t) 0 = JetTheory.fr g 0 + s • JetTheory.fr g 1 := by
    rw [← map_smul, ← map_add, ← zero]
    rfl
  have off' : ∀ l, l ≠ 0 → JetTheory.fr (g * t) l = JetTheory.fr g l := fun l hl => congrArg g.1 (off l hl)
  refine ⟨g * t, zero', off', ?_⟩
  rw [diag_two, line_top, zero', off' 1 one_ne_zero, ln, Nat.add_sub_cancel_left, pow_one, slopeSubmodule, Submodule.span_insert]

theorem span_pair_eq (g : FinitaryGLZModPow p m) : (.span _ {JetTheory.fr g 0, JetTheory.fr g 1} : Sm p m) = diag g ![m + 1, m + 1] := by
  rw [diag_two, line_top, line_top, Submodule.span_insert]

theorem relIndex_ne_zero (h : A.FG ∨ Cof N) : N.toAddSubgroup.relIndex A.toAddSubgroup ≠ 0 := by
  have fin : ∀ A : Sm p m, A.FG → N.toAddSubgroup.relIndex A.toAddSubgroup ≠ 0 := fun A hA =>
    have : Finite A.toAddSubgroup := fg_iff_finite.1 hA
    AddSubgroup.index_ne_zero_of_finite
  rcases h with h | h
  · exact fin A h
  · obtain ⟨d, hd⟩ := eventually_atTop.1 h
    have le : far 1 d ≤ N := Submodule.span_le.2 (by rintro _ ⟨l, hl, rfl⟩; exact hd l hl)
    have top : low p m d ⊔ N = ⊤ := top_unique ((low_far d).sup_eq_top.ge.trans (sup_le_sup_left le _))
    refine fun zero => fin _ (fg_low d) ?_
    rw [← AddSubgroup.relIndex_sup_right, ← Submodule.sup_toAddSubgroup, top]
    exact AddSubgroup.relIndex_eq_zero_of_le_right le_top zero

theorem relLength_of_le₃ (h : A ≤ N) : rlen A N = 0 := by
  rw [rlen, AddSubgroup.relIndex_eq_one.2 h, Nat.cast_one, Real.logb_one]

theorem relLength_inf₂ (A N : Sm p m) : rlen A (A ⊓ N) = rlen A N := by
  rw [rlen, rlen, ← AddSubgroup.inf_relIndex_left A.toAddSubgroup N.toAddSubgroup]
  rfl

theorem relLength_sup₃ (A N : Sm p m) : rlen (A ⊔ N) N = rlen A N := by
  rw [rlen, rlen, Submodule.sup_toAddSubgroup, AddSubgroup.relIndex_sup_right]

theorem relLength_add₂ {N'' : Sm p m} (h₁ : N'' ≤ N') (h₂ : N' ≤ N) (h : N.FG ∨ Cof N'') :
    rlen N N'' = rlen N N' + rlen N' N'' := by
  have mul := AddSubgroup.relIndex_mul_relIndex N''.toAddSubgroup N'.toAddSubgroup N.toAddSubgroup h₁ h₂
  have ne := relIndex_ne_zero h
  rw [← mul, mul_ne_zero_iff] at ne
  rw [rlen, ← mul, Nat.cast_mul, Real.logb_mul (Nat.cast_ne_zero.2 ne.1) (Nat.cast_ne_zero.2 ne.2), add_comm]
  rfl

theorem length_sup_add_length_inf_of_fg (h : N.FG) (h' : N'.FG) : rlen (N ⊔ N') ⊥ + rlen (N ⊓ N') ⊥ = rlen N ⊥ + rlen N' ⊥ := by
  rw [relLength_add₂ bot_le le_sup_right (.inl (h.sup h')), relLength_add₂ (N := N) bot_le inf_le_left (.inl h), relLength_sup₃,
    relLength_inf₂]
  ring

private theorem length_ln_frameVector (g : FinitaryGLZModPow p m) (l : ℕ) {i : ℕ} (hi : i ≤ m + 1) : rlen (ln (JetTheory.fr g l) i) ⊥ = i := by
  have cyclic : ∀ x : AA p m, (Submodule.span (ZMod (p ^ (m + 1))) {x}).toAddSubgroup = .zmultiples x := fun x => by
    refine le_antisymm (fun y hy => ?_) (AddSubgroup.zmultiples_le_of_mem (Submodule.mem_span_singleton_self x))
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hy
    obtain ⟨k, rfl⟩ := ZMod.natCast_zmod_surjective c
    rw [Nat.cast_smul_eq_nsmul]
    exact AddSubgroup.nsmul_mem_zmultiples x k
  have inj : Function.Injective (LinearMap.toSpanSingleton (ZMod (p ^ (m + 1))) _ (JetTheory.fr g l)) := fun c c' e => by
    have : g.1 (c • eA l) = g.1 (c' • eA l) := by simpa only [map_smul, LinearMap.toSpanSingleton_apply] using e
    simpa using DFunLike.congr_fun (g.1.injective this) l
  have order := addOrderOf_injective (LinearMap.toSpanSingleton _ _ (JetTheory.fr g l)).toAddMonoidHom inj
    ((p : ZMod (p ^ (m + 1))) ^ (m + 1 - i))
  rw [ModBox.addOrderOf_pow hi] at order
  have one_lt : (1 : ℝ) < p := Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt
  rw [rlen, Submodule.bot_toAddSubgroup, AddSubgroup.relIndex_bot_left, ln, cyclic, Nat.card_zmultiples]
  erw [order]
  rw [Nat.cast_pow, Real.logb_pow, Real.logb_self_eq_one one_lt, mul_one]

theorem length_diag_eq_sum (hj : ∀ l, j l ≤ m + 1) : rlen (diag g j) ⊥ = ∑ l, (j l : ℝ) := by
  induction d with
  | zero => rw [relLength_of_le₃ (A := diag g j) (iSup_le fun l : Fin 0 => l.elim0), Finset.univ_eq_empty, Finset.sum_empty]
  | succ d ih =>
    have low : (diag g fun l : Fin d => j l.castSucc) ≤ diag g fun _ : Fin d => m + 1 :=
      iSup_mono fun l => line_mono₂ _ (hj _)
    have high : ln (JetTheory.fr g d) (j (Fin.last d)) ≤ far g d :=
      ((line_mono₂ _ (hj _)).trans (line_top _).le).trans (Submodule.span_mono (by simpa using ⟨d, le_rfl, rfl⟩))
    have modular := length_sup_add_length_inf_of_fg (fg_diag g fun l : Fin d => j l.castSucc) (fg_line (JetTheory.fr g d) (j (Fin.last d)))
    rw [((diag_far g d).disjoint.mono low high).eq_bot, relLength_of_le₃ le_rfl, add_zero, ← diag_succ,
      ih fun l => hj _, length_ln_frameVector g d (hj _)] at modular
    rw [modular, Fin.sum_univ_castSucc]

theorem length_ln_of_isUnimodularVector {a : AA p m} (ha : IsUnimodularVector a) {i : ℕ} (hi : i ≤ m + 1) : rlen (ln a i) ⊥ = i := by
  obtain ⟨g, rfl⟩ := ha
  exact length_ln_frameVector g 0 hi

theorem relLength_of_isCompl (h : IsCompl A A') (hN : N = N ⊓ A ⊔ N ⊓ A') :
    rlen N A' = rlen (N ⊓ A) ⊥ ∧ rlen ⊤ (N ⊔ A') = rlen A N := by
  constructor
  · have disj : N ⊓ A ⊓ (N ⊓ A') = ⊥ := (h.disjoint.mono inf_le_right inf_le_right).eq_bot
    rw [← relLength_inf₂ N A']
    conv_lhs => enter [1]; rw [hN]
    rw [relLength_sup₃, ← relLength_inf₂, disj]
  · have top : A ⊔ (N ⊔ A') = ⊤ := top_unique (h.sup_eq_top.ge.trans (sup_le_sup_left le_sup_right _))
    have part : N ⊔ A' = N ⊓ A ⊔ A' := by
      conv_lhs => rw [hN]
      rw [sup_assoc, sup_eq_right.2 (inf_le_right : N ⊓ A' ≤ A')]
    have meet : A ⊓ (N ⊔ A') = A ⊓ N := by
      rw [part, inf_comm, sup_inf_assoc_of_le _ inf_le_right, h.symm.inf_eq_bot, sup_bot_eq, inf_comm]
    rw [← top, relLength_sup₃, ← relLength_inf₂, meet, relLength_inf₂]

end AbcFoundations.WittJets
