module

public import AbcConjecture.Foundations.Places.BinaryApproximation.Bits
public import AbcConjecture.Foundations.Places.BinaryApproximation.Distance

@[expose] public section

open MeasureTheory Filter Topology
noncomputable section
namespace AbcFoundations.BinaryApprox
open LeveledPartitionParty FiniteEntropy₂
set_option warn.classDefReducibility false

section General
variable {N N' : Type} [Alphabet N] [DecidableEq N] [Alphabet N'] [DecidableEq N'] {I : Finset N}
  {J : Finset N'} {x : LeveledPartitionParty N} {A A' : Omega N' → Omega N}

def pullBy (A : Omega N' → Omega N) (x : LeveledPartitionParty N) : LeveledPartitionParty N' := cut fun t => Setoid.comap A (x t)

omit [DecidableEq N] [DecidableEq N'] in
theorem comap_mono (A : Omega N' → Omega N) : Monotone (Setoid.comap A : Var N → Var N') :=
  fun _ _ h _ _ e => h e

omit [DecidableEq N] in
theorem pullBy_isOn (h : x.IsOn I) (hA : fine J ≤ Setoid.comap A (fine I)) :
    (pullBy A x).Chain ∧ (pullBy A x).IsOn J := by
  refine cut_isOn ((comap_mono A).comp h.mono) ?_ (fun t => ?_) (h.high.imp fun t ht => ?_)
    fun t ht => hA.trans (comap_mono A (h.pos t ht))
  · have := h.finite.image (Setoid.comap A)
    rwa [← Set.range_comp] at this
  · obtain ⟨ε, hε, e⟩ := h.left t
    exact ⟨ε, hε, fun s hs => by rw [e s hs]⟩
  · rw [ht]; rfl

theorem restrict_extend (I : Finset N) (b : (n : I) → Fin (Alphabet.size (n : N))) :
    (fun n : I => extend I b n) = b := funext fun n => dite_eq_left n.2

theorem fine_extend_iff {ω : Omega N} {b : (n : I) → Fin (Alphabet.size (n : N))} :
    fine I ω (extend I b) ↔ (fun n : I => ω n) = b := by
  rw [fine, Setoid.ker_def, restrict_extend]

theorem fine_extend (I : Finset N) (ω : Omega N) : fine I ω (extend I fun n => ω n) :=
  fine_extend_iff.2 rfl

omit [DecidableEq N] in
theorem ent_comap (J : Finset N') (A : Omega N' → Omega N) (Y : Var N) :
    ent J (Setoid.comap A Y) = H fun a => Quotient.mk Y (A (extend J a)) := by
  rw [ent_eq_H]
  exact H_congr fun a b => Quotient.eq.trans (Quotient.eq (r := Setoid.comap A Y)).symm

omit [DecidableEq N] in
theorem ent_inf_sub (J : Finset N') (A A' : Omega N' → Omega N) (Y : Var N) :
    ent J (Setoid.comap A Y ⊓ Setoid.comap A' Y) - ent J (Setoid.comap A' Y) =
      condH (fun a => Quotient.mk Y (A (extend J a))) fun a => Quotient.mk Y (A' (extend J a)) := by
  rw [condH, ent_comap J A', ent_eq_H]
  congr 1
  refine H_congr fun a b => ?_
  rw [Prod.mk.injEq, Quotient.eq, Quotient.eq, Quotient.eq]
  rfl

theorem exists_gap_le (I : Finset N) {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ (J : Finset N')
    (A A' : Omega N' → Omega N) (Y : Var N), Y.IsVariableOn I → alphabetProbOn J (fun ω => ¬ fine I (A ω) (A' ω)) ≤ δ →
      gap J (Setoid.comap A Y) (Setoid.comap A' Y) ≤ ε := by
  classical
  obtain ⟨δ, hδ, h⟩ := exists_condEntropy_le (Fintype.card ((n : I) → Fin (Alphabet.size (n : N))))
    (show 0 < (ε / 2) ^ 2 by positivity)
  refine ⟨δ, hδ, fun J A A' Y hY hp => ?_⟩
  have half : ∀ A A' : Omega N' → Omega N, alphabetProbOn J (fun ω => ¬ fine I (A ω) (A' ω)) ≤ δ →
      √(ent J (Setoid.comap A Y ⊓ Setoid.comap A' Y) - ent J (Setoid.comap A' Y)) ≤ ε / 2 := by
    intro A A' hp
    rw [Real.sqrt_le_iff, ent_inf_sub]
    refine ⟨by positivity, h _ _ (Finset.univ.image fun b => Quotient.mk Y (extend I b)) Finset.card_image_le
      (fun a => Finset.mem_image.2 ⟨_, Finset.mem_univ _, (Quotient.sound (hY (fine_extend I _))).symm⟩)
      ((prob_mono₅ fun a ne e => ne (Quotient.sound (hY e))).trans hp)⟩
  have h₁ := half A A' hp
  have h₂ := half A' A ((prob_mono₅ fun a ne e => ne ((fine I).symm e)).trans hp)
  rw [inf_comm] at h₂
  rw [gap]
  linarith

theorem exists_dist_le (m : ModelOn N') (h : x.IsOn I) {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ (J : Finset N')
    (A A' : Omega N' → Omega N), fine J ≤ Setoid.comap A (fine I) → fine J ≤ Setoid.comap A' (fine I) →
      alphabetProbOn J (fun ω => ¬ fine I (A ω) (A' ω)) ≤ δ → dist (m.F (pullBy A x)) (m.F (pullBy A' x)) ≤ ε := by
  obtain ⟨T, hT⟩ := h.high
  have pos : 0 < max T 1 := lt_max_of_lt_right one_pos
  obtain ⟨δ, hδ, close⟩ := exists_gap_le (N' := N') I (div_pos hε pos)
  refine ⟨δ, hδ, fun J A A' hA hA' hp => ?_⟩
  rw [← mul_div_cancel₀ ε pos.ne']
  refine dist_le_mul m (pullBy_isOn h hA).1 (pullBy_isOn h hA').1 (pullBy_isOn h hA).2 (pullBy_isOn h hA').2
    pos.le (fun t ht => ?_) fun t ht => ?_
  · have : x t = ⊤ := top_le_iff.1 (hT.ge.trans (h.mono ((le_max_left _ _).trans ht.le)))
    rw [pullBy, pullBy, cut_pos _ (pos.trans ht), cut_pos _ (pos.trans ht), this]
    rfl
  · rw [pullBy, pullBy, cut_pos _ ht, cut_pos _ ht]
    exact close J A A' _ (h.pos t ht) hp

omit [DecidableEq N] [DecidableEq N'] in
theorem move_pullBy (A : Omega N' → Omega N) (g : Equiv.Perm (Omega N')) (x : LeveledPartitionParty N) :
    (pullBy A x).move g = pullBy (A ∘ g.symm) x := by
  funext t
  rcases le_or_gt t 0 with ht | ht
  · simp only [LeveledPartitionParty.move, pullBy, cut, ht, ite_true]
    exact (Supp.moveIso g).map_bot
  · rw [LeveledPartitionParty.move, pullBy, pullBy, cut_pos _ ht, cut_pos _ ht]; rfl

theorem ent_comap_le (J : Finset N') (A : Omega N' → Omega N) {Y : Var N} (hY : Y.IsVariableOn I) :
    ent J (Setoid.comap A Y) ≤ Real.log (Fintype.card ((n : I) → Fin (Alphabet.size (n : N)))) := by
  rw [ent_comap]
  refine (H_le_of_fun (Z := fun a (n : I) => A (extend J a) n) fun a b e => Quotient.sound (hY e)).trans ?_
  exact H_le_log_card _

theorem entropyInner_eq (hx : x.Chain) (h : x.IsOn I) {x' : LeveledPartitionParty N} (hx' : x'.Chain) (h' : x'.IsOn I) {L : ℝ}
    (hL : ∀ t, 0 < t → ent I (x t) ≤ L) :
    entropyInner I x x' = ∫ r in Set.Ioc 0 L, sSup (above I x r) * sSup (above I x' r) := by
  have off : ∀ L : ℝ, (∀ t, 0 < t → ent I (x t) ≤ L) →
      ∫ r in Set.Ioi 0, sSup (above I x r) * sSup (above I x' r) =
        ∫ r in Set.Ioc 0 L, sSup (above I x r) * sSup (above I x' r) := fun L hL => by
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Set.Ioc_subset_Ioi_self
      fun r hr => ?_
    have lt : L < r := not_le.1 fun le => hr.2 ⟨hr.1, le⟩
    have : above I x r = ∅ := Set.eq_empty_of_forall_notMem fun t ht => ((hL t ht.1).trans_lt lt).not_ge ht.2
    simp [this]
  rw [← off L hL, off _ fun t ht => ent_anti I (h.pos t ht), entropyInner,
    intervalIntegral.integral_of_le (ent_nonneg _ _)]
  exact setIntegral_congr_fun measurableSet_Ioc fun r hr => by
    simp only [level_eq hx h hr.1, level_eq hx' h' hr.1]

theorem antitoneOn_sSup_above (h : x.IsOn I) : AntitoneOn (fun r => sSup (above I x r)) (Set.Ioi 0) :=
  fun r hr _ _ le => Real.sSup_le
    (fun _ ht => le_csSup (bddAbove_above h hr) ⟨ht.1, le.trans ht.2⟩) (sSup_above_nonneg r)

theorem sSup_above_le (h : Monotone x) {T : ℝ} (h₀ : 0 ≤ T) (hT : x T = ⊤) {r : ℝ} (hr : 0 < r) :
    sSup (above I x r) ≤ T := Real.sSup_le (fun _ ht => le_of_mem_above h hT hr ht) h₀

theorem exists_renaming_le (A : Omega N' → Omega N) (hA' : fine J ≤ Setoid.comap A' (fine I)) :
    ∃ h, Renaming h J ∧ alphabetProbOn J (fun ω => ¬ fine I (A ω) (A' (h.symm ω))) ≤
      ∑ b : (n : I) → Fin (Alphabet.size (n : N)), |pr (fun a => (fun n : I => A (extend J a) n) = b) -
        pr fun a => (fun n : I => A' (extend J a) n) = b| := by
  obtain ⟨e, he⟩ := exists_matching (fun a (n : I) => A (extend J a) n) fun a (n : I) => A' (extend J a) n
  obtain ⟨h, ren, hh⟩ := exists_renaming J e
  have key : ∀ a, ¬ fine I (A (extend J a)) (A' (h (extend J a))) →
      (fun n : I => A' (extend J (e a)) n) ≠ fun n : I => A (extend J a) n := fun a ne eq => by
    have h₁ : fine J (h (extend J a)) (extend J (e a)) :=
      fine_extend_iff.2 (funext fun n => by rw [hh, restrict_extend])
    have h₂ : fine I (A' (extend J (e a))) (A (extend J a)) := eq
    exact ne ((fine I).symm ((fine I).trans (hA' h₁) h₂))
  exact ⟨h⁻¹, ren.inv, (prob_mono₅ key).trans he⟩
end General

variable {I : Finset Name} {x x' : LeveledPartitionParty Name}

theorem pull_eq (k : ℕ) (x : LeveledPartitionParty Name) : x.pull k = pullBy (Name.approx k) x := rfl

theorem pull_isOn (k : ℕ) (h : x.IsOn I) : (x.pull k).Chain ∧ (x.pull k).IsOn (Name.bits k I) :=
  pullBy_isOn h (fine_le_comap_approx subset_rfl)

theorem tendsto_law_approx (I : Finset Name) (b : (n : I) → Fin (Alphabet.size (n : Name))) :
    Tendsto (fun k => pr fun a => (fun n : I => Name.approx k (extend (Name.bits k I) a) n) = b) atTop
      (𝓝 (1 / Fintype.card ((n : I) → Fin (Alphabet.size (n : Name))))) :=
  (tendsto_probOn_approx I (extend I b)).congr fun _ => prob_congr₇ fun _ => fine_extend_iff

theorem tendsto_law_moved {g : Equiv.Perm (Omega Name)} (hg : Renaming g I)
    (b : (n : I) → Fin (Alphabet.size (n : Name))) :
    Tendsto (fun k => pr fun a => (fun n : I => g.symm (Name.approx k (extend (Name.bits k I) a)) n) = b) atTop
      (𝓝 (1 / Fintype.card ((n : I) → Fin (Alphabet.size (n : Name))))) := by
  refine (tendsto_probOn_approx I (g (extend I b))).congr fun k => prob_congr₇ fun a => .trans ?_ fine_extend_iff
  exact ⟨fun e => by simpa using hg.inv.2 _ _ e, fun e => by simpa using hg.2 _ _ e⟩

theorem tendsto_ent_comap {Y : Var Name} (hY : Y.IsVariableOn I) :
    Tendsto (fun k => ent (Name.bits k I) (Setoid.comap (Name.approx k) Y)) atTop (𝓝 (ent I Y)) := by
  rw [ent_eq_H I Y]
  refine (tendsto_H _ (tendsto_law_approx I) fun b => Quotient.mk Y (extend I b)).congr fun k => ?_
  rw [ent_comap]
  congr 1
  exact funext fun a => (Quotient.sound (hY (fine_extend I _))).symm

theorem eventually_above_pull (h : x.IsOn I) {r : ℝ} (hr : r ∉ ent I '' Set.range x) :
    ∀ᶠ k in atTop, above (Name.bits k I) (x.pull k) r = above I x r := by
  have : ∀ Y ∈ Set.range x, ∀ᶠ k in atTop, Var.IsVariableOn Y I →
      (r ≤ ent (Name.bits k I) (Setoid.comap (Name.approx k) Y) ↔ r ≤ ent I Y) := fun Y hY => by
    by_cases on : Var.IsVariableOn Y I
    · rcases lt_or_gt_of_ne (show r ≠ ent I Y from fun e => hr ⟨Y, hY, e.symm⟩) with lt | gt
      · exact ((tendsto_ent_comap on).eventually_const_lt lt).mono fun k hk _ => iff_of_true hk.le lt.le
      · exact ((tendsto_ent_comap on).eventually_lt_const gt).mono fun k hk _ =>
          iff_of_false hk.not_ge gt.not_ge
    · exact .of_forall fun k on' => absurd on' on
  refine ((eventually_all_finite h.finite).2 this).mono fun k hk => Set.ext fun t => ?_
  refine and_congr_right fun ht => ?_
  rw [pull_eq, pullBy, cut_pos _ ht]
  exact hk _ ⟨t, rfl⟩ (h.pos t ht)

theorem exists_top (h : x.IsOn I) (h' : x'.IsOn I) : ∃ T, 0 < T ∧ x T = ⊤ ∧ x' T = ⊤ := by
  obtain ⟨t, ht⟩ := h.high
  obtain ⟨t', ht'⟩ := h'.high
  refine ⟨max 1 (max t t'), lt_max_of_lt_left one_pos, top_le_iff.1 (ht.ge.trans (h.mono ?_)),
    top_le_iff.1 (ht'.ge.trans (h'.mono ?_))⟩ <;> simp

theorem tendsto_entropyInner_pull (hx : x.Chain) (hx' : x'.Chain) (h : x.IsOn I) (h' : x'.IsOn I) :
    Tendsto (fun k => entropyInner (Name.bits k I) (x.pull k) (x'.pull k)) atTop (𝓝 (entropyInner I x x')) := by
  set L := Real.log (Fintype.card ((n : I) → Fin (Alphabet.size (n : Name))))
  obtain ⟨T, hT, top, top'⟩ := exists_top h h'
  have bound : ∀ {y : LeveledPartitionParty Name}, y.IsOn I → y T = ⊤ → ∀ k r, 0 < r →
      |sSup (above (Name.bits k I) (y.pull k) r)| ≤ T := fun hy e k r hr => by
    rw [abs_of_nonneg (sSup_above_nonneg r)]
    exact sSup_above_le (pull_isOn k hy).2.mono hT.le (by rw [pull_eq, pullBy, cut_pos _ hT, e]; rfl) hr
  have meas : ∀ {y : LeveledPartitionParty Name}, y.IsOn I → ∀ k, AEStronglyMeasurable
      (fun r => sSup (above (Name.bits k I) (y.pull k) r)) (volume.restrict (Set.Ioc 0 L)) := fun hy k =>
    (aemeasurable_restrict_of_antitoneOn measurableSet_Ioc
      ((antitoneOn_sSup_above (pull_isOn k hy).2).mono Set.Ioc_subset_Ioi_self)).aestronglyMeasurable
  rw [entropyInner_eq (L := L) hx h hx' h' fun t ht => ent_comap_le I id (h.pos t ht)]
  simp only [fun k => entropyInner_eq (L := L) (pull_isOn k h).1 (pull_isOn k h).2 (pull_isOn k h').1
    (pull_isOn k h').2 fun t ht => by rw [pull_eq, pullBy, cut_pos _ ht]; exact ent_comap_le _ _ (h.pos t ht)]
  refine tendsto_integral_of_dominated_convergence (fun _ => T * T) (fun k => (meas h k).mul (meas h' k))
    (integrableOn_const (by simp)) (fun k => ?_) ?_
  · refine (ae_restrict_iff' measurableSet_Ioc).2 (.of_forall fun r hr => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (bound h top k r hr.1) (bound h' top' k r hr.1) (abs_nonneg _) hT.le
  · have null := ((h.finite.image (ent I)).union (h'.finite.image (ent I))).countable.ae_notMem
      (volume.restrict (Set.Ioc 0 L))
    refine null.mono fun r hr => tendsto_const_nhds.congr' ?_
    rw [Set.mem_union, not_or] at hr
    filter_upwards [eventually_above_pull h hr.1, eventually_above_pull h' hr.2] with k e e'
    rw [e, e']

theorem exists_renaming_approx {g : Equiv.Perm (Omega Name)} (hg : Renaming g I) :
    ∃ h : ℕ → Equiv.Perm (Omega Bit), (∀ k, Renaming (h k) (Name.bits k I)) ∧
      Tendsto (fun k => alphabetProbOn (Name.bits k I) fun ω =>
        ¬ fine I (g.symm (Name.approx k ω)) (Name.approx k ((h k).symm ω))) atTop (𝓝 0) := by
  choose h ren le using fun k => exists_renaming_le (g.symm ∘ Name.approx k)
    (fine_le_comap_approx (k := k) (I := I) subset_rfl)
  have lim := tendsto_finsetSum Finset.univ fun b _ =>
    ((tendsto_law_moved hg b).sub (tendsto_law_approx I b)).abs
  rw [sub_self, abs_zero, Finset.sum_const_zero] at lim
  exact ⟨h, ren, squeeze_zero (fun k => prob_nonneg₅ _) le lim⟩

end AbcFoundations.BinaryApprox
