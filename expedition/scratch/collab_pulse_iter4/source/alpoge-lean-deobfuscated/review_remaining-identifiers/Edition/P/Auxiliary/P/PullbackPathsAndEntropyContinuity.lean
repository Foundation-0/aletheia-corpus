/- Reading edition
Pulls partition paths back along configuration maps, controls entropy changes when two
maps rarely disagree, and shows that superlevel times and inner quantile integrals
converge under dyadic approximation of pair-indexed configurations.
-/

module
public import P.Auxiliary.B.BinaryApproximationDualCore
public import P.Auxiliary.P.PartitionPathIntegralDistanceBound

@[expose] public section

open MeasureTheory Filter Topology
noncomputable section
namespace AuxiliaryTheory.BinaryEncoding
open PartitionPath FiniteEntropy
set_option warn.classDefReducibility false

section ImportedGeneralCase
variable {N N' : Type} [SizedIndex N] [DecidableEq N] [SizedIndex N'] [DecidableEq N'] {I : Finset N}
  {J : Finset N'} {x : PartitionPath N} {A A' : Config N' → Config N}

def pullbackPath (A : Config N' → Config N) (x : PartitionPath N) : PartitionPath N' := cut2 fun t => Setoid.comap A (x t)

omit [DecidableEq N] [DecidableEq N'] in
theorem comap_mono2 (A : Config N' → Config N) : Monotone (Setoid.comap A : ConfigPartition N → ConfigPartition N') :=
  fun _ _ h _ _ hab => h hab

private theorem agree_on_iff_restrict_eq2 {M : Type} [SizedIndex M] {K : Finset M} {u v : Config M} :
    agreeOn K u v ↔ (fun n : K => u n) = fun n : K => v n := Iff.rfl

omit [DecidableEq N] [DecidableEq N'] in
private theorem comap_top_eq_top (A : Config N' → Config N) : Setoid.comap A (⊤ : ConfigPartition N) = ⊤ :=
  eq_top_iff.2 fun _ _ _ => trivial

omit [DecidableEq N] [DecidableEq N'] in
private theorem pullback_path_apply_of_pos {t : ℝ} (ht : 0 < t) : pullbackPath A x t = Setoid.comap A (x t) :=
  cut_out_in_weight_of_pos _ ht

omit [DecidableEq N] in
theorem pullback_chain_and_adapted (h : x.AdaptedTo I) (hA : agreeOn J ≤ Setoid.comap A (agreeOn I)) :
    (pullbackPath A x).IsPosAdapted ∧ (pullbackPath A x).AdaptedTo J :=
  cut_out_chain_and_adapted ((comap_mono2 A).comp h.mono)
    ((h.finite.image _).subset (Set.range_comp (Setoid.comap A) x).le)
    (fun t => (h.left t).imp fun _ ⟨hε, hs⟩ =>
      ⟨hε, fun s hs' => congrArg (Setoid.comap A) (hs s hs')⟩)
    (h.high.imp fun _ ht => (congrArg _ ht).trans (comap_top_eq_top A))
    fun t ht => hA.trans (comap_mono2 A (h.pos t ht))

theorem restrict_extend2 (I : Finset N) (b : (n : I) → Fin (SizedIndex.size (n : N))) :
    (fun n : I => extend2 I b n) = b := by
  funext n
  simp [extend2]

theorem agree_on_extend_iff {ω : Config N} {b : (n : I) → Fin (SizedIndex.size (n : N))} :
    agreeOn I ω (extend2 I b) ↔ (fun n : I => ω n) = b := by
  rw [agree_on_iff_restrict_eq2, restrict_extend2]

theorem agree_on_extend (I : Finset N) (ω : Config N) : agreeOn I ω (extend2 I fun n => ω n) :=
  agree_on_extend_iff.2 rfl

omit [DecidableEq N] in
theorem entropy_comap_eq_quotient_entropy (J : Finset N') (A : Config N' → Config N) (Y : ConfigPartition N) :
    partitionEntropy J (Setoid.comap A Y) = H fun a => Quotient.mk Y (A (extend2 J a)) :=
  (entropy_eq_quotient_entropy J _).trans (entropy_eq_of_same_fibers fun _ _ => by
    simp only [Quotient.eq]
    rfl)

omit [DecidableEq N] in
theorem entropy_comap_inf_sub_eq_conditional (J : Finset N') (A A' : Config N' → Config N) (Y : ConfigPartition N) :
    partitionEntropy J (Setoid.comap A Y ⊓ Setoid.comap A' Y) - partitionEntropy J (Setoid.comap A' Y) =
      conditionalEntropy (fun a => Quotient.mk Y (A (extend2 J a))) fun a => Quotient.mk Y (A' (extend2 J a)) := by
  rw [entropy_comap_eq_quotient_entropy J A' Y, entropy_eq_quotient_entropy, conditionalEntropy]
  congr 1
  exact entropy_eq_of_same_fibers fun _ _ => by
    simp only [Prod.ext_iff, Quotient.eq]
    rfl

theorem entropy_gap_comap_small_of_mismatch (I : Finset N) {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ (J : Finset N')
    (A A' : Config N' → Config N) (Y : ConfigPartition N), Y.DependsOnlyOn I → finiteProb J (fun ω => ¬ agreeOn I (A ω) (A' ω)) ≤ δ →
      entropyGap J (Setoid.comap A Y) (Setoid.comap A' Y) ≤ ε := by
  classical
  obtain ⟨δ, hδ, hF⟩ := conditional_entropy_small_of_mismatch (Fintype.card ((n : I) → Fin (SizedIndex.size (n : N))))
    (pow_pos (half_pos hε) 2)
  refine ⟨δ, hδ, fun J A A' Y hY hp => ?_⟩
  have key : ∀ B B' : Config N' → Config N, finiteProb J (fun ω => ¬ agreeOn I (B ω) (B' ω)) ≤ δ →
      √(partitionEntropy J (Setoid.comap B Y ⊓ Setoid.comap B' Y) - partitionEntropy J (Setoid.comap B' Y)) ≤ ε / 2 := by
    intro B B' hB
    rw [entropy_comap_inf_sub_eq_conditional, Real.sqrt_le_left (half_pos hε).le]
    exact (hF _ _ (Finset.univ.image fun b => Quotient.mk Y (extend2 I b))
      (Finset.card_image_le.trans_eq Finset.card_univ)
      (fun a => Finset.mem_image.2 ⟨fun n : I => B (extend2 J a) n, Finset.mem_univ _,
        (Quotient.sound (hY (agree_on_extend I _))).symm⟩)
      ((prob_mono fun _ h hf => h (Quotient.sound (hY hf))).trans hB))
  have h2 := key A' A ((prob_congr fun _ => not_congr ⟨(agreeOn I).symm, (agreeOn I).symm⟩).trans_le hp)
  rw [inf_comm] at h2
  unfold entropyGap
  linarith [key A A' hp]

theorem dist_pullback_small_of_mismatch (m : PointModel N') (h : x.AdaptedTo I) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ (J : Finset N') (A A' : Config N' → Config N),
      agreeOn J ≤ Setoid.comap A (agreeOn I) → agreeOn J ≤ Setoid.comap A' (agreeOn I) →
      finiteProb J (fun ω => ¬ agreeOn I (A ω) (A' ω)) ≤ δ →
      dist (m.F (pullbackPath A x)) (m.F (pullbackPath A' x)) ≤ ε := by
  obtain ⟨t₀, ht₀⟩ := h.high
  have hT : (0 : ℝ) < max t₀ 1 := lt_max_of_lt_right one_pos
  obtain ⟨δ, hδ, hg⟩ := entropy_gap_comap_small_of_mismatch (N' := N') I (div_pos hε hT)
  refine ⟨δ, hδ, fun J A A' hA hA' hp => ?_⟩
  obtain ⟨c, o⟩ := pullback_chain_and_adapted h hA
  obtain ⟨c', o'⟩ := pullback_chain_and_adapted h hA'
  refine (dist_le_of_agree_after m (T := max t₀ 1) (ε := ε / max t₀ 1) c c' o o' hT.le (fun t ht => ?_)
    fun t ht => ?_).trans_eq (by field_simp)
  · simp only [pullback_path_apply_of_pos (hT.trans ht), comap_top_eq_top,
      top_unique (ht₀.symm.trans_le (h.mono ((le_max_left _ _).trans ht.le)))]
  · simp only [pullback_path_apply_of_pos ht]
    exact hg J A A' (x t) (h.pos t ht) hp

omit [DecidableEq N] [DecidableEq N'] in
theorem move_pullback_path (A : Config N' → Config N) (g : Equiv.Perm (Config N')) (x : PartitionPath N) :
    (pullbackPath A x).move g = pullbackPath (A ∘ g.symm) x := by
  funext t
  by_cases ht : t ≤ 0
  · simp only [PartitionPath.move, pullbackPath, cut2, ite_eq_left ht]
    exact eq_bot_iff.2 fun a b h => g.symm.injective h
  · simp only [PartitionPath.move, pullbackPath, cut2, ite_eq_right ht]
    rfl

theorem entropy_comap_le_log_card (J : Finset N') (A : Config N' → Config N) {Y : ConfigPartition N} (hY : Y.DependsOnlyOn I) :
    partitionEntropy J (Setoid.comap A Y) ≤ Real.log (Fintype.card ((n : I) → Fin (SizedIndex.size (n : N)))) := by
  rw [entropy_comap_eq_quotient_entropy]
  exact (entropy_le_of_determined (Z := fun a => fun n : I => A (extend2 J a) n)
    fun a a' h => Quotient.sound (hY h)).trans (entropy_le_log_card _)

theorem quantile_inner_eq_integral_sup (hx : x.IsPosAdapted) (h : x.AdaptedTo I) {x' : PartitionPath N} (hx' : x'.IsPosAdapted) (h' : x'.AdaptedTo I)
    {L : ℝ} (hL : ∀ t, 0 < t → partitionEntropy I (x t) ≤ L) :
    quantileInner I x x' = ∫ r in Set.Ioc 0 L, sSup (four_point_height_bound I x r) * sSup (four_point_height_bound I x' r) := by
  have off : ∀ M, ∀ r ∈ Set.Ioc 0 M \ Set.Ioc 0 (min L (partitionEntropy I (agreeOn I))),
      sSup (four_point_height_bound I x r) * sSup (four_point_height_bound I x' r) = 0 := fun M r hr => by
    rw [Set.eq_empty_of_forall_notMem (s := four_point_height_bound I x r) fun t ⟨ht, htAux⟩ => hr.2 ⟨hr.1.1,
      le_min (htAux.trans (hL t ht)) (htAux.trans (entropy_antitone I (h.pos t ht)))⟩, Real.sSup_empty, zero_mul]
  rw [quantileInner, intervalIntegral.integral_of_le (entropy_nonneg2 _ _)]
  calc _ = ∫ r in Set.Ioc 0 (partitionEntropy I (agreeOn I)), sSup (four_point_height_bound I x r) * sSup (four_point_height_bound I x' r) :=
        setIntegral_congr_fun measurableSet_Ioc fun r hr => by
          simp only [eq_sSup_of_adapted hx h hr.1, eq_sSup_of_adapted hx' h' hr.1]
    _ = _ := by
      rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioc
          (Set.Ioc_subset_Ioc_right (min_le_right _ _)) (off _),
        setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioc
          (Set.Ioc_subset_Ioc_right (min_le_left _ _)) (off _)]

theorem entropy_superlevel_sup_antitone (h : x.AdaptedTo I) :
    AntitoneOn (fun r => sSup (four_point_height_bound I x r)) (Set.Ioi 0) := by
  intro r hr r' _ hrr'
  dsimp only
  rcases (four_point_height_bound I x r').eq_empty_or_nonempty with e | e
  · rw [e, Real.sSup_empty]
    exact entropy_superlevel_sup_nonneg r
  · exact csSup_le_csSup (entropy_superlevel_bdd_above h hr) e fun t ht => ⟨ht.1, hrr'.trans ht.2⟩

theorem entropy_superlevel_sup_le_top_time (h : Monotone x) {T : ℝ} (h₀ : 0 ≤ T) (hT : x T = ⊤) {r : ℝ} (hr : 0 < r) :
    sSup (four_point_height_bound I x r) ≤ T :=
  Real.sSup_le (fun _ ht => entropy_superlevel_le_top_time h hT hr ht) h₀

private def hPermOnImage (J : Finset N') (e : Equiv.Perm ((n : J) → Fin (SizedIndex.size (n : N')))) :
    Equiv.Perm (Config N') where
  toFun ω n := if hn : n ∈ J then e (fun m : J => ω m) ⟨n, hn⟩ else ω n
  invFun ω n := if hn : n ∈ J then e.symm (fun m : J => ω m) ⟨n, hn⟩ else ω n
  left_inv ω := funext fun n => by by_cases hn : n ∈ J <;> simp [hn]
  right_inv ω := funext fun n => by by_cases hn : n ∈ J <;> simp [hn]

private theorem extend_perm_outside_restrict (e : Equiv.Perm ((n : J) → Fin (SizedIndex.size (n : N'))))
    (ω : Config N') :
    (fun m : J => hPermOnImage J e ω m) = e fun m : J => ω m := funext fun m => dite_eq_left m.2

theorem exists_renaming_mismatch_le_sum_abs (A : Config N' → Config N) (hA' : agreeOn J ≤ Setoid.comap A' (agreeOn I)) :
    ∃ h, Renaming h J ∧ finiteProb J (fun ω => ¬ agreeOn I (A ω) (A' (h.symm ω))) ≤
      ∑ b : (n : I) → Fin (SizedIndex.size (n : N)),
        |prob (fun a => (fun n : I => A (extend2 J a) n) = b) -
          prob fun a => (fun n : I => A' (extend2 J a) n) = b| := by
  obtain ⟨e, he⟩ := exists_perm_mismatch_le_sum_abs (fun a => fun n : I => A (extend2 J a) n)
    fun a => fun n : I => A' (extend2 J a) n
  refine ⟨hPermOnImage J e.symm, ⟨fun ω => PartitionPathRenaming.agree_off_iff.2 fun n hn => dite_eq_right hn, fun ω ω' hω =>
    agree_on_iff_restrict_eq2.2 (by rw [extend_perm_outside_restrict, extend_perm_outside_restrict, agree_on_iff_restrict_eq2.1 hω])⟩,
    (prob_congr fun a => ?_).trans_le he⟩
  have h1 : agreeOn I (A' ((hPermOnImage J e.symm).symm (extend2 J a))) (A' (extend2 J (e a))) :=
    hA' (agree_on_extend_iff.2 ((extend_perm_outside_restrict e _).trans (congrArg e (restrict_extend2 J a))))
  dsimp only
  rw [agree_on_iff_restrict_eq2, agree_on_iff_restrict_eq2.1 h1, eq_comm]

private theorem renaming_symm_restrict_eq_iff {g : Equiv.Perm (Config N)} (hg : Renaming g I) (u : Config N)
    (b : (n : I) → Fin (SizedIndex.size (n : N))) :
    (fun n : I => g.symm u n) = b ↔ (fun n : I => u n) = fun n : I => g (extend2 I b) n := by
  have key : ∀ v : Config N, (fun n : I => v n) = fun n : I => g (extend2 I fun n : I => g.symm v n) n :=
    fun v => by
      have := hg.2 _ _ (agree_on_extend I (g.symm v))
      rwa [Equiv.apply_symm_apply] at this
  have inj : Function.Injective fun c => fun n : I => g (extend2 I c) n :=
    Finite.injective_iff_surjective.2 fun d => ⟨_, (key _).symm.trans (restrict_extend2 I d)⟩
  exact ⟨fun hb => hb ▸ key u, fun hu => inj ((key u).symm.trans hu)⟩
end ImportedGeneralCase

variable {I : Finset CoordSlot} {x x' : PartitionPath CoordSlot}

theorem pull_eq_approx (k : ℕ) (x : PartitionPath CoordSlot) : x.pull k = pullbackPath (CoordSlot.approx k) x := rfl

theorem pull_chain_and_adapted (k : ℕ) (h : x.AdaptedTo I) : (x.pull k).IsPosAdapted ∧ (x.pull k).AdaptedTo (CoordSlot.bitIndices k I) :=
  pullback_chain_and_adapted h (agreeOn_le_comap_approx subset_rfl)

theorem tendsto_approx_config_prob (I : Finset CoordSlot) (b : (n : I) → Fin (SizedIndex.size (n : CoordSlot))) :
    Tendsto (fun k => prob fun a => (fun n : I => CoordSlot.approx k (extend2 (CoordSlot.bitIndices k I) a) n) = b)
      atTop (𝓝 (1 / Fintype.card ((n : I) → Fin (SizedIndex.size (n : CoordSlot))))) := by
  simpa only [finiteProb, agree_on_extend_iff] using tendsto_prob_agreeOn I (extend2 I b)

theorem tendsto_renamed_approx_config_prob {g : Equiv.Perm (Config CoordSlot)} (hg : Renaming g I)
    (b : (n : I) → Fin (SizedIndex.size (n : CoordSlot))) :
    Tendsto (fun k => prob fun a =>
        (fun n : I => g.symm (CoordSlot.approx k (extend2 (CoordSlot.bitIndices k I) a)) n) = b)
      atTop (𝓝 (1 / Fintype.card ((n : I) → Fin (SizedIndex.size (n : CoordSlot))))) :=
  (tendsto_approx_config_prob I fun n : I => g (extend2 I b) n).congr fun _ =>
    prob_congr fun _ => (renaming_symm_restrict_eq_iff hg _ b).symm

theorem tendsto_entropy_comap_approx {Y : ConfigPartition CoordSlot} (hY : Y.DependsOnlyOn I) :
    Tendsto (fun k => partitionEntropy (CoordSlot.bitIndices k I) (Setoid.comap (CoordSlot.approx k) Y)) atTop
      (𝓝 (partitionEntropy I Y)) := by
  rw [entropy_eq_quotient_entropy]
  refine (tendsto_entropy_comp_of_uniform (fun k (a : (n : CoordSlot.bitIndices k I) → Fin (SizedIndex.size (n : BinaryIndex))) =>
    fun n : I => CoordSlot.approx k (extend2 (CoordSlot.bitIndices k I) a) n) (tendsto_approx_config_prob I)
    fun b => Quotient.mk Y (extend2 I b)).congr fun k => ?_
  rw [entropy_comap_eq_quotient_entropy]
  exact congrArg H <| funext fun _ => (Quotient.sound (hY (agree_on_extend I _))).symm

theorem eventually_pull_superlevel_eq (h : x.AdaptedTo I) {r : ℝ} (hr : r ∉ partitionEntropy I '' Set.range x) :
    ∀ᶠ k in atTop, four_point_height_bound (CoordSlot.bitIndices k I) (x.pull k) r = four_point_height_bound I x r := by
  have hEventuallyY : ∀ Y ∈ Set.range x ∩ {Y | ConfigPartition.DependsOnlyOn Y I}, ∀ᶠ k in atTop,
      (r ≤ partitionEntropy (CoordSlot.bitIndices k I) (Setoid.comap (CoordSlot.approx k) Y) ↔ r ≤ partitionEntropy I Y) := by
    rintro Y ⟨⟨t, rfl⟩, hY⟩
    rcases lt_or_gt_of_ne (fun e => hr ⟨x t, ⟨t, rfl⟩, e.symm⟩ : r ≠ partitionEntropy I (x t)) with hl | hl
    · exact ((tendsto_entropy_comap_approx hY).eventually (lt_mem_nhds hl)).mono fun k hk =>
        iff_of_true hk.le hl.le
    · exact ((tendsto_entropy_comap_approx hY).eventually (gt_mem_nhds hl)).mono fun k hk =>
        iff_of_false hk.not_ge hl.not_ge
  refine ((Filter.eventually_all_finite (h.finite.inter_of_left _)).2 hEventuallyY).mono fun k hk =>
    Set.ext fun t => ?_
  simp only [four_point_height_bound, Set.mem_ofPred_eq]
  refine and_congr_right fun ht => ?_
  rw [pull_eq_approx, pullback_path_apply_of_pos ht]
  exact hk _ ⟨⟨t, rfl⟩, h.pos t ht⟩

theorem exists_common_top (h : x.AdaptedTo I) (h' : x'.AdaptedTo I) : ∃ T, 0 < T ∧ x T = ⊤ ∧ x' T = ⊤ := by
  obtain ⟨⟨t, ht⟩, ⟨t', ht'⟩⟩ := And.intro h.high h'.high
  exact ⟨max (max t t') 1, lt_max_of_lt_right one_pos,
    top_unique (ht.symm.trans_le (h.mono (by simp))),
    top_unique (ht'.symm.trans_le (h'.mono (by simp)))⟩

theorem tendsto_quantileInner_pull (hx : x.IsPosAdapted) (hx' : x'.IsPosAdapted) (h : x.AdaptedTo I) (h' : x'.AdaptedTo I) :
    Tendsto (fun k => quantileInner (CoordSlot.bitIndices k I) (x.pull k) (x'.pull k)) atTop
      (𝓝 (quantileInner I x x')) := by
  obtain ⟨T, hT, hTAux, hTSpec⟩ := exists_common_top h h'
  set L := Real.log (Fintype.card ((n : I) → Fin (SizedIndex.size (n : CoordSlot))))
  have top : ∀ {y : PartitionPath CoordSlot}, y.AdaptedTo I → y T = ⊤ → ∀ k r, 0 < r →
      ‖sSup (four_point_height_bound (CoordSlot.bitIndices k I) (y.pull k) r)‖ ≤ T := fun hy hyT k r hr => by
    rw [Real.norm_of_nonneg (entropy_superlevel_sup_nonneg r)]
    exact entropy_superlevel_sup_le_top_time (pull_chain_and_adapted k hy).2.mono hT.le
      (by rw [pull_eq_approx, pullback_path_apply_of_pos hT, hyT, comap_top_eq_top]) hr
  have hYFinsetSpec : ∀ {y : PartitionPath BinaryIndex} {J : Finset BinaryIndex}, y.AdaptedTo J →
      AEMeasurable (fun r => sSup (four_point_height_bound J y r)) (volume.restrict (Set.Ioc 0 L)) := fun hy =>
    aemeasurable_restrict_of_antitoneOn measurableSet_Ioc
      ((entropy_superlevel_sup_antitone hy).mono Set.Ioc_subset_Ioi_self)
  rw [quantile_inner_eq_integral_sup hx h hx' h' (L := L) fun t ht => entropy_comap_le_log_card I id (h.pos t ht)]
  refine Tendsto.congr (fun k => (quantile_inner_eq_integral_sup (pull_chain_and_adapted k h).1 (pull_chain_and_adapted k h).2
    (pull_chain_and_adapted k h').1 (pull_chain_and_adapted k h').2 (L := L) fun t ht => ?_).symm) ?_
  · rw [pull_eq_approx, pullback_path_apply_of_pos ht]
    exact entropy_comap_le_log_card _ _ (h.pos t ht)
  refine tendsto_integral_of_dominated_convergence (fun _ => T * T)
    (fun k => ((hYFinsetSpec (pull_chain_and_adapted k h).2).mul (hYFinsetSpec (pull_chain_and_adapted k h').2)).aestronglyMeasurable)
    (integrable_const _) (fun k => ?_) ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    rw [norm_mul]
    exact mul_le_mul (top h hTAux k r hr.1) (top h' hTSpec k r hr.1) (norm_nonneg _) hT.le
  · filter_upwards [ae_restrict_of_ae (((h.finite.image (partitionEntropy I)).union
      (h'.finite.image (partitionEntropy I))).countable.ae_notMem volume)] with r hr
    exact tendsto_const_nhds.congr' (((eventually_pull_superlevel_eq h fun e => hr (Or.inl e)).and
      (eventually_pull_superlevel_eq h' fun e => hr (Or.inr e))).mono fun k hk => by
        simp only [hk.1, hk.2])

theorem exists_binary_renamings_approx {g : Equiv.Perm (Config CoordSlot)} (hg : Renaming g I) :
    ∃ h : ℕ → Equiv.Perm (Config BinaryIndex), (∀ k, Renaming (h k) (CoordSlot.bitIndices k I)) ∧
      Tendsto (fun k => finiteProb (CoordSlot.bitIndices k I) fun ω =>
        ¬ agreeOn I (g.symm (CoordSlot.approx k ω)) (CoordSlot.approx k ((h k).symm ω))) atTop (𝓝 0) := by
  choose h hh hb using fun k => exists_renaming_mismatch_le_sum_abs (J := CoordSlot.bitIndices k I) (I := I)
    (fun ω => g.symm (CoordSlot.approx k ω)) (agreeOn_le_comap_approx (k := k) subset_rfl)
  refine ⟨h, hh, squeeze_zero (fun k => prob_nonneg _) hb ?_⟩
  simpa only [sub_self, abs_zero, Finset.sum_const_zero] using
    tendsto_finsetSum Finset.univ fun b _ =>
    ((tendsto_renamed_approx_config_prob hg b).sub (tendsto_approx_config_prob I b)).abs

end AuxiliaryTheory.BinaryEncoding
