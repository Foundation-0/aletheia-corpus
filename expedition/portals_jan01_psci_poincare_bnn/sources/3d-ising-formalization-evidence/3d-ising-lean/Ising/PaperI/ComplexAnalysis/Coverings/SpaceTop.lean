import Ising.PaperI.ComplexAnalysis.Coverings.SpaceTopLocal

/-!
# Stage C2a: topology and charts of the Riemann surface of `lem:cover`

The space `combRS_Pt D` of `CombRSDefs.lean` (unramified points `S° ⊆ ℂ × ℂ` and one point per
cycle at each bad point) carries the final topology of the inclusion of `S°` and of the branch
parametrisations `t ↦ (c + tᵉ, φ(t))`. This file proves that both are open embeddings, that the
space is Hausdorff, and builds the charts: on `S°` the projection `π` (a local homeomorphism of
`S°` by the implicit function theorem), at a branch point the parameter `t`
(`manuscript/ising_obstructions_combined.tex` l.2414-2422). Only the fields of the Puiseux data
`D` are used; this stage does not depend on Stage C1.

Locked interface for later stages: `combRS_continuous_proj`, `combRS_isOpenEmbedding_ptGood`,
`combRS_isOpenEmbedding_branchMap`, the instances `combRS_t2Space`, `combRS_chartedSpace`, and the
chart identities `combRS_chartAt_ptGood_eqOn`, `combRS_chartAt_ptGood_self`,
`combRS_chartAt_ptBranch_source`, `combRS_chartAt_ptBranch_target`,
`combRS_chartAt_ptBranch_branchMap`, `combRS_proj_branchMap`, `combRS_val_branchMap`.

Routes.
* Continuity of `ptGood`, `branchMap`: definition of the final topology (proved below).
* `combRS_isOpenEmbedding_ptGood`: a set is open iff its preimages under `ptGood` and every
  `branchMap` are open (`isOpen_iSup_iff`, `isOpen_coinduced`); for `V ⊆ S°` open the preimage of
  `ptGood '' V` under `branchMap b` is `{t ≠ 0 : (c + tᵉ, φ t) ∈ V}`, open by continuity of
  `t ↦ (c + tᵉ, φ t)` (field `analytic`).
* `combRS_isOpenEmbedding_branchMap`: injective (two parameters with the same image are `t` and
  `ζ t`, `ζᵉ = 1`, and `φ(ζ t) ≠ φ(t)` for `ζ ≠ 1` because the roots in field `roots` are
  simple); open (the image of an open `W` meets `S°` in an open set by the local inverse
  `z ↦ (z - c)^{1/e}` near `tᵉ ≠ 0` and `artAlg_root_eventuallyEq`; the images of other branch
  maps are disjoint by `rad_disj` and by distinctness of the cycles).
* `combRS_t2`: `π` separates points over different `z` (`π(S°)` avoids the bad set); two branch
  points over the same `c` have disjoint parameter-disc images; two points of `S°` are separated
  in `S° ⊆ ℂ × ℂ`.
* `combRS_good_isLocalHomeomorph`: `artAlg_local_roots` (`ArtAlgSheets.lean`) gives the local
  inverse `z ↦ (z, y_i(z))`.

All statements are proved. The plane lemmas (local graph property of the root set, the local
homeomorphism `(z, w) ↦ z`, a local inverse of `t ↦ c + tᵉ`, distinctness of branch values) are in
`CombRSSpaceTopLocal.lean`. Helpers here: `combRS_spaceTop_isOpen_iff` and
`combRS_spaceTop_continuous_iff` (the final topology), `combRS_spaceTop_branchMap_zero` /
`combRS_spaceTop_branchMap_ne` (unfolding `branchMap`), `combRS_spaceTop_branchMap_eq` (two branch
parametrisations meet only at equal parameters of the same branch point), and unfolded forms of
the charts.
-/

open Filter Topology Metric
open scoped Manifold ContDiff

namespace Ising3D

noncomputable section

variable {n : ℕ} {a : Fin n → ℂ → ℂ} (D : combRS_PuiseuxData a)

/-- The inclusion `S° → S` is continuous (definition of the final topology). -/
theorem combRS_continuous_ptGood : Continuous (combRS_ptGood D) := by
  rw [continuous_iff_coinduced_le]
  exact le_sup_left

/-- Each branch parametrisation is continuous (definition of the final topology). -/
theorem combRS_continuous_branchMap (b : combRS_BranchIdx D) :
    Continuous (combRS_branchMap D b) := by
  rw [continuous_iff_coinduced_le]
  exact le_sup_of_le_right
    (le_iSup (fun b ↦ TopologicalSpace.coinduced (combRS_branchMap D b) inferInstance) b)

/-- The parameter disc `|t|ᵉ < rad c` is open in `ℂ`. -/
theorem combRS_isOpen_branchDom (b : combRS_BranchIdx D) :
    IsOpen {t : ℂ | ‖t‖ ^ D.e b.1 b.2 < D.rad b.1} :=
  isOpen_lt (continuous_norm.pow _) continuous_const

/-- The centre `t = 0` lies in the parameter disc (`e ≥ 1`, `rad c > 0`). -/
theorem combRS_zero_mem_branchDom (b : combRS_BranchIdx D) :
    ‖(0 : ℂ)‖ ^ D.e b.1 b.2 < D.rad b.1 := by
  rw [norm_zero, zero_pow (by have := D.e_pos b.1 b.2; omega)]
  exact D.rad_pos _

/-- A set of `S` is open iff its preimages under the inclusion of `S°` and under every branch
parametrisation are open (definition of the final topology). -/
theorem combRS_spaceTop_isOpen_iff (s : Set (combRS_Pt D)) :
    IsOpen s ↔ IsOpen (combRS_ptGood D ⁻¹' s) ∧ ∀ b, IsOpen (combRS_branchMap D b ⁻¹' s) :=
  isOpen_sup.trans
    (and_congr isOpen_coinduced (isOpen_iSup_iff.trans (forall_congr' fun _ ↦ isOpen_coinduced)))

/-- A map out of `S` is continuous iff its compositions with the inclusion of `S°` and with every
branch parametrisation are continuous. -/
theorem combRS_spaceTop_continuous_iff {X : Type} [TopologicalSpace X] (f : combRS_Pt D → X) :
    Continuous f ↔
      Continuous (f ∘ combRS_ptGood D) ∧ ∀ b, Continuous (f ∘ combRS_branchMap D b) :=
  continuous_sup_dom.trans (and_congr continuous_coinduced_dom
    (continuous_iSup_dom.trans (forall_congr' fun _ ↦ continuous_coinduced_dom)))

/-- The inclusion `S° → S` is injective. -/
theorem combRS_spaceTop_ptGood_injective : Function.Injective (combRS_ptGood D) :=
  Sum.inl_injective

/-- The branch parametrisation sends `t = 0` to the branch point. -/
theorem combRS_spaceTop_branchMap_zero (b : combRS_BranchIdx D) (t : combRS_BranchDom D b)
    (ht : t.1 = 0) : combRS_branchMap D b t = combRS_ptBranch D b := by
  simp only [combRS_branchMap, ht, ↓reduceDIte]

/-- The branch parametrisation sends `t ≠ 0` to the unramified point `(c + tᵉ, φ(t))`. -/
theorem combRS_spaceTop_branchMap_ne (b : combRS_BranchIdx D) (t : combRS_BranchDom D b)
    (ht : t.1 ≠ 0) :
    combRS_branchMap D b t = combRS_ptGood D ⟨((b.1 : ℂ) + t.1 ^ D.e b.1 b.2, D.φ b.1 b.2 t.1),
      D.mem_good b.1 b.1.2 b.2 t.1 ht t.2⟩ := by
  simp only [combRS_branchMap, ht, ↓reduceDIte]

/-- Two branch parametrisations meet only if they belong to the same branch point and the
parameters agree: images over distinct bad points are disjoint by `rad_disj`, over one bad point
the branch values are distinct (`combRS_spaceTop_branch_inj`). -/
theorem combRS_spaceTop_branchMap_eq {b b' : combRS_BranchIdx D} {t : combRS_BranchDom D b}
    {t' : combRS_BranchDom D b'} (h : combRS_branchMap D b t = combRS_branchMap D b' t') :
    b = b' ∧ t.1 = t'.1 := by
  by_cases ht : t.1 = 0 <;> by_cases ht' : t'.1 = 0
  · rw [combRS_spaceTop_branchMap_zero D b t ht, combRS_spaceTop_branchMap_zero D b' t' ht'] at h
    exact ⟨Sum.inr_injective h, ht.trans ht'.symm⟩
  · rw [combRS_spaceTop_branchMap_zero D b t ht, combRS_spaceTop_branchMap_ne D b' t' ht'] at h
    exact absurd h Sum.inr_ne_inl
  · rw [combRS_spaceTop_branchMap_ne D b t ht, combRS_spaceTop_branchMap_zero D b' t' ht'] at h
    exact absurd h Sum.inl_ne_inr
  · rw [combRS_spaceTop_branchMap_ne D b t ht, combRS_spaceTop_branchMap_ne D b' t' ht'] at h
    have h2 := congrArg Subtype.val (Sum.inl_injective h)
    simp only [Prod.mk.injEq] at h2
    obtain ⟨hz, hw⟩ := h2
    obtain ⟨⟨c, hc⟩, i⟩ := b
    obtain ⟨⟨c', hc'⟩, i'⟩ := b'
    have hcc : c = c' := by
      by_contra hne
      have hd := D.rad_disj c hc c' hc' hne
      have hcc' : c - c' = t'.1 ^ D.e c' i' - t.1 ^ D.e c i := by
        linear_combination hz
      have hlt : ‖c - c'‖ < D.rad c + D.rad c' := by
        rw [hcc']
        calc ‖t'.1 ^ D.e c' i' - t.1 ^ D.e c i‖
            ≤ ‖t'.1 ^ D.e c' i'‖ + ‖t.1 ^ D.e c i‖ := norm_sub_le _ _
          _ = ‖t'.1‖ ^ D.e c' i' + ‖t.1‖ ^ D.e c i := by rw [norm_pow, norm_pow]
          _ < D.rad c' + D.rad c := add_lt_add t'.2 t.2
          _ = D.rad c + D.rad c' := add_comm _ _
      linarith
    subst hcc
    have hpow : t'.1 ^ D.e c i' = t.1 ^ D.e c i := by linear_combination -hz
    obtain ⟨hii, htt⟩ := combRS_spaceTop_branch_inj a D hc ht t.2 hpow hw
    subst hii
    exact ⟨rfl, htt⟩

/-- `π (branchMap b t) = c + tᵉ`, also at `t = 0` (`e ≥ 1`). -/
theorem combRS_spaceTop_proj_branchMap (b : combRS_BranchIdx D) (t : combRS_BranchDom D b) :
    combRS_proj D (combRS_branchMap D b t) = (b.1 : ℂ) + t.1 ^ D.e b.1 b.2 := by
  by_cases ht : t.1 = 0
  · rw [combRS_spaceTop_branchMap_zero D b t ht, ht, zero_pow (by have := D.e_pos b.1 b.2; omega),
      add_zero]
    rfl
  · rw [combRS_spaceTop_branchMap_ne D b t ht]
    rfl

/-- The projection `π` is continuous on `S`. -/
theorem combRS_continuous_proj : Continuous (combRS_proj D) := by
  rw [combRS_spaceTop_continuous_iff]
  refine ⟨continuous_fst.comp continuous_subtypeVal, fun b ↦ ?_⟩
  have h : combRS_proj D ∘ combRS_branchMap D b = fun t ↦ (b.1 : ℂ) + t.1 ^ D.e b.1 b.2 :=
    funext (combRS_spaceTop_proj_branchMap D b)
  rw [h]
  exact continuous_const.add (continuous_subtypeVal.pow _)

/-- The projection `(z, w) ↦ z` is a local homeomorphism of `S°` onto open subsets of `ℂ`
(implicit function theorem at the simple roots of `P_z`, l.2414). -/
theorem combRS_good_isLocalHomeomorph :
    IsLocalHomeomorph (fun x : combRS_Good a ↦ x.1.1) :=
  combRS_spaceTop_isLocalHomeomorph a

/-- The inclusion of `S°` is an open embedding. -/
theorem combRS_isOpenEmbedding_ptGood : Topology.IsOpenEmbedding (combRS_ptGood D) := by
  refine .of_continuous_injective_isOpenMap (combRS_continuous_ptGood D)
    (combRS_spaceTop_ptGood_injective D) ?_
  intro V hV
  rw [combRS_spaceTop_isOpen_iff]
  refine ⟨by rwa [Set.preimage_image_eq _ (combRS_spaceTop_ptGood_injective D)], fun b ↦ ?_⟩
  obtain ⟨V', hV'o, rfl⟩ := isOpen_induced_iff.1 hV
  rw [isOpen_iff_mem_nhds]
  intro t₀ ht₀
  have ht₀0 : t₀.1 ≠ 0 := by
    intro h
    rw [Set.mem_preimage, combRS_spaceTop_branchMap_zero D b t₀ h] at ht₀
    obtain ⟨x, -, hx⟩ := ht₀
    exact Sum.inl_ne_inr hx
  rw [Set.mem_preimage, combRS_spaceTop_branchMap_ne D b t₀ ht₀0] at ht₀
  obtain ⟨x, hx, hxe⟩ := ht₀
  obtain rfl := combRS_spaceTop_ptGood_injective D hxe
  have hg : ContinuousAt (fun t : ℂ ↦ ((b.1 : ℂ) + t ^ D.e b.1 b.2, D.φ b.1 b.2 t)) t₀.1 :=
    (continuousAt_const.add (continuousAt_id.pow _)).prodMk
      (D.analytic b.1 b.1.2 b.2 t₀.1 ht₀0 t₀.2).continuousAt
  have hN : (fun t : ℂ ↦ ((b.1 : ℂ) + t ^ D.e b.1 b.2, D.φ b.1 b.2 t)) ⁻¹' V' ∩ {t | t ≠ 0} ∈
      𝓝 t₀.1 :=
    Filter.inter_mem (hg.preimage_mem_nhds (hV'o.mem_nhds hx)) (isOpen_ne.mem_nhds ht₀0)
  filter_upwards [continuous_subtypeVal.continuousAt.preimage_mem_nhds hN] with t ht
  rw [Set.mem_preimage, combRS_spaceTop_branchMap_ne D b t ht.2]
  exact ⟨_, ht.1, rfl⟩

/-- Each branch parametrisation `t ↦ (c + tᵉ, φ(t))`, `0 ↦ b`, is an open embedding of the
parameter disc into `S` (l.2422, "adjoining this point"). -/
theorem combRS_isOpenEmbedding_branchMap (b : combRS_BranchIdx D) :
    Topology.IsOpenEmbedding (combRS_branchMap D b) := by
  have hinj : Function.Injective (combRS_branchMap D b) := fun t t' h ↦
    Subtype.ext (combRS_spaceTop_branchMap_eq D h).2
  refine .of_continuous_injective_isOpenMap (combRS_continuous_branchMap D b) hinj ?_
  intro W hW
  rw [combRS_spaceTop_isOpen_iff]
  refine ⟨?_, fun b' ↦ ?_⟩
  · obtain ⟨W', hW'o, rfl⟩ := isOpen_induced_iff.1 hW
    rw [isOpen_iff_mem_nhds]
    intro x₀ hx₀
    obtain ⟨t₀, ht₀W, ht₀⟩ := hx₀
    have ht₀0 : t₀.1 ≠ 0 := by
      intro h
      rw [combRS_spaceTop_branchMap_zero D b t₀ h] at ht₀
      exact Sum.inr_ne_inl ht₀
    rw [combRS_spaceTop_branchMap_ne D b t₀ ht₀0] at ht₀
    obtain rfl := combRS_spaceTop_ptGood_injective D ht₀
    have he : D.e b.1 b.2 ≠ 0 := by have := D.e_pos b.1 b.2; omega
    obtain ⟨τ, hτc, hτ₀, hτ⟩ := combRS_spaceTop_rootInv (b.1 : ℂ) t₀.1 ht₀0 he
    set T : Set ℂ := W' ∩ {t | ‖t‖ ^ D.e b.1 b.2 < D.rad b.1} ∩ {t | t ≠ 0} with hT
    have hTo : IsOpen T := (hW'o.inter (combRS_isOpen_branchDom D b)).inter isOpen_ne
    have hτT : ∀ᶠ z in 𝓝 ((b.1 : ℂ) + t₀.1 ^ D.e b.1 b.2), τ z ∈ T :=
      hτc.preimage_mem_nhds (hTo.mem_nhds (by rw [hτ₀]; exact ⟨⟨ht₀W, t₀.2⟩, ht₀0⟩))
    have hyc : ContinuousAt (fun z ↦ D.φ b.1 b.2 (τ z)) ((b.1 : ℂ) + t₀.1 ^ D.e b.1 b.2) :=
      ContinuousAt.comp_of_eq (g := D.φ b.1 b.2)
        (D.analytic b.1 b.1.2 b.2 t₀.1 ht₀0 t₀.2).continuousAt hτc hτ₀
    have hyr : ∀ᶠ z in 𝓝 ((b.1 : ℂ) + t₀.1 ^ D.e b.1 b.2),
        (artAlgPoly a z).IsRoot (D.φ b.1 b.2 (τ z)) := by
      filter_upwards [hτT] with z hz
      have h := (D.mem_good b.1 b.1.2 b.2 (τ z) hz.2 hz.1.2).2
      rwa [hτ z] at h
    have hgr := combRS_spaceTop_eventually_graph a
      (D.mem_good b.1 b.1.2 b.2 t₀.1 ht₀0 t₀.2).1 hyc (congrArg (D.φ b.1 b.2) hτ₀) hyr
    have hN := hgr.and ((continuous_fst.tendsto _).eventually hτT)
    filter_upwards [continuous_subtypeVal.continuousAt.preimage_mem_nhds hN] with x hx
    obtain ⟨h1, h2⟩ := hx
    refine ⟨⟨τ x.1.1, h2.1.2⟩, h2.1.1, ?_⟩
    rw [combRS_spaceTop_branchMap_ne D b _ h2.2]
    congr 1
    exact Subtype.ext (Prod.ext (hτ _) (h1 x.2.2).symm)
  · by_cases hb : b' = b
    · subst hb
      rwa [Set.preimage_image_eq _ hinj]
    · convert isOpen_empty
      refine Set.eq_empty_of_forall_notMem fun t' ht' ↦ ?_
      obtain ⟨t, -, ht⟩ := ht'
      exact hb (combRS_spaceTop_branchMap_eq D ht).1.symm

/-- `S` is Hausdorff. -/
theorem combRS_t2 : T2Space (combRS_Pt D) := by
  have hproj : ∀ q q' : combRS_Pt D, combRS_proj D q ≠ combRS_proj D q' →
      ∃ u v : Set (combRS_Pt D), IsOpen u ∧ IsOpen v ∧ q ∈ u ∧ q' ∈ v ∧ Disjoint u v := by
    intro q q' hne
    obtain ⟨u, v, hu, hv, hqu, hqv, huv⟩ := t2_separation hne
    exact ⟨_, _, hu.preimage (combRS_continuous_proj D), hv.preimage (combRS_continuous_proj D),
      hqu, hqv, huv.preimage _⟩
  rw [t2Space_iff]
  intro q q' hqq'
  rcases (q : combRS_Good a ⊕ combRS_BranchIdx D) with x | b <;>
    rcases (q' : combRS_Good a ⊕ combRS_BranchIdx D) with x' | b'
  · have hne : x ≠ x' := fun h ↦ hqq' (congrArg _ h)
    obtain ⟨u, v, hu, hv, hxu, hxv, huv⟩ := t2_separation hne
    exact ⟨_, _, (combRS_isOpenEmbedding_ptGood D).isOpenMap u hu,
      (combRS_isOpenEmbedding_ptGood D).isOpenMap v hv, ⟨x, hxu, rfl⟩, ⟨x', hxv, rfl⟩,
      (Set.disjoint_image_iff (combRS_spaceTop_ptGood_injective D)).2 huv⟩
  · refine hproj _ _ fun h ↦ x.2.1 ?_
    have h' : x.1.1 = (b'.1 : ℂ) := h
    rw [h']
    exact b'.1.2
  · refine hproj _ _ fun h ↦ x'.2.1 ?_
    have h' : (b.1 : ℂ) = x'.1.1 := h
    rw [← h']
    exact b.1.2
  · have hne : b ≠ b' := fun h ↦ hqq' (congrArg _ h)
    refine ⟨_, _, (combRS_isOpenEmbedding_branchMap D b).isOpen_range,
      (combRS_isOpenEmbedding_branchMap D b').isOpen_range,
      ⟨⟨0, combRS_zero_mem_branchDom D b⟩, combRS_spaceTop_branchMap_zero D b _ rfl⟩,
      ⟨⟨0, combRS_zero_mem_branchDom D b'⟩, combRS_spaceTop_branchMap_zero D b' _ rfl⟩, ?_⟩
    rw [Set.disjoint_left]
    rintro _ ⟨t, rfl⟩ ⟨t', ht'⟩
    exact hne (combRS_spaceTop_branchMap_eq D ht'.symm).1

/-- `S` is Hausdorff (instance form of `combRS_t2`). -/
instance combRS_t2Space : T2Space (combRS_Pt D) :=
  combRS_t2 D

/-- The preferred charts: at a point `x` of `S°` the inverse of the inclusion followed by the local
homeomorphism `(z, w) ↦ z`; at a branch point `b` the inverse of the branch parametrisation
followed by the inclusion of the parameter disc into `ℂ`. -/
def combRS_chart (q : combRS_Pt D) : OpenPartialHomeomorph (combRS_Pt D) ℂ :=
  match (q : combRS_Good a ⊕ combRS_BranchIdx D) with
  | Sum.inl x =>
      haveI : Nonempty (combRS_Good a) := ⟨x⟩
      ((combRS_isOpenEmbedding_ptGood D).toOpenPartialHomeomorph _).symm.trans
        (combRS_good_isLocalHomeomorph x).choose
  | Sum.inr b =>
      haveI : Nonempty (combRS_BranchDom D b) := ⟨⟨0, combRS_zero_mem_branchDom D b⟩⟩
      ((combRS_isOpenEmbedding_branchMap D b).toOpenPartialHomeomorph _).symm.trans
        ((combRS_isOpen_branchDom D b).isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph _)

/-- The chart at a point `x` of `S°`, unfolded. -/
theorem combRS_spaceTop_chart_ptGood (x : combRS_Good a) [Nonempty (combRS_Good a)] :
    combRS_chart D (combRS_ptGood D x) =
      ((combRS_isOpenEmbedding_ptGood D).toOpenPartialHomeomorph _).symm.trans
        (combRS_good_isLocalHomeomorph x).choose :=
  rfl

/-- The chart at a branch point, unfolded. -/
theorem combRS_spaceTop_chart_ptBranch (b : combRS_BranchIdx D)
    [Nonempty (combRS_BranchDom D b)] :
    combRS_chart D (combRS_ptBranch D b) =
      ((combRS_isOpenEmbedding_branchMap D b).toOpenPartialHomeomorph _).symm.trans
        ((combRS_isOpen_branchDom D b).isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph _) :=
  rfl

/-- The source of the chart at a branch point is the image of its parameter disc
(`combRS_chart` form). -/
theorem combRS_spaceTop_chart_ptBranch_source (b : combRS_BranchIdx D) :
    (combRS_chart D (combRS_ptBranch D b)).source = Set.range (combRS_branchMap D b) := by
  have : Nonempty (combRS_BranchDom D b) := ⟨⟨0, combRS_zero_mem_branchDom D b⟩⟩
  rw [combRS_spaceTop_chart_ptBranch, OpenPartialHomeomorph.trans_source,
    OpenPartialHomeomorph.symm_source, Topology.IsOpenEmbedding.toOpenPartialHomeomorph_target,
    Topology.IsOpenEmbedding.toOpenPartialHomeomorph_source, Set.preimage_univ, Set.inter_univ]

/-- Every point lies in the source of its preferred chart. -/
theorem combRS_mem_chart_source (q : combRS_Pt D) : q ∈ (combRS_chart D q).source := by
  rcases (q : combRS_Good a ⊕ combRS_BranchIdx D) with x | b
  · have : Nonempty (combRS_Good a) := ⟨x⟩
    change combRS_ptGood D x ∈ (combRS_chart D (combRS_ptGood D x)).source
    rw [combRS_spaceTop_chart_ptGood, OpenPartialHomeomorph.trans_source,
      OpenPartialHomeomorph.symm_source, Topology.IsOpenEmbedding.toOpenPartialHomeomorph_target]
    refine ⟨⟨x, rfl⟩, ?_⟩
    rw [Set.mem_preimage, Topology.IsOpenEmbedding.toOpenPartialHomeomorph_left_inv]
    exact (combRS_good_isLocalHomeomorph x).choose_spec.1
  · change combRS_ptBranch D b ∈ (combRS_chart D (combRS_ptBranch D b)).source
    rw [combRS_spaceTop_chart_ptBranch_source]
    exact ⟨⟨0, combRS_zero_mem_branchDom D b⟩, combRS_spaceTop_branchMap_zero D b _ rfl⟩

/-- `S` is a charted space modelled on `ℂ`, with the charts `combRS_chart`. -/
instance combRS_chartedSpace : ChartedSpace ℂ (combRS_Pt D) where
  atlas := Set.range (combRS_chart D)
  chartAt := combRS_chart D
  mem_chart_source := combRS_mem_chart_source D
  chart_mem_atlas q := Set.mem_range_self q

/-- On the source of the chart at a point of `S°` the chart is the projection `π`. -/
theorem combRS_chartAt_ptGood_eqOn (x : combRS_Good a) :
    ∀ q ∈ (chartAt ℂ (combRS_ptGood D x)).source,
      chartAt ℂ (combRS_ptGood D x) q = combRS_proj D q := by
  have : Nonempty (combRS_Good a) := ⟨x⟩
  change ∀ q ∈ (combRS_chart D (combRS_ptGood D x)).source,
    combRS_chart D (combRS_ptGood D x) q = combRS_proj D q
  rw [combRS_spaceTop_chart_ptGood]
  intro q hq
  rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
    Topology.IsOpenEmbedding.toOpenPartialHomeomorph_target] at hq
  obtain ⟨⟨y, rfl⟩, -⟩ := hq
  rw [OpenPartialHomeomorph.coe_trans, Function.comp_apply,
    Topology.IsOpenEmbedding.toOpenPartialHomeomorph_left_inv,
    ← (combRS_good_isLocalHomeomorph x).choose_spec.2]
  rfl

/-- The chart at a point `(z, w)` of `S°` sends it to `z`. -/
theorem combRS_chartAt_ptGood_self (x : combRS_Good a) :
    chartAt ℂ (combRS_ptGood D x) (combRS_ptGood D x) = x.1.1 :=
  combRS_chartAt_ptGood_eqOn D x _ (mem_chart_source ℂ _)

/-- The source of the chart at a branch point is the image of its parameter disc. -/
theorem combRS_chartAt_ptBranch_source (b : combRS_BranchIdx D) :
    (chartAt ℂ (combRS_ptBranch D b)).source = Set.range (combRS_branchMap D b) :=
  combRS_spaceTop_chart_ptBranch_source D b

/-- The target of the chart at a branch point is its parameter disc. -/
theorem combRS_chartAt_ptBranch_target (b : combRS_BranchIdx D) :
    (chartAt ℂ (combRS_ptBranch D b)).target = {t : ℂ | ‖t‖ ^ D.e b.1 b.2 < D.rad b.1} := by
  have : Nonempty (combRS_BranchDom D b) := ⟨⟨0, combRS_zero_mem_branchDom D b⟩⟩
  change (combRS_chart D (combRS_ptBranch D b)).target = _
  rw [combRS_spaceTop_chart_ptBranch, OpenPartialHomeomorph.trans_target,
    OpenPartialHomeomorph.symm_target, Topology.IsOpenEmbedding.toOpenPartialHomeomorph_target,
    Topology.IsOpenEmbedding.toOpenPartialHomeomorph_source, Set.preimage_univ, Set.inter_univ,
    Subtype.range_coe_subtype]
  rfl

/-- The chart at a branch point inverts the branch parametrisation. -/
theorem combRS_chartAt_ptBranch_branchMap (b : combRS_BranchIdx D)
    (t : combRS_BranchDom D b) :
    chartAt ℂ (combRS_ptBranch D b) (combRS_branchMap D b t) = t.1 := by
  have : Nonempty (combRS_BranchDom D b) := ⟨⟨0, combRS_zero_mem_branchDom D b⟩⟩
  change combRS_chart D (combRS_ptBranch D b) (combRS_branchMap D b t) = t.1
  rw [combRS_spaceTop_chart_ptBranch, OpenPartialHomeomorph.coe_trans, Function.comp_apply,
    Topology.IsOpenEmbedding.toOpenPartialHomeomorph_left_inv]
  rfl

/-- `π (branchMap b t) = c + tᵉ` (l.2422, `π(t) = a + tᵉ`). -/
theorem combRS_proj_branchMap (b : combRS_BranchIdx D) (t : combRS_BranchDom D b) :
    combRS_proj D (combRS_branchMap D b t) = (b.1 : ℂ) + t.1 ^ D.e b.1 b.2 :=
  combRS_spaceTop_proj_branchMap D b t

/-- `υ (branchMap b t) = φ(t)` for `t ≠ 0`. -/
theorem combRS_val_branchMap (b : combRS_BranchIdx D) (t : combRS_BranchDom D b)
    (ht : t.1 ≠ 0) : combRS_val D (combRS_branchMap D b t) = D.φ b.1 b.2 t.1 := by
  rw [combRS_spaceTop_branchMap_ne D b t ht]
  rfl

end

end Ising3D
