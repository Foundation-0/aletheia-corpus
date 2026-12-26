/- Reading edition
Proves the slope formula on a component of valence at most two, summing orders over its
fibre as the node order plus the sibling order when present
-/

import P.Arithmetic.S.ShortChainIntegrality

noncomputable section

namespace ArithmeticCore.ValuedFunctionFields.SemistableReduction2

open Module
open scoped NNReal Classical

theorem short_chain_slope_formula : ShortChainSlopeStep := by
  intro G K L Ω F _ _ _ _ _ _ t hB X b S M hM β hβ h2 a c c' hc hc'
  have hC := G.saturated_of_lift_base
  have hR := G.degreeSub.mean L Ω t hB
  have hV := hM.toIsReductionModel
  have g1 := (K.fill L Ω F t hB X b S M hM).group
  have ha : a ≠ 0 := fun h => by simp [h] at hc
  rw [← hV.order_eq hC hR _ hc, ← hV.order_eq hC hR _ hc']
  have two := fun γ => branch_eq_partner_or_successor_partner K.skel hβ h2 (γ := γ)
  have f1 := Contraction.partner_sibling_fst_eq S β
  have f2 : S.proximity2 β ∈ S.nodeSupport2 := (Contraction.sibling_eq_self_or_mem_nodes S β).elim (fun h => h.symm ▸ hβ) id
  generalize hi : (S.other4 β).1 = i at *
  obtain ⟨e, -, he⟩ := hV.exists_smul_valuation_eq_one (g1 i) ha
  have hIsoIff := (hV.val_eq_one_iff_reduce_ne_zero he.le).mp he
  let Z := (hC.finiteSupport2 Ω F a ha).toFinset
  let ι : Place5 L (S.K i) ↪ S.ComponentPlace := .sigmaMk (β := fun i => Place5 L (S.K i)) i
  let B₀ := (S.nodeSupport2 ∪ Z.image M.sp).preimage ι ι.injective.injOn ∪ (principalDivisor L (M.red i (e • a))).support
  have hFirstEq : ∀ γ ∈ B₀.map ι, γ.1 = i := fun γ h => by
    obtain ⟨P, -, rfl⟩ := Finset.mem_map.mp h
    rfl
  have hMemMap : ∀ γ : S.ComponentPlace, γ.1 = i → γ ∈ S.nodeSupport2 ∪ Z.image M.sp → γ ∈ B₀.map ι := by
    rintro ⟨_, P⟩ rfl h
    exact Finset.mem_map.mpr ⟨P, Finset.mem_union_left _ (Finset.mem_preimage.mpr h), rfl⟩
  have s1 : sumOrdersOn (M.SpecializesToComponent i) a = ∑ γ ∈ B₀.map ι, M.branchOrder γ a := by
    rw [orderSum_eq_finset_sum _ a Z fun x _ h => by simpa [Z] using h, Finset.sum_congr rfl fun γ _ => M.localOrder_eq_support_sum hC γ ha,
      Finset.sum_comm]
    refine Finset.sum_congr rfl fun x hx => ?_
    split_ifs with h
    · obtain ⟨γ, h1, h3⟩ := h
      rw [Finset.sum_eq_single_of_mem γ (hMemMap γ h1 ?_), if_pos h3]
      · refine fun δ hδ hNotMem => if_neg fun h4 => ?_
        rcases M.eq_or_eq_partner_of_over h3 h4 with h5 | rfl
        · exact hNotMem h5
        · exact S.other γ hNotMem ((hFirstEq _ hδ).trans h1.symm)
      · by_cases hn : γ ∈ S.nodeSupport2
        · exact Finset.mem_union_left _ hn
        · exact Finset.mem_union_right _ (Finset.mem_image.mpr
            ⟨x, hx, h3.elim id fun h => h.trans (S.not_mem_branches_iff.mp hn)⟩)
    · exact (Finset.sum_eq_zero fun γ hγ => if_neg fun h3 => h ⟨γ, hFirstEq γ hγ, h3⟩).symm
  have s2 : ∑ γ ∈ B₀.map ι, M.toReductionData5.o Ω γ.1 γ.2 a = 0 := by
    rw [Finset.sum_map, ← hC.gluingBound L _ _ hIsoIff, Divisor2.indexWeight,
      Finsupp.sum_of_support_subset _ (s := B₀) Finset.subset_union_right _ fun _ _ => rfl]
    exact Finset.sum_congr rfl fun P _ => (hV.order_eq hC hR P he).trans (principal_divisor_apply2 hC.finiteSupport2 hIsoIff P).symm
  have hFilterEq : (B₀.map ι).filter (· ∈ S.nodeSupport2) = {S.other4 β, S.other4 (S.proximity2 β)} := by
    ext γ
    rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun h => two γ h.2 (hFirstEq γ h.1), ?_⟩
    rintro (rfl | rfl)
    · exact ⟨hMemMap _ hi (Finset.mem_union_left _ (S.swap_mem_branches_iff.mpr hβ)), S.swap_mem_branches_iff.mpr hβ⟩
    · exact ⟨hMemMap _ f1 (Finset.mem_union_left _ (S.swap_mem_branches_iff.mpr f2)), S.swap_mem_branches_iff.mpr f2⟩
  refine s1.trans ?_
  rw [Finset.sum_congr rfl fun γ _ => hM.branch_order_eq_sum_endpoint_orders hC hR g1 γ ha, Finset.sum_add_distrib, s2, zero_add,
    ← Finset.sum_filter, hFilterEq]
  split_ifs with h
  · rw [Finset.sum_pair fun e => h (S.swap_injective2 e).symm, S.mapEq, S.mapEq]
  · rw [not_not.mp h, Finset.pair_eq_singleton, Finset.sum_singleton, S.mapEq, add_zero]

end ArithmeticCore.ValuedFunctionFields.SemistableReduction2
