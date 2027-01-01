import UniversalDet.IterationRank

/-! The valuation of two sets of a transitive ZF universe belongs
to that universe. In particular generic filters related by a ground
permutation give the same transitive universe of interpretations. -/
namespace UniversalDet.Iteration
open ZFSet
noncomputable section

variable {G H t W M V U : Z}

theorem val_rank (G t : Z) : (val G t).rank ≤ t.rank := by
  induction t using WellFounded.induction
      (show WellFounded (fun a b : Z => a.rank < b.rank) from
        InvImage.wf ZFSet.rank (inferInstance : WellFoundedLT Ord)) with
  | h t ih =>
    rw [rank_le_iff]
    intro x hx
    obtain ⟨u,_,_,he,rfl⟩ := mem_val.mp hx
    exact (ih u (first_lower he)).trans_lt (first_lower he)

theorem val_mem (m : ModelsZF W) (hg : G ∈ W) (ht : t ∈ W) : val G t ∈ W := by
  induction t using WellFounded.induction
      (show WellFounded (fun a b : Z => a.rank < b.rank) from
        InvImage.wf ZFSet.rank (inferInstance : WellFoundedLT Ord)) with
  | h t ih =>
    let R := rankIn W t.rank
    have hr := m.rank_mem (m.rankOrdinal ht)
    have tr := rankIn_trans m.trans t.rank
    have into : ∀ s ∈ R, val G s ∈ R := by
      intro s hs
      obtain ⟨hsw,lt⟩ := rankIn_iff.mp hs
      exact rankIn_iff.mpr ⟨ih s lt hsw,(val_rank G s).trans_lt lt⟩
    have hgraph := valuation_graph m tr tr hr hr hg into
    let v : Fin 4 → Z := ![R,G,t,graphOn R (val G)]
    have hv : InModel W v := by
      intro i
      fin_cases i
      · exact hr
      · exact hg
      · exact ht
      · exact hgraph
    have h : Expressible (fun _ (r : Option (Fin 4) → Z) =>
        ∃ s ∈ r (some 0), ∃ p ∈ r (some 1), pair s p ∈ r (some 2) ∧
          pair s (r none) ∈ r (some 3)) := by firstOrder
    have eq : val G t = R.sep (fun x =>
        ∃ s ∈ R, ∃ p ∈ G, pair s p ∈ t ∧ pair s x ∈ graphOn R (val G)) := by
      ext x
      rw [mem_sep,mem_val]
      constructor
      · rintro ⟨s,p,hp,hsp,rfl⟩
        have hs := rankIn_iff.mpr ⟨fst_in m.trans (m.trans _ ht hsp),first_lower hsp⟩
        exact ⟨into s hs,s,hs,p,hp,hsp,pair_graphOn.mpr ⟨hs,rfl⟩⟩
      · rintro ⟨_,s,_,p,hp,hsp,he⟩
        exact ⟨s,p,hp,hsp,(pair_graphOn.mp he).2.symm⟩
    rw [eq]
    exact h.sep m hr v hv

theorem evaluations_subset (v : Evaluates M V G) (w : ModelsZF W)
    (hw : M ⊆ W) (hg : G ∈ W) : V ⊆ W := by
  intro x hx
  obtain ⟨t,ht,rfl⟩ := (v x).mp hx
  exact val_mem w hg (hw ht)

theorem evaluations_eq (v : Evaluates M V G) (u : Evaluates M U H)
    (mv : ModelsZF V) (mu : ModelsZF U) (hv : M ⊆ V) (hu : M ⊆ U)
    (hg : G ∈ U) (hh : H ∈ V) : V = U :=
  ZFSet.ext fun _ => ⟨fun h => evaluations_subset v mu hu hg h,
    fun h => evaluations_subset u mv hv hh h⟩

end
end UniversalDet.Iteration
