import UniversalDet.DefRead

/-! In the actual final W the usual semantic OD predicate is first
order. This uses the cofinal elementary ranks already supplied by
the construction, without any additional reflection assumption. -/
namespace UniversalDet.OrdinalDefinition
noncomputable section
open ZFSet Forcing Limit.Hierarchy Construction
variable {D W x : Z} {i : Ord}

theorem rank (m : ModelsZF W) (hi : i.toZFSet ∈ W) : Generated W (rankIn W i) := by
  have t : Generated W i.toZFSet := term_ord m hi (isOrdinal_toZFSet _)
  have h := m.rank_mem hi
  exact combine m t t t t h (.inl (.inl (.inl ⟨(value_iff m hi h).mpr rfl,
    fun _ hy => (value_iff m hi hy).mp⟩)))

theorem reflects (w : Witness D W) (hx : x ∈ W) :
    ∃ i : Ord, i.toZFSet ∈ W ∧ x ∈ rankIn W i ∧
      Elementary (fun _ => False) (rankIn W i) W id := by
  obtain ⟨U,G,P,R,_,v,cuts,rfl⟩ := w.presentation
  obtain ⟨i,lt,_,_,_,h,e⟩ := cuts _ (v.ordinals (w.world.1.1.rankOrdinal hx))
  exact ⟨i,v.sub h.high,rankIn_iff.mpr ⟨hx,lt⟩,(v.result h e).2.2.1⟩

theorem complete (w : Witness D W) (h : OD W x) : Generated W x := by
  obtain ⟨hx,n,p,v,hv,ho,u⟩ := h
  have m := w.world.1.1
  obtain ⟨η,hη,hh,el⟩ := reflects w (m.pair _ hx _ (tuple_mem m hv))
  have tr := rankIn_trans m.trans η
  have rankX := tr _ hh (show x ∈ ({x,ZFSet.range v} : Z) by simp)
  have rankV := tr _ hh (show ZFSet.range v ∈ ({x,ZFSet.range v} : Z) by simp)
  have env : InModel (rankIn W η) v := fun i => tr _ rankV (mem_range.mpr ⟨i,rfl⟩)
  apply read m (rank m hη) v env ho rankX p
  intro y hy
  exact (Limit.cut_holds el p _ (env.cons hy)).trans (u _ (rankIn_iff.mp hy).1)

theorem equivalence (w : Witness D W) : Generated W x ↔ OD W x :=
  ⟨sound w.world.1.1,complete w⟩

end
end UniversalDet.OrdinalDefinition
