import Foundations.Magidor

/-! Simultaneous reflection with a specified lower bound on the
critical point and the entire corresponding rank fixed. -/
namespace UniversalDet.Foundations.Magidor
noncomputable section
open ZFSet Order Limit Limit.Hierarchy Search.Code.Bounds
variable {M a : Z} {α β δ η ζ : Ord} {j : Z → Z}

theorem reflect (m : ModelsZF M) (h : SupercompactIn M δ) (lt : β < δ) (ha : a ∈ M) :
    ∃ α < δ, β < α ∧ Ordinal.omega0 < α ∧ IsSuccLimit α ∧
      ∃ η < δ, α < η ∧ ∃ ζ > δ, ∃ j : Z → Z,
        Elementary (fun _ => False) (rankIn M η) (rankIn M ζ) j ∧
        j α.toZFSet = δ.toZFSet ∧ j (rankIn M α) = rankIn M δ ∧
        (∀ x ∈ M, x.rank < α → j x = x) ∧
        ∃ b ∈ rankIn M η, j b = a := by
  have hd := h.2.1.1
  have lim := h.2.1.limit m h.1.le
  obtain ⟨H,hh,hist⟩ := entries m hd
    (fun _ hb => built m (m.trans _ hd (Ordinal.toZFSet_mem_toZFSet_iff.mpr hb)))
  let ξ := max β Ordinal.omega0
  have hi : ξ < δ := max_lt lt h.1
  let p := pair H (pair ξ.toZFSet a)
  have hp : p ∈ M := m.ordered hh (m.ordered
    (m.trans _ hd (Ordinal.toZFSet_mem_toZFSet_iff.mpr hi)) ha)
  let A : Z := {δ.toZFSet,p}
  let κ := A.rank
  have hA := m.pair _ hd _ hp
  have k : δ < κ := (Ordinal.rank_toZFSet _).symm.trans_lt
    (rank_lt_of_mem (show δ.toZFSet ∈ A by simp [A]))
  have ps : p ∈ rankIn M κ := rankIn_iff.mpr ⟨hp,rank_lt_of_mem (show p ∈ A by simp [A])⟩
  obtain ⟨θ,th,α,at',b,hb,j,_,e,fix,mov,eq⟩ := h.2.2 _ k (m.rankOrdinal hA) _ ps
  have src := rankIn_trans m.trans (θ+1)
  have dst := rankIn_trans m.trans (κ+1)
  have inside : b ∈ rankIn M (θ+1) := rankIn_iff.mpr
    ⟨(rankIn_iff.mp hb).1,(rankIn_iff.mp hb).2.trans (lt_succ θ)⟩
  obtain ⟨⟨G,hg,g⟩,q,hq,qeq⟩ := unpack e src dst inside eq
  obtain ⟨early,w⟩ := unpack e src dst hq qeq
  have ad := at'.trans th
  have ae := at'.trans (lt_succ θ)
  have ax : α.toZFSet ∈ rankIn M (θ+1) := rankIn_iff.mpr
    ⟨m.trans _ hd (Ordinal.toZFSet_mem_toZFSet_iff.mpr ad),(Ordinal.rank_toZFSet _).trans_lt ae⟩
  have lo := below e ax fix mov hi early
  have l : IsSuccLimit α := by
    have c : Expressible (fun _ (v : Fin 1 → Z) => NoLast (v 0)) := by
      unfold NoLast
      firstOrder
    apply (noLast_iff _).mp
    apply (c.transfer e src dst (fun _ => α.toZFSet) (fun _ => ax)).mpr
    change NoLast (j α.toZFSet)
    rw [mov]
    exact (noLast_iff _).mpr lim
  have tall := k.trans (lt_succ κ)
  have hv : InModel (rankIn M (θ+1)) ![G,α.toZFSet] := by
    intro i; fin_cases i; exact hg; exact ax
  have gh : History (rankIn M (θ+1)) G α.toZFSet := by
    apply ((code_history 0 1).transfer e src dst _ hv).mpr
    change History (rankIn M (κ+1)) (j G) (j α.toZFSet)
    rw [g,mov]
    exact history dst (restrict_correct hist tall)
  have ht : θ+1 < δ := lim.succ_lt th
  have jump : MovesPast j α (θ+1) :=
    ⟨fix,by rw [mov]; exact Ordinal.toZFSet_mem_toZFSet_iff.mpr ht⟩
  have va : rankIn M α ∈ rankIn M (θ+1) :=
    rankIn_iff.mpr ⟨m.rank_mem (rankIn_iff.mp ax).1,(rankIn_le _ _).trans_lt ae⟩
  have eq₁ : rankIn (rankIn M (θ+1)) α = rankIn M α := by
    ext z
    simp only [rankIn_iff]
    exact ⟨fun q => ⟨q.1.1,q.2⟩,fun q => ⟨⟨q.1,q.2.trans ae⟩,q.2⟩⟩
  have val : Value (rankIn M (θ+1)) α.toZFSet (rankIn M α) :=
    ⟨G,hg,gh,(row_iff src (correct src gh) va).mpr eq₁.symm⟩
  have lift : Value (rankIn M (κ+1)) (j α.toZFSet) (j (rankIn M α)) :=
    ((code_value 0 1).transfer e src dst ![α.toZFSet,rankIn M α] (by
      intro i; fin_cases i; exact ax; exact va)).mp val
  rw [mov] at lift
  have level : j (rankIn M α) = rankIn M δ := by
    rw [value_eq dst (e.maps va) lift]
    ext z
    simp only [rankIn_iff]
    exact ⟨fun q => ⟨q.1.1,q.2⟩,fun q => ⟨⟨q.1,q.2.trans tall⟩,q.2⟩⟩
  refine ⟨α,ad,lt_of_le_of_lt (le_max_left _ _) lo,lt_of_le_of_lt (le_max_right _ _) lo,
    l,_,ht,ae,_,tall,j,e,mov,level,?_,w⟩
  exact fun _ hx small => fixed_points m (recover m hg ae gh) ae ax hg e jump hx small

end
end UniversalDet.Foundations.Magidor
