import Foundations.AuxiliaryLegal

/-! At any finite record, a fresh root challenge is available. -/
namespace UniversalDet.Foundations.Auxiliary
noncomputable section
open ZFSet Search.Code Search.Code.Small Iteration Order Preserve Tower Stretch Companion
variable {M I J K L U V W D X Y A B C F G R S T E H N O P a b c x y z p q t s r w u v : Z}
variable {α β κ δ η ζ : Ord} {ι : Type}

theorem position_small (d : ModelsZF K) (h : p ∈ Positions M K) : p ∈ K := by
  obtain ⟨l,rfl⟩ := as_list h
  apply Forcing.finite_mem d
  · refine ⟨List.ofFn (fun i : Fin l.length => pair (natZ i.val) l[i.val].val),?_⟩
    intro x
    rw [posZ_mem_iff,List.mem_ofFn]
    exact ⟨fun ⟨i,u,e⟩ => ⟨⟨i,u⟩,e.symm⟩,fun ⟨i,e⟩ => ⟨_,i.isLt,e.symm⟩⟩
  intro z a
  obtain ⟨n,i,rfl⟩ := (posZ_mem_iff _ _).mp a
  exact d.ordered (natZ_mem d _) l[n].property

theorem total (m : ModelsZF M) (unb : UnboundedSupercompacts M) (sc : SupercompactIn M δ)
    (x : X ∈ rankIn M δ) (u : U ∈ M) (s : U ⊆ rankIn M δ)
    (h : p ∈ Positions M (rankIn M δ)) :
    ∃ v ∈ rankIn M δ, pair p v ∈ legal M (rankIn M δ) X U := by
  have d := Magidor.cut m sc
  have y := position_small d h
  have k := sc.2.1.limit m sc.1.le
  obtain ⟨I,i,b,A,a,c⟩ := many m unb sc u s
    (k.succ_lt (max_lt (rankIn_iff.mp x).2 (rankIn_iff.mp y).2))
  have j := proposal_mem d 0 0 i a
  refine ⟨_,j,legal_iff.mpr ⟨h,j,_,natZ_in_omega 0,_,natZ_in_omega 0,_,i,_,a,_,
    d.ordered i a,rfl,(tag_iff d).mpr rfl,?_,?_,?_,?_,.inl ⟨rfl,rfl,c⟩⟩⟩
  all_goals
    obtain ⟨_,_,_,_,eq,t,f⟩ := c
    obtain ⟨rfl,rfl⟩ := pair_inj.mp eq
  · exact t
  · exact b (rankIn_iff.mpr ⟨Preserve.low x,(le_max_left _ _).trans_lt (lt_succ _)⟩)
  · exact f.2.1
  have v := b (rankIn_iff.mpr ⟨Preserve.low y,(le_max_right _ _).trans_lt (lt_succ _)⟩)
  exact fun _ z => t.trans _ v z

theorem root_legal (d : ModelsZF K) (h : pair (posZ ([] : List (Letter K))) v ∈ legal M K X U) :
    ∃ I A, v = proposal 0 0 I A ∧ Codes M omegaZ K (pair I A) U := by
  obtain ⟨_,_,_,_,_,_,e,_,_,_,_,a⟩ := shape d h
  rcases a with ⟨rfl,rfl,c⟩ | q
  · exact ⟨_,_,e,c⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,f,_⟩ := q
  obtain ⟨_,_,g,_⟩ := f
  simp [posZ_mem_iff] at g

end
end UniversalDet.Foundations.Auxiliary
