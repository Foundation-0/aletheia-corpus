import Foundations.CardinalCode

/-! Completeness of the cardinal formula in the models of the
Berkeley argument and its set forcing extensions. -/
namespace UniversalDet.Foundations.CardinalCode
noncomputable section
open ZFSet Order Search.Code.Listing Limit.Hierarchy Magidor Preserve Iteration
variable {M H a : Z} {δ κ : Ord}

theorem build (m : ModelsZF M) (unb : UnboundedSupercompacts M)
    (sc : SupercompactIn M δ) (h : Correct M H δ)
    (lt : δ < κ) (hk : κ.toZFSet ∈ M) (ha : a ∈ rankIn M κ) :
    Candidate M δ.toZFSet omegaZ H (rankIn M (κ+1)) a := by
  obtain ⟨η,ed,α,ae,big,ζ,dz,_,v,w,j,hj,e,fix,mov,b,hb,eq⟩ :=
    ranks m sc unb sc.1 (m.ordered hk (low ha))
  obtain ⟨⟨x,hx,k⟩,y,hy,rfl⟩ := unpack e v.trans w.trans hb eq
  have theta := v.rankOrdinal hx
  have t := map_rank e v w hx
  rw [k,Ordinal.rank_toZFSet] at t
  have ax := Preserve.ranked (m.trans _ sc.2.1.1
    (Ordinal.toZFSet_mem_toZFSet_iff.mpr (ae.trans ed))) ae
  have l : α < x.rank := Ordinal.toZFSet_mem_toZFSet_iff.mp ((e.mem ax theta).mpr
    (by rw [mov,t]; exact Ordinal.toZFSet_mem_toZFSet_iff.mpr lt))
  have yy := map_rank e v w hy
  have yr := (e.mem (v.rankOrdinal hy) theta).mpr (by
    rw [yy,t]; exact Ordinal.toZFSet_mem_toZFSet_iff.mpr (rankIn_iff.mp ha).2)
  obtain ⟨hs,u⟩ := successor_image v w e theta t
  have es : x.rank+1 < η := by simpa using (rankIn_iff.mp hs).2
  have zs : κ+1 < ζ := by
    have z := (rankIn_iff.mp (e.maps hs)).2
    rwa [u,Ordinal.rank_toZFSet] at z
  have dx := (rankIn_iff.mp hx).2.trans ed
  have ds := es.trans ed
  obtain ⟨hq,q⟩ := h _ dx
  obtain ⟨ht,r⟩ := h _ ds
  have prev : y ∈ rankIn M x.rank :=
    rankIn_iff.mpr ⟨low hy,Ordinal.toZFSet_mem_toZFSet_iff.mp yr⟩
  refine ⟨_,Ordinal.toZFSet_mem_toZFSet_iff.mpr dx,_,Ordinal.toZFSet_mem_toZFSet_iff.mpr ds,
    _,Ordinal.toZFSet_mem_toZFSet_iff.mpr l,_,hq,_,ht,_,prev,_,hj,?_,(q _ hq).mpr rfl,
    (r _ ht).mpr rfl,?_,pair_graphOn.mpr ⟨ax,mov.symm⟩,pair_graphOn.mpr ⟨hy,rfl⟩,?_⟩
  · intro z _; rw [Ordinal.toZFSet_add_one,mem_insert_iff]
  · intro i hi
    obtain ⟨ξ,hξ,rfl⟩ := Ordinal.mem_toZFSet_iff.mp hi
    exact pair_graphOn.mpr ⟨v.trans _ ax hi,(fix ξ hξ).symm⟩
  have X := v.rank_mem hs
  have im := map_rankIn e v w.trans hs
  rw [u,Ordinal.rank_toZFSet,nested es.le,nested zs.le] at im
  rw [nested es.le] at X
  rw [← im]
  apply Simulation.ambient m v w (ed.trans dz).le e _ X
  intro i hi
  obtain ⟨n,rfl⟩ := omegaZ_cases hi
  exact fix _ ((Ordinal.natCast_lt_omega0 n).trans big)

theorem complete (m : ModelsZF M) (unb : UnboundedSupercompacts M)
    (sc : SupercompactIn M δ) : Test M δ.toZFSet := by
  have hd := sc.2.1.1
  obtain ⟨H,hh,h⟩ := entries m hd
    (fun _ l => built m (m.trans _ hd (Ordinal.toZFSet_mem_toZFSet_iff.mpr l)))
  refine ⟨ordinal_iff.mpr (isOrdinal_toZFSet _),(Rows.initial_iff hd).mpr sc.2.1,
    _,m.omega_mem,Seed.omega_iff.mpr rfl,Ordinal.toZFSet_mem_toZFSet_iff.mpr sc.1,
    H,hh,history m.trans h,?_⟩
  intro k hk d o t ht adj Q hq vq Y hy vy a ha
  obtain ⟨κ,rfl⟩ : ∃ κ : Ord, κ.toZFSet = k := ⟨_,(ordinal_iff.mp o).toZFSet_rank_eq⟩
  have eq : t = (κ+1).toZFSet := by
    ext z
    rw [Ordinal.toZFSet_add_one,mem_insert_iff]
    exact ⟨fun u => (adj z (m.trans _ ht u)).mp u,fun u =>
      (adj z (u.elim (fun l => l.symm ▸ hk) (fun l => m.trans _ hk l))).mpr u⟩
  subst t
  obtain rfl := value_eq m.trans hq vq
  obtain rfl := value_eq m.trans hy vy
  exact build m unb sc h (Ordinal.toZFSet_mem_toZFSet_iff.mp d) hk ha

theorem iff_supercompact (m : ModelsZF M) (unb : UnboundedSupercompacts M)
    (hd : δ.toZFSet ∈ M) : Test M δ.toZFSet ↔ SupercompactIn M δ :=
  ⟨sound m hd,complete m unb⟩

end
end UniversalDet.Foundations.CardinalCode
