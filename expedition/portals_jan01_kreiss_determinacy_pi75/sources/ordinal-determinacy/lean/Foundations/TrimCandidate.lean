import Foundations.TrimSimulation

/-! A candidate test witnessed in the outer model can be witnessed
by a graph in any ZF rank cut containing its parameters. -/
namespace UniversalDet.Foundations.CardinalCode
noncomputable section
open ZFSet Magidor Simulation Preserve
variable {M W X Y H d a : Z} {η : Ord}

theorem trans_cover (m : ModelsZF M) (hx : X ∈ M) :
    ∃ D ∈ M, D.IsTransitive ∧ X ⊆ D := by
  exact ⟨_,m.rank_mem (m.rankOrdinal hx),rankIn_trans m.trans X.rank,
    fun _ h => rankIn_iff.mpr ⟨m.trans _ hx h,rank_lt_of_mem h⟩⟩

theorem fit (hx : Capacity M W X) (hy : Capacity M W Y)
    (w : ModelsZF W) (hd : d ∈ W) (hh : H ∈ W) (ha : a ∈ W) :
    ∃ D ∈ W, D.IsTransitive ∧ d ∈ D ∧ H ∈ D ∧ a ∈ D ∧ Capacity M D X ∧ Capacity M D Y := by
  obtain ⟨D,t,o,k⟩ := trans_cover w
    (w.adjoin hd (w.adjoin hh (w.adjoin ha (w.adjoin hx.1 (w.adjoin hy.1 (w.adjoin hx.2.1
      (w.adjoin hx.2.2.1 (w.adjoin hy.2.2.1 (w.adjoin hx.2.2.2 (w.adjoin hy.2.2.2 w.empty))))))))))
  refine ⟨D,t,o,?_,?_,?_,⟨?_,?_,?_,?_⟩,⟨?_,?_,?_,?_⟩⟩ <;> apply k <;> simp

theorem trim (m : ModelsZF M) (w : ModelsZF (rankIn M η))
    (hd : d ∈ rankIn M η) (hh : H ∈ rankIn M η) (hy : Y ∈ rankIn M η)
    (ha : a ∈ rankIn M η) (h : Candidate M d omegaZ H Y a) :
    Candidate (rankIn M η) d omegaZ H Y a := by
  obtain ⟨θ,k,t,l,α,r,Q,_,X,_,b,hb,G,hg,u,v,z,f,mov,arg,test⟩ := h
  have hq := snd_in w.trans (w.trans _ hh v)
  have hx := snd_in w.trans (w.trans _ hh z)
  obtain ⟨D,hD,o,dd,dh,da,cx,cy⟩ := fit (capacity w hx) (capacity w hy) w hd hh ha
  have ad := o _ (o _ dd k) r
  have bd := o _ (snd_in o (o _ dh v)) hb
  have hG : clip D G ∈ rankIn M η := by
    have p := w.product hD hD
    exact rankIn_iff.mpr ⟨m.intersection hg (low p),
      (rank_mono (show clip D G ⊆ prod D D from fun _ e => (mem_inter.mp e).2)).trans_lt
        (rankIn_iff.mp p).2⟩
  exact ⟨_,k,_,l,_,r,_,hq,_,hx,_,hb,_,hG,fun _ e => u _ (low e),v,z,
    fun _ e => clipped (f _ e) (o _ ad e) (o _ ad e),clipped mov ad dd,clipped arg bd da,
    clip_test m.trans o (fun _ e => w.trans _ hD e) low cx cy test⟩

end
end UniversalDet.Foundations.CardinalCode
