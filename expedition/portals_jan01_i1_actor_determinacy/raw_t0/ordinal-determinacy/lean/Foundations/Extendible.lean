import Foundations.MagidorGraph

/-! Internal Magidor embeddings at every extendible height, with
an arbitrary prescribed parameter in the range. -/
namespace UniversalDet.Foundations
noncomputable section
open ZFSet Order Simulation Limit.Hierarchy Search.Code.Bounds Magidor
variable {M H D a : Z} {δ κ η ζ : Ord} {j : Z → Z}

theorem Magidor.transferred_history (m : ModelsZF M)
    (e : Elementary (fun _ => False) (rankIn M η) (rankIn M ζ) j)
    (ds : δ.toZFSet ∈ rankIn M η) (hs : H ∈ rankIn M η) (hist : Correct M H δ) :
    Correct M (j H) (j δ.toZFSet).rank := by
  have s := rankIn_trans m.trans η
  have t := rankIn_trans m.trans ζ
  have lt : δ < η := by simpa using (rankIn_iff.mp ds).2
  have ord := Iteration.maps_ordinal e s t ds (isOrdinal_toZFSet _)
  apply Magidor.recover m (e.maps hs) (rankIn_iff.mp (e.maps ds)).2
  rw [ord.toZFSet_rank_eq]
  have hv : InModel (rankIn M η) ![H,δ.toZFSet] := by
    intro i; fin_cases i; exact hs; exact ds
  exact ((code_history 0 1).transfer e s t _ hv).mp (history s (restrict_correct hist lt))

theorem Magidor.candidate (f : Frame M (rankIn M η) (rankIn M ζ) D (rankIn M (κ+1)) j)
    (lt : δ < κ) (ha : a ∈ rankIn M κ) (ds : δ.toZFSet ∈ D) (ks : (κ+1).toZFSet ∈ D)
    (hs : H ∈ D) (hist : Correct M H δ) (hg : graphOn D j ∈ rankIn M ζ)
    (jump : MovesPast j δ η) (big : Ordinal.omega0 < δ) :
    Candidate (rankIn M ζ) (j δ.toZFSet) (j omegaZ) (j H) (j (rankIn M (κ+1))) (j a) := by
  have m := f.model
  have e := f.elem
  have lift := transferred_history m e (f.small ds) (f.small hs) hist
  have ord := Iteration.maps_ordinal e f.src f.dst (f.small ds) (isOrdinal_toZFSet _)
  have kj : (κ+1).toZFSet ∈ j δ.toZFSet := ord.mem_trans
    (Ordinal.toZFSet_mem_toZFSet_iff.mpr (by simpa using (rankIn_iff.mp (f.small ks)).2)) jump.2
  have sk : κ < κ+1 := lt_succ _
  have kk := ord.mem_trans (Ordinal.toZFSet_mem_toZFSet_iff.mpr sk) kj
  have high {i : Ord} (h : i.toZFSet ∈ j δ.toZFSet) : i < (j δ.toZFSet).rank :=
    (Ordinal.rank_toZFSet _).symm.trans_lt (rank_lt_of_mem h)
  obtain ⟨hQ,q⟩ := lift _ (high kk)
  obtain ⟨hX,x⟩ := lift _ (high kj)
  have qt : rankIn M κ ∈ rankIn M ζ :=
    rankIn_iff.mpr ⟨hQ,(rankIn_le _ _).trans_lt ((high kk).trans (rankIn_iff.mp (e.maps (f.small ds))).2)⟩
  have low := f.dom _ f.cap.1 (rise sk.le ha)
  refine ⟨_,kk,_,kj,_,Ordinal.toZFSet_mem_toZFSet_iff.mpr lt,_,qt,_,f.inc (f.small f.cap.1),
    _,ha,_,hg,?_,(q _ hQ).mpr rfl,(x _ hX).mpr rfl,?_,pair_graphOn.mpr ⟨ds,rfl⟩,
    pair_graphOn.mpr ⟨low,rfl⟩,?_⟩
  · intro z _
    rw [Ordinal.toZFSet_add_one,mem_insert_iff]
  · intro i hi
    obtain ⟨ξ,hξ,rfl⟩ := Ordinal.mem_toZFSet_iff.mp hi
    exact pair_graphOn.mpr ⟨f.dom _ ds hi,(jump.1 _ hξ).symm⟩
  rw [show j omegaZ = omegaZ from by
    exact (show j Ordinal.omega0.toZFSet = Ordinal.omega0.toZFSet from jump.1 _ big)]
  exact f.witness

/-- No large cardinal hypothesis in addition to the original extendibility. -/
theorem supercompact_of_extendible (m : ModelsZF M) (large : ExtendibleIn M δ) :
    SupercompactIn M δ := by
  refine ⟨large.1,large.2.1,?_⟩
  intro κ lt hk a ha
  have hd := large.2.1.1
  have hw : omegaZ ∈ M := m.trans _ hd (Ordinal.toZFSet_mem_toZFSet_iff.mpr large.1)
  have hk' : (κ+1).toZFSet ∈ M := by rw [Ordinal.toZFSet_add_one]; exact m.adjoin hk hk
  have hy := (built m hk').1
  obtain ⟨H,hh,hist⟩ := entries m hd
    (fun _ h => built m (m.trans _ hd (Ordinal.toZFSet_mem_toZFSet_iff.mpr h)))
  obtain ⟨D,hD,d,cap,ds,ks,hs⟩ := pack m hy hw hd hk' hh
  obtain ⟨η,hη,di,bound⟩ := room m hD
  have s := rankIn_trans m.trans η
  have small := s _ di
  have l : δ < η := by simpa using (rankIn_iff.mp (small ds)).2
  obtain ⟨ζ,j,_,graph,e,jump⟩ := large.2.2 η l hη
  have t := rankIn_trans m.trans ζ
  have mov : η < (j δ.toZFSet).rank :=
    (Ordinal.rank_toZFSet _).symm.trans_lt (rank_lt_of_mem jump.2)
  have tall := mov.trans (rankIn_iff.mp (e.maps (small ds))).2
  have hg := bound ζ j graph e (mov.trans (rank_lt_of_mem ((e.mem (small ds) di).mp ds)))
  have f : Frame M (rankIn M η) (rankIn M ζ) D (rankIn M (κ+1)) j :=
    ⟨m,d,s,t,small,rise tall.le,fun _ h => (rankIn_iff.mp h).1,cap,e,by
      intro i hi
      obtain ⟨n,rfl⟩ := omegaZ_cases hi
      exact jump.1 _ ((Ordinal.natCast_lt_omega0 n).trans large.1)⟩
  apply decode m s (fun _ h => (rankIn_iff.mp h).1) (small ds) (small cap.2.1)
    hist lt hy ha (small cap.2.2.1)
  have hv : InModel (rankIn M η) ![δ.toZFSet,omegaZ,H,rankIn M (κ+1),a] := by
    intro i; fin_cases i
    · exact small ds
    · exact small cap.2.1
    · exact small hs
    · exact small cap.1
    · exact small (d _ cap.1 (rise (lt_succ κ).le ha))
  exact (candidate_code.transfer e s t _ hv).mpr
    (Magidor.candidate f lt ha ds ks hs hist hg jump large.1)

theorem unbounded_supercompacts (m : ModelsZF M) (h : UnboundedExtendibles M) :
    UnboundedSupercompacts M := by
  intro α ha
  obtain ⟨δ,lt,k⟩ := h α ha
  exact ⟨δ,lt,supercompact_of_extendible m k⟩

end
end UniversalDet.Foundations
