import Foundations.TrimCandidate

/-! Downward absoluteness of the internal supercompactness criterion
to any ZF rank cut containing the cardinal. -/
namespace UniversalDet.Foundations.CardinalCode
noncomputable section
open ZFSet Search.Code.Listing Limit.Hierarchy Preserve Iteration
variable {M : Z} {δ η : Ord}

theorem test_below (m : ModelsZF M) (unb : UnboundedSupercompacts M)
    (sc : SupercompactIn M δ) (w : ModelsZF (rankIn M η)) (lt : δ < η) :
    Test (rankIn M η) δ.toZFSet := by
  have hd := ranked sc.2.1.1 lt
  have card : CardinalIn (rankIn M η) δ :=
    ⟨hd,fun i hi ⟨f,hf,e⟩ => sc.2.1.2 i hi ⟨f,low hf,e⟩⟩
  obtain ⟨H,hh,h⟩ := entries w hd
    (fun _ l => built w (w.trans _ hd (Ordinal.toZFSet_mem_toZFSet_iff.mpr l)))
  have hist := history w.trans h
  have full := Magidor.recover m hh lt hist
  refine ⟨ordinal_iff.mpr (isOrdinal_toZFSet _),(Rows.initial_iff hd).mpr card,
    _,w.omega_mem,Seed.omega_iff.mpr rfl,Ordinal.toZFSet_mem_toZFSet_iff.mpr sc.1,H,hh,hist,?_⟩
  intro k hk d o t ht adj Q hq vq Y hy vy a ha
  obtain ⟨κ,rfl⟩ : ∃ κ : Ord, κ.toZFSet = k := ⟨_,(ordinal_iff.mp o).toZFSet_rank_eq⟩
  have eq : t = (κ+1).toZFSet := by
    ext z
    rw [Ordinal.toZFSet_add_one,mem_insert_iff]
    exact ⟨fun u => (adj z (w.trans _ ht u)).mp u,fun u =>
      (adj z (u.elim (fun l => l.symm ▸ hk) (fun l => w.trans _ hk l))).mpr u⟩
  subst t
  obtain rfl := value_eq w.trans hq vq
  obtain rfl := value_eq w.trans hy vy
  apply trim m w hd hh hy (w.trans _ hq ha)
  have l : κ+1 < η := by simpa using (rankIn_iff.mp ht).2
  rw [nested l.le]
  exact build m unb sc full (Ordinal.toZFSet_mem_toZFSet_iff.mp d) (low hk)
    (rankIn_iff.mpr ⟨low (rankIn_iff.mp ha).1,(rankIn_iff.mp ha).2⟩)

theorem below (m : ModelsZF M) (unb : UnboundedSupercompacts M)
    (sc : SupercompactIn M δ) (w : ModelsZF (rankIn M η)) (lt : δ < η) :
    SupercompactIn (rankIn M η) δ :=
  sound w (ranked sc.2.1.1 lt) (test_below m unb sc w lt)

end
end UniversalDet.Foundations.CardinalCode
