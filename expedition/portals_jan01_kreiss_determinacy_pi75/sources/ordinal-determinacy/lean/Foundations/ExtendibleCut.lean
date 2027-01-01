import Foundations.SupercompactBelow

/-! Each extendible cuts off a ZFC universe with internally unbounded
supercompacts. The argument uses only the local Magidor witnesses
below the moved height. -/
namespace UniversalDet.Foundations.CardinalCode
noncomputable section
open ZFSet Search.Code.Listing Preserve Iteration
variable {M : Z} {δ θ : Ord}

theorem many_below (m : ModelsZF M) (unb : UnboundedSupercompacts M) (ext : ExtendibleIn M δ) :
    UnboundedSupercompacts (rankIn M δ) := by
  have sc := supercompact_of_extendible m ext
  obtain ⟨μ,lt,hμ⟩ := unb δ sc.2.1.1
  obtain ⟨ζ,j,_,_,e,mov⟩ := ext.2.2 μ lt hμ.2.1.1
  have v := Magidor.cut m hμ
  have w := Magidor.cut m sc
  have t := rankIn_trans m.trans ζ
  let ν := (j δ.toZFSet).rank
  have hd := ranked sc.2.1.1 lt
  have high : δ < ν := lt.trans ((Ordinal.rank_toZFSet μ).symm.trans_lt (rank_lt_of_mem mov.2))
  have below := (rankIn_iff.mp (e.maps hd)).2
  have u := rank_restrict e v t hd
  rw [nested lt.le,nested below.le] at u
  have n := u.zf_up w (rankIn_trans m.trans ν) (ranked m.omega_mem (sc.1.trans high))
  have test := test_below m unb sc n high
  have c : Expressible (fun W (z : Fin 1 → Z) => ∃ d ∈ W, z 0 ∈ d ∧ Test W d) := by
    apply Expressible.bound
    apply Expressible.conj
    · firstOrder
    apply code
  intro α ha
  have l : α < δ := by simpa using (rankIn_iff.mp ha).2
  have h : j α.toZFSet ∈ δ.toZFSet := by rw [mov.1 α l]; exact Ordinal.toZFSet_mem_toZFSet_iff.mpr l
  obtain ⟨d,hm,k,a⟩ := (c.transfer u w.trans n.trans (fun _ => α.toZFSet) (fun _ => ha)).mpr
    ⟨_,ranked sc.2.1.1 high,h,test⟩
  have eq := (ordinal_iff.mp a.1).toZFSet_rank_eq
  rw [← eq] at hm k a
  exact ⟨d.rank,Ordinal.toZFSet_mem_toZFSet_iff.mp k,sound w hm a⟩

end
end UniversalDet.Foundations.CardinalCode
