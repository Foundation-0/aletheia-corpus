import Foundations.PovedaSize

/-! The concrete tower embedding fixes every higher supercompact.
This argument needs neither canonical functions nor invariance of
ordinal images across generics. -/
namespace UniversalDet.Foundations.Poveda
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor Forcing Iteration Order Preserve
variable {M X Y U V A B C D E I F H S T a b c x y p q r g : Z} {κ δ : Ord} {ι : Type}
open Cross
variable {η ζ α β : Ord} {j : Z → Z}
variable {K W L R J G Z' z f h i : Z}
open Tower
variable {P Q N n o t : Z}
open Sealing
variable (w : Founded M κ g)

theorem higher (unb : UnboundedSupercompacts M) (lt : κ < δ)
    (sc : SupercompactIn M δ) : w.map δ.toZFSet = δ.toZFSet := by
  have m := w.model
  have hd := sc.2.1.1
  have o := maps_ordinal w.elem m.1.trans w.trans hd (isOrdinal_toZFSet _)
  suffices (w.map δ.toZFSet).rank ≤ δ by
    exact o.toZFSet_rank_eq.symm.trans (congrArg Ordinal.toZFSet (this.antisymm (floor m.1 w.image hd)))
  by_contra! l
  have t := Ordinal.toZFSet_mem_toZFSet_iff.mpr l
  rw [o.toZFSet_rank_eq] at t
  obtain ⟨f,k,e⟩ := w.from_bound hd ⟨_,Ordinal.toZFSet_mem_toZFSet_iff.mpr sc.1⟩ t
  let p : Probe M δ.toZFSet κ := ⟨_,_,low f.small,(rankIn_iff.mp f.small).2,k⟩
  obtain ⟨α,a,fn⟩ := trim m sc lt p f.member
  have ha := m.1.trans _ hd (Ordinal.toZFSet_mem_toZFSet_iff.mpr a)
  have h := Extender.map_func m.1 w.elem w.trans (countable_in m.1 (low f.small)) ha f.member fn
  have v := (pair_mem_prod.mp (h.1 (w.evaluate f))).2
  rw [e] at v
  have r := maps_ordinal w.elem m.1.trans w.trans ha (isOrdinal_toZFSet _)
  exact not_covered w unb lt sc (Magidor.ranked ha a) (isOrdinal_toZFSet _).isTransitive
    (fun _ q => r.isTransitive _ v q)

theorem small_map (unb : UnboundedSupercompacts M) (lt : κ < δ)
    (sc : SupercompactIn M δ) (hx : X ∈ rankIn M δ) : w.map X ∈ rankIn w.target δ := by
  have a := w.elem.mem (low hx) (w.model.1.rank_mem sc.2.1.1)
  have h := a.mp hx
  rwa [map_rankIn w.elem w.model.1 w.trans sc.2.1.1,higher w unb lt sc,Ordinal.rank_toZFSet] at h

theorem small_relation (unb : UnboundedSupercompacts M) (lt : κ < δ)
    (sc : SupercompactIn M δ) (s : Site M κ U P) (hp : P ∈ rankIn M δ) :
    max (w.map P).rank (relation w P).rank < δ := by
  have h := small_map w unb lt sc hp
  have t := (CardinalCode.map w.model.1 w.model_target.1 w.elem unb sc.2.1.1).mp sc
  rw [higher w unb lt sc,Ordinal.rank_toZFSet] at t
  have d := Magidor.cut w.model_target.1 t
  have b := (s.base w).order
  exact max_lt (rankIn_iff.mp h).2
    (rankIn_iff.mp (Cross.subset_in (d.product h h) b.order b.domain)).2

end
end UniversalDet.Foundations.Poveda
