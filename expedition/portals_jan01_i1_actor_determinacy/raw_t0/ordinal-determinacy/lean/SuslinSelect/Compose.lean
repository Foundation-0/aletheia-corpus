import SuslinSelect.Data

namespace VerificationMaster.SuslinSelect
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Literature.Pullback Classical
variable {D I K U P A B C H X Y R S T G F x y z b c a p q r s t i j k n u v w : Z}
set_option maxHeartbeats 1600000
variable {p₀ q₀ : Z → Z → Prop}

theorem Represented.compose (d : Bound D K) (h : Represented D K p₀)
    (g : Represented D K q₀) :
    Represented D K fun x y => ∃ z ∈ Cantor D, p₀ x z ∧ q₀ z y := by
  obtain ⟨T,c,l⟩ := h
  obtain ⟨S,w,r⟩ := g
  let m := d.zf
  let p := fun x y t => At T x (readBits (fst D t)) (fst D (snd D t)) ∧
     At S (readBits (fst D t)) y (snd D (snd D t))
  have ex : Explicit D p := by
    have a := c.old
    have b := w.old
    have f := table_mem m
    have q := m.omega_mem
    have k := natZ_mem m 0
    have n := natZ_mem m 1
    unfold Explicit Pred p At readBits fst snd extract num left right
    model
  have st : Stable D K p := by
    intro x y t f v u a b z X Y Z' A
    have k := readBits_mem m (d.one z)
    refine ⟨c.stable a k (d.one (d.two z)) X (Z'.one m).bits ((Z'.two m).one m) ?_,
      w.stable k b (d.two (d.two z)) (Z'.one m).bits Y ((Z'.two m).two m) ?_⟩
    · exact A.map fun _ e => ⟨e.1,readBits_mem m (d.one e.2.2.1),
        d.one (d.two e.2.2.1),e.2.2.2.1⟩
    exact A.map fun _ e => ⟨readBits_mem m (d.one e.2.2.1),e.2.1,
      d.two (d.two e.2.2.1),e.2.2.2.2⟩
  apply represented d ex st
  intro x a y b
  constructor
  · rintro ⟨z,k,j,i⟩
    obtain ⟨u,t,e⟩ := (l _ a _ k).mp j
    obtain ⟨v,h,f⟩ := (r _ k _ b).mp i
    obtain ⟨q,y',s,o,p'⟩ := packed d k t h
    exact ⟨_,y',by unfold p; rw [s,o,p']; exact ⟨e,f⟩⟩
  rintro ⟨t,h,v,j⟩
  have k := readBits_mem m (d.one h)
  exact ⟨_,k,(l _ a _ k).mpr ⟨_,d.one (d.two h),v⟩,
    (r _ k _ b).mpr ⟨_,d.two (d.two h),j⟩⟩

theorem Represented.congr (h : Represented D K p₀)
    (v : ∀ x ∈ Cantor D, ∀ y ∈ Cantor D, p₀ x y ↔ q₀ x y) :
    Represented D K q₀ := by
  obtain ⟨T,c,s⟩ := h
  exact ⟨_,c,fun x a y b => (v x a y b).symm.trans (s x a y b)⟩

end
end VerificationMaster.SuslinSelect
