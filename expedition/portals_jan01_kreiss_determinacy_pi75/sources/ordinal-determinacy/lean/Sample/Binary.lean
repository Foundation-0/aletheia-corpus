import Sample.Empty

namespace VerificationMaster.Sample
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Literature.Propagation
variable {W D K L I J N U V T F G H A B C X Y S Q P R E M Z' i j a b x y z r s t p q u v w : Z}
set_option maxHeartbeats 1700000
open Exclusion Classical
open Descent

def plane (K F c : Z) :=
  (prod (prod K K) (prod K K)).sep fun z =>
    pair (clip (ev F (left (left z))) (right (left z)))
      (clip (ev F (left (right z))) (right (right z))) ∈ bin (ev F (left (left z))) c

theorem plane_iff (i' : i ∈ K) (a : x ∈ K) (b : y ∈ K) :
    pair (pair i x) (pair i y) ∈ plane K F p ↔
      pair (clip (ev F i) x) (clip (ev F i) y) ∈ bin (ev F i) p := by
  rw [plane,mem_sep,and_iff_right (pair_mem_prod.mpr
    ⟨pair_mem_prod.mpr ⟨i',a⟩,pair_mem_prod.mpr ⟨i',b⟩⟩)]
  simp only [left_pair,right_pair]

namespace Copy
variable (h : Copy D T K x M F)
include h

theorem plane_old (e : p ∈ Cantor D) : plane K F p ∈ D := by
  have m := h.zf
  have k := m.product (dom h.m) (dom h.m)
  have l := left_fn m
  have r := right_fn m
  have e' := m.empty
  have f := h.f
  have a := (mem_powers.mp e).1
  apply Rel.sep m (m.product k k)
  unfold clip bin
  model

theorem eval (u : a ∈ Cantor D) (c : i ∈ K)
    (d : ev F i ∈ tuples D T ∧ left (ev F i) ∈ i) :
    clip (ev F i) (ev (word K F a) i) = pt (ev F i) a := by
  rw [h.word_ok u c d,clip,ite_eq_left ((mem_sep.mp d.1).2 _ u)]

theorem lines (u : Full D L x) (l : L ∈ D)
    (d : E ∈ powers D (prod L L)) (e : p ∈ Cantor D) (b : bin x p = E) :
    Matches D K L M (book D K F x) (unary D K L M F x)
      (fun i j => pair i j ∈ E) (fun z w => pair z w ∈ plane K F p) := by
  intro a i
  obtain ⟨r,v,q⟩ := u.2.1 _ i
  have m := h.zf
  have c := m.trans _ l i
  have y := (mem_powers.mp d).1
  let A := L.sep fun j => pair a j ∈ E
  have z : A ∈ powers D L := mem_powers.mpr ⟨Rel.sep m l (by model),sep_subset⟩
  obtain ⟨s,w,o⟩ := u.2.2.1 _ z
  have t : across x r s p := by
    intro j k
    have g : j ∈ L := u.1 ▸ k
    rw [o,q,b]
    exact mem_sep.trans (and_iff_right g)
  refine ⟨_,h.word_reg v,im_iff.mpr ⟨_,v,by rw [q]⟩,_,h.piece_mem w,
    (unary_iff (h.piece_mem w) z).mpr ⟨_,w,o,h.piece_ok s⟩,?_⟩
  refine (h.good.and h.m (h.across_ok v w e t)).mono h.m ?_
  rintro j hj ⟨f,g⟩ k hk
  have y := value (reg_typed (h.word_reg v)).2 hj
  change pair j k ∈ piece K F s ↔ pair (pair j (ev (word K F r) j)) (pair j k) ∈ plane K F p
  rw [plane_iff hj y hk,h.eval v hj f,piece,mem_sep,
    and_iff_right (pair_mem_prod.mpr ⟨hj,hk⟩),left_pair,right_pair]
  exact g _ (clip_mem h.theta.2.1 f.1 v k)

theorem columns (u : Full D L x) (l : L ∈ D)
    (d : E ∈ powers D (prod L L)) (e : p ∈ Cantor D) (b : bin x p = E) :
    Matches D K L M (book D K F x) (unary D K L M F x)
      (fun i j => pair j i ∈ E) (fun z w => pair w z ∈ plane K F p) := by
  intro a i
  obtain ⟨r,v,q⟩ := u.2.1 _ i
  have m := h.zf
  have c := m.trans _ l i
  have y := (mem_powers.mp d).1
  let A := L.sep fun j => pair j a ∈ E
  have z : A ∈ powers D L := mem_powers.mpr ⟨Rel.sep m l (by model),sep_subset⟩
  obtain ⟨s,w,o⟩ := u.2.2.1 _ z
  have t : down x r s p := by
    intro j k
    have g : j ∈ L := u.1 ▸ k
    rw [o,q,b]
    exact mem_sep.trans (and_iff_right g)
  refine ⟨_,h.word_reg v,im_iff.mpr ⟨_,v,by rw [q]⟩,_,h.piece_mem w,
    (unary_iff (h.piece_mem w) z).mpr ⟨_,w,o,h.piece_ok s⟩,?_⟩
  refine (h.good.and h.m (h.down_ok v w e t)).mono h.m ?_
  rintro j hj ⟨f,g⟩ k hk
  have y := value (reg_typed (h.word_reg v)).2 hj
  change pair j k ∈ piece K F s ↔ pair (pair j k) (pair j (ev (word K F r) j)) ∈ plane K F p
  rw [plane_iff hj hk y,h.eval v hj f,piece,mem_sep,
    and_iff_right (pair_mem_prod.mpr ⟨hj,hk⟩),left_pair,right_pair]
  exact g _ (clip_mem h.theta.2.1 f.1 v k)

theorem binary (u : Full D L x) (l : L ∈ D) :
    TwoSided D K L M (book D K F x) (unary D K L M F x) := by
  intro E d
  obtain ⟨p,e,b⟩ := u.2.2.2 E d
  exact ⟨_,h.plane_old e,h.lines u l d e b,h.columns u l d e b⟩

end Copy

end
end VerificationMaster.Sample
