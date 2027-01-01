import Sample.Point

namespace VerificationMaster.Sample
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Literature.Propagation
variable {W D K L I J N U V T F G H A B C X Y S Q P R E M Z' i j a b x y z r s t p q u v w : Z}
set_option maxHeartbeats 1700000
open Exclusion Classical
open Descent

def clip (x j : Z) := if j ∈ left x then j else ∅

theorem clip_mem (o : T.IsOrdinal) (e : x ∈ tuples D T) (a : r ∈ Cantor D) (j : Z) :
    clip x j ∈ left x := by
  unfold clip
  split
  · assumption
  by_contra q
  have b := (isOrdinal_empty.notMem_iff_subset (o.mem (size_mem e))).mp q
  exact notMem_empty _ (b ((mem_sep.mp e).2 _ a))

def reports (K M F r B : Z) :=
  AE M fun i => ∀ j ∈ K, pair i j ∈ B ↔ clip (ev F i) j ∈ un (ev F i) r

def unary (D K L M F x : Z) :=
  (prod (powers D (prod K K)) (powers D L)).sep fun z =>
    ∃ r ∈ Cantor D, un x r = right z ∧ reports K M F r (left z)

theorem unary_iff (b : B ∈ powers D (prod K K)) (a : A ∈ powers D L) :
    pair B A ∈ unary D K L M F x ↔ ∃ r ∈ Cantor D, un x r = A ∧ reports K M F r B := by
  rw [unary,mem_sep,and_iff_right (pair_mem_prod.mpr ⟨b,a⟩),left_pair,right_pair]

def piece (K F a : Z) := (prod K K).sep fun z => clip (ev F (left z)) (right z) ∈ un (ev F (left z)) a

namespace Copy
variable (h : Copy D T K x M F)
include h

theorem unary_old (l : L ∈ D) (b : x ∈ D) : unary D K L M F x ∈ D := by
  have m := h.zf
  have k := dom h.m
  have r := cantor_mem m
  have l' := left_fn m
  have r' := right_fn m
  have e := m.empty
  have w := h.m.internal
  have f := h.f
  apply Rel.sep m (m.product (m.power _ (m.product k k)) (m.power _ l))
  unfold reports clip un
  model

theorem piece_mem (u : a ∈ Cantor D) :
    piece K F a ∈ powers D (prod K K) := by
  have m := h.zf
  have k := dom h.m
  have g := (mem_powers.mp u).1
  have l := left_fn m
  have r := right_fn m
  have e := m.empty
  have f := h.f
  refine mem_powers.mpr ⟨Rel.sep m (m.product k k) ?_,sep_subset⟩
  unfold clip un
  model

theorem piece_ok (a : Z) : reports K M F a (piece K F a) :=
  AE.of_all h.m fun i hi j hj => by
    rw [piece,mem_sep,and_iff_right (pair_mem_prod.mpr ⟨hi,hj⟩),left_pair,right_pair]

theorem change (l : L ∈ D) (u : Full D L x) (a : A ∈ powers D L) (y : B ∈ powers D (prod K K))
    (d : pair B A ∈ unary D K L M F x) :
    pair (prod K K \ B) (L \ A) ∈ unary D K L M F x := by
  have m := h.zf
  have k := dom h.m
  obtain ⟨r,b,e,q⟩ := (unary_iff y a).mp d
  have v : L \ A ∈ powers D L := mem_powers.mpr ⟨m.difference
    l (mem_powers.mp a).1,fun _ i => (mem_sdiff.mp i).1⟩
  obtain ⟨s,p,w⟩ := u.2.2.1 _ v
  have z : neg x r s := by
    intro j i
    rw [w,e,mem_sdiff,and_iff_right (show j ∈ L from u.1 ▸ i)]
  have t : prod K K \ B ∈ powers D (prod K K) := mem_powers.mpr
    ⟨m.difference (m.product k k) (mem_powers.mp y).1,fun _ i => (mem_sdiff.mp i).1⟩
  refine (unary_iff t v).mpr ⟨_,p,w,?_⟩
  refine ((h.good.and h.m q).and h.m (h.opposite b p z)).mono h.m ?_
  rintro i hi ⟨⟨g,r⟩,v⟩ j hj
  rw [mem_sdiff,and_iff_right (pair_mem_prod.mpr ⟨hi,hj⟩),r _ hj,
    v _ (clip_mem h.theta.2.1 g.1 b j)]

end Copy

end
end VerificationMaster.Sample
