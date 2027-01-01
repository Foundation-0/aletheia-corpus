import Sample.Laws

namespace VerificationMaster.Sample
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Literature.Propagation
variable {W D K L I J N U V T F G H A B C X Y S Q P R E M Z' i j a b x y z r s t p q u v w : Z}
set_option maxHeartbeats 1700000
open Exclusion Classical
open Descent

def one (F a i : Z) :=
  if pt (ev F i) a ∈ i then pt (ev F i) a else ∅
def word (K F a : Z) := graphOn K (one F a)
def book (D K F x : Z) := im (Cantor D) (fun a => pair (word K F a) (pt x a))

namespace Copy
variable (h : Copy D T K x M F)
include h

theorem word_reg (v : a ∈ Cantor D) : word K F a ∈ reg D K := by
  have m := h.zf
  have k := dom h.m
  have l := left_fn m
  have r := right_fn m
  have y := h.f
  have b := (mem_powers.mp v).1
  have e := m.empty
  have old : Fn D (one F a) := by unfold one pt; model
  have o := h.theta.2.1.mem h.k
  have z : (∅ : Z) ∈ K := by
    obtain ⟨_,d⟩ := h.m.domain
    by_contra q
    exact notMem_empty _ (((isOrdinal_empty.notMem_iff_subset o).mp q) d)
  refine mem_sep.mpr ⟨name_iff.mpr ⟨graph_mem m k old,graph_fn ?_⟩,?_⟩
  · intro i d
    unfold one
    split
    · exact o.mem_trans (by assumption) d
    exact z
  intro i d
  rw [word,ev_graph d]
  unfold one
  split
  · exact .inl (by assumption)
  exact .inr rfl

theorem word_ok (v : a ∈ Cantor D) (c : i ∈ K)
    (d : ev F i ∈ tuples D T ∧ left (ev F i) ∈ i) :
    ev (word K F a) i = pt (ev F i) a := by
  have o := (h.theta.2.1.mem h.k).mem c
  rw [word,ev_graph c,one,ite_eq_left (o.mem_trans ((mem_sep.mp d.1).2 _ v) d.2)]

theorem book_old (a : x ∈ D) : book D K F x ∈ D := by
  have m := h.zf
  have k := dom h.m
  have l := left_fn m
  have r := right_fn m
  have y := h.f
  have e := m.empty
  apply im_mem m (cantor_mem m)
  unfold word one pt
  model

omit h in
theorem name (v : pair G i ∈ book D K F x) :
    ∃ a ∈ Cantor D, word K F a = G ∧ pt x a = i := by
  obtain ⟨a,b,e⟩ := im_iff.mp v
  exact ⟨_,b,pair_inj.mp e⟩

theorem points (a : x ∈ D) (l : L ∈ D) (u : Full D L x) :
    Points D K L M (book D K F x) ∧ Ordered D K L M (book D K F x) := by
  refine ⟨⟨h.book_old a,l,?_,?_⟩,?_⟩
  · intro i t
    obtain ⟨b,y,rfl⟩ := u.2.1 i t
    exact ⟨_,h.word_reg y,im_iff.mpr ⟨_,y,rfl⟩⟩
  · intro i _ f _ t g _ p
    obtain ⟨a,x,rfl,w⟩ := name t
    obtain ⟨b,y,rfl,z⟩ := name p
    exact (h.good.and h.m (h.agree x y (w.trans z.symm))).mono h.m fun _ i d => by
      rw [h.word_ok x i d.1,h.word_ok y i d.1]; exact d.2
  intro i _ j s f _ t g _ p
  obtain ⟨a,x,rfl,w⟩ := name t
  obtain ⟨b,y,rfl,z⟩ := name p
  exact (h.good.and h.m (h.order x y)).mono h.m fun _ i d => by
    rw [h.word_ok x i d.1,h.word_ok y i d.1]
    exact d.2.mpr (by rwa [w,z])

end Copy

end
end VerificationMaster.Sample
