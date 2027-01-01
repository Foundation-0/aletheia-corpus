import Literature.Fibers
namespace UniversalDet.Literature
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
variable {D K A B C I J L U V F G H X Y R P Q x y z a b i j s t : Z}
set_option maxHeartbeats 1100000
open Classical
variable {W M N : Z}
namespace Propagation
variable {S T E H' U' V' L' : Z}



def Tracks (D L N B U U' : Z) :=
  ∀ A ∈ powers D L, ∀ C ∈ U', CodesSet D L N B A C → A ∈ U

def raw (D K L N B Q a : Z) :=
  (powers D L).sep fun A => ∃ f ∈ D, pair f a ∈ B ∧ A ∈ descend D L N B (piece D K N Q f)

def kernel (D K L N B Q U a : Z) :=
  if raw D K L N B Q a ∈ measures D L then raw D K L N B Q a else U

namespace Window
variable (h : Window D K L N B S)
include h

theorem raw_fn (q : Q ∈ D) : Fn D (raw D K L N B Q) := by
  have m := h.zf
  have p := m.power _ h.domain
  have b := h.book
  have u := h.down_fn
  have v := h.piece_fn q
  unfold raw
  generalize descend D L N B = d at u ⊢
  generalize piece D K N Q = e at v ⊢
  model

theorem family (q : Q ∈ D) (u : IsMeasure D L U) :
    Family D L L (graphOn L (kernel D K L N B Q U)) := by
  have m := h.zf
  have r := h.raw_fn q
  have t := measures_internal m h.domain
  have d := u.internal
  refine family_graph m h.domain (by unfold kernel; model) ?_
  intro a ha
  unfold kernel
  split
  · exact measures_iff.mp ‹_›
  exact u

theorem at_good (q : Family D (prod K K) (prod K K) Q) (ha : a ∈ L) (hf : F ∈ D)
    (e : pair F a ∈ B) (good : AE N fun i => GoodAt S Q (node F i)) :
    ev (graphOn L (kernel D K L N B Q U)) a = descend D L N B (piece D K N Q F) := by
  have z : raw D K L N B Q a = descend D L N B (piece D K N Q F) := by
    ext A
    rw [raw,mem_sep]
    constructor
    · rintro ⟨_,g,hg,p,t⟩
      rwa [h.piece_eq (Q := Q) ha hf e hg p]
    exact fun t => ⟨(mem_sep.mp t).1,F,hf,e,t⟩
  have r := h.down_measure (h.piece_measure q ha hf e) (h.piece_refines q ha hf e good)
  rw [ev_graph ha,kernel,z,ite_eq_left (measures_iff.mpr r)]

theorem track_events (u : IsMeasure D L U) (u' : IsMeasure D (prod K K) U')
    (l : Tracks D L N B U U') {p : Z → Prop} (hp : Pred D p) :
    AE U (fun a => ∃ f ∈ D, pair f a ∈ B ∧ AE N fun i => p (node f i)) ↔ AE U' p := by
  have m := h.zf
  constructor
  · intro t
    by_contra z
    have y := (AE.other z m u' hp).closed m u' (Rel.neg hp)
    obtain ⟨a,b⟩ := h.extent_spec (u'.parts y).1
    obtain ⟨x,w,⟨f,o,e,q⟩,c⟩ := (t.and u (AE.of_mem (l _ a _ y b))).get u
    obtain ⟨_,_,j,k⟩ := (q.and h.base ((b _ w _ o e).mp c)).get h.base
    exact (mem_sep.mp k).2 j
  intro t
  have y := t.closed m u' hp
  obtain ⟨a,b⟩ := h.extent_spec (u'.parts y).1
  refine (AE.of_mem (l _ a _ y b)).mono u ?_
  intro i hi e
  obtain ⟨f,t,r⟩ := h.onto i hi
  exact ⟨_,t,r,((b _ hi _ t r).mp e).mono h.base fun _ _ z => (mem_sep.mp z).2⟩

end Window

end Propagation

end
end UniversalDet.Literature
