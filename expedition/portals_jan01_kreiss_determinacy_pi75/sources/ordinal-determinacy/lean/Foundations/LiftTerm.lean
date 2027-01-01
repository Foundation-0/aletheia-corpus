import Foundations.LiftCollapse

/-! Function terms over a small domain I. A term belongs to its source
model and can take values anywhere in that model. -/
namespace UniversalDet.Foundations.Lift
noncomputable section
open ZFSet Search.Code Search.Code.Small Iteration Order Preserve Tower Stretch Companion
variable {M Q I J K L U V W D X Y A B C F G R S T E H N O P a b c x y z p q t s r w u v : Z}
variable {α β κ δ η ζ : Ord} {ι : Type}
variable {j k : Z → Z}

structure Term (Q I : Z) where
  graph : Z
  member : graph ∈ Q
  fn : IsFunc I Q graph

namespace Term
variable (f : Term Q I)

def get (i : Z) : Z := by
  classical
  exact if h : i ∈ I then (f.fn.2 i h).choose else ∅

theorem atPoint (i : a ∈ I) : pair a (f.get a) ∈ f.graph := by
  classical
  simp only [get,dite_eq_left i]
  exact (f.fn.2 _ i).choose_spec.1

theorem entry (i : a ∈ I) : pair a b ∈ f.graph ↔ f.get a = b :=
  ⟨fun k => isFunc_unique f.fn (f.atPoint i) k,fun k => k ▸ f.atPoint i⟩

theorem maps (i : a ∈ I) : f.get a ∈ Q := (pair_mem_prod.mp (f.fn.1 (f.atPoint i))).2

theorem in_book : f.graph ∈ book Q I Q := book_iff.mpr ⟨f.member,f.fn⟩

def from_book (e : F ∈ book Q I Q) : Term Q I :=
  ⟨F,(book_iff.mp e).1,(book_iff.mp e).2⟩

theorem graphs {g : Term Q I} (p : f.graph = g.graph) : f = g := by
  cases f; cases g; simp_all

def ofFn (m : ModelsZF Q) {B : Z} (b : B ∈ Q)
    (r : F ∈ Q) (k : IsFunc I B F) : Term Q I where
  graph := F
  member := r
  fn := by
    refine ⟨?_,k.2⟩
    intro z i
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_prod.mp (k.1 i)
    exact pair_mem_prod.mpr ⟨hx,m.trans _ b hy⟩

def const (m : ModelsZF Q) (i : I ∈ Q) (h : x ∈ Q) : Term Q I where
  graph := prod I ({x} : Z)
  member := m.product i (by simpa using m.pair x h x h)
  fn := by
    constructor
    · intro z j
      obtain ⟨_,a,y,b,rfl⟩ := mem_prod.mp j
      obtain rfl := mem_singleton.mp b
      exact pair_mem_prod.mpr ⟨a,h⟩
    intro y j
    exact ⟨x,pair_mem_prod.mpr ⟨j,mem_singleton.mpr rfl⟩,
      fun _ k => mem_singleton.mp (pair_mem_prod.mp k).2⟩

theorem const_value (m : ModelsZF Q) (i : I ∈ Q) (h : x ∈ Q) (k : a ∈ I) :
    (const m i h).get a = x :=
  ((const m i h).entry k).mp (pair_mem_prod.mpr ⟨k,mem_singleton.mpr rfl⟩)

end Term

end
end UniversalDet.Foundations.Lift
