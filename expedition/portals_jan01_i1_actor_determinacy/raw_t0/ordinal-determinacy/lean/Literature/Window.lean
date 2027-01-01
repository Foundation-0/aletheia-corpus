import Literature.Diamond
namespace UniversalDet.Literature
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
variable {D K A B C I J L U V F G H X Y R P Q x y z a b i j s t : Z}
set_option maxHeartbeats 1100000
open Classical
variable {W M N : Z}
namespace Propagation
variable {S T E H' U' V' L' : Z}


def node (f i : Z) := pair i (ev f i)

def CodesSet (D L N B A C : Z) :=
  ∀ a ∈ L, ∀ f ∈ D, pair f a ∈ B → (a ∈ A ↔ AE N fun i => node f i ∈ C)

def CodesPair (D L N B E R : Z) :=
  ∀ a ∈ L, ∀ f ∈ D, pair f a ∈ B → ∀ b ∈ L, ∀ g ∈ D, pair g b ∈ B →
    (pair a b ∈ E ↔ AE N fun i => pair (node f i) (node g i) ∈ R)

/-- Concrete presentation of an initial segment in an ordinal ultrapower.
B is the internal graph assigning ordinals to representatives. S gives
the fibrewise domain. Binary subsets have representatives, with no
function choosing representatives. -/
structure Window (D K L N B S : Z) : Prop where
  zf : ModelsZF D
  base : IsMeasure D K N
  ord : K.IsOrdinal
  domain : L ∈ D
  book : B ∈ D
  cut : S ∈ D
  onto : ∀ a ∈ L, ∃ f ∈ D, pair f a ∈ B
  eqv : ∀ a ∈ L, ∀ f ∈ D, pair f a ∈ B → ∀ g ∈ D, pair g a ∈ B →
    AE N fun i => ev f i = ev g i
  typed : ∀ a ∈ L, ∀ f ∈ D, pair f a ∈ B → IsFunc K K f
  full : ∀ f ∈ D, IsFunc K K f → (AE N fun i => node f i ∈ S) → ∃ a ∈ L, pair f a ∈ B
  omega : omegaZ ⊆ L
  numerals : ∀ n ∈ omegaZ, pair (graphOn K fun _ => n) n ∈ B
  lift : ∀ E ∈ powers D (prod L L), ∃ R ∈ D, CodesPair D L N B E R

def extent (D L N B C : Z) :=
  L.sep fun a => ∃ f ∈ D, pair f a ∈ B ∧ AE N fun i => node f i ∈ C

def Refines (D L N B T : Z) :=
  ∀ C ∈ T, ∃ a ∈ L, ∃ f ∈ D, pair f a ∈ B ∧ AE N fun i => node f i ∈ C

def descend (D L N B T : Z) :=
  (powers D L).sep fun A => ∃ C ∈ T, CodesSet D L N B A C

namespace Window
variable (h : Window D K L N B S)
include h

theorem extent_spec (hc : C ∈ D) :
    extent D L N B C ∈ powers D L ∧ CodesSet D L N B (extent D L N B C) C := by
  have m := h.zf
  have b := h.book
  have n := h.base.internal
  refine ⟨mem_powers.mpr ⟨Rel.sep m h.domain ?_,sep_subset⟩,?_⟩
  · unfold node
    model
  intro a ha f hf e
  refine ⟨?_,fun k => mem_sep.mpr ⟨ha,_,hf,e,k⟩⟩
  intro t
  obtain ⟨_,g,hg,l,w⟩ := mem_sep.mp t
  exact ((h.eqv a ha g hg l f hf e).and h.base w).mono h.base fun i _ r => by
    unfold node at *
    rw [← r.1]
    exact r.2

theorem down_fn : Fn D (descend D L N B) := by
  have m := h.zf
  have b := h.book
  have n := h.base.internal
  have a := h.domain
  have p := m.power _ a
  unfold descend CodesSet node
  model

theorem down_iff (t : IsMeasure D (prod K K) T) (r : Refines D L N B T)
    (a : A ∈ powers D L) (hc : C ∈ powers D (prod K K)) (l : CodesSet D L N B A C) :
    A ∈ descend D L N B T ↔ C ∈ T := by
  refine ⟨?_,fun k => mem_sep.mpr ⟨a,_,k,l⟩⟩
  intro x
  obtain ⟨_,Y,y,p⟩ := mem_sep.mp x
  by_contra bad
  have u := (t.decides _ hc).resolve_left bad
  obtain ⟨x,hx,f,hf,w,e⟩ := r _ (t.inter _ y _ u)
  have q := (l x hx f hf w).mp ((p x hx f hf w).mpr (e.mono h.base fun _ _ k => (mem_inter.mp k).1))
  obtain ⟨_,_,d,e⟩ := (e.and h.base q).get h.base
  exact (mem_sdiff.mp (mem_inter.mp d).2).2 e

end Window

end Propagation

end
end UniversalDet.Literature
