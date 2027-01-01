import Literature.Internal
namespace UniversalDet.Literature
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
variable {D K A B C I J L U V F G H X Y R P Q x y z a b i j s t : Z}
set_option maxHeartbeats 1100000
open Classical
variable {W M N : Z}
namespace Propagation
variable {S T E H' U' V' L' : Z}


open Search.Code.Foundation


/-- Every subset of the ordinal segment has a representative in the
ordinary ultrapower on the smaller ordinal. -/
def Includes (D K L N B : Z) :=
  ∀ A ∈ powers D L, ∃ G ∈ D, IsFunc K (powers D K) G ∧
    ∀ H ∈ names D K, ev B H ∈ L → (ev B H ∈ A ↔ AE N fun i => ev H i ∈ ev G i)

theorem OrdinalPower.closed (h : OrdinalPower D K N J B)
    (p : Includes D K L N B) : OrdinalPower.Closed D L N B := by
  have m := h.zf
  have k := dom h.base
  intro A a
  obtain ⟨G,g,_,r⟩ := p _ a
  have l : Fn D left := by unfold left; model
  have t : Fn D right := by unfold right; model
  refine ⟨(prod K K).sep fun z => right z ∈ ev G (left z),
    Rel.sep m (m.product k k) (by model),?_⟩
  intro x hx H _ q
  have z := r _ (pair_mem_prod.mp (h.fn.1 q)).1
  rw [ev_eq (isFunc_iff.mp h.fn).2.1 q] at z
  refine (z hx).trans (AE.congr h.base ?_)
  intro i hi
  have y := value (h.typed q).2 hi
  simp only [node,mem_sep,pair_mem_prod,hi,y,true_and,left_pair,right_pair]

/-- Descent through a single ordinal ultrapower. The closure assumption is
only for sets of ordinals. The two internality hypotheses are separate
and contain no comparison data. -/
theorem propagate (h : OrdinalPower D K N J B)
    (k : Initial D K) (l : Initial D L) (a : L ∈ J) (p : Includes D K L N B)
    (ua : TA.Square.UAAt D K) (u : IsMeasure D L U) (v : IsMeasure D L V)
    (i : Internal D K N B U) (j : Internal D K N B V) :
    ProductTest D L L U V := by
  obtain ⟨T,_,e⟩ := h.onto _ a
  have w := h.make_window (h.ord.subset_of_mem k.1)
    ((h.ordinal.mem a).subset_of_mem l.1) e (h.binary k l a (h.closed p))
  exact compare w ua u v (h.presented e u w i) (h.presented e v w j)

/-- The joint strength objective at a fixed upper ordinal. The quantifier
over presentations of the ordinal power is nonvacuous by collapse. -/
def Strength (D K L : Z) :=
  ∀ U V, IsMeasure D L U → IsMeasure D L V →
    ∃ N, IsMeasure D K N ∧ ∀ J B, OrdinalPower D K N J B →
      L ∈ J ∧ Includes D K L N B ∧ Internal D K N B U ∧ Internal D K N B V

theorem above (w : ModelsZFC W) (lr : IsLR W D) (ad : AD D) (t : Theta D I)
    (b : K ∈ I) (k : Initial D K) (ua : TA.Square.UAAt D K)
    (a : L ∈ I) (l : Initial D L) (strong : Strength D K L) :
    TA.Square.UAAt D L := by
  have m := lr.1.1
  apply (ua_at_iff m (m.trans _ t.1 a)).mpr
  intro U V u v
  obtain ⟨N,n,q⟩ := strong U V u v
  obtain ⟨J,B,h⟩ := collapse w lr ad t b n
  obtain ⟨e,p,i,j⟩ := q J B h
  exact square_of_test m u v (propagate h k l e p ua u v i j)

end Propagation

end
end UniversalDet.Literature
