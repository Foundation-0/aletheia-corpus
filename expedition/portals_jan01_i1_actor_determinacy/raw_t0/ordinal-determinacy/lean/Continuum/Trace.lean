import Continuum.Policy
namespace CanonicalContinuum.Matrix
open ZFSet UniversalDet UniversalDet.Iteration UniversalDet.Search.Code
noncomputable section
variable {M A L U V B C X Y Z' D E F H J i j k x y z : Z}


/-- Local descriptions at one cell. A past containing all earlier outputs
can be tested against the original condition without any choice of parameters. -/
def Traces (A L B i x : Z) :=
  ∃ y ∈ B, Earlier A L i x y ∧ (i ∈ x ↔ i ∈ y)

def Ready (A L U B i x : Z) :=
  ∀ j ∈ A, relates L j i → j ∉ U → (j ∈ x ↔ bit L U B j x)

theorem Traces.weaken (h : Traces A L B i x) (s : B ⊆ C) : Traces A L C i x := by
  obtain ⟨y,i,h⟩ := h
  exact ⟨y,s i,h⟩

namespace Split
variable (b : Split M A L U B)
include b

theorem agrees (hi : i ∈ A) (k : i ∉ U) (hy : y ∈ B) (a : Past L U i x y) :
    bit L U B i x ↔ i ∈ y := by
  refine ⟨?_,fun h => ⟨_,hy,a,h⟩⟩
  rintro ⟨z,hz,e,p⟩
  exact (b.det i hi k _ hy _ hz (fun _ j l => (a _ j l).symm.trans (e _ j l))).mpr p

theorem of_trace (hi : i ∈ A) (k : i ∉ U) (h : Traces A L B i x) :
    i ∈ x ↔ bit L U B i x := by
  obtain ⟨y,hy,e,v⟩ := h
  exact v.trans (b.agrees hi k hy (fun _ j l => e _ (b.cells j) l)).symm

theorem realize (hx : x ∈ space M A) (hi : i ∈ A)
    (r : Ready A L U B i x)
    (v : i ∉ U → (i ∈ x ↔ bit L U B i x)) : Traces A L B i x := by
  obtain ⟨y,hy,t⟩ := b.total _ hx
  refine ⟨y,hy,?_,?_⟩
  · intro j hj l
    by_cases u : j ∈ U
    · exact t _ u
    exact (r _ hj l u).trans (b.agrees hj u hy (fun _ a _ => t _ a))
  by_cases u : i ∈ U
  · exact t _ u
  exact (v u).trans (b.agrees hi u hy (fun _ a _ => t _ a))

theorem by_trace (hx : x ∈ space M A) (h : ∀ i ∈ A, Traces A L B i x) : x ∈ B :=
  (b.valid hx).mpr fun i hi k => b.of_trace hi k (h i hi)

theorem compare (c : Split M A L V C) (inc : C ⊆ B)
    (hi : i ∈ A) (u : i ∉ U) (hx : x ∈ space M A) (r : Ready A L V C i x) :
    bit L V C i x ↔ bit L U B i x := by
  obtain ⟨y,hy,t⟩ := c.total _ hx
  have a : Past L U i x y := by
    intro j hj l
    by_cases v : j ∈ V
    · exact t _ v
    exact (r _ (b.cells hj) l v).trans (c.agrees (b.cells hj) v hy (fun _ w _ => t _ w))
  exact (c.agrees hi (fun e => u (b.free_mono c inc e)) hy
    (fun _ w _ => t _ w)).trans (b.agrees hi u (inc hy) a).symm

end Split

end
end CanonicalContinuum.Matrix
