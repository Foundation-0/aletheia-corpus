import Continuum.Trace
namespace CanonicalContinuum.Matrix
open ZFSet UniversalDet UniversalDet.Iteration UniversalDet.Search.Code
noncomputable section
variable {M A L U V B C X Y Z' D E F H J i j k x y z : Z}
variable {K R S t u W : Z}


/-- K comprises all cells through the retained front, including the front.
An assignment is a ground matrix, of which only the U ∩ K part is used. -/
def slice (B U K t : Z) := B.sep fun x => Agree (U ∩ K) x t

def Lower (L K : Z) := ∀ {i j}, i ∈ K → relates L j i → j ∈ K

theorem merge (m : ModelsZF M) (hx : x ∈ space M A) (hy : y ∈ space M A) (k : K ∈ M) :
    ∃ z ∈ space M A, (∀ i ∈ K, i ∈ z ↔ i ∈ x) ∧ (∀ i, i ∉ K → (i ∈ z ↔ i ∈ y)) := by
  have a := in_space.mp hx
  have b := in_space.mp hy
  refine ⟨(x ∩ K) ∪ (y \ K),in_space.mpr ⟨?_,m.un (m.intersection a.2 k) (m.difference b.2 k)⟩,?_,?_⟩
  · intro i h
    rcases mem_union.mp h with c|c
    · exact a.1 (mem_inter.mp c).1
    exact b.1 (mem_sdiff.mp c).1
  · intro i h
    simp only [mem_union,mem_inter,mem_sdiff,h,and_true,not_true_eq_false,and_false,or_false]
  intro i h
  simp only [mem_union,mem_inter,mem_sdiff,h,and_false,not_false_eq_true,and_true,false_or]

namespace Split
variable (b : Split M A L U B)
include b

theorem slice_mem (k : K ∈ M) (a : t ∈ space M A) : slice B U K t ∈ M := by
  have m := b.frame.model
  have e : Expressible (fun _ (v : Option (Fin 2) → Z) =>
      Agree (v (some 0)) (v none) (v (some 1))) := by
    unfold Agree
    firstOrder
  exact e.sep m b.body ![U ∩ K,t]
    (by intro i; fin_cases i; exact m.intersection b.free k; exact (in_space.mp a).2)

theorem sliced (k : K ∈ M) (a : t ∈ space M A) :
    Split M A L (U \ K) (slice B U K t) := by
  have m := b.frame.model
  refine ⟨b.frame,m.difference b.free k,fun _ h => b.cells (mem_sdiff.mp h).1,
    b.slice_mem k a,fun _ h => b.matrices (sep_subset h),?_,?_⟩
  · intro x hx
    obtain ⟨z,hz,f,g⟩ := merge m a hx k
    obtain ⟨y,hy,w⟩ := b.total z hz
    refine ⟨y,mem_sep.mpr ⟨hy,?_⟩,?_⟩
    · intro i j
      obtain ⟨u,v⟩ := mem_inter.mp j
      exact (w i u).symm.trans (f i v)
    intro i j
    obtain ⟨u,v⟩ := mem_sdiff.mp j
    exact (g i v).symm.trans (w i u)
  intro i hi no x hx y hy e
  have same (j) (p : j ∈ U) (q : j ∈ K) : j ∈ x ↔ j ∈ y :=
    ((mem_sep.mp hx).2 j (mem_inter.mpr ⟨p,q⟩)).trans
      ((mem_sep.mp hy).2 j (mem_inter.mpr ⟨p,q⟩)).symm
  by_cases u : i ∈ U
  · exact same i u (Classical.byContradiction fun v => no (mem_sdiff.mpr ⟨u,v⟩))
  refine b.det i hi u _ (sep_subset hx) _ (sep_subset hy) ?_
  intro j hj l
  by_cases p : j ∈ K
  · exact same _ hj p
  exact e _ (mem_sdiff.mpr ⟨hj,p⟩) l

theorem early (lo : Lower L K)
    (h : ∀ j ∈ K, j ∈ A → j ∉ U → (j ∈ x ↔ bit L U B j x))
    (hy : y ∈ B) (hi : i ∈ K) (ti : i ∈ A)
    (a : Past L (U ∩ K) i x y) (q : i ∈ U → (i ∈ x ↔ i ∈ y)) : Earlier A L i x y ∧ (i ∈ x ↔ i ∈ y) := by
  have p : Past L U i x y := fun _ k l => a _ (mem_inter.mpr ⟨k,lo hi l⟩) l
  constructor
  · intro j hj l
    by_cases u : j ∈ U
    · exact p _ u l
    exact (h _ (lo hi l) hj u).trans (b.agrees hj u hy
      (fun _ z w => p _ z (b.frame.trans w l)))
  by_cases u : i ∈ U
  · exact q u
  exact (h _ hi ti u).trans (b.agrees ti u hy p)

end Split

end
end CanonicalContinuum.Matrix
