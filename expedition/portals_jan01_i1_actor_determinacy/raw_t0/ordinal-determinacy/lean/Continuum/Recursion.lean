import Continuum.Projection

/-! Internal, well-founded systems of bit equations. A solution is a set of
positive bits. A functional on all ground histories is itself a ground set. -/
namespace CanonicalContinuum.Matrix
open ZFSet UniversalDet UniversalDet.Iteration UniversalDet.Search.Code
noncomputable section
variable {M A L U V B C X Y Z' D E F H J i j k x y z : Z}

def space (M A : Z) := A.powerset ∩ M

theorem in_space : x ∈ space M A ↔ x ⊆ A ∧ x ∈ M := by
  rw [space,mem_inter,mem_powerset]

structure Frame (M A L : Z) : Prop where
  model : ModelsZF M
  cells : A ∈ M
  order : L ∈ M
  domain : L ⊆ prod A A
  trans : ∀ {i j k}, relates L i j → relates L j k → relates L i k
  wf : WellFounded (relates L)

def Earlier (A L i x y : Z) :=
  ∀ j ∈ A, relates L j i → (j ∈ x ↔ j ∈ y)

def Local (M A L D : Z) :=
  ∀ i ∈ A, ∀ x ∈ space M A, ∀ y ∈ space M A, Earlier A L i x y →
    (pair i x ∈ D ↔ pair i y ∈ D)

def Correct (D x i : Z) := (i ∈ x ↔ pair i x ∈ D)
def Through (A L D x i : Z) :=
  Correct D x i ∧ ∀ j ∈ A, relates L j i → Correct D x j

namespace Frame
variable (f : Frame M A L)
include f

theorem matrices : space M A ∈ M := f.model.power _ f.cells

theorem irreflexive (i : Z) : ¬ relates L i i := by
  induction i using f.wf.induction with
  | h i ih => exact fun h => ih i h h

theorem through_unique (d : Local M A L D) (hx : x ∈ space M A) (hy : y ∈ space M A)
    (hi : i ∈ A) (a : Through A L D x i) (b : Through A L D y i) : i ∈ x ↔ i ∈ y := by
  induction i using f.wf.induction with
  | h i ih =>
    refine a.1.trans ((d i hi x hx y hy ?_).trans b.1.symm)
    intro j hj l
    exact ih j l hj ⟨a.2 j hj l,fun _ u v => a.2 _ u (f.trans v l)⟩
      ⟨b.2 j hj l,fun _ u v => b.2 _ u (f.trans v l)⟩

/-- Strict initial segments only. This construction is by Separation in M,
including at limit levels, without an external list of chosen witnesses. -/
theorem solve (h : D ∈ M) (d : Local M A L D) :
    ∃! x, x ∈ space M A ∧ ∀ i ∈ A, Correct D x i := by
  let y := A.sep fun i => ∃ x ∈ space M A, Through A L D x i ∧ i ∈ x
  have c : Expressible (fun _ (v : Option (Fin 4) → Z) =>
      ∃ x ∈ v (some 0), Through (v (some 1)) (v (some 2)) (v (some 3)) x (v none) ∧
        v none ∈ x) := by
    unfold Through Correct relates
    firstOrder
  have ym : y ∈ M := c.sep f.model f.cells ![space M A,A,L,D]
    (by intro n; fin_cases n; exact f.matrices; exact f.cells; exact f.order; exact h)
  have hy : y ∈ space M A := in_space.mpr ⟨sep_subset,ym⟩
  have all (i : Z) (hi : i ∈ A) : Correct D y i := by
    induction i using f.wf.induction with
    | h i ih =>
      constructor
      · intro p
        obtain ⟨_,x,hx,a,b⟩ := mem_sep.mp p
        apply (d i hi x hx y hy _).mp (a.1.mp b)
        intro j hj l
        exact f.through_unique d hx hy hj
          ⟨a.2 _ hj l,fun _ u v => a.2 _ u (f.trans v l)⟩
          ⟨ih _ l hj,fun _ u v => ih _ (f.trans v l) u⟩
      · intro p
        let z := insert i y
        have hz : z ∈ space M A := by
          refine in_space.mpr ⟨?_,f.model.adjoin (f.model.trans _ f.cells hi) ym⟩
          intro j hj
          rcases mem_insert_iff.mp hj with rfl|k
          · exact hi
          exact (in_space.mp hy).1 k
        have before : Earlier A L i y z := by
          intro j _ l
          change j ∈ y ↔ j ∈ insert i y
          rw [mem_insert_iff,or_iff_right (show j ≠ i from fun eq => f.irreflexive i (eq ▸ l))]
        have iz : i ∈ z := mem_insert _ _
        refine mem_sep.mpr ⟨hi,z,hz,⟨iff_of_true iz ((d _ hi _ hy _ hz before).mp p),?_⟩,iz⟩
        intro j hj l
        exact (before _ hj l).symm.trans ((ih j l hj).trans (d _ hj _ hy _ hz
          (fun _ u v => before _ u (f.trans v l))))
  refine ⟨y,⟨hy,all⟩,?_⟩
  rintro x ⟨hx,w⟩
  ext i
  by_cases a : i ∈ A
  · exact f.through_unique d hx hy a ⟨w i a,fun _ k _ => w _ k⟩
      ⟨all i a,fun _ k _ => all _ k⟩
  exact iff_of_false (fun j => a ((in_space.mp hx).1 j)) (fun j => a ((in_space.mp hy).1 j))

end Frame

end
end CanonicalContinuum.Matrix
