import Continuum.Recursion
namespace CanonicalContinuum.Matrix
open ZFSet UniversalDet UniversalDet.Iteration UniversalDet.Search.Code
noncomputable section
variable {M A L U V B C X Y Z' D E F H J i j k x y z : Z}

/-- Free assignments are arbitrary ground matrices. Dependent bits are
functions of the strictly earlier free cells in their downward cone. -/
def Agree (U x y : Z) := ∀ i ∈ U, (i ∈ x ↔ i ∈ y)
def Past (L U i x y : Z) := ∀ j ∈ U, relates L j i → (j ∈ x ↔ j ∈ y)

structure Split (M A L U B : Z) : Prop where
  frame : Frame M A L
  free : U ∈ M
  cells : U ⊆ A
  body : B ∈ M
  matrices : B ⊆ space M A
  total : ∀ x ∈ space M A, ∃ y ∈ B, Agree U x y
  det : ∀ i ∈ A, i ∉ U → ∀ x ∈ B, ∀ y ∈ B, Past L U i x y → (i ∈ x ↔ i ∈ y)

def rules (M A U D : Z) := (space M A).sep fun x => ∀ i ∈ A, i ∉ U → Correct D x i

def fill (M A U D z : Z) :=
  (prod A (space M A)).sep fun p => ∃ i ∈ A, ∃ x ∈ space M A, p = pair i x ∧
    ((i ∈ U ∧ i ∈ z) ∨ (i ∉ U ∧ pair i x ∈ D))

theorem fill_iff (hi : i ∈ A) (hx : x ∈ space M A) :
    pair i x ∈ fill M A U D z ↔ ((i ∈ U ∧ i ∈ z) ∨ (i ∉ U ∧ pair i x ∈ D)) := by
  rw [fill,mem_sep]
  constructor
  · rintro ⟨_,j,_,y,_,a,b⟩
    obtain ⟨rfl,rfl⟩ := pair_inj.mp a
    exact b
  exact fun h => ⟨pair_mem_prod.mpr ⟨hi,hx⟩,i,hi,x,hx,rfl,h⟩

namespace Frame
variable (f : Frame M A L)
include f

theorem fill_mem (u : U ∈ M) (h : D ∈ M) (t : z ∈ M) : fill M A U D z ∈ M := by
  have c : Expressible (fun _ (v : Option (Fin 5) → Z) =>
      ∃ i ∈ v (some 0), ∃ x ∈ v (some 1), v none = pair i x ∧
        ((i ∈ v (some 2) ∧ i ∈ v (some 3)) ∨ (i ∉ v (some 2) ∧ pair i x ∈ v (some 4)))) := by
    firstOrder
  exact c.sep f.model (f.model.product f.cells f.matrices) ![A,space M A,U,z,D]
    (by intro n; fin_cases n; exact f.cells; exact f.matrices; exact u; exact t; exact h)

theorem rules_mem (u : U ∈ M) (h : D ∈ M) : rules M A U D ∈ M := by
  have c : Expressible (fun _ (v : Option (Fin 3) → Z) =>
      ∀ i ∈ v (some 0), i ∉ v (some 1) → Correct (v (some 2)) (v none) i) := by
    unfold Correct
    firstOrder
  exact c.sep f.model f.matrices ![A,U,D] (by intro n; fin_cases n; exact f.cells; exact u; exact h)

theorem build (u : U ∈ M) (s : U ⊆ A) (h : D ∈ M) (d : Local M A L D) :
    Split M A L U (rules M A U D) := by
  refine ⟨f,u,s,f.rules_mem u h,sep_subset,?_,?_⟩
  · intro z hz
    have l : Local M A L (fill M A U D z) := by
      intro i hi x hx y hy eq
      rw [fill_iff hi hx,fill_iff hi hy,d i hi x hx y hy eq]
    obtain ⟨y,⟨hy,w⟩,_⟩ := f.solve (f.fill_mem u h (in_space.mp hz).2) l
    refine ⟨y,mem_sep.mpr ⟨hy,?_⟩,?_⟩
    · intro i hi v
      have t := w i hi
      unfold Correct at *
      rw [fill_iff hi hy,or_iff_right (fun k => v k.1),and_iff_right v] at t
      exact t
    intro i hi
    have t := w i (s hi)
    unfold Correct at t
    rw [fill_iff (s hi) hy,or_iff_left (fun k => k.1 hi),and_iff_right hi] at t
    exact t.symm
  · intro i hi v x hx y hy a
    obtain ⟨mx,kx⟩ := mem_sep.mp hx
    obtain ⟨my,ky⟩ := mem_sep.mp hy
    induction i using f.wf.induction with
    | h i ih =>
      refine (kx i hi v).trans ((d _ hi _ mx _ my ?_).trans (ky i hi v).symm)
      intro j hj l
      by_cases k : j ∈ U
      · exact a _ k l
      exact ih j l hj k (fun _ t w => a _ t (f.trans w l))

end Frame

namespace Split
variable (b : Split M A L U B)
include b

theorem unique (hx : x ∈ B) (hy : y ∈ B) (a : Agree U x y) : x = y := by
  ext i
  by_cases k : i ∈ A
  · by_cases h : i ∈ U
    · exact a _ h
    exact b.det _ k h _ hx _ hy (fun _ j _ => a _ j)
  exact iff_of_false (fun h => k ((in_space.mp (b.matrices hx)).1 h))
    (fun h => k ((in_space.mp (b.matrices hy)).1 h))

theorem free_mono (c : Split M A L V C) (inc : C ⊆ B) : V ⊆ U := by
  intro i hi
  by_contra k
  have f := b.frame
  have ti := c.cells hi
  have m := f.model
  have z : (∅ : Z) ∈ space M A := in_space.mpr ⟨fun _ e => (notMem_empty _ e).elim,m.empty⟩
  have o : ({i} : Z) ∈ space M A := in_space.mpr
    ⟨fun _ h => (mem_singleton.mp h).symm ▸ ti,m.sing (m.trans _ f.cells ti)⟩
  obtain ⟨x,hx,ax⟩ := c.total _ z
  obtain ⟨y,hy,ay⟩ := c.total _ o
  have eq : Past L U i x y := by
    intro j hj l
    have p : Past L V j x y := by
      intro r hr v
      rw [← ax _ hr,← ay _ hr,mem_singleton]
      exact iff_of_false (notMem_empty _) (fun e => by subst r; exact f.irreflexive i (f.trans v l))
    by_cases jv : j ∈ V
    · rw [← ax _ jv,← ay _ jv,mem_singleton]
      exact iff_of_false (notMem_empty _) (fun e => f.irreflexive i (e ▸ l))
    exact c.det _ (b.cells hj) jv _ hx _ hy p
  exact notMem_empty _ ((ax _ hi).mpr ((b.det _ ti k _ (inc hx) _ (inc hy) eq).mpr
    ((ay _ hi).mp (mem_singleton.mpr rfl))))

/-- Agreement on a downward closed set of free inputs gives agreement there. -/
theorem restrict_eq (sub : J ⊆ A)
    (lo : ∀ {i j}, i ∈ J → relates L j i → j ∈ J)
    (hx : x ∈ B) (hy : y ∈ B) (a : Agree (J ∩ U) x y) : Agree J x y := by
  intro i hi
  by_cases k : i ∈ U
  · exact a _ (mem_inter.mpr ⟨hi,k⟩)
  exact b.det _ (sub hi) k _ hx _ hy
    (fun _ u l => a _ (mem_inter.mpr ⟨lo hi l,u⟩))

end Split

end
end CanonicalContinuum.Matrix
