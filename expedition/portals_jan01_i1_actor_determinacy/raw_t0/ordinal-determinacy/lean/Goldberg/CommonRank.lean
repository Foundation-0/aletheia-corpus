import Goldberg.Charts

namespace VerificationMaster.Goldberg
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Classical
variable {W D K L I J X Y A B C F G H R S T P Q U V Z' a b c d e x y z u v w i j k p q r s t : Z}
set_option maxHeartbeats 1100000

open SuslinSelect
variable {n l E O M N : Z}

def Compatible (p q : Z) :=
  ∀ x ∈ region p, x ∈ region q → ∀ y ∈ region p, y ∈ region q →
    (pair x y ∈ claims p ↔ pair x y ∈ claims q)

def terrain (J A : Z) := J.sep fun x => ∃ p ∈ A, x ∈ region p
def dataSet (J A : Z) := (prod J J).sep fun z => ∃ p ∈ A, z ∈ claims p
def readings (K A x : Z) := K.sep fun i =>
  ∃ p ∈ A, x ∈ region p ∧ ev (labelsOf p) x = i

structure Growing (D J K A : Z) : Prop where
  model : ModelsZF D
  ground : J ∈ D
  height : K ∈ D
  ord : K.IsOrdinal
  old : A ∈ D
  has : A.Nonempty
  forms : ∀ p ∈ A, Piece J K p
  moves : ∀ p ∈ A, ∀ q ∈ A, ∃ r ∈ A, Between p r ∧ region q ⊆ region r

theorem terrain_old (m : ModelsZF D) (j : J ∈ D) (a : A ∈ D) : terrain J A ∈ D := by
  apply Rel.sep m j
  unfold region left
  model

theorem dataSet_old (m : ModelsZF D) (j : J ∈ D) (a : A ∈ D) : dataSet J A ∈ D := by
  apply Rel.sep m (m.product j j)
  unfold claims left right
  model

theorem least_reading_fn (m : ModelsZF D) (k : K ∈ D) (a : A ∈ D) :
    Fn D fun x => firstIn (readings K A x) := by
  unfold firstIn readings region labelsOf left right
  model

namespace Growing
variable (gr : Growing D J K A)
include gr

theorem covers (h : p ∈ A) : region p ⊆ terrain J A :=
  fun _ u => mem_sep.mpr ⟨(gr.forms _ h).1 u,_,h,u⟩

theorem observed_at (c : ∀ p ∈ A, ∀ q ∈ A, Compatible p q) (h : p ∈ A)
    (u : x ∈ region p) (v : y ∈ region p) :
    pair x y ∈ dataSet J A ↔ pair x y ∈ claims p := by
  constructor
  · intro e
    obtain ⟨_,q,j,t⟩ := mem_sep.mp e
    obtain ⟨i,l⟩ := pair_mem_prod.mp ((gr.forms _ j).2.1 t)
    exact (c _ j _ h _ i u _ l v).mp t
  intro e
  exact mem_sep.mpr ⟨pair_mem_prod.mpr ⟨(gr.forms _ h).1 u,(gr.forms _ h).1 v⟩,_,h,e⟩

theorem read (u : x ∈ terrain J A) :
    firstIn (readings K A x) ∈ readings K A x ∧
    ∀ i ∈ readings K A x, firstIn (readings K A x) ⊆ i := by
  obtain ⟨_,p,h,b⟩ := mem_sep.mp u
  exact Heights.minimum gr.ord sep_subset
    ⟨_,mem_sep.mpr ⟨(gr.forms _ h).2.2.1 _ b,_,h,b,rfl⟩⟩

end Growing

end
end VerificationMaster.Goldberg
