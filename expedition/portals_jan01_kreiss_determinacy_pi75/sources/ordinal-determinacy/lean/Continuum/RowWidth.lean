import Continuum.SingleInput
namespace CanonicalContinuum.Width
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open CanonicalContinuum.Coding CanonicalContinuum.Matrix CanonicalContinuum.Geology
noncomputable section
variable {M N W V B P R Q S I K A X Y F G H D E L U J T O C f x y z t p q r s i j k a b : Z}
variable {α β δ : UniversalDet.Ord}

variable {κ η θ : UniversalDet.Ord}
local notation "V₁" => extension M G
open UniversalDet.Limit.Packing
local notation "Λ" => κ.toZFSet
open UniversalDet.Foundations
variable {f₁ f₂ : Z → Z}
open CanonicalContinuum.Intermediate CanonicalContinuum.Gap

def Thin (M I A B : Z) := (space M (prod A B)).sep fun H =>
  ∀ i ∈ A, ∃ f ∈ M, RowList I B H i f

theorem thin_mem (m : ModelsZF M) (k : I ∈ M) (a' : A ∈ M) (b' : B ∈ M) :
    Thin M I A B ∈ M := by
  have e : Expressible (fun M (v : Option (Fin 3) → Z) =>
      ∀ i ∈ v (some 0), ∃ f ∈ M, RowList (v (some 1)) (v (some 2)) (v none) i f) := by
    unfold RowList; firstOrder
  exact e.sep m (m.power _ (m.product a' b')) ![A,I,B] (by
    intro i; fin_cases i; exact a'; exact k; exact b')

theorem row_of_list (m : ModelsZF M) (k : I ∈ M) (b' : B ∈ M) (n : B.Nonempty)
    (h : H ∈ M) (u : i ∈ M) (l : Lists M I (slot B H i)) :
    ∃ f ∈ M, RowList I B H i f := by
  by_cases ne : (slot B H i).Nonempty
  · obtain ⟨f,a',z,c⟩ := l
    obtain ⟨g,t',p,w⟩ := Columns.total m k (slot_mem m b' h u) ne a' z c
    exact ⟨g,t',⟨fun _ j => prod_sub (fun _ e => e) sep_subset (p.1 j),p.2⟩,
      fun _ r s => w _ (mem_sep.mpr ⟨r,s⟩)⟩
  obtain ⟨b,r⟩ := n
  refine ⟨_,m.product k (m.sing (m.trans _ b' r)),?_,fun x a p =>
    (ne ⟨x,mem_sep.mpr ⟨a,p⟩⟩).elim⟩
  apply isFunc_iff.mpr
  refine ⟨prod_sub (fun _ i => i) (fun _ i => mem_singleton.mp i ▸ r),?_,?_⟩
  · exact fun {_ _ _} i j => (mem_singleton.mp (pair_mem_prod.mp i).2).trans
      (mem_singleton.mp (pair_mem_prod.mp j).2).symm
  exact fun _ i => ⟨b,r,pair_mem_prod.mpr ⟨i,mem_singleton.mpr rfl⟩⟩

theorem thin_iff (m : ModelsZF M) (k : I ∈ M) (a' : A ∈ M) (b' : B ∈ M)
    (n : B.Nonempty) :
    H ∈ Thin M I A B ↔ (H ⊆ prod A B ∧ H ∈ M) ∧ ∀ i ∈ A, Lists M I (slot B H i) := by
  rw [Thin,mem_sep,in_space]
  apply and_congr_right
  intro u
  constructor
  · intro l i p
    obtain ⟨f,r,v,c⟩ := l _ p
    exact ⟨f,r,isFunc_unique v,fun _ j => c _ (mem_sep.mp j).1 (mem_sep.mp j).2⟩
  exact fun l _ p => row_of_list m k b' n u.2 (m.trans _ a' p) (l _ p)

theorem thin_up (s' : M ⊆ V) (l : H ∈ Thin M I A B) : H ∈ Thin V I A B := by
  obtain ⟨a',c⟩ := mem_sep.mp l
  obtain ⟨j,h⟩ := in_space.mp a'
  refine mem_sep.mpr ⟨in_space.mpr ⟨j,s' h⟩,?_⟩
  intro i u
  obtain ⟨f,r,v⟩ := c _ u
  exact ⟨_,s' r,v⟩

theorem compress (v : ModelsZFC V) (k : Λ ∈ V) (b' : B ∈ V)
    (big : Ordinal.omega0 ≤ κ) (h : H ∈ Thin V Λ Λ B)
    (c : C ∈ V) (w : ∀ x ∈ C, ∃ i ∈ Λ, pair i x ∈ H) : Lists V Λ C := by
  obtain ⟨p,t'⟩ := mem_sep.mp h
  obtain ⟨s',u⟩ := in_space.mp p
  exact (enumerate_rows v k b' u big s' t').chain (seconds v.1 b' k u s' w) v.1 k u c
end
end CanonicalContinuum.Width
