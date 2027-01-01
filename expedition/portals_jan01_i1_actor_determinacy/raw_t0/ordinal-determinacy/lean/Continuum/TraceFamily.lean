import Continuum.UniqueGround
namespace CanonicalContinuum.Gap
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open CanonicalContinuum.Coding CanonicalContinuum.Matrix CanonicalContinuum.Geology
noncomputable section
variable {M N W V B P R Q S I K A X Y F G H D E L U J T O C f x y z t p q r s i j k a b : Z}
variable {α β δ : UniversalDet.Ord}

variable {κ η θ : UniversalDet.Ord}
local notation "V₁" => extension M G
open UniversalDet.Limit.Packing
local notation "Λ" => κ.toZFSet
open CanonicalContinuum.Intermediate
local notation "U₁" => priorSet K Λ D F

def Small (V I X : Z) := ∃ j ∈ I, ∃ F ∈ V, Approx.Surjects j X F

theorem small_iff : Small V Λ X ↔ Short V κ X := by
  constructor
  · rintro ⟨j,h,v⟩
    obtain ⟨α,t',rfl⟩ := Ordinal.mem_toZFSet_iff.mp h
    exact ⟨α,t',v⟩
  rintro ⟨α,t',v⟩
  exact ⟨_,Ordinal.toZFSet_mem_toZFSet_iff.mpr t',v⟩

def Stable (V K I D : Z) :=
  CofinalFamily V K I D ∧ ∀ X ∈ listed V K I,
    (∀ A ∈ V, Small V I A → ∃ Y ∈ D, ∀ x ∈ A, x ∈ X ↔ x ∈ Y) → X ∈ D

def actual (M V K I : Z) := space M K ∩ listed V K I

theorem actual_stable (v : ModelsZFC V) (l : Omega.Big V κ)
    (m : Context M V κ) (h : K ∈ M) :
    Stable V K Λ (actual M V K Λ) := by
  have k := l.card.1
  have n : (Λ).Nonempty := ⟨_,Ordinal.toZFSet_mem_toZFSet_iff.mpr l.uncountable⟩
  have c := cofinal m.base.1 v.1 m.sub m.covers h m.mem n
  refine ⟨⟨v.1.intersection (m.sub (m.base.1.power _ h)) (listed_mem v.1 (m.sub h) k),
    fun _ i => (mem_inter.mp i).2,?_⟩,?_⟩
  · intro X x'
    obtain ⟨Y,a',b'⟩ := c.2.2 _ x'
    exact ⟨Y,mem_inter.mpr ⟨(mem_sep.mp a').1,c.2.1 a'⟩,b'⟩
  intro X x' w
  have y := in_space.mp (mem_sep.mp x').1
  refine mem_inter.mpr ⟨in_space.mpr ⟨y.1,m.approx _ y.2
    (fun _ i => m.base.1.trans _ h (y.1 i)) ?_⟩,x'⟩
  intro A a' b'
  obtain ⟨Y,i',r'⟩ := w _ (m.sub a') (small_iff.mpr (small_up m.sub b'))
  have e : X ∩ A = Y ∩ A := by
    ext x
    rw [mem_inter,mem_inter]
    exact ⟨fun j => ⟨(r' x j.2).mp j.1,j.2⟩,fun j => ⟨(r' x j.2).mpr j.1,j.2⟩⟩
  rw [e]
  exact m.base.1.intersection (in_space.mp (mem_inter.mp i').1).2 a'

theorem intersect (v : ModelsZFC V) (l : Omega.Big V κ)
    (h : K ∈ V) (c : Stable V K Λ C) (d : Stable V K Λ D)
    (u : X ∈ listed V K Λ) : ∃ Y ∈ C, Y ∈ D ∧ X ⊆ Y := by
  have i' := l.card.1
  have o : (Λ).Nonempty := ⟨_,Ordinal.toZFSet_mem_toZFSet_iff.mpr l.uncountable⟩
  obtain ⟨F,r',t'⟩ := chain_exists v h l c.1 d.1 u
  have q := in_space.mp (prior_mem v.1 h i' d.1.1 r')
  obtain ⟨s',⟨x,x'⟩,_⟩ := (listed_iff v.1 i' o).mp u
  have seed := t'.seed l s'.1
  have p := (listed_iff v.1 i' o).mpr ⟨q,⟨x,seed x'⟩,
    listed_union v h i' l.uncountable.le d.1.1 d.1.2.1 r' (isFunc_unique t'.typed) u⟩
  have eq (Y A) (j : priorSet K Λ D F ∩ A = Y ∩ A) (x) (i : x ∈ A) :
      x ∈ priorSet K Λ D F ↔ x ∈ Y := by
    have y := ZFSet.ext_iff.mp j x
    rwa [mem_inter,mem_inter,and_iff_left i,and_iff_left i] at y
  refine ⟨_,c.2 _ p ?_,d.2 _ p ?_,seed⟩
  · intro A a' b'
    obtain ⟨Y,y,_,_,z,_⟩ := t'.traces v l h d.1 r' a' (small_iff.mp b')
    exact ⟨_,y,eq _ _ z⟩
  intro A a' b'
  obtain ⟨_,_,Y,y,_,z⟩ := t'.traces v l h d.1 r' a' (small_iff.mp b')
  exact ⟨_,y,eq _ _ z⟩
end
end CanonicalContinuum.Gap
