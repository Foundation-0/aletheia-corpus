import Continuum.Candidate
namespace CanonicalContinuum.Validation
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open CanonicalContinuum.Coding CanonicalContinuum.Matrix CanonicalContinuum.Geology
noncomputable section
variable {M N W V B P R Q S I K A X Y F G H D E L U J T O C f x y z t p q r s i j k a b : Z}
variable {α β δ : UniversalDet.Ord}

open UniversalDet.Foundations CanonicalContinuum.Gap
variable {ι τ σ : Type} {f₁ f₂ : Z → Z}

open Classical in
def first (t : Z) := if h : ∃ x, ∃ y, pair x y = t then h.choose else (∅ : Z)

theorem first_pair (x y : Z) : first (pair x y) = x := by
  have h : ∃ a, ∃ b, pair a b = pair x y := ⟨x,y,rfl⟩
  rw [first,dite_eq_left h]
  exact (pair_inj.mp h.choose_spec.choose_spec).1

theorem column {F x y : Z} (a' : pair x y ∈ F) : y ∈ ⋃₀ (⋃₀ F) :=
  mem_sUnion_of_mem (show y ∈ ({x,y} : Z) by simp)
    (mem_sUnion_of_mem (show ({x,y} : Z) ∈ pair x y by simp [pair]) a')

namespace Basic
variable (m : Basic M)
include m

theorem singled (h : x ∈ M) : ({x} : Z) ∈ M := by
  rw [← pair_eq_singleton]
  exact m.pairing _ h _ h

theorem graph (a' : A ∈ M) (b' : B ∈ M) {p : Rule} (c : Closed M p)
    (i' : I ∈ M) (j' : J ∈ M) (u : ∀ i ∈ A, f₁ i ∈ B)
    (w : ∀ i ∈ A, ∀ y ∈ B, p M I J (pair i y) ↔ y = f₁ i) : graphOn A f₁ ∈ M := by
  have eq : graphOn A f₁ = (prod A B).sep (p M I J) := by
    ext z
    constructor
    · intro h
      obtain ⟨i,v,rfl⟩ := mem_graphOn.mp h
      exact mem_sep.mpr ⟨pair_mem_prod.mpr ⟨v,u _ v⟩,(w _ v _ (u _ v)).mpr rfl⟩
    intro h
    obtain ⟨i,v,y,l,rfl⟩ := mem_prod.mp (mem_sep.mp h).1
    exact pair_graphOn.mpr ⟨v,(w _ v _ l).mp (mem_sep.mp h).2⟩
  rw [eq]
  exact c _ (m.product a' b') _ i' _ j'

theorem identity (a' : A ∈ M) : graphOn A id ∈ M := by
  apply m.graph a' a' m.ops.2.2.2.2.2.1 a' a' (fun _ i => i)
  intro i i' y _
  exact ⟨fun ⟨_,_,j⟩ => (pair_inj.mp j).2.trans (pair_inj.mp j).1.symm,
    fun j => ⟨i,m.trans _ a' i',pair_inj.mpr ⟨rfl,j⟩⟩⟩

theorem constant (a' : A ∈ M) (h : x ∈ M) : graphOn A (fun _ => x) ∈ M := by
  apply m.graph a' (m.singled h) m.ops.2.2.2.2.2.2.1 h a' (fun _ _ => mem_singleton.mpr rfl)
  intro i i' y _
  exact ⟨fun ⟨_,_,j⟩ => (pair_inj.mp j).2,
    fun j => ⟨i,m.trans _ a' i',pair_inj.mpr ⟨rfl,j⟩⟩⟩

theorem latter (a' : A ∈ M) (b' : B ∈ M) : graphOn (prod A B) second ∈ M := by
  have d := m.product a' b'
  apply m.graph d b' m.ops.2.2.2.2.2.2.2.1 a' a'
  · intro t i'
    obtain ⟨x,_,y,h,rfl⟩ := mem_prod.mp i'
    rwa [second_pair]
  intro t i' z _
  obtain ⟨x,h,y,l,rfl⟩ := mem_prod.mp i'
  rw [second_pair]
  constructor
  · rintro ⟨_,_,_,_,_,_,p,q⟩
    obtain ⟨e,u⟩ := pair_inj.mp p
    exact u.trans (pair_inj.mp (e.trans q)).2.symm
  rintro rfl
  exact ⟨_,m.trans _ d i',_,m.trans _ a' h,_,m.trans _ b' l,rfl,rfl⟩

theorem carry_graph (a' : A ∈ M) (b' : B ∈ M) (h : graphOn A f₁ ∈ M) :
    graphOn (prod A B) (f₁ ∘ first) ∈ M := by
  have d := m.product a' b'
  have y := m.union _ (m.union _ h)
  apply m.graph d y m.ops.2.2.2.2.2.2.2.2 h a'
  · intro t i'
    obtain ⟨x,l,_,_,rfl⟩ := mem_prod.mp i'
    rw [Function.comp_apply,first_pair]
    exact column (pair_graphOn.mpr ⟨l,rfl⟩)
  intro t i' z z'
  obtain ⟨x,l,b,q,rfl⟩ := mem_prod.mp i'
  rw [Function.comp_apply,first_pair]
  constructor
  · rintro ⟨_,_,_,_,_,_,_,_,p,r,s⟩
    obtain ⟨e,u⟩ := pair_inj.mp p
    obtain ⟨rfl,rfl⟩ := pair_inj.mp (e.trans r)
    exact u.trans (pair_graphOn.mp s).2
  rintro rfl
  exact ⟨_,m.trans _ d i',_,m.trans _ a' l,_,m.trans _ b' q,_,m.trans _ y z',rfl,rfl,
    pair_graphOn.mpr ⟨l,rfl⟩⟩
end Basic
end
end CanonicalContinuum.Validation
