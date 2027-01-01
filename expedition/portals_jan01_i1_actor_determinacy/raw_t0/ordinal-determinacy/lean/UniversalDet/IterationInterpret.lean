import UniversalDet.IterationVal
import UniversalDet.LimitFormula

/-! Transport of bounded forcing assertions across a ground elementary
map and lifting by names. The common forcing definition can mention the
definable order class. It need not be an element of either carrier. -/
namespace UniversalDet.Iteration
open ZFSet
noncomputable section

abbrev UniformForcing := ∀ {α : Type}, Form α → Form (Option α)

def Interprets (F : UniformForcing) (M V G : Z) : Prop :=
  ∀ {α : Type} [Fintype α] (φ : Form α) (v : α → Z), InModel M v →
    (Holds V φ (val G ∘ v) ↔ ∃ p ∈ G, Holds M (F φ) (bindVar p v))

def Evaluates (M V G : Z) : Prop :=
  ∀ x, x ∈ V ↔ ∃ t ∈ M, val G t = x

variable {F : UniformForcing} {M N V U G H W : Z} {j : Z → Z} {S : Z → Prop}
  {α : Type} [Fintype α]

theorem finite_transfer (e : Elementary S M N j) (φ : Form α)
    {v : α → Z} (hv : InModel M v) :
    φ.sat M S v ↔ φ.sat N S (j ∘ v) := by
  let f := Fintype.equivFin α
  let w := v ∘ f.symm
  have hf : w ∘ f = v := funext fun i => congrArg v (f.symm_apply_apply i)
  have he := e.2 _ (Comparison.Hull.rename f φ) w (fun i => hv (f.symm i))
  rwa [Comparison.Hull.sat_rename, Comparison.Hull.sat_rename, Function.comp_assoc j w f, hf] at he

theorem transfer_names (e : Elementary (fun _ => False) M N j)
    (small : G ⊆ M) (hits : ∀ p ∈ G, j p ∈ H)
    (left : Interprets F M V G) (right : Interprets F N U H)
    (φ : Form α) {v : α → Z} (hv : InModel M v) :
    Holds V φ (val G ∘ v) ↔ Holds U φ (val H ∘ j ∘ v) := by
  have pos : ∀ ψ : Form α, Holds V ψ (val G ∘ v) → Holds U ψ (val H ∘ j ∘ v) := by
    intro ψ hs
    obtain ⟨p,hp,hf⟩ := (left ψ v hv).mp hs
    have hv' : InModel N (j ∘ v) := fun i => e.maps (hv i)
    have eq : j ∘ bindVar p v = bindVar (j p) (j ∘ v) := by
      funext i
      cases i <;> rfl
    have ht := (finite_transfer e (F ψ) (Limit.in_bind (small hp) hv)).mp hf
    rw [eq] at ht
    exact (right ψ _ hv').mpr ⟨_,hits p hp,ht⟩
  exact ⟨pos φ,fun hu => by
    by_contra hn
    exact pos (.neg φ) hn hu⟩

structure LiftData (F : UniformForcing) (M N V U G H : Z) (j : Z → Z) : Prop where
  elem : Elementary (fun _ => False) M N j
  small : G ⊆ M
  hits : ∀ p ∈ G, j p ∈ H
  left : Interprets F M V G
  right : Interprets F N U H
  source : Evaluates M V G
  target : Evaluates N U H

namespace LiftData
variable (d : LiftData F M N V U G H j)
include d

theorem coherent {x y : Z} (hx : x ∈ M) (hy : y ∈ M) :
    val G x = val G y ↔ val H (j x) = val H (j y) := by
  let v : Fin 2 → Z := ![x,y]
  have hv : InModel M v := by
    intro i
    fin_cases i
    · exact hx
    · exact hy
  exact transfer_names d.elem d.small d.hits d.left d.right (.eq 0 1) hv

/-- Representatives are chosen outside the models. Only the graph of
the resulting function, independent of choices, is needed inside W. -/
theorem lifted : ∃ l : Z → Z, Elementary (fun _ => False) V U l ∧
    ∀ t ∈ M, l (val G t) = val H (j t) := by
  classical
  let name : Z → Z := fun x => if h : x ∈ V then ((d.source x).mp h).choose else ∅
  have hn : ∀ x ∈ V, name x ∈ M ∧ val G (name x) = x := by
    intro x hx
    simp only [name,dite_eq_left hx]
    exact ((d.source x).mp hx).choose_spec
  refine ⟨val H ∘ j ∘ name,⟨?_,?_⟩,?_⟩
  · intro x hx
    exact (d.target _).mpr ⟨_,d.elem.maps (hn _ hx).1,rfl⟩
  · intro n φ v hv
    have hs : InModel M (name ∘ v) := fun i => (hn _ (hv i)).1
    have eq : val G ∘ (name ∘ v) = v := funext fun i => (hn _ (hv i)).2
    have ht := transfer_names d.elem d.small d.hits d.left d.right φ hs
    rwa [eq] at ht
  · intro t ht
    have hv := (d.source _).mpr ⟨t,ht,rfl⟩
    exact (d.coherent (hn _ hv).1 ht).mp (hn _ hv).2

end LiftData
end
end UniversalDet.Iteration
