import Foundations.ForcingCut
import UniversalDet.IterationCheck

/-! Lift over a fixed set order. Transfer the forcing formula with
its two explicit parameters, using the same generic at both ends. -/
namespace UniversalDet.Foundations.Preserve
noncomputable section
open ZFSet Forcing Iteration
variable {M N P R g : Z} {j : Z → Z} {n : ℕ}

theorem commute {ι : Type} (x : Z) (v : ι → Z) :
    j ∘ bindVar x v = bindVar (j x) (j ∘ v) := by
  funext i; cases i <;> rfl

structure SameOrder (M N P R g : Z) (j : Z → Z) : Prop where
  src : Base M P R
  dst : Base N P R
  left : Generic M P R g
  right : Generic N P R g
  elem : Elementary (fun _ => False) M N j
  carrier : j P = P
  order : j R = R
  fixed : ∀ p ∈ P, j p = p

namespace SameOrder
variable (s : SameOrder M N P R g j)
include s

theorem transfer (φ : Form (Fin n)) {v : Fin n → Z} (hv : InModel M v) :
    Holds (extension M g) φ (val g ∘ v) ↔ Holds (extension N g) φ (val g ∘ (j ∘ v)) := by
  have hu : InModel N (j ∘ v) := fun i => s.elem.maps (hv i)
  rw [s.src.truth s.left φ v hv,s.dst.truth s.right φ _ hu]
  apply exists_congr
  intro p
  apply and_congr_right
  intro hp
  have h := s.left.cond _ hp
  have env := Limit.in_bind (s.src.point h) (Limit.in_bind s.src.order.conditions
    (Limit.in_bind s.src.order.order hv))
  have e := finite_transfer s.elem (forcesForm φ) env
  rw [commute,commute,commute,s.carrier,s.order,s.fixed _ h] at e
  exact (holds_forces _ _).symm.trans (e.trans (holds_forces _ _))

theorem equal {x y : Z} (hx : x ∈ M) (hy : y ∈ M) :
    val g x = val g y ↔ val g (j x) = val g (j y) :=
  s.transfer (n := 2) (.eq 0 1) (v := ![x,y]) (by intro i; fin_cases i; exact hx; exact hy)

theorem lift : ∃ l : Z → Z,
    Elementary (fun _ => False) (extension M g) (extension N g) l ∧
    (∀ t ∈ M, l (val g t) = val g (j t)) ∧
    (∀ a : Ord, a.toZFSet ∈ M → l a.toZFSet = j a.toZFSet) := by
  classical
  let V := extension M g
  let name := fun x => if h : x ∈ V then ((eval_extension M g x).mp h).choose else ∅
  have hn (x) (hx : x ∈ V) : name x ∈ M ∧ val g (name x) = x := by
    simp only [name,dite_eq_left hx]
    exact ((eval_extension M g x).mp hx).choose_spec
  let l := val g ∘ j ∘ name
  have com (t) (ht : t ∈ M) : l (val g t) = val g (j t) := by
    have h := hn _ ((eval_extension _ _ _).mpr ⟨_,ht,rfl⟩)
    exact (s.equal h.1 ht).mp h.2
  refine ⟨l,⟨?_,?_⟩,com,?_⟩
  · intro x hx
    exact (eval_extension _ _ _).mpr ⟨_,s.elem.maps (hn x hx).1,rfl⟩
  · intro n φ v hv
    have hs : InModel M (name ∘ v) := fun i => (hn _ (hv i)).1
    have eq : val g ∘ (name ∘ v) = v := funext fun i => (hn _ (hv i)).2
    have k := s.transfer φ hs
    rw [eq] at k
    exact k
  intro a ha
  obtain ⟨p,hp⟩ := s.left.nonempty
  have u := s.left.cond _ hp
  have hm := s.src.point u
  have k := com _ (checks_ord s.src.model hm ha).1
  rwa [map_check s.elem s.src.model s.dst.model.trans hm ha,s.fixed _ u,
    val_check hp,val_check hp] at k

end SameOrder
end
end UniversalDet.Foundations.Preserve
