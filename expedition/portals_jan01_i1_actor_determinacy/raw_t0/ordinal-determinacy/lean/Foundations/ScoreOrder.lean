import UniversalDet.SuccessorProbe

/-! An order lemma for comparing two families of generic values.
A constant lower approximation must touch the given function somewhere.
Only the strict and weak comparisons on the common domain are needed. -/
namespace UniversalDet.Foundations.ScoreOrder
noncomputable section
universe u v w
variable {X : Type u} {I : Type v} {J : Type w}

def Constant (a : X → I → Ord) (f : X) := ∃ α, ∀ i, a f i = α

def Approximates (a : X → I → Ord) :=
  ∀ f, ∃ g, Constant a g ∧ (∀ i, a g i ≤ a f i) ∧ ¬ ∀ i, a g i < a f i

variable {a : X → I → Ord} {b : X → J → Ord}
  (weak : ∀ f g, (∀ i, a f i ≤ a g i) ↔ ∀ j, b f j ≤ b g j)
  (strict : ∀ f g, (∀ i, a f i < a g i) ↔ ∀ j, b f j < b g j)
  (left : Approximates a) (right : Approximates b)
include weak strict left right

theorem transfer (f : X) (h : Constant a f) : Constant b f := by
  obtain ⟨α,c⟩ := h
  induction α using WellFoundedLT.induction generalizing f with
  | ind α ih =>
    obtain ⟨g,gb,le,nt⟩ := right f
    have gf := (weak _ _).mpr le
    suffices fg : ∀ i, a f i ≤ a g i by
      obtain ⟨β,t⟩ := gb
      exact ⟨β,fun j => ((weak _ _).mp fg j).antisymm (le j) |>.trans (t j)⟩
    intro i
    by_contra! sm
    obtain ⟨p,⟨β,d⟩,pg,np⟩ := left g
    have lt : β < α := by rw [← d i,← c i]; exact (pg i).trans_lt sm
    obtain ⟨θ,u⟩ := ih _ lt p d
    obtain ⟨γ,v⟩ := gb
    have eq : γ ≤ θ := le_of_not_gt fun w => np ((strict _ _).mpr (fun j => by
      rw [u j,v j]; exact w))
    have gp := (weak g p).mpr (fun j => by rw [v j,u j]; exact eq)
    exact nt ((strict _ _).mp (fun k => (gp k).trans_lt (by rwa [c k,d k])))

theorem iff_constant (f : X) : Constant a f ↔ Constant b f :=
  ⟨transfer weak strict left right f,transfer (fun x y => (weak x y).symm)
    (fun x y => (strict x y).symm) right left f⟩

end
end UniversalDet.Foundations.ScoreOrder
