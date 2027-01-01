import UniversalDet.SetTruth
import UniversalDet.Generic
/-! Ordinary forcing by regularization, and its exact semantic reading
over a countable transitive ground. The interpretation universe is a
literal range on all the ground sets. -/
namespace UniversalDet.Forcing
noncomputable section
open ZFSet Search.Code Iteration

variable {M P R g p q : Z} {α : Type}

def extension (M g : Z) := ZFSet.range fun t : M => val g t.val

theorem eval_extension (M g : Z) : Evaluates M (extension M g) g := by
  intro x
  rw [extension,mem_range]
  exact ⟨fun ⟨t,h⟩ => ⟨t.val,t.property,h⟩,fun ⟨t,ht,h⟩ => ⟨⟨t,ht⟩,h⟩⟩

def forces (M P R p : Z) (φ : Form α) (v : Env α) : Prop :=
  setCode.forces M (args P R) (.neg (.neg φ)) v p

def forcesForm (φ : Form α) : Form (Three α) :=
  setCode.translate (.neg (.neg φ)) (some ∘ some ∘ some) none
    (fun i => if i = 0 then some none else some (some none))

theorem holds_forces (φ : Form α) (v : Env α) :
    Holds M (forcesForm φ) (bindVar p (bindVar P (bindVar R v))) ↔
      forces M P R p φ v := by
  let w := bindVar p (bindVar P (bindVar R v))
  let b : Fin 2 → Three α := fun i => if i = 0 then some none else some (some none)
  have e : w ∘ b = args P R := by funext i; fin_cases i <;> rfl
  have h := setCode.holds_translate M (.neg (.neg φ)) w
    (some ∘ some ∘ some) none b
  rw [e] at h
  exact h

namespace Base
variable (b : Base M P R)
include b

theorem through (count : (M : Set Z).Countable) (hp : p ∈ P) :
    ∃ g, Generic M P R g ∧ p ∈ g :=
  Forcing.through count ⟨_,b.model.empty⟩ (fun _ h => b.point h)
    (fun _ h => b.reflexive h) (fun _ _ _ _ _ _ => b.chain) hp

theorem truth [Fintype α] (gen : Generic M P R g) (φ : Form α) (v : Env α)
    (hv : InModel M v) :
    Holds (extension M g) φ (val g ∘ v) ↔ ∃ p ∈ g, forces M P R p φ v :=
  not_not.symm.trans (b.set_truth gen (eval_extension M g) (.neg (.neg φ)) v hv)

theorem sound [Fintype α] (gen : Generic M P R g) (hp : p ∈ g) (φ : Form α)
    (v : Env α) (hv : InModel M v) (f : forces M P R p φ v) :
    Holds (extension M g) φ (val g ∘ v) :=
  (b.truth gen φ v hv).mpr ⟨p,hp,f⟩

theorem semantics [Fintype α] (count : (M : Set Z).Countable) (hp : p ∈ P)
    (φ : Form α) (v : Env α) (hv : InModel M v) :
    forces M P R p φ v ↔
      ∀ g, Generic M P R g → p ∈ g → Holds (extension M g) φ (val g ∘ v) := by
  refine ⟨fun h _ gen hg => b.sound gen hg φ v hv h,?_⟩
  intro h q _ l hn
  have k := b.set_le.mp l
  obtain ⟨g,gen,hq⟩ := b.through count (b.left k)
  have ne := (b.set_truth gen (eval_extension M g) (.neg φ) v hv).mpr ⟨q,hq,hn⟩
  exact ne (h g gen (gen.upward _ hq _ hp k))

theorem monotone {φ : Form α} {v : Env α} (l : relates R q p) (h : forces M P R p φ v) :
    forces M P R q φ v :=
  fun _ hu k => h _ hu (b.set_le.mpr (b.chain (b.set_le.mp k) l))

theorem conditions_mem [Fintype α] (φ : Form α) (v : Env α) (hv : InModel M v) :
    P.sep (fun p => forces M P R p φ v) ∈ M :=
  b.strong_mem (.neg (.neg φ)) v hv

end Base
end
end UniversalDet.Forcing
