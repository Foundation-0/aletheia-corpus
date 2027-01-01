import Foundations.TowerExt

/-! Transitive collapse of the generic ultrapower when its membership
relation is well founded. The recursion takes place on representatives,
so no quotient representatives have to be chosen. -/
namespace UniversalDet.Foundations.Tower
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor Forcing Iteration Order Preserve
variable {M X Y U V A B C D E I F H S T a b c x y p q r g : Z} {κ δ : Ord} {ι : Type}

structure Founded (M : Z) (κ : Ord) (g : Z) : Prop extends Run M κ g where
  wf : WellFounded (Belongs g : Rep M κ → Rep M κ → Prop)

variable {f h l : Rep M κ}

namespace Founded
variable (w : Founded M κ g)

def value : Rep M κ → Z :=
  letI := small_rep w.model.1 κ
  w.wf.fix (C := fun _ => Z) fun f prev =>
    ZFSet.range (fun h : {h // Belongs g h f} => prev h.val h.property)

theorem value_iff : x ∈ w.value f ↔ ∃ l, Belongs g l f ∧ w.value l = x := by
  let := small_rep w.model.1 κ
  have eq : w.value f = ZFSet.range (fun l : {l // Belongs g l f} => w.value l.val) := by
    unfold value
    rw [WellFounded.fix_eq]
  rw [eq,mem_range]
  exact ⟨fun ⟨l,e⟩ => ⟨l.val,l.property,e⟩,fun ⟨l,h,e⟩ => ⟨⟨l,h⟩,e⟩⟩

theorem same (e : Same g f h) : w.value f = w.value h := by
  ext x
  rw [w.value_iff,w.value_iff]
  exact ⟨fun ⟨l,k,q⟩ => ⟨_,e.right w.toRun k,q⟩,fun ⟨l,k,q⟩ => ⟨_,e.symm.right w.toRun k,q⟩⟩

theorem eq_value : w.value f = w.value h ↔ Same g f h := by
  refine ⟨?_,w.same⟩
  induction f using w.wf.induction generalizing h with
  | h f ih =>
    intro e
    apply w.toRun.ext.mpr
    intro l
    constructor
    · intro t
      have k := (w.value_iff (f := f) (x := w.value l)).mpr ⟨_,t,rfl⟩
      rw [e] at k
      obtain ⟨i,z,q⟩ := w.value_iff.mp k
      exact (ih _ t q.symm).symm.left w.toRun z
    intro t
    have k := (w.value_iff (f := h) (x := w.value l)).mpr ⟨_,t,rfl⟩
    rw [← e] at k
    obtain ⟨i,z,q⟩ := w.value_iff.mp k
    exact (ih _ z q).left w.toRun z

theorem mem_value : w.value f ∈ w.value h ↔ Belongs g f h := by
  rw [w.value_iff]
  refine ⟨?_,fun h => ⟨_,h,rfl⟩⟩
  rintro ⟨l,t,e⟩
  exact (w.eq_value.mp e).left w.toRun t

def target : Z :=
  letI := small_rep w.model.1 κ
  ZFSet.range w.value

theorem target_iff : x ∈ w.target ↔ ∃ f, w.value f = x := by
  let := small_rep w.model.1 κ
  exact mem_range

theorem trans : w.target.IsTransitive := by
  intro a ha x hx
  obtain ⟨f,rfl⟩ := w.target_iff.mp ha
  obtain ⟨l,_,e⟩ := w.value_iff.mp hx
  exact w.target_iff.mpr ⟨_,e⟩

end Founded
end
end UniversalDet.Foundations.Tower
