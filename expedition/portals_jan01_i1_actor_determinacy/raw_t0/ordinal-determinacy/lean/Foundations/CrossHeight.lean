import Foundations.CrossCompare

/-! Cross-height comparison of ordinal sets. The smaller tower needs
ordinary representation. Only the larger tower needs hereditary
representatives. The proof uses small elementary maps and does not
assume a stationary reflection or a canonicity theorem. -/
namespace UniversalDet.Foundations.Cross
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor Preserve Iteration ReflectionMap
variable {M S : Z} {κ δ : Ord}

def Decides (p : Supported M κ) (S : Z) := Tests true M p.f S ∨ Tests false M p.f S

namespace Level
variable (u : Level M κ) (v : Level M δ)

theorem signed (hs : S ∈ M) (h : Fixed v.t S) (p : Supported M δ)
    (c : ScoreOrder.Constant (v.evaluate le_rfl) p) : Decides p S := by
  let b := GHCode.board v.t v.m v.cnt v.lim p.hy p.ord p.ne
  obtain ⟨α,r⟩ := (show b.Constant p.f from c)
  obtain ⟨i⟩ := b.some_index
  by_cases t : α.toZFSet ∈ (v.t.images i).map S
  · left
    apply (b.tests_iff true p.vis hs).mpr
    intro k
    change (b.score p.f k).toZFSet ∈ (v.t.images k).map S
    rwa [r k,h k i]
  right
  apply (b.tests_iff false p.vis hs).mpr
  intro k
  change (b.score p.f k).toZFSet ∉ (v.t.images k).map S
  rwa [r k,h k i]

theorem test_all (hs : OrdSet M S) (h : AllHereditary v.t)
    (decide : ∀ p : Supported M δ, Hereditary v.t p → Decides p S) : Fixed v.t S := by
  suffices sub : ∀ k l, (v.t.images k).map S ⊆ (v.t.images l).map S from
    fun k l => ZFSet.ext (fun _ => ⟨fun e => sub k l e,fun e => sub l k e⟩)
  intro k l x hx
  have o := GHCode.image_ordinal v.t v.m.1 hs k hx
  rw [← o.toZFSet_rank_eq] at hx ⊢
  have ha := old_ordinal v.t.base (v.t.target k
    ((v.t.images k).trans _ ((v.t.images k).elem.maps hs.1) hx))
  obtain ⟨p,_,r,her⟩ := h _ ha
  let b := GHCode.board v.t v.m v.cnt v.lim p.hy p.ord p.ne
  have c := (b.rep_iff p.vis).mpr r
  rcases decide p her with yes|no
  · have e : (b.score p.f l).toZFSet ∈ (v.t.images l).map S := (b.tests_iff true p.vis hs.1).mp yes l
    rwa [c l] at e
  have e : (b.score p.f k).toZFSet ∉ (v.t.images k).map S := (b.tests_iff false p.vis hs.1).mp no k
  rw [c k] at e
  exact (e hx).elim

variable (le : κ ≤ δ) (sc : SupercompactIn M κ) (unb : UnboundedSupercompacts M)
  (reps : RepresentsAll u.t) (her : AllHereditary v.t)
include le sc unb reps her

theorem functions (p : Supported M κ) :
    ScoreOrder.Constant (u.evaluate le_rfl) p ↔ ScoreOrder.Constant (v.evaluate le) p :=
  u.equiv v le sc.2.1.1 reps (v.reflection le sc unb her) p

theorem height_iff (hs : OrdSet M S) : GHCode.AtHeight M κ.toZFSet S ↔ Fixed v.t S := by
  have m := u.m.1
  have hk := sc.2.1.1
  constructor
  · intro h
    have fixed := (GHCode.fixed_iff u.t u.m u.cnt u.lim hk reps hs).mp h
    apply v.test_all hs her
    intro p c
    obtain ⟨η,ζ,w,_,_,hit⟩ := make m sc unb sc.1 (m.ordered (code_in m p) hs.1)
    obtain ⟨hp,t⟩ := w.split hit
    obtain ⟨q,r,a⟩ := w.shrink v le p hp c
    have b := (u.functions v le sc unb reps her q).mpr a
    exact (u.signed hs.1 fixed q b).imp (r.tests t true).mp (r.tests t false).mp
  intro fixed
  apply (GHCode.height_iff m hk).mpr
  intro Y hy o ne
  let b := GHCode.board u.t u.m u.cnt u.lim hy o ne
  apply (GHCode.bounded_iff b hk reps).mpr
  intro f hf c
  let p : Supported M κ := ⟨_,hy,o,ne,f,hf⟩
  have a := (u.functions v le sc unb reps her p).mp c
  exact v.signed hs.1 fixed (p.up le) a

theorem sets (hs : OrdSet M S) : Fixed u.t S ↔ Fixed v.t S :=
  (GHCode.fixed_iff u.t u.m u.cnt u.lim sc.2.1.1 reps hs).symm.trans
    (u.height_iff v le sc unb reps her hs)

end Level
end
end UniversalDet.Foundations.Cross
