import Erdos1183.CleanYRoof

/-!
Concrete dyadic groups have at most one representative per binary
order. Their slab labels are the occupied high keys at 6A. A common
coarser cut at J/16 suffices also when no remote groups are active.
-/
namespace Erdos1183.Near.Remote
open Finset Law Growth Growth.Time Schedule
open scoped Classical
noncomputable section

variable {G : Type*} {J n H : ℕ} {S : Finset ℕ} {p : Phase}

structure Dyadic (G : Type*) (J n : ℕ) where
  band : G → ℕ
  distinct : Function.Injective (fun g => lg (band g))
  ready : ∀ g, Active (band g) J n

namespace Dyadic
variable (a : Dyadic G J n)

theorem small (g : G) : 6*a.band g ≤ J/16 :=
  slab_cut (le_trans (Nat.pow_pos (by decide) : 1 ≤ 2^(order (a.band g))) (rank_lower _)) (a.ready g).low

include a in
theorem count [Fintype G] : Fintype.card G ≤ lg J+1 := by
  let f : G → Fin (lg J+1) := fun g => ⟨lg (a.band g),
    Nat.lt_succ_of_le (lg_mono (by have := a.small g; omega))⟩
  have hi : Function.Injective f :=
    fun _ _ he => a.distinct (congrArg Fin.val he)
  simpa using Fintype.card_le_of_injective f hi

abbrev Slab (p : Phase) (S : Finset ℕ) (g : G) :=
  ↥(univ.image (fun w : p.Alphabet S J 0 => p.roof (6*a.band g) w))

def projection (p : Phase) (S : Finset ℕ) (g : G) (w : p.Alphabet S J 0) : a.Slab p S g :=
  ⟨p.roof (6*a.band g) w,mem_image_of_mem _ (mem_univ _)⟩

def plane [Fintype G] (v : Growth.Design.Kit H) (hv : p.book = v.book)
    (hz : Near.Opening.Ready J) (he : p.start J ≤ J) (S : Finset ℕ) :
    Plane (p.Alphabet S J 0) G (a.Slab p S) (Set ℕ) J n where
  epoch := by have := hz.high; omega
  bound := a.count
  band := a.band
  active := a.ready
  slab := a.projection p S
  block g b := univ.filter fun w => p.roof (6*a.band g) w = b.val
  touch _ _ := mem_filter.mpr ⟨mem_univ _,rfl⟩
  width g b := p.roof_card hz v hv he (a.small g) b.val
  coarse := p.roof (J/16)
  common g w w' h := by
    have hh : p.roof (6*a.band g) w = p.roof (6*a.band g) w' := congrArg Subtype.val h
    exact p.high_eq.mpr ((p.high_eq.mp hh).mono (a.small g) le_rfl le_rfl)

end Dyadic
end
end Erdos1183.Near.Remote
