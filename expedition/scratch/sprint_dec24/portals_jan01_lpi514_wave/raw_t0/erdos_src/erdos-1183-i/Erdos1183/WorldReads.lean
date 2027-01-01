import Erdos1183.WorldRecord

/-! Observations of the two earlier words, with their actual
periods. Sign summands can be arbitrary functions of their keys. -/
namespace Erdos1183
open Finset Filter Growth Growth.Time Growth.Design Word
open Near.Schedule
open scoped Classical
noncomputable section

namespace World
variable {P : World} {S T : Finset ℕ} {i j k l m n t u b d a J : ℕ}
namespace Record
variable {r : Record}
namespace Legal
variable (h : r.Legal P S) {x y e g : ℕ}
include h

theorem restrict (ht : T ⊆ S) : r.Legal P T :=
  ⟨fun x hx y hy => h.initial x (ht hx) y (ht hy),
    fun i x hx y hy => h.signs i x (ht hx) y (ht hy),
    fun t x hx y hy => h.super t x (ht hx) y (ht hy),
    fun t l x hx y hy => h.trials t l x (ht hx) y (ht hy)⟩

theorem cover (hx : x ∈ S) (hy : y ∈ S) (he : P.phase.name t l x = P.phase.name t l y) :
    r.super (epoch P.B t) x = r.super (epoch P.B t) y := by
  apply h.super _ x hx y hy
  apply P.phase.zero.mpr
  have hw := (Prod.mk.inj he).1
  change P.book.W _ (exacted (epoch P.B (epoch P.B t))) _ =
    P.book.W _ (exacted (epoch P.B (epoch P.B t))) _
  rw [epoch_idem]
  exact hw

theorem mask (hx : x ∈ S) (hy : y ∈ S) (he : P.phase.name t l x = P.phase.name t l y) :
    r.mask P t x l = r.mask P t y l :=
  r.mask_eq (h.cover hx hy he)
    (fun k hk => h.trials _ k _ hx _ hy (P.phase.lower le_rfl hk he))

theorem observe (q : ∀ j, P.B < j → j < t → ∀ x ∈ S, ∀ y ∈ S, P.Sight e l x y →
    P.phase.name j (group j) x = P.phase.name j (group j) y) :
    P.ReadsSight S e l (r.shift P g t) := by
  intro x hx y hy he
  apply congrArg₂ Bool.xor
  · exact congrArg₂ Bool.xor (h.initial x hx y hy he.zero)
      (blend_congr fun j _ => h.signs j x hx y hy (he.sign_eq j))
  exact blend_congr fun j hj => h.mask hx hy
    (q j (mem_Ico.mp hj).1 (mem_Ico.mp hj).2 _ hx _ hy he)

theorem pre (hi : P.B < i) : P.BeforeSign S i (r.pre P i) :=
  h.observe (fun _ ht hj _ _ _ _ he => he.earlier hi ht hj le_rfl)

theorem incoming (hi : P.B < i) (ht : i ≤ t) :
    P.ReadsSight S (exacted (epoch P.B t)) (group i) (r.incoming P i) := by
  apply h.observe
  intro j hj hq x _ y _ he
  have hv := hq.le.trans (epoch_le hi)
  exact he.ordinary (exact_mono (epoch_mono _ (hv.trans ht))) (group_mono (Nat.zero_lt_of_lt hj) hv)

end Legal
end Record
end World
end
end Erdos1183
