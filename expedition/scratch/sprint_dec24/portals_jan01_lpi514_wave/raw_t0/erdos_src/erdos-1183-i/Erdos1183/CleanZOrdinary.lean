import Erdos1183.CleanZFrame
import Erdos1183.CleanZReserve

/-!
The supermask charges a reduced copy of one of exactly two ordinary
roles. Their incidence tests therefore use the same encodings and the
same prior inventories as the ordinary gate.
-/
namespace Erdos1183.Near.Opening.Grid
open Finset Schedule Row
open scoped Classical
noncomputable section

variable {Ω W M ι τ : Type*} {κ : ι → Type*} {J : ℕ}
  [∀ i, Fintype (κ i)] [DecidableEq M] [DecidableEq W]
  {v : Grid Ω τ W M ι κ J} {k : W} {h : List τ} {j : τ}

def ordinary (v : Grid Ω τ W M ι κ J) (k : W) (h : List τ) (j : τ) : Price :=
  if v.active k j then
    if v.fresh h j then .short (v.gate j).R (v.gate j).height (v.gate j).size
    else .original (v.gate j).R (v.gate j).height
  else .zero

theorem reduced (hJ : 256 ≤ J) (j : τ) :
    v.price k h j ≤ Real.exp (-gain J) * (v.ordinary k h j).upper := by
  unfold ordinary active price
  split
  · split
    · exact (v.gate j).fresh_bound hJ
    exact (v.gate j).risk_bound hJ
  simp [Price.upper,Price.base]

theorem ordinary_zero (ha : ¬v.active k j) : v.ordinary k h j = .zero :=
  ite_eq_right ha

theorem ordinary_coarse (ha : v.active k j) (hf : ¬v.fresh h j) :
    v.ordinary k h j = .original (v.gate j).R (v.gate j).height := by
  rw [ordinary,ite_eq_left ha,ite_eq_right hf]

theorem ordinary_short (ha : v.active k j) (hf : v.fresh h j) :
    v.ordinary k h j = .short (v.gate j).R (v.gate j).height (v.gate j).size := by
  rw [ordinary,ite_eq_left ha,ite_eq_left hf]

omit [DecidableEq W] in
theorem old {n i : ℕ} {m : Fin n → M} (hi : (v.gate j).height = i)
    (ha : Align (v.gate j).main m) (hf : ¬v.fresh h j) :
    mainDefect m (priorScope (fun _ k => v.names k i) h) := by
  by_cases he : Function.Injective (v.gate j).main
  · have hs : 3 ≤ (v.stale h j).card := Nat.lt_of_not_ge (fun hs => hf ⟨he,hs⟩)
    rw [← hi]
    exact Or.inr (hs.trans (ha.count _))
  left
  intro hinj
  obtain ⟨g,hg,hk⟩ := ha.matched
  exact he (fun j k h => hg (hinj (by rw [hk,hk,h])))

end
end Erdos1183.Near.Opening.Grid
