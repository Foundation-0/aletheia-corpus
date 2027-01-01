import Erdos1183.TerminalShortPad
import Erdos1183.TerminalRecipeGrid

/-! The rare fibre loss fits the same slow budget in the active and
carried orientations. No auxiliary sequence of matches is required. -/

namespace Erdos1183.Terminal.Run.Recipe
open Finset Growth Growth.Design Word _root_.Erdos1183.Tree Tree.Dyadic
open scoped Classical
noncomputable section

variable {P : Recipe} {i m e h K V C D E k r d : ℕ} {v : Kit h} {S : Finset ℕ}
variable {α : Type} [PartialOrder α] [Fintype α] [DecidableEq α] {wt : α → ℕ}
    {Q : Node α} {w : ℕ → Bool} {b : Bool} {N : ℕ}
variable {β : Type*} [PartialOrder β] [Fintype β] [DecidableEq β]
    {u : β → ℕ} {Y : Finset β} {t : RunRow}

theorem Valid.rank_fee (H : P.Valid) (hr : r ≤ 2^P.g) : r^P.p ≤ P.F := by
  have hh : P.g*P.p ≤ 16*P.g*(P.big+1) :=
    Nat.mul_le_mul (Nat.le_mul_of_pos_left _ (by decide)) (by unfold Recipe.big;omega)
  have hb : P.g*P.p ≤ boundaryCost P.g P.big :=
    hh.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  have hs : P.g*P.p ≤ P.w := hb.trans ((Nat.le_add_left _ _).trans H.size)
  refine (Nat.pow_le_pow_left hr _).trans ?_
  rw [← pow_mul]
  exact Nat.pow_le_pow_right (by decide) hs

theorem Valid.short_cap (H : P.Valid) (hb : P.GridBudget K V C D E k)
    (hm : Reach e (P.F^200))
    (ht : Conic.GridThin (v.book.W m e) S t.step P.f K)
    (hx : Q.places wt ⊆ S)
    (he : SparseAnti (inducedWeight u Y) (P.p+1) (D+E))
    (hp : ∀ x, 0 < u x) (hs : AllStarts (Q.places wt) u Y t)
    (hd : Remote.Padded Q wt d r) (hr : r ≤ 2^P.g)
    (hl : P.f ≤ t.gaps) (ha : weight u Y < t.step) (hw : weight u Y ≤ d) :
    LightCap u Y P.F := by
  have hR : v.book.Ready m e (P.F^200) (P.F^48) :=
    v.ready _ (Nat.pow_pos P.positive) (H.twice.trans (Nat.le_self_pow (by decide) _))
      hm ((P.power (by decide : 48 ≤ 200)).trans hm)
  have hcount := (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ hb.stride)).trans hb.count
  have hwidth := hs.narrow he hcount hb.columns hp (ht.sub hx) H.broad hR.frame hb.long hl ha
  exact fun j => (hs.rect_cap hd hw hp hwidth j).trans (H.rank_fee hr)

theorem Valid.remote_cap (H : P.Valid) (hb : P.GridBudget K V C D E k)
    (hm : Reach e (P.F^200))
    (ht : Conic.GridThin (v.book.W m e) S t.step P.f K)
    (hx : Q.places wt ⊆ S)
    (hw : ∀ x, 0 < wt x) (hs : Q.Feasible wt w b N)
    (hc : CubeFree (colour w b Q.base (Q.length wt)) k)
    (hy : AllStarts (Q.places wt) wt Q.active t)
    (hd : Remote.Padded Q wt d r) (hr : r ≤ 2^P.g)
    (hl : P.f ≤ t.gaps) (ha : Q.length wt < t.step) (hn : Q.length wt ≤ d) :
    LightCap wt Q.active P.F := by
  have he := SparseAnti.of_cube hc hb.cube (Q.subwt_pos hw) (hit hs)
  exact H.short_cap hb hm ht hx (he.larger (Nat.le_add_right _ _)) hw hy hd hr hl
    ((Nat.lt_succ_self _).trans ha) ((Nat.le_succ _).trans hn)

end
end Erdos1183.Terminal.Run.Recipe
