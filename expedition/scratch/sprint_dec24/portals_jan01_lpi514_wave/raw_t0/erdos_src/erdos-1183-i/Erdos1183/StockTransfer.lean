import Erdos1183.StockEvents
import Erdos1183.CleanLidStore
import Erdos1183.StockTags

/-! Reading the same named prefix transfers an exact agreement
unless the common prefix of a late edit is open. -/
namespace Erdos1183
open Finset Filter Growth Growth.Time Growth.Design Word
open Near.Schedule
open scoped Classical
noncomputable section

namespace World
variable {P : World} {S T : Finset ℕ} {i j k l m n t u b d a J : ℕ}
open Law Near.Schedule
namespace Stock
open Erdos1183.Row
variable {α : Type*} {R : α → Record} {G : Finset Ray} {A H e c w h q Q : ℕ}
    {M : Finset ℕ} {r : Ray}
variable {b : Record} {x y U : ℕ}
open Near

theorem down (hu : l ≤ k) (hh : b.mask P t x k = true) :
    b.mask P t x l = true := by
  induction k, hu using Nat.le_induction with
  | base => exact hh
  | succ k _ ih => exact ih (Bool.and_eq_true_iff.mp hh).1

theorem lower (hf : epoch P.B J = J) (ht : t < nextEpoch J) :
    epoch P.B t ≤ J := by
  rcases le_total t J with h|h
  · exact (epoch_mono _ h).trans_eq hf
  have hp := epoch_range (B := P.B) (t := J) (J := t)
  rw [hf] at hp
  exact (hp h ht).le

theorem copy (hl : b.Legal P S) (hf : epoch P.B J = J)
    (hi : P.B < i) (hx : x ∈ S) (hy : y ∈ S)
    (hs : P.Sight (exacted J) (group i+1) x y)
    (hn : ¬∃ t ∈ Scan.late i (nextEpoch J), b.mask P t y (group i) = true) :
    b.bandWord P i (nextEpoch J) y = b.bandWord P i (nextEpoch J) x := by
  symm
  refine congrArg₂ Bool.xor (congrArg₂ Bool.xor (hl.initial _ hx _ hy hs.zero)
    (blend_congr (fun j _ => hl.signs j _ hx _ hy (hs.sign_eq _)))) (blend_congr ?_)
  intro t ht
  have he := exact_mono (lower hf (mem_Ico.mp ht).2)
  by_cases hv : t ≤ i + live i
  · exact hl.mask hx hy (hs.ordinary he (live_width hv))
  have ha : t ∈ Scan.late i (nextEpoch J) :=
    mem_Ioc.mpr ⟨lt_of_not_ge hv,by have := (mem_Ico.mp ht).2; omega⟩
  have hb : b.mask P t y (group i) ≠ true := fun h => hn ⟨t,ha,h⟩
  have hc : b.mask P t x (group i) ≠ true :=
    (hl.mask hx hy (hs.ordinary he (Nat.le_succ _))).symm ▸ hb
  have hg := group_mono (Nat.zero_lt_of_lt hi) (show i ≤ t by omega)
  have hd : b.edit P t x ≠ true := fun h => hc (down hg h)
  have hg' : b.edit P t y ≠ true := fun h => hb (down hg h)
  exact (Bool.eq_false_iff.mpr hd).trans (Bool.eq_false_iff.mpr hg').symm

def places (P : World) (b : Record) (U : ℕ) (r : Ray) (z : Cut) :=
  (errors (Record.row (b.bandWord P r.i U) r) (Ticket.target (r,z))).image Fin.val

theorem place_cost {z : Cut} (ha : b.amount P r z U = h) :
    places P b U r z ∈ powersetCard h (range r.n) := by
  refine mem_powersetCard.mpr ⟨image_subset_iff.mpr (fun j _ => mem_range.mpr j.isLt),?_⟩
  unfold places
  rwa [card_image_of_injective _ Fin.val_injective]

theorem place_ok {z : Cut} (hj : j < r.n) (hh : j ∉ places P b U r z) :
    b.bandWord P r.i U (r.point j) = cutBit z j := by
  by_contra he
  exact hh (mem_image.mpr ⟨⟨j,hj⟩,mem_errors.mpr he,rfl⟩)
end Stock
end World
end
end Erdos1183
