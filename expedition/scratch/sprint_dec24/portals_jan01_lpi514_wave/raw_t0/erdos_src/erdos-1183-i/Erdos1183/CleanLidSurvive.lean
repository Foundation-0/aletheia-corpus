import Erdos1183.CleanLidSeal
import Erdos1183.CleanLidHigh

/-!
A cap with a positive pre-remote error margin keeps at least
one error. A later high-sign suffix can add one further change
to the requested terminal pattern.
-/
namespace Erdos1183.World.Record
open Finset Near Near.Schedule Growth Growth.Time Growth.Design Word
open scoped Classical
noncomputable section

variable {P : World} {S : Finset ℕ} {R : Record} {r : Ray} {c : Cut} {L t g a : ℕ}

def amount (R : Record) (P : World) (r : Ray) (c : Cut) (L : ℕ) :=
  (errors (row (R.bandWord P r.i L) r) (Ticket.target (r,c))).card

def Secured (R : Record) (P : World) (r : Ray) (L t : ℕ) :=
  ∀ c ∈ cuts r.n, 0 < R.amount P r c L ∧
    Lid.Erosion R P r (range r.n) L t (R.amount P r c L)

theorem survives (hj : epoch P.B L = L) (ht : L ≤ t)
    (hp : 0 < R.amount P r c L)
    (hd : Lid.Erosion R P r (range r.n) L t (R.amount P r c L))
    (ha : ∀ j < r.n, R.bandWord P r.i t (r.point j) = cutBit c j) : False := by
  obtain ⟨E,he,hq⟩ := hd.unchanged hj ht (Nat.cast_nonneg _) (assign (epoch P.B r.i))
  let Z := errors (row (R.bandWord P r.i L) r) (Ticket.target (r,c))
  have hv : Z.image Fin.val ⊆ E := by
    intro j hh
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hh
    by_contra hn
    have he := hq u (mem_range.mpr u.isLt) hn
    exact (mem_errors.mp hu) (he.symm.trans (ha _ u.isLt))
  have hh := card_le_card hv
  rw [card_image_of_injective _ Fin.val_injective] at hh
  have hu : (R.amount P r c L:ℝ) ≤ E.card := Nat.cast_le.mpr hh
  have hv : (0:ℝ) < R.amount P r c L := Nat.cast_pos.mpr hp
  linarith only [he,hu,hv]

theorem tail_changes (hw : R.Legal P S) (hr : r.Fits P S) (g : ℕ) :
    ∃ k ≤ r.n, ∀ j < r.n,
      R.tail (assign (epoch P.B r.i)) g (r.point j) =
        (R.tail (assign (epoch P.B r.i)) g (r.point 0) ^^ decide (k ≤ j)) := by
  apply hr.change
  intro j hj k hk he
  apply blend_congr
  intro u hu
  have hb := P.future _ (epoch_gt P.B r.i) _ (epoch_end P.B r.i) u (mem_Ico.mp hu).1
  apply hw.signs u _ (hr.legal _ (hj.le.trans hr.bound)) _ (hr.legal _ (hk.le.trans hr.bound))
  have hh : r.i+2 ≤ P.top := hr.prepared.footprint.trans hr.top
  exact Layout.key_eq.mpr
    ((Layout.Agree.of_quot (b := 0) (e := 0) he hh).mono hb (Nat.zero_le _) le_rfl)

theorem one_cut (hw : R.Legal P S) (hr : r.Fits P S)
    (hg : assign (epoch P.B r.i) ≤ g) (ha : a ≤ r.n) (b : Bool)
    (h : ∀ j < r.n, R.shift P g t (r.point j) = (b ^^ decide (a ≤ j))) :
    ∃ c ∈ cuts r.n, ∀ j < r.n, R.bandWord P r.i t (r.point j) = cutBit c j := by
  let I := assign (epoch P.B r.i)
  have hi : P.B < I :=
    hr.active.trans ((assigned_here P.B r.i).trans_le (assign_mono (P.ahead _ hr.active)))
  obtain ⟨k,hk,he⟩ := tail_changes hw hr g
  refine ⟨(a,k,b ^^ R.tail I g (r.point 0)),cut_iff.mpr ⟨ha,hk⟩,?_⟩
  intro j hj
  have hx := h j hj
  rw [R.change_signs P hi hg,he j hj] at hx
  have aux (a b c d e : Bool) (h : (a ^^ (b ^^ c)) = (d ^^ e)) :
      a = (((d ^^ b) ^^ e) ^^ c) := by
    revert h
    cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide
  exact aux _ _ _ _ _ hx

theorem Secured.excludes (hc : R.Secured P r L t)
    (hj : epoch P.B L = L) (ht : L ≤ t) (hw : R.Legal P S) (hr : r.Fits P S)
    (hg : assign (epoch P.B r.i) ≤ g) (ha : a ≤ r.n) (b : Bool)
    (h : ∀ j < r.n, R.shift P g t (r.point j) = (b ^^ decide (a ≤ j))) : False := by
  obtain ⟨c,hc',hf⟩ := one_cut hw hr hg ha b h
  exact survives hj ht (hc c hc').1 (hc c hc').2 hf

end
end Erdos1183.World.Record
