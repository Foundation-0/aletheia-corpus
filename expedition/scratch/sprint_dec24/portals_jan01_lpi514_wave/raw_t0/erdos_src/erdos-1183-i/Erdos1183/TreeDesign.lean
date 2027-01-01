import Erdos1183.TreeWide
import Erdos1183.TreeShelf
import Erdos1183.GrowthMotion

/-! Remote channels of the selected infinite arithmetic word.
Each slot uses its own large angular scale and its prescribed broad
gap, preserving the squared-gap estimates without any choices. -/

namespace Erdos1183.Tree.Remote
open Finset Slot Erdos1183.Angle Growth Growth.Design Word
open scoped Classical BigOperators
noncomputable section

variable {h D R M : ℕ}

def mag (h : ℕ) := 2^leash h

theorem mag_bound (h : ℕ) : Bits (mag h) (leash h) := Bits.refl _

theorem mag_lower (v : Space h) : 2 ≤ mag h := by
  have := v.stretch_big
  exact Nat.pow_le_pow_right (by decide : 0 < (2:ℕ))
    (show 1 ≤ leash h by unfold leash;omega)

def chan (v : Space h) (U : Datum h) (D R : ℕ)
    (hd : 0 < D) (hr : size h ≤ R) : Channel (mag h) where
  m := dimension h
  p := U.prime
  b := U.choice
  D := D
  R := R
  q := U.q
  L := cell h
  B := U.B (size h)
  C := U.C (size h)
  w := broad h
  G := gapSize (radix U.prime) U.q (broad h) (dimension h)
  Z := mag h
  pos := hd
  gap := by
    have := (v.four (mag_bound _)).trans_le hr
    omega
  expand := by exact_mod_cast mag_lower v
  control := U.regime (v.fits U).ha (dim_min h) (cell_pos h) (v.quartic (mag_bound _))
    Space.seed_ge (by have := mag_lower v;omega) v.fine_room (v.fits U).hw
    (v.wide (mag_bound _)) (v.sharp (mag_bound _) (mag_bound _))

theorem chan_margin (v : Space h) (U : Datum h) (hd : 0 < D) (hr : size h ≤ R) :
    Margin (chan v U D R hd hr) (scaleY h) := by
  obtain ⟨h1,h2⟩ := v.remote_margin U (v.four (mag_bound _)).le
  refine ⟨?_,?_,?_⟩
  · exact (le_trans (by decide : 2 ≤ 512) v.seed_big).trans (Nat.le_self_pow (by decide) _)
  · change (scaleY h:ℤ)*U.B (size h) ≤ radix U.prime
    exact_mod_cast h1
  · change 4*(mag h:ℤ)*(scaleY h*(U.B (size h):ℤ)) ≤
      (gapSize (radix U.prime) U.q (broad h) (dimension h):ℤ)^2
    exact_mod_cast h2


theorem chan_focus (v : Space h) (U : Datum h) (hd : 0 < D) (hr : size h ≤ R)
    {H A : ℕ} (hp : 0 < H) (hh : 12*H ≤ scaleY h*size h) (ha : 4*(A+1) ≤ mag h) :
    Focus (chan v U D R hd hr) (scaleY h) H A := by
  refine ⟨chan_margin v U hd hr,hp,by exact_mod_cast ha,?_,?_⟩
  · have ht := gap_paid v U (show 0 < mag h by have := mag_lower v;omega) (mag_bound h)
    change 2*(mag h:ℤ)*radix U.prime ≤
      (gapSize (radix U.prime) U.q (broad h) (dimension h):ℤ)^2
    exact_mod_cast ht
  · have ht : 12*H*scaleY h*U.B (size h) ≤ radix U.prime := by
      apply (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hh)).trans
      convert v.broad_payment U using 1
      ring
    change 12*(H:ℤ)*scaleY h*U.B (size h) ≤ radix U.prime
    exact_mod_cast ht

variable {H i L e : ℕ} (v : Kit H)

def openChannel (hi : v.book.P i ≠ 1) : Channel (mag i) :=
  let w := v.large i ((v.hidden_iff i).mp hi).1
  chan w w.datum (v.book.D i) (v.book.R i) (v.book.pos i)
    (v.tall ((v.hidden_iff i).mp hi).1).1

theorem open_reads (hi : v.book.P i ≠ 1) :
    Reads v.book i (openChannel v hi) := by
  have hs := (v.hidden_iff i).mp hi
  let w := v.large i hs.1
  refine ⟨rfl,?_,?_⟩
  · change radix w.datum.prime = (v.pane i).P
    rw [v.opened hs]
    rfl
  · intro x y he
    change (v.pane i).fine _ = (v.pane i).fine _ at he
    rw [v.opened hs] at he
    exact he

theorem open_margin (hi : v.book.P i ≠ 1) :
    Margin (openChannel v hi) (scaleY i) :=
  let w := v.large i ((v.hidden_iff i).mp hi).1
  chan_margin w w.datum (v.book.pos i) (v.tall ((v.hidden_iff i).mp hi).1).1

def rack (L e : ℕ) (I : Finset ℕ) (loss : ℕ → ℕ) : Shelf v.book L e where
  M := fun i => mag i
  channel := fun i => openChannel v (Layout.mem_hidden.mp i.property).2.2
  models := fun i => open_reads v (Layout.mem_hidden.mp i.property).2.2
  Y := scaleY
  margins := fun i => open_margin v (Layout.mem_hidden.mp i.property).2.2
  near := I
  loss := loss

end
end Erdos1183.Tree.Remote


