import Erdos1183.TreeNumerical

/-! All tests borrow from the same family of slot charges. Restricting
the visible word or increasing its exact cutoff forgets some slots and
does not change the price of any remaining one. -/

namespace Erdos1183.Tree.Remote
open Finset Slot Growth Growth.Design Word Terminal.Giant
open scoped Classical BigOperators
noncomputable section

variable {α β κ Ω ι : Type} [PartialOrder α] [DecidableEq α] [Fintype α]
    {R : Board α β κ Ω ι} {s : Stage α}
    {e₀ : ℕ → ℕ} {L Q m e c H i m' e' : ℕ} {x : ℕ → ℕ → ℝ}
    {P : Node α} {wt : α → ℕ} {I I' : Finset ℕ} {loss loss' : ℕ → ℕ}
    (v : Kit H)

theorem fixed_focus (hi : v.book.P i ≠ 1) :
    Focus (openChannel v hi) (scaleY i) (mag i) (roomCap i+1) := by
  have hh := ((v.hidden_iff i).mp hi).1
  have w := v.large i hh
  have ht : 12*mag i ≤ size i :=
    (Nat.mul_le_mul_left 12 (Nat.le_self_pow (by decide : 4 ≠ 0) _)).trans
      (w.quartic (mag_bound i)).le
  have hy : 0 < scaleY i := Nat.pow_pos (Nat.pow_pos (size_pos _))
  exact chan_focus w w.datum (v.book.pos i) (v.tall hh).1
    (by have := mag_lower w;omega) (ht.trans (Nat.le_mul_of_pos_left _ hy)) (room_reach w)

def fixed (hi : v.book.P i ≠ 1) : PanelData (openChannel v hi) (scaleY i) where
  H := mag i
  A := roomCap i
  G := mag i
  Z := denominator i
  a := credit i
  f := fixed_focus v hi
  rate := by
    have w := v.large i ((v.hidden_iff i).mp hi).1
    refine ⟨Nat.cast_nonneg _,denom_pos _,?_,short_place v hi⟩
    change (load (mag i) (roomCap i) (mag i) (denominator i):ℤ)*scaleY i*w.datum.B (size i)
      ≤ radix w.datum.prime
    exact_mod_cast price_room w w.datum

def bookMenu (m e : ℕ) (I : Finset ℕ) (loss : ℕ → ℕ) : Menu (rack v m e I loss) :=
  fun i => fixed v (Layout.mem_hidden.mp i.property).2.2

theorem book_budget (hc : 0 < c) (hh : c ≤ max H e) :
    Budget (bookMenu v m e I loss) c L 1 := by
  apply budget_of_price hc
  intro i
  have hi := Layout.mem_hidden.mp i.property
  have hj := ((v.hidden_iff _).mp hi.2.2).1
  have ht := band_place v hi.2.2
  exact ⟨ht.1,ht.2,bill_room (v.large _ hj) (hh.trans (max_le hj hi.2.1))⟩

theorem restrict_clear (h : Clear (bookMenu v m e I loss) P wt Q)
    (hm : m' ≤ m) (he : e ≤ e') : Clear (bookMenu v m' e' I' loss') P wt Q := by
  intro i
  have hi := Layout.mem_hidden.mp i.property
  exact h ⟨i.val,Layout.mem_hidden.mpr ⟨hi.1.trans_le hm,he.trans hi.2.1,hi.2.2⟩⟩


def global (v : Kit H) (m c : ℕ) := bookMenu v m c ∅ (fun _ => 0)

theorem universal (h : Clear (global v m c) P wt Q)
    (hm : m' ≤ m) (he : c ≤ e') : Clear (bookMenu v m' e' I' loss') P wt Q :=
  restrict_clear v h hm he

theorem universal_clear (hg : R.Gate e₀ L x) (hs : R.Pending e₀ L s)
    (hz : fees (global v m R.F.c) R.wt Q s ≤ R.cross s)
    (hm : m' ≤ m) (he : R.F.c ≤ e') :
    Clear (bookMenu v m' e' I' loss') s.P R.wt Q :=
  universal v (clear hg hz hs.unpaid) hm he

def standard (p : R.Policy) (hg : R.Gate e₀ L x)
    (hc : CapAt (global v m R.F.c) R e₀ L)
    (hz : ∀ s, fees (global v m R.F.c) R.wt Q s ≤ R.cross s) :
    Board.Portion p 1 (fees (global v m R.F.c) R.wt Q) :=
  portion p hg zero_le_one (book_budget v R.F.positive.2.2.1 (le_max_right _ _)) hc hz

end
end Erdos1183.Tree.Remote



