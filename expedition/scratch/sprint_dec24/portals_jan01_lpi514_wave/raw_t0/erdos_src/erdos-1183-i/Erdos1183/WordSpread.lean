import Erdos1183.WordBundle

/-! The ordinary anchor, optional exact slots and untested digits
below the coarse cutoff. -/
namespace Erdos1183.Word
open Finset
open scoped Classical
noncomputable section
open Erdos1183.Row Erdos1183.Slot Erdos1183.Digits

variable {α ι : Type*} [Fintype ι] {s : Finset α} {M : ℕ} {t : ι → ℤ} {X Y : α → ℤ}

namespace Layout
variable {U : Layout} {H a e i j g v : ℕ}


namespace Rows
variable (r : U.Rows H a e i g M s t X Y)


def exactCost (U : Layout) (e j n M : ℕ) :=
  if j < e then U.P j*U.P j*digitCost n M else 1

def lowCost (U : Layout) (j n M : ℕ) :=
  U.R j * digitCost n M * (U.P j*U.P j * digitCost n M)

include r

omit [Fintype ι] in
theorem raw_anchor (hj : j < g) : Fixed s (fun x => U.raw j (X x)) :=
  fun _ hx _ hy => (w_eq.mp (r.anchor _ hx _ hy)).raw _ (Nat.zero_le _) (hj.trans_le r.top)

omit [Fintype ι] in
theorem fine_anchor (hj : j < g) : Fixed s (fun x => U.fine j (X x)) :=
  fun _ hx _ hy => (w_eq.mp (r.anchor _ hx _ hy)).fine _ (Nat.zero_le _) (hj.trans_le r.top)
    (Nat.zero_le _)

theorem exact_few (j : ℕ) :
    Few s (stream (U.exactRead e j) t X Y) (exactCost U e j (Fintype.card ι) M) := by
  unfold exactCost
  split
  next hj =>
    rw [show U.exactRead e j = U.val j by funext x; simp [exactRead,hj]]
    exact digit_few (U.pos j) (U.ppos j) r.pos r.times (digit_any _ (U.ppos j) _ X (s := s))
        (digit_any _ (U.ppos j) _ Y)
  next hj =>
    apply Fixed.few
    intro x _ y _
    funext z
    simp [stream,exactRead,hj]

theorem raw_cost (hj : j < g) {k : ℕ} (hk : Few s (fun x => U.raw j (Y x)) k) :
    Few s (stream (U.raw j) t X Y) (k*digitCost (Fintype.card ι) M) := by
  have h := digit_few (Nat.mul_pos (U.pos j) (U.ppos j))
    (U.raw_pos j) r.pos r.times (X := X) (Y := Y) (r.raw_anchor hj).few hk
  rw [one_mul] at h
  exact h

theorem raw_any (hj : j < g) :
    Few s (stream (U.raw j) t X Y) (U.R j*digitCost (Fintype.card ι) M) :=
  r.raw_cost hj (digit_any _ (U.raw_pos j) _ Y)

theorem low_packet (hj : j < g) :
    Few s (stream (U.packet e j) t X Y) (lowCost U j (Fintype.card ι) M) := by
  have hh := digit_few (U.pos j) (U.ppos j) r.pos r.times (s := s)
    (digit_any _ (U.ppos j) _ X) (digit_any _ (U.ppos j) _ Y)
  refine ((r.raw_any hj).pair hh).of_fibers ?_
  intro x _ y _ he
  obtain ⟨hr,hv⟩ := Prod.mk.inj he
  funext z
  have hv' : U.val j (X x+t z*Y x) = U.val j (X y+t z*Y y) := congrFun hv z
  exact Prod.ext (congrFun hr z) (Prod.ext ((U.slot j).periodic hv')
    (by simp only [stream,packet,exactRead,hv']))

omit r in
theorem pack {k l : ℕ}
    (hr : Few s (stream (U.raw j) t X Y) k)
    (hf : Few s (stream (U.fine j) t X Y) l)
    (he : Few s (stream (U.exactRead e j) t X Y) (exactCost U e j (Fintype.card ι) M)) :
    Few s (stream (U.packet e j) t X Y)
      (k*(l*exactCost U e j (Fintype.card ι) M)) := by
  refine (hr.pair (hf.pair he)).of_fibers ?_
  intro x _ y _ hh
  obtain ⟨hr,hh⟩ := Prod.mk.inj hh
  obtain ⟨hf,he⟩ := Prod.mk.inj hh
  funext z
  exact Prod.ext (congrFun hr z) (Prod.ext (congrFun hf z) (congrFun he z))

end Rows
end Layout
end
end Erdos1183.Word
