import Erdos1183.Unwrap
import Erdos1183.AnglePair

/-! Exact equality of the three physical digit differences follows from
modular equality plus a small error in the original displacement relation. -/
namespace Erdos1183.Angle
open Finset
open scoped Classical
noncomputable section
open Erdos1183.Row Erdos1183.Slot

variable {M r s V F J x y z : ℤ} {P : ℕ}

open Erdos1183.Digits
namespace Gaps

variable {D R : ℕ} {a b c : Pair}

def Still (D P R : ℕ) (a : Pair) :=
  Digits.read (D*P) R a.v = Digits.read (D*P) R a.u

theorem physical (h : Gaps M r s) (hd : 0 < D) (hp : 0 < P) (hr : 3*M < (R:ℤ))
    (ha : Still D P R a) (hb : Still D P R b) (hc : Still D P R c)
    (hs : |form r s a.offset b.offset c.offset|+3*M*D < (D:ℤ)*P)
    (h1 : (P:ℤ) ∣ b.g D - a.g D) (h2 : (P:ℤ) ∣ c.g D - a.g D) :
    a.p D P = b.p D P ∧ a.p D P = c.p D P := by
  let upper := fun (z : Pair) => high D P R z.v z.u
  refine h.carry_zero (v := form r s a.offset b.offset c.offset) (D := D)
    (l := form r s (a.tail D) (b.tail D) (c.tail D))
    (a := form r s (upper a) (upper b) (upper c))
    (by exact_mod_cast hp) (by exact_mod_cast hd) hr
    (change_bound hp D _ _) (change_bound hp D _ _) (change_bound hp D _ _) ?_ ?_
    (Pair.reduce D P h1) (Pair.reduce D P h2)
  · apply lt_of_le_of_lt _ hs
    exact add_le_add le_rfl (h.bound (low_bound hd a.v a.u) (low_bound hd b.v b.u) (low_bound hd c.v c.u))
  · unfold form Pair.offset Pair.tail Pair.p upper
    rw [gap_split ha,gap_split hb,gap_split hc]
    ring

end Gaps
end
end Erdos1183.Angle
