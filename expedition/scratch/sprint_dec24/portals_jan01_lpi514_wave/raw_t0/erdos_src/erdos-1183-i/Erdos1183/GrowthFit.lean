import Erdos1183.GrowthPlaces
import Erdos1183.Bits

/-! The raw digit covers at least half of each nominal exponent gap. -/
namespace Erdos1183.Growth
open Finset Filter
open scoped Classical
noncomputable section

variable {a b c d e h i j k l m n p q r s t u x y : ℕ}



namespace Design
open Word

def SmallDigits (A : ℕ → Pane) := ∀ i, Bits (A i).P (2^i / 4)

variable {A : ℕ → Pane}

theorem log_pair {x y u v : ℕ} (hx : x < 2^(u+1)) (hy : Bits y v) :
    lg (x*y) ≤ u+v := by
  apply lg_le
  rw [add_right_comm u v 1,pow_add]
  exact (Nat.mul_le_mul_left _ hy.le).trans_lt (Nat.mul_lt_mul_of_pos_right hx (by positivity))

namespace SmallDigits
variable (digs : SmallDigits A)
include digs

theorem place_upper (i : ℕ) : (layout A).D i < 2^(2^i+1) := by
  induction i with
  | zero => change 1 < (2:ℕ)^(2^0+1); decide
  | succ i ih =>
    have h := log_pair ih (digs i)
    exact below _ (d := (layout A).D i*(A i).P) (h.trans (by rw [pow_succ]; omega))

theorem raw_lower (i : ℕ) : 2^(2^i/2) ≤ (layout A).R i := by
  have h := log_pair (digs.place_upper i) (digs i)
  change _ ≤ 2^(2^(i+1)-lg ((layout A).D i*(A i).P))
  apply Nat.pow_le_pow_right (by decide)
  rw [pow_succ]
  omega

end SmallDigits
end Design
end
end Erdos1183.Growth
