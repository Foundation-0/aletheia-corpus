import Erdos1183.SlotDrift
import Erdos1183.Joint

/-! The wider rotation certificate at a nontrivial joint match. Keep
the lower drift itself, independently of the span of the progression. -/
namespace Erdos1183.Slot
open Finset
open scoped Classical
noncomputable section
variable {m : ℕ} {p : Fin m → ℕ}

open Erdos1183.Row

variable {a M L w R z : ℕ} [NeZero R] {banned : Finset ℕ}


theorem Short.subtract {b : Choice p} {x y : ℤ}
    (hx : Short b L x) (hy : Short b L y) (hw : 2*L ≤ w) : Short b w (x-y) := by
  intro i
  obtain ⟨u,hu⟩ := hx i
  obtain ⟨v,hv⟩ := hy i
  have h1 := mem_Icc.mp u.property
  have h2 := mem_Icc.mp v.property
  refine ⟨⟨u.val-v.val,mem_Icc.mpr (by omega)⟩,?_⟩
  change coord b i (x-y) = ((u.val-v.val:ℤ):ZMod (p i))
  rw [Int.cast_sub,← hu,← hv]
  unfold coord
  rw [Int.cast_sub,mul_sub]

theorem large_product {P K Z : ℕ} (hk : 0 < K) (hv : Z*K^2 ≤ P)
    {g d : ℤ} (hg : P/K < g.natAbs) (hd : P/K < d.natAbs) :
    (Z:ℤ)*P ≤ |g| * |d| := by
  have hh := (Nat.div_lt_iff_lt_mul hk).mp hg
  have hh' := (Nat.div_lt_iff_lt_mul hk).mp hd
  have ht : Z*P ≤ g.natAbs*d.natAbs := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < K^2 by positivity)
    calc
      _ = P*(Z*K^2) := by ring
      _ ≤ P*P := Nat.mul_le_mul_left P hv
      _ ≤ g.natAbs*K*(d.natAbs*K) := Nat.mul_le_mul hh.le hh'.le
      _ = _ := by ring
  rw [← Int.natCast_natAbs,← Int.natCast_natAbs]
  exact_mod_cast ht

namespace Data
variable {U : Data a m L w R banned} {B : ℤ} {x y x' y' : ℤ}

theorem gap_unique (hL : 0 < L) (hw : 2*L ≤ w)
    (he : joint U.choice L B x = joint U.choice L B y)
    (he' : joint U.choice L B x' = joint U.choice L B y')
    (hg : (x-y-(x'-y')).natAbs ≤ gapSize (radix U.prime) U.q w m) :
    x-y = x'-y' := by
  have h1 := short_of_main U.isPrime hL (le_refl L) he
  have h2 := short_of_main U.isPrime hL (le_refl L) he'
  by_contra hn
  exact hg.not_gt (U.certified.wide _ (sub_ne_zero.mpr hn) (h1.subtract h2 hw))

theorem phase_gap (hL : 0 < L) (hw : L ≤ w)
    (hb : 0 < B) (hf : 2*B < (radix U.prime : ℤ))
    (he : joint U.choice L B x = joint U.choice L B y)
    (hg : ¬ (radix U.prime : ℤ) ∣ x-y) :
    ∃ d : ℤ, (d : ZMod (radix U.prime)) =
        (phaseNum U.choice : ZMod (radix U.prime))*↑(x-y) ∧ |d| ≤ B ∧
      gapSize (radix U.prime) U.q w m < d.natAbs ∧
      gapSize (radix U.prime) U.q w m < (x-y).natAbs ∧
      |delta (radix U.prime) (phaseNum U.choice*x^2) (phaseNum U.choice*y^2)| ≤ B := by
  have : NeZero (radix U.prime) := ⟨(radix_pos U.isPrime).ne'⟩
  let d := delta (radix U.prime) (phaseNum U.choice*x) (phaseNum U.choice*y)
  have hd : |d| ≤ B := delta_bound hb (same_phase he)
  have hd' : (d : ZMod (radix U.prime)) = (phaseNum U.choice : ZMod (radix U.prime))*↑(x-y) := by
    unfold d
    rw [delta_cast]
    push_cast
    ring
  have hs := short_of_main U.isPrime hL hw he
  have ht := U.certified.drift _ hg hs
  have hdv : ((↑(phaseNum U.choice*(x-y)) : ZMod (radix U.prime))).valMinAbs = d := by
    rw [ZMod.valMinAbs_spec,Int.cast_mul,← hd']
    rw [abs_le] at hd
    exact ⟨rfl,by rw [Set.mem_Ioc]; omega⟩
  rw [hdv] at ht
  exact ⟨d,hd',hd,ht,U.certified.wide _ (fun hz => hg (by rw [hz]; exact dvd_zero _)) hs,
    delta_bound hb (same_rough he)⟩

end Data
end
end Erdos1183.Slot
