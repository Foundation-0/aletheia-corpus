import Erdos1183.Bits
import Erdos1183.WordLocal

/-! Integer bit costs for an interpolated digit chart. -/
namespace Erdos1183.Growth
open Finset Filter
open scoped Classical
noncomputable section

variable {a b c d e h i j k l m n p q r s t u x y : ℕ}

open Row Row.Chart Word Word.Layout.Rows
variable {M R w g z P : ℕ} {B : ℤ} {U : Layout}

theorem moment_bits (hn : Bits n w) (hc : Bits c p) (hd : Bits d q) (b : ℕ) :
    Bits (momentCost n c d b) ((w+(p+q)+1)*b) :=
  ((hn.mul (hc.mul hd)).succ).pow b

theorem bin_bits (hn : Bits n w) (hc : Bits c p) (b : ℕ) :
    Bits (binCost n c b) ((w+(p+(2+(b+p)+1))+1)*b) := by
  have h := (Bits.nat 2).mul ((Bits.nat b).mul hc)
  exact moment_bits hn hc (h.add ((Bits.nat 2).mono (Nat.le_add_right _ _))) b

theorem div_bits (hd : Bits d p) (hk : Bits k q) : Bits (divCost d k) (p+q+16) := by
  have h := (Bits.nat 2).mul ((Bits.nat 2).mul hk)
  have g := (h.add ((Bits.nat 2).mono (Nat.le_add_right _ _))).succ
  exact (((((Bits.nat 2).mul hd).succ.succ).mul g).mul (Bits.nat 3)).mono (by omega)

theorem slope_bits (h : Bits M w) : Bits (slopeCost M) (w+20) :=
  (div_bits ((Bits.nat 2).mul h) (Bits.nat 2)).mono (by omega)

theorem pair_bits (h : Bits M w) (hr : Bits R p) :
    Bits (quadDivCost M R) (4*w+p+36) := by
  have h₁ := ((Bits.nat 2).mul hr).mono (show 2+p ≤ 12+w*2+p by omega)
  have h₂ := ((Bits.nat 12).mul (h.pow 2)).mono (show 12+w*2 ≤ 12+w*2+p by omega)
  exact (div_bits ((Bits.nat 4).mul (h.pow 2)) (h₁.add h₂)).mono (by omega)

theorem three_bits (h : Bits M w) :
    Bits (threeCost M) (7*w+30) :=
  (div_bits ((Bits.nat 2).mul (h.pow 3)) ((Bits.nat 12).mul (h.pow 4))).mono (by omega)
end
end Erdos1183.Growth
