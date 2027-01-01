import Erdos1183.TreeCollarFee

/-! Simultaneous quotient collars over all later step bands.
The polynomial charge per bad window is summable in both indices. -/

namespace Erdos1183.Tree.Collar
open Finset Growth Growth.Design Growth.Time Word Erdos1183.Tree.Dyadic
open Compare.Clock Filter
open scoped Classical BigOperators
noncomputable section

variable {H B L N C n i D k : ℕ} {v : Kit H}

def span (v : Kit H) (n i : ℕ) := n+Time.pad i*v.book.D (i+1)+(i+1)

theorem span_bits (v : Kit H) (hi : idx n-C ≤ i) :
    Bits (span v n i) (2^(i+C+5)) := by
  have hh : Bits (lg n+1) (i+C+1) :=
    (show Bits (lg n+1) (idx n+1) from lg_hi _).mono (by omega)
  have hn := (show Bits n (lg n+1) from (lg_hi _).le).mono hh.le
  have hm := (show Bits (Time.pad i) (2+i) from (Bits.refl 2).mul (Bits.refl i)).mul
    (show Bits (v.book.D (i+1)) (2^(i+1)+1) from (v.place (Nat.zero_lt_succ _)).2.le)
  have ha : i+1 ≤ 2^i := Nat.lt_two_pow_self
  have hb : 2^i ≤ 2^(i+C) := Nat.pow_le_pow_right (by decide) (by omega)
  have hg : 2+i+(2^(i+1)+1) ≤ 2^(i+C+3) := by rw [pow_succ,pow_add (a := (2:ℕ)) (i+C)]; omega
  have hs := (hn.mono (by rw [pow_add (a := (2:ℕ)) (i+C) 3,pow_succ];omega :
    2^(i+C+1) ≤ 2^(i+C+3))).add (hm.mono hg)
  have hr : i+1 ≤ 2^(i+C+3)+1 := by rw [pow_add (a := (2:ℕ)) (i+C)];omega
  apply (hs.add ((Bits.nat _).mono hr)).mono
  rw [pow_add (a := (2:ℕ)) (i+C) 3,pow_add (a := (2:ℕ)) (i+C) 5]
  omega

def Wide (v : Kit H) (C B n : ℕ) : Prop :=
  0 < idx n-C ∧ ∀ i ≥ idx n-C, span v n i^(exponent B+2+15) ≤ v.book.D (border i)

theorem wide (v : Kit H) (C B : ℕ) :
    ∀ᶠ n in atTop, Wide v C B n := by
  have hi : Tendsto idx atTop atTop := lg_large.comp lg_large
  filter_upwards [hi.eventually (eventually_ge_atTop (2*C+exponent B+30))] with n hn
  refine ⟨by omega,?_⟩
  intro i hi
  have hh : i+C+5+(exponent B+2+15) ≤ border i := by
    unfold border
    have hx := Nat.mul_le_mul_left i (by omega : 2 ≤ lg i+2)
    omega
  have hu := ((Bits.refl (i+C+5)).mul (Bits.nat (exponent B+2+15))).mono hh
  apply le_trans _ (v.place (show 0 < border i by omega)).1
  exact (((span_bits v hi).pow _).mono hu.le).le

theorem tier_total (hn : 2 ≤ n) (hw : Wide v C B n) (hi : idx n-C ≤ i) (N : ℕ) :
    (walls (v.book.D (border i)) (width (span v n i)) N).card *
      n^(exponent B+2)*(n*(n+1))*(i*(i+1)) ≤ N+1 := by
  let t := span v n i
  have ht : n ≤ t := by unfold t span; omega
  have hl : i+1 ≤ t := by unfold t span; omega
  apply le_trans _ (total (hn.trans ht) (hw.2 _ hi) N)
  rw [pow_add (span v n i) (exponent B+2) 2,pow_two]
  conv_lhs => rw [mul_right_comm]; lhs; rw [mul_assoc]
  exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.mul_le_mul
    (Nat.pow_le_pow_left ht _) (Nat.mul_le_mul (Nat.le_of_succ_le hl) hl)))
    (Nat.mul_le_mul ht (Nat.succ_le_succ ht))

end
end Erdos1183.Tree.Collar


