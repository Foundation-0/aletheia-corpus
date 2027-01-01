import Erdos1183.TreeScales

/-! The numerical bill for rejected tiles. The large outer gain
pays for all branch and projected key multiplicities before assigning
the much smaller inner gain to the low-ideal count. -/

namespace Erdos1183.Tree.Dyadic
open Finset Nest
open scoped Classical BigOperators

variable {n a u p b c A M Y K F G E Z H i j : ℕ}

structure Counts (a b A M Y K F G : ℕ) : Prop where
  optional : A ≤ 2^a
  traces : M ≤ 2^a
  carries : Y ≤ 2^a
  fibres : K ≤ 2^a
  arity : F ≤ 2^(b/2)
  kinds : G ≤ 2^a

namespace Scales
variable (t : Scales n a u p b c)
    (h : Counts a b A M Y K F G)
include h t

theorem site_count : t.fine_fit.band.siteBudget A M (mass a) Y ≤ 2^(102*a) := by
  refine (two_mul h.carries (two_mul h.traces (t.child_high h.optional))).trans ?_
  exact two_mono (by omega)

theorem failure_bill
    (hz : Z ≤ Active.allowance n A (block u) (volume u) (ratio b)) :
    t.fine_fit.band.failBudget A M (mass a) Y K Z (quota n b) F G * 2^p ≤ 3*n := by
  have hh := t.powers
  have h1 := t.inner
  have hg := two_mul (two_mul h.kinds h.arity) (t.site_count h)
  have hx : G*F*t.fine_fit.band.siteBudget A M (mass a) Y * (Y*K) * 2^p ≤ 2^b :=
    (two_mul (two_mul hg (two_mul h.carries h.fibres)) le_rfl).trans (two_mono (by omega))
  have ha : A ≤ 2^u := h.optional.trans (two_mono (by omega))
  have hZ := allowance_total hz ha hh.2.2.1 t.coarse.pos
  unfold Band.failBudget
  rw [← Nat.mul_assoc,Nat.mul_right_comm, Nat.mul_comm]
  exact le_trans (Nat.mul_le_mul_left _ hx) hZ

def bill (A M Y K E Z F G H : ℕ) :=
  t.fine_fit.band.waste A M (mass a) Y K E (quota n p) Z (quota n b) F G H

theorem discarded (he : E ≤ Active.allowance n A (block a) (volume a) (ratio p))
    (hz : Z ≤ Active.allowance n A (block u) (volume u) (ratio b))
    (hh : H*(mass a+1) ≤ n) :
    t.bill A M Y K E Z F G H * 2^p ≤ 8*n := by
  have h1 := allowance_total he h.optional t.powers.1 t.fine_fit.pos
  rw [Nat.add_mul] at h1
  have h2 := t.ends
  have h3 : H * (4*t.fine_fit.band.period 0+1) * 2^p ≤ n := by
    rw [Nat.mul_assoc]
    exact (Nat.mul_le_mul_left _ t.heavy).trans hh
  have h4 := t.failure_bill h hz
  rw [bill,Band.waste,Nat.add_mul,Nat.add_mul,Nat.add_mul,Nat.add_mul]
  omega

end Scales


variable {r L V : ℕ}

theorem low_bits (hr : 4*r ≤ p) (h₀ : 3 ≤ r)
    (hv : V ≤ 2^r) (hl : L ≤ 2^r) (hs : Rate.scale n ≤ 2^r) :
    V * L * Rate.scale n * 8 ≤ 2^p :=
  (two_mul (two_mul (two_mul hv hl) hs) (by decide : 8 ≤ 2^3)).trans (two_mono (by omega))

theorem low_price (hd : E * 2^p ≤ 8*n) (hb : V * L * Rate.scale n * 8 ≤ 2^p) :
    (V:ℝ)*E*L ≤ Rate.error n * n := by
  have h : V*E*L*Rate.scale n ≤ n := by
    apply Nat.le_of_mul_le_mul_right _ (by decide : 0 < 8)
    calc
      _ = E * (V * L * Rate.scale n * 8) := by ring
      _ ≤ E * 2^p := Nat.mul_le_mul_left _ hb
      _ ≤ 8*n := hd
      _ = n*8 := Nat.mul_comm _ _
  rw [Rate.error,div_mul_eq_mul_div,one_mul,le_div_iff₀ (Rate.scale_pos n)]
  exact_mod_cast h

end Erdos1183.Tree.Dyadic

