import Erdos1183.PrimeSupply
import Erdos1183.Exceptional

/-! An explicit small prime that divides no nonzero palette entry. -/

namespace Erdos1183.Terminal

open Finset
open scoped Classical

variable {E : Finset ℤ} {e l p : ℕ}

def Distinguishes (E : Finset ℤ) (p : ℕ) : Prop :=
  ∀ z ∈ E, (z : ZMod p) = 0 → z = 0

def primeCap (e l : ℕ) := (4*(e*l+2))^11

theorem palette_prime (he : E.card ≤ e) (hl : ∀ z ∈ E, z.natAbs ≤ 2^l) :
    ∃ p ≤ primeCap e l, p.Prime ∧ Distinguishes E p := by
  let B := E.biUnion fun z => z.natAbs.primeFactors
  have hb : B.card ≤ e*l :=
    (card_biUnion_le_card_mul E _ l (fun z hz => Slot.card_pp (hl z hz))).trans
      (Nat.mul_le_mul_right _ he)
  obtain ⟨R,hr,hd,hs⟩ := PrimePool.supply 1 0 B
  obtain ⟨p,hp⟩ := card_pos.mp (show 0 < R.card by omega)
  obtain ⟨hprime,-,-,hcap⟩ := hs p hp
  refine ⟨p,hcap.trans (Nat.pow_le_pow_left (by omega) _),hprime,?_⟩
  intro z hz h
  by_contra hne
  have hdvd := Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h)
  exact disjoint_left.mp hd hp (mem_biUnion.mpr ⟨z,hz,Nat.mem_primeFactors.mpr
    ⟨hprime,hdvd,Int.natAbs_ne_zero.mpr hne⟩⟩)

theorem Distinguishes.eq (h : Distinguishes E p) {x y : ℤ}
    (he : x-y ∈ E) (hm : (x : ZMod p) = (y : ZMod p)) : x = y := by
  apply sub_eq_zero.mp
  exact h _ he (by rw [Int.cast_sub,hm,sub_self])

end Erdos1183.Terminal
