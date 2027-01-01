import Erdos1183.PrimeSupply

/-! Polynomial-size fast primes, plus a denominator whose bit length
is linear in the batch's bit budget. -/
namespace Erdos1183.Fast
open Finset
open scoped Classical
noncomputable section

variable {a b c p q r n t u v i j k : ℕ} {S T : Finset ℕ}


theorem few_new (hr : r + S.card + 65 ≤ u) :
    ∃ T : Finset ℕ, T.card = r ∧ Disjoint T S ∧
      ∀ p ∈ T, p.Prime ∧ p % 4 = 1 ∧ u^2 ≤ p ∧ p ≤ u^33 := by
  obtain ⟨T,hT,hs,h⟩ := PrimePool.supply r (u^2) S
  refine ⟨T,hT,hs,?_⟩
  intro p hp
  obtain ⟨h1,h2,h3,h4⟩ := h p hp
  refine ⟨h1,h2,h3,h4.trans ?_⟩
  have hh : 4*(r+u^2+S.card+1) ≤ u^3 := by
    have h1 : 8*u^2 ≤ u*u^2 := Nat.mul_le_mul_right _ (by omega)
    have hs := Nat.le_self_pow (by decide : 2 ≠ 0) u
    linarith only [h1,hr,hs]
  exact (Nat.pow_le_pow_left hh 11).trans_eq (by rw [← pow_mul])

theorem denom (hr : 65 ≤ u) (hT : T.card+2 ≤ u) (hq : q ≤ u^(33*r)) :
    ∃ p : ℕ, p.Prime ∧ p ∉ T ∧ u^2 ≤ p ∧ q^4 ≤ p ∧
      q*p^2 ≤ u^((r+1)*4096) := by
  let a := 132*(r+1)
  let l := max (u^2) (q^4)
  have ha : 2 ≤ a := by unfold a; omega
  have hu : 0 < u := by omega
  have hl : l ≤ u^a := by
    apply max_le (Nat.pow_le_pow_right hu ha)
    refine (Nat.pow_le_pow_left hq 4).trans ?_
    rw [← pow_mul]
    exact Nat.pow_le_pow_right hu (by unfold a; omega)
  have ht : 4*(1+l+T.card+1) ≤ u^(a+1) := by
    rw [pow_succ']
    have hv := Nat.le_self_pow (show a ≠ 0 by omega) u
    have h1 : 8*u^a ≤ u*u^a := Nat.mul_le_mul_right _ (by omega)
    omega
  obtain ⟨B,hB,hd,hp⟩ := PrimePool.supply 1 l T
  obtain ⟨p,hm⟩ := card_pos.mp (show 0 < B.card by omega)
  obtain ⟨h1,_,h2,h3⟩ := hp p hm
  refine ⟨p,h1,fun hh => disjoint_left.mp hd hm hh,(le_max_left ..).trans h2,
    (le_max_right ..).trans h2,?_⟩
  have h4 := h3.trans (Nat.pow_le_pow_left ht 11)
  refine (Nat.mul_le_mul hq (Nat.pow_le_pow_left h4 2)).trans ?_
  rw [← pow_mul,← pow_mul,← pow_add]
  exact Nat.pow_le_pow_right hu (by unfold a; omega)

end
end Erdos1183.Fast
