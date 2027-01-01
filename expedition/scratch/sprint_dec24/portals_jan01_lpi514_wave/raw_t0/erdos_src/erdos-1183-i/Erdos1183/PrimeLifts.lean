import Mathlib.NumberTheory.SumTwoSquares
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A polynomial supply of primes 1 mod 4 without the prime number theorem
for progressions. Each prime power divides at most two classes of samples. -/
namespace Erdos1183.PrimePool
open Finset
open scoped Classical
noncomputable section


def value (K n : ℕ) := 2 * (K^4+n)
def sample (K n : ℕ) := value K n ^ 2 + 1

variable {K n m p j : ℕ}

theorem odd_sample (h : p ∣ sample K n) : p ≠ 2 := by
  intro e
  subst p
  rw [Nat.dvd_iff_mod_eq_zero] at h
  simp [sample,value,Nat.add_mod,Nat.pow_mod] at h

theorem neg_root (h : p ∣ sample K n) : (value K n : ZMod p)^2 = -1 := by
  have hz := (ZMod.natCast_eq_zero_iff _ _).mpr h
  rw [sample] at hz
  push_cast at hz
  exact eq_neg_of_add_eq_zero_left hz

theorem prime_residue (hp : p.Prime) (h : p ∣ sample K n) : p % 4 = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have he : p % 4 ≠ 3 := ZMod.exists_sq_eq_neg_one_iff.mp
    ⟨(value K n : ZMod p),by rw [← sq,neg_root h]⟩
  have ho := hp.eq_two_or_odd.resolve_left (odd_sample h)
  omega

theorem sep_lift (hp : p.Prime) (hj : 0 < j)
    (hn : p^j ∣ sample K n) (hm : p^j ∣ sample K m)
    (he : (value K n : ZMod p) = (value K m : ZMod p))
    (hle : n ≤ m) : p^j ∣ m - n := by
  have : Fact p.Prime := ⟨hp⟩
  have hpn := dvd_trans (dvd_pow_self p hj.ne') hn
  have hnz : (value K n : ZMod p) ≠ 0 := by
    intro h
    have hz := neg_root hpn
    simp [h] at hz
  have ht : (2 : ZMod p) ≠ 0 := by
    intro h
    have eq : (value K n : ZMod p) = 0 := by
      simp [value,h]
    exact hnz eq
  let a := 2 * (value K n + value K m)
  have ca : (p^j).Coprime a := by
    apply Nat.Coprime.pow_left
    rw [hp.coprime_iff_not_dvd,← ZMod.natCast_eq_zero_iff]
    dsimp only [a]
    push_cast
    rw [← he, ← two_mul]
    exact mul_ne_zero ht (mul_ne_zero ht hnz)
  have eq : sample K n + a * (m-n) = sample K m := by
    obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le hle
    simp only [a,sample,value,Nat.add_sub_cancel_left]
    ring
  rw [← eq, ← Nat.dvd_add_iff_right hn] at hm
  exact ca.dvd_of_dvd_mul_left hm

theorem tag_inj (hp : p.Prime) (hj : 0 < j)
    (hn : p^j ∣ sample K n) (hm : p^j ∣ sample K m)
    (hd : n / p^j = m / p^j)
    (he : (value K n : ZMod p) = (value K m : ZMod p)) : n = m := by
  rcases le_total n m with le | le
  · have h := (Nat.modEq_iff_dvd' le).mpr (sep_lift hp hj hn hm he le)
    unfold Nat.ModEq at h
    rw [← Nat.div_add_mod n (p^j), ← Nat.div_add_mod m (p^j),hd,h]
  · have h := (Nat.modEq_iff_dvd' le).mpr (sep_lift hp hj hm hn he.symm le)
    unfold Nat.ModEq at h
    rw [← Nat.div_add_mod n (p^j), ← Nat.div_add_mod m (p^j),hd,h]

theorem count_lifts (hp : p.Prime) (hj : 0 < j) (K : ℕ) :
    ((range K).filter fun n => p^j ∣ sample K n).card ≤ 2 * (K / p^j + 1) := by
  have : Fact p.Prime := ⟨hp⟩
  let T := (range K).filter fun n => p^j ∣ sample K n
  rcases T.eq_empty_or_nonempty with h | ⟨r,hr⟩
  · rw [show ((range K).filter fun n => p^j ∣ sample K n) = ∅ from h,card_empty]
    omega
  let z : ZMod p := value K r
  let S : Finset (ZMod p) := {z,-z}
  have hz : z^2 = -1 := neg_root (dvd_trans (dvd_pow_self p hj.ne') (mem_filter.mp hr).2)
  have hc : S.card ≤ 2 := (card_insert_le _ _).trans (by simp)
  calc
    _ ≤ (S ×ˢ range (K / p^j + 1)).card := by
      apply card_le_card_of_injOn (fun n : ℕ => ((value K n : ZMod p),n / p^j))
      · intro n hn
        obtain ⟨hnk,hd⟩ := mem_filter.mp hn
        apply mem_product.mpr
        constructor
        · have he := neg_root (dvd_trans (dvd_pow_self p hj.ne') hd)
          simpa [S] using (sq_eq_sq_iff_eq_or_eq_neg.mp (he.trans hz.symm))
        · exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (mem_range.mp hnk).le))
      · intro n hn m hm he
        exact tag_inj hp hj (mem_filter.mp hn).2 (mem_filter.mp hm).2
          (congrArg Prod.snd he) (congrArg Prod.fst he)
    _ ≤ _ := by rw [card_product,card_range]; exact Nat.mul_le_mul_right _ hc

end
end Erdos1183.PrimePool
