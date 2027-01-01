import Erdos1183.RotationSize

/-! A finite existence theorem for a whole slow slot, with explicit thresholds. -/
namespace Erdos1183.Slot
open Finset
open scoped Classical
noncomputable section
variable {m : ℕ} {p : Fin m → ℕ}


structure Data (a m L w R : ℕ) [NeZero R] (banned : Finset ℕ) where
  q : ℕ
  qlow : a^100 ≤ q
  qhigh : q ≤ 2*a^102
  prime : Fin m → ℕ
  isPrime : ∀ i, (prime i).Prime
  inj : Function.Injective prime
  skip : ∀ i, prime i ∉ banned
  away : ∀ i, (prime i).Coprime R
  narrow : ∀ i, q ≤ prime i ∧ prime i < q + a^98
  choice : Choice prime
  certified : Good choice R L w (gapSize (radix prime) q L m)
    (gapSize (radix prime) q w m) (gapSize (radix prime) q w m) (a^6) (radix prime/a^80)

theorem select_slot {a L w R r : ℕ} [NeZero R] (banned : Finset ℕ)
    (ha : 512 ≤ a) (hm : 0 < m) (hsize : 2^m ≤ a)
    (hL : 0 < L) (hw : 0 < w)
    (hr : (L+2)*R ≤ 2^r)
    (hb : banned.card + r ≤ a^100)
    (hpool : m * (L * (L*((2*L+3)*r)) + 1) ≤ a^95)
    (hlarge : 4*R^2*3^m ≤ L^m) : Nonempty (Data a m L w R banned) := by
  have hR : R ≤ 2^r := (Nat.le_mul_of_pos_left _ (by omega : 0 < L+2)).trans hr
  have hban : (banned ∪ R.primeFactors).card ≤ a^100 :=
    (card_union_le _ _).trans ((Nat.add_le_add_left (card_pp hR) _).trans hb)
  obtain ⟨q,hl,hu,s,hs,hd,hspec⟩ := PrimePool.narrow ha _ hban
  have hcop : ∀ z ∈ s, z.Prime ∧ z.Coprime R := by
    intro z hz
    have hp := (hspec z hz).1
    refine ⟨hp,hp.coprime_iff_not_dvd.mpr (fun h => disjoint_left.mp hd hz ?_)⟩
    exact mem_union_right _ (Nat.mem_primeFactors.mpr ⟨hp,h,NeZero.ne _⟩)
  obtain ⟨p,hinj,hp,he⟩ := choose_primes hL hr hcop (hpool.trans hs)
  have hprime : ∀ i, (p i).Prime := fun i => (hcop _ (hp i)).1
  have hlo : ∀ i, q ≤ p i := fun i => (hspec _ (hp i)).2.1
  have hq : 2*a ≤ q := by
    calc
      _ ≤ a^2 := by nlinarith
      _ ≤ a^100 := Nat.pow_le_pow_right (by omega) (by decide)
      _ ≤ _ := hl
  have hq' : 2*m ≤ q := by
    have := (Nat.lt_two_pow_self (n := m)).trans_le hsize
    omega
  have hc : ∀ i, a^6 < p i := by
    intro i
    exact ((Nat.pow_lt_pow_right (by omega : 1 < a) (by decide : 6 < 100)).trans_le hl).trans_le (hlo i)
  have hrp : a^80 ≤ radix p := by
    have hpos : 0 < radix p := prod_pos fun i _ => (hprime i).pos
    let i : Fin m := ⟨0,hm⟩
    exact (Nat.pow_le_pow_right (by omega) (by decide : 80 ≤ 100)).trans
      (hl.trans ((hlo i).trans (Nat.le_of_dvd hpos (p_dvd_radix p i))))
  obtain ⟨b,hb'⟩ := choose_rotation hprime hinj hL hc he hlarge
    (expense_fits (by omega) (by omega) hL hw hq' hlo (standard_small ha hsize)
      (by positivity) hrp)
  exact ⟨⟨q,hl,hu,p,hprime,hinj,fun i hz => disjoint_left.mp hd (hp i) (mem_union_left _ hz),
    fun i => (hcop _ (hp i)).2,fun i => (hspec _ (hp i)).2,b,hb'⟩⟩

end
end Erdos1183.Slot
