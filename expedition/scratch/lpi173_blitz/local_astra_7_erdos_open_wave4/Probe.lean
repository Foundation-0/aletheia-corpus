import Erdos700

/-!
# Five distinct prime factors in Erdős 700(a)

The first possible largest prime is 37. The first possible product is 21630.
For each other product in either range a certificate gives one index and
two prime factors omitted by its binomial coefficient.
-/

namespace Erdos700
namespace Five

open Finset

private def carry (n k p j : ℕ) : Bool :=
  Nat.ble (p ^ j) (k % (p ^ j) + (n - k) % (p ^ j))

private def seen (n k p h : ℕ) : Bool :=
  (List.range' 1 h).any (carry n k p)

private def part (n k p : ℕ) : ℕ :=
  if seen n k p 16 then p else 1

private def score (n k c d e : ℕ) : ℕ :=
  part n k 2 * part n k 3 * part n k c * part n k d * part n k e

private def segment (n c d e start len : ℕ) : Bool :=
  (List.range' start len).all (fun k => Nat.ble (n / e) (score n k c d e))

set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

variable {a b c d e n k p h : ℕ}

private theorem visible (hp : p.Prime) (hk : k ≤ n) (hd : p ∣ n) :
    part n k p ∣ p ∧ part n k p ∣ Nat.gcd n (n.choose k) := by
  unfold part
  split
  · rename_i he
    obtain ⟨i, hi, hc⟩ := List.any_eq_true.mp he
    obtain ⟨h1, h2⟩ := List.mem_range'_1.mp hi
    refine ⟨dvd_refl _, Nat.dvd_gcd hd ((hp.dvd_iff_one_le_factorization
      (Nat.choose_pos hk).ne').mpr ?_)⟩
    rw [Nat.factorization_choose hp hk (show Nat.log p n < Nat.log p n + 17 by omega)]
    exact card_pos.mpr ⟨i, mem_filter.mpr ⟨mem_Ico.mpr ⟨h1, by omega⟩, Nat.ble_eq.mp hc⟩⟩
  · exact ⟨one_dvd _, one_dvd _⟩

private theorem combine {i j x y z : ℕ} (hij : i.Coprime j)
    (hx : x ∣ i ∧ x ∣ z) (hy : y ∣ j ∧ y ∣ z) : x * y ∣ i * j ∧ x * y ∣ z :=
  ⟨Nat.mul_dvd_mul hx.1 hy.1,
    (Nat.Coprime.of_dvd hx.1 hy.1 hij).mul_dvd_of_dvd_of_dvd hx.2 hy.2⟩

private theorem absent (hp : p.Prime) (hk : k ≤ n) (hn : 0 < n)
    (hh : n < p ^ h) (he : seen n k p h = false) :
    p.Coprime (Nat.gcd n (n.choose k)) := by
  apply hp.coprime_iff_not_dvd.mpr
  intro hd
  have hpos := hp.factorization_pos_of_dvd (Nat.choose_pos hk).ne'
    (hd.trans (Nat.gcd_dvd_right _ _))
  rw [Nat.factorization_choose hp hk (Nat.log_lt_of_lt_pow hn.ne' hh)] at hpos
  obtain ⟨i, hi⟩ := card_pos.mp hpos
  obtain ⟨hi, hc⟩ := mem_filter.mp hi
  have hh' := mem_Ico.mp hi
  have : seen n k p h = true := List.any_eq_true.mpr
    ⟨i, List.mem_range'_1.mpr ⟨hh'.1, by omega⟩, Nat.ble_eq.mpr hc⟩
  simp [he] at this

private theorem from_segment {u v : ℕ} (hs : segment n c d e u v = true)
    (lo : u ≤ k) (hi : k < u + v) : n / e ≤ score n k c d e :=
  Nat.ble_eq.mp (List.all_eq_true.mp hs k (List.mem_range'_1.mpr ⟨lo, hi⟩))

private theorem positive (hc : c.Prime) (hd : d.Prime) (he : e.Prime)
    (hfac : 2 ∣ n ∧ 3 ∣ n ∧ c ∣ n ∧ d ∣ n ∧ e ∣ n ∧
      Nat.Coprime 6 c ∧ Nat.Coprime (6 * c) d ∧ Nat.Coprime (6 * c * d) e)
    (hsize : 1 < e ∧ e ≤ n / 2 ∧ n < e ^ 5 ∧ seen n e e 5 = false)
    (hall : ∀ k, 1 < k → k ≤ n / 2 → n / e ≤ score n k c d e) : f n = n / e := by
  obtain ⟨h2, h3, hcn, hdn, hen, h6, h6c, h6cd⟩ := hfac
  obtain ⟨hel, heh, hh, hu⟩ := hsize
  have mem : Nat.gcd n (n.choose e) ∈ fSet n := ⟨e, hel, heh, rfl⟩
  have hn : 0 < n := by omega
  refine le_antisymm ((show f n ≤ _ from Nat.sInf_le mem).trans ?_) ?_
  · have hco := absent he (by omega : e ≤ n) hn hh hu
    have hdiv : Nat.gcd n (n.choose e) ∣ e * (n / e) := by
      rw [Nat.mul_div_cancel' hen]
      exact Nat.gcd_dvd_left _ _
    exact Nat.le_of_dvd (Nat.div_pos (by omega) (by omega)) (hco.symm.dvd_of_dvd_mul_left hdiv)
  · have hm : f n ∈ fSet n := Nat.sInf_mem ⟨_, mem⟩
    obtain ⟨k, hk, hkn, eq⟩ := hm
    have kle : k ≤ n := by omega
    have h23 := combine (by decide : Nat.Coprime 2 3)
      (visible Nat.prime_two kle h2) (visible Nat.prime_three kle h3)
    have h23c := combine h6 h23 (visible hc kle hcn)
    have h23cd := combine h6c h23c (visible hd kle hdn)
    have hscore := (combine h6cd h23cd (visible he kle hen)).2
    rw [eq]
    exact (hall k hk hkn).trans (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hn) hscore)

/-! A failed equality is certified by a pair of omitted prime factors. -/

private def rejects (n e k p q : ℕ) : Bool :=
  decide (1 < k ∧ k ≤ n / 2 ∧ p.Prime ∧ q.Prime ∧ p ≠ q ∧
    e < p * q ∧ p * q ∣ n ∧ n < p ^ 24 ∧ n < q ^ 24) &&
    !(seen n k p 24) && !(seen n k q 24)

private theorem reject_sound {q : ℕ} (he : e ∣ n) (hc : rejects n e k p q = true) :
    f n < n / e := by
  simp only [rejects, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hc
  obtain ⟨⟨⟨hk, hkn, hp, hq, _, hlt, hdiv, h1, h2⟩, ha⟩, hb⟩ := hc
  have hn : 0 < n := by omega
  have hco := (absent hp (by omega : k ≤ n) hn h1 ha).mul_left
    (absent hq (by omega : k ≤ n) hn h2 hb)
  let g := Nat.gcd n (n.choose k)
  have hmem : g ∈ fSet n := ⟨k, hk, hkn, rfl⟩
  have hgd : g ∣ p * q * (n / (p * q)) := by
    rw [Nat.mul_div_cancel' hdiv]
    exact Nat.gcd_dvd_left _ _
  have hpos := Nat.div_pos (Nat.le_of_dvd hn hdiv) (Nat.mul_pos hp.pos hq.pos)
  have hle : g ≤ n / (p * q) := Nat.le_of_dvd hpos (hco.symm.dvd_of_dvd_mul_left hgd)
  have hl : n / (p * q) < n / e := by
    rw [Nat.div_lt_iff_lt_mul (Nat.mul_pos hp.pos hq.pos)]
    exact (Nat.div_mul_cancel he).symm.trans_lt (Nat.mul_lt_mul_of_pos_left hlt
      (Nat.div_pos (Nat.le_of_dvd hn he) (Nat.pos_of_dvd_of_pos he hn)))
  exact (show f n ≤ g from Nat.sInf_le hmem).trans_lt
    (hle.trans_lt hl)

private def small : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37]
private def large : List ℕ := [41,43,47,53,59,61,67,71,73,79,83,89,97,101,103]

private def below (u : ℕ) := small.filter fun v => decide (v < u)

private def rows (e : ℕ) : List ℕ :=
  let ds := below (if e ≤ 37 then e else 24)
  (ds.flatMap fun d => (below d).flatMap fun c =>
    (below c).flatMap fun b => (below b).map fun a => a * b * c * d * e).filter
      (fun n => decide ((e ≤ 37 ∨ n ≤ 21630) ∧ n ≠ 48174 ∧ n ≠ 21630))

private def verify (e : ℕ) : List ℕ → List (ℕ × ℕ × ℕ) → Bool
  | [], [] => true
  | n :: ns, (k, p, q) :: cs => rejects n e k p q && verify e ns cs
  | _, _ => false

private theorem covered (he : e ∣ n) {ns : List ℕ} {cs : List (ℕ × ℕ × ℕ)}
    (hcheck : verify e ns cs = true) (hn : n ∈ ns) : f n < n / e := by
  induction ns generalizing cs with
  | nil => simp at hn
  | cons i is ih =>
    cases cs with
    | nil => simp [verify] at hcheck
    | cons t ts =>
      rcases t with ⟨k,p,q⟩
      rw [verify, Bool.and_eq_true] at hcheck
      rcases List.mem_cons.mp hn with rfl | h
      · exact reject_sound he hcheck.1
      · exact ih hcheck.2 h
private theorem primes103 (hp : p.Prime) (h : p ≤ 103) : p ∈ small ++ large := by
  have hcheck : ∀ t ∈ List.range 104, t.Prime → t ∈ small ++ large := by decide +kernel
  exact hcheck p (List.mem_range.mpr (by omega)) hp

private theorem primes37 (hp : p.Prime) (h : p ≤ 37) : p ∈ small := by
  have hcheck : ∀ t ∈ List.range 38, t.Prime → t ∈ small := by decide +kernel
  exact hcheck p (List.mem_range.mpr (by omega)) hp

private theorem last_factor (ha : a.Prime) (hb : b.Prime) (hc : c.Prime)
    (hd : d.Prime) (he : e.Prime) (hab : a < b) (hbc : b < c) (hcd : c < d) (hde : d < e) :
    P (a*b*c*d*e) = e := by
  have hab0 := Nat.mul_ne_zero ha.ne_zero hb.ne_zero
  have hc0 := Nat.mul_ne_zero hab0 hc.ne_zero
  have hd0 := Nat.mul_ne_zero hc0 hd.ne_zero
  unfold P
  rw [Nat.primeFactors_mul hd0 he.ne_zero, Nat.primeFactors_mul hc0 hd.ne_zero,
    Nat.primeFactors_mul hab0 hc.ne_zero, Nat.primeFactors_mul ha.ne_zero hb.ne_zero,
    ha.primeFactors, hb.primeFactors, hc.primeFactors, hd.primeFactors, he.primeFactors]
  simp only [Finset.sup_union, Finset.sup_singleton, id_eq]
  change max (max (max (max a b) c) d) e = e
  omega

private theorem bounds (ha : a.Prime) (hc : c.Prime)
    (hd : d.Prime) (hab : a < b) (hbc : b < c) (hcd : c < d)
    (lower : 37 < e) (upper : a*b*c*d*e ≤ 21630) : d < 24 ∧ e ≤ 103 := by
  have ha2 := ha.two_le
  have hb3 : 3 ≤ b := by omega
  have hc5 : 5 ≤ c := by
    by_contra! h
    exact (by decide : ¬ Nat.Prime 4) ((show c = 4 by omega) ▸ hc)
  have hd7 : 7 ≤ d := by
    by_contra! h
    exact (by decide : ¬ Nat.Prime 6) ((show d = 6 by omega) ▸ hd)
  have h30 : 30 ≤ a*b*c := Nat.mul_le_mul (Nat.mul_le_mul ha2 hb3) hc5
  have h210 : 210 ≤ a*b*c*d := Nat.mul_le_mul h30 hd7
  have h1 := (Nat.mul_le_mul_right e h210).trans upper
  have h2 := (Nat.mul_le_mul (Nat.mul_le_mul_right d h30) lower).trans upper
  omega

private theorem in_rows (ha : a.Prime) (hb : b.Prime) (hc : c.Prime)
    (hd : d.Prime) (hab : a < b) (hbc : b < c) (hcd : c < d) (hde : d < e)
    (hr : e ≤ 37 ∨ a*b*c*d*e ≤ 21630)
    (h1 : a*b*c*d*e ≠ 48174) (h2 : a*b*c*d*e ≠ 21630) :
    e ≤ 103 ∧ a*b*c*d*e ∈ rows e := by
  have h : d < (if e ≤ 37 then e else 24) ∧ e ≤ 103 := by
    split
    · exact ⟨hde, by omega⟩
    · exact bounds ha hc hd hab hbc hcd (by omega) (by omega)
  have hd37 : d ≤ 37 := by split at h <;> omega
  have lt (x y : ℕ) (hp : x.Prime) (hx : x ≤ 37) (hy : x < y) : x ∈ below y :=
    List.mem_filter.mpr ⟨primes37 hp hx, decide_eq_true hy⟩
  refine ⟨h.2, List.mem_filter.mpr ⟨?_, decide_eq_true ⟨hr, h1, h2⟩⟩⟩
  exact List.mem_flatMap.mpr ⟨d, lt d _ hd hd37 h.1, List.mem_flatMap.mpr
    ⟨c, lt c d hc (by omega) hcd, List.mem_flatMap.mpr
    ⟨b, lt b c hb (by omega) hbc, List.mem_map.mpr ⟨a, lt a b ha (by omega) hab, rfl⟩⟩⟩⟩

variable (equality_21630 : f 21630 = 21630 / 103) (equality_48174 : f 48174 = 48174 / 37)
    (verified : ∀ {x : ℕ}, x ∈ small ++ large → ∃ cs, verify x (rows x) cs = true)
/-- Products of five distinct primes in increasing order. -/
def fivePrimes (n : ℕ) : Prop :=
  ∃ a b c d e : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ d.Prime ∧ e.Prime ∧
    a < b ∧ b < c ∧ c < d ∧ d < e ∧ n = a*b*c*d*e

private theorem first_product : fivePrimes 21630 ∧ P 21630 = 103 := by
  refine ⟨⟨2, 3, 5, 7, 103, by decide⟩, ?_⟩
  exact last_factor (a := 2) (b := 3) (c := 5) (d := 7) (e := 103)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

private theorem first_cap : fivePrimes 48174 ∧ P 48174 = 37 := by
  refine ⟨⟨2, 3, 7, 31, 37, by decide⟩, ?_⟩
  exact last_factor (a := 2) (b := 3) (c := 7) (d := 31) (e := 37)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

include equality_21630 equality_48174 verified
/-- Complete equality classification up to either of the two sharp thresholds. -/
theorem classification (hn : fivePrimes n) (h : P n ≤ 37 ∨ n ≤ 21630) :
    f n = n / P n ↔ n = 48174 ∨ n = 21630 := by
  constructor
  · intro hf
    obtain ⟨a,b,c,d,e,ha,hb,hc,hd,he,h1,h2,h3,h4,rfl⟩ := hn
    rw [last_factor ha hb hc hd he h1 h2 h3 h4] at h hf
    by_contra! hne
    obtain ⟨hle, hmem⟩ := in_rows ha hb hc hd h1 h2 h3 h4 h hne.1 hne.2
    exact (covered (dvd_mul_left _ _) (verified (primes103 he hle)).choose_spec hmem).ne hf
  · rintro (rfl | rfl)
    · rw [first_cap.2, equality_48174]
    · rw [first_product.2, equality_21630]

/-- The smallest product attaining equality. -/
theorem least_product :
    IsLeast {n | fivePrimes n ∧ f n = n / P n} 21630 := by
  refine ⟨⟨first_product.1, by rw [first_product.2, equality_21630]⟩, ?_⟩
  rintro n ⟨hn, hf⟩
  by_contra! h
  have := (classification equality_21630 equality_48174 verified hn (Or.inr h.le)).mp hf
  omega

/-- The smallest possible largest prime factor is attained just once. -/
theorem least_cap :
    IsLeast {p | ∃ n, fivePrimes n ∧ f n = n / P n ∧ P n = p} 37 ∧
      ∀ n, fivePrimes n → P n ≤ 37 → (f n = n / P n ↔ n = 48174) := by
  have unique : ∀ n, fivePrimes n → P n ≤ 37 → (f n = n / P n ↔ n = 48174) := by
    intro n hn h
    rw [classification equality_21630 equality_48174 verified hn (Or.inl h)]
    have hne : n ≠ 21630 := by
      rintro rfl
      rw [first_product.2] at h
      omega
    exact or_iff_left hne
  refine ⟨⟨⟨48174, first_cap.1, by rw [first_cap.2, equality_48174], first_cap.2⟩, ?_⟩, unique⟩
  rintro p ⟨n, hn, hf, rfl⟩
  by_contra! h
  rw [(unique n hn h.le).mp hf, first_cap.2] at h
  omega

end Five
end Erdos700

#print axioms Erdos700.Five.classification
#print axioms Erdos700.Five.least_product
#print axioms Erdos700.Five.least_cap
