import Conjectures.RandomCayleyIndependence.ForbiddenSumsStructure

/-!
# Forbidden sums: cost

Per-prime cost accounting for the elementary chain.
-/

open Finset

set_option linter.unusedSectionVars false

namespace RandomCayleyIndependence.ForbiddenSums

lemma lam_le (L m : ℕ) (hL : L + 1 ≤ 2 ^ m) : ∀ d, lam L d ≤ 2 ^ ((m + 1) * d ^ 2) := by
  intro d
  induction d with
  | zero => simp [lam]
  | succ d ih =>
    simp only [lam]
    calc 2 * (L + 1) ^ d * lam L d ≤ 2 * (2 ^ m) ^ d * 2 ^ ((m + 1) * d ^ 2) := by
          gcongr
      _ = 2 ^ (1 + m * d + (m + 1) * d ^ 2) := by
          rw [← pow_mul, pow_add, pow_add]; ring
      _ ≤ 2 ^ ((m + 1) * (d + 1) ^ 2) := by
          apply Nat.pow_le_pow_right (by norm_num)
          nlinarith

lemma list_len_le (w : ℕ) : ∀ l : List ℕ, (∀ p ∈ l, 2 ≤ p) → l.prod ≤ 2 ^ w → l.length ≤ w := by
  have key : ∀ l : List ℕ, (∀ p ∈ l, 2 ≤ p) → 2 ^ l.length ≤ l.prod := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      intro h
      have ha := h a List.mem_cons_self
      have := ih (fun p hp => h p (List.mem_cons_of_mem _ hp))
      simp only [List.length_cons, List.prod_cons, pow_succ]
      calc 2 ^ l.length * 2 = 2 * 2 ^ l.length := by ring
        _ ≤ a * l.prod := Nat.mul_le_mul ha this
  intro l hl hp
  have := (key l hl).trans hp
  exact (Nat.pow_le_pow_iff_right (by norm_num)).1 this

lemma clog_pow_le (p : ℕ) (hp : 2 ≤ p) : 2 ^ Nat.clog 2 p ≤ 2 * p := by
  have h1 : 1 ≤ Nat.clog 2 p := Nat.clog_pos (by norm_num) (by omega)
  have h2 := Nat.pow_pred_clog_lt_self (b := 2) (x := p) (by norm_num) (by omega)
  calc 2 ^ Nat.clog 2 p = 2 * 2 ^ (Nat.clog 2 p).pred := by
        rw [← pow_succ']; congr 1; exact (Nat.succ_pred_eq_of_pos h1).symm
    _ ≤ 2 * p := by omega

lemma list_clog_sum (w : ℕ) : ∀ l : List ℕ, (∀ p ∈ l, 2 ≤ p) → l.prod ≤ 2 ^ w →
    (l.map (Nat.clog 2)).sum ≤ 2 * w := by
  have key : ∀ l : List ℕ, (∀ p ∈ l, 2 ≤ p) →
      2 ^ (l.map (Nat.clog 2)).sum ≤ 2 ^ l.length * l.prod := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      intro h
      have ha := h a List.mem_cons_self
      have := ih (fun p hp => h p (List.mem_cons_of_mem _ hp))
      have hc := clog_pow_le a ha
      simp only [List.map_cons, List.sum_cons, List.length_cons, List.prod_cons, pow_add, pow_succ]
      calc 2 ^ Nat.clog 2 a * 2 ^ (l.map (Nat.clog 2)).sum
          ≤ (2 * a) * (2 ^ l.length * l.prod) := Nat.mul_le_mul hc this
        _ = _ := by ring
  intro l hl hp
  have hlen := list_len_le w l hl hp
  have h1 := key l hl
  have h2 : 2 ^ (l.map (Nat.clog 2)).sum ≤ 2 ^ (2 * w) := by
    calc _ ≤ 2 ^ l.length * l.prod := h1
      _ ≤ 2 ^ w * 2 ^ w := Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) hlen) hp
      _ = 2 ^ (2 * w) := by rw [← pow_add]; ring_nf
  exact (Nat.pow_le_pow_iff_right (by norm_num)).1 h2

lemma sumsq_le (f : ℕ → ℕ) : ∀ l : List ℕ, ((l.map f).map (· ^ 2)).sum ≤ ((l.map f).sum) ^ 2 := by
  intro l
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    nlinarith [Nat.zero_le (f a), Nat.zero_le (l.map f).sum]

/-- Per-prime cost bound. -/
def Acost (m : ℕ) : ℕ := 10 + 3 * m + 8 * m * (16 + 5 * m) ^ 2

/-- Per-prime cost bound, coefficient of the square. -/
def Bcost (m : ℕ) : ℕ := 3 + 128 * m

lemma kel_le (p Lg m : ℕ) (hp : 2 ≤ p) (hm : Nat.clog 2 (Lg + 1) = m) (hLg : 1 ≤ Lg) :
    kel p Lg ≤ Acost m + Bcost m * (Nat.clog 2 p) ^ 2 := by
  have hcp : 1 ≤ Nat.clog 2 p := Nat.clog_pos (by norm_num) (by omega)
  set cp := Nat.clog 2 p with hcpdef
  have hLg2 : Lg + 1 ≤ 2 ^ m := by rw [← hm]; exact Nat.le_pow_clog (by norm_num) _
  have hp2 : p ≤ 2 ^ cp := Nat.le_pow_clog (by norm_num) _
  have hell : ell p Lg ≤ 16 + 5 * m + 4 * cp := by
    unfold ell
    apply Nat.clog_le_of_le_pow
    calc 2 ^ 16 * (Lg + 1) ^ 5 * p ^ 4 ≤ 2 ^ 16 * (2 ^ m) ^ 5 * (2 ^ cp) ^ 4 := by gcongr
      _ = 2 ^ (16 + 5 * m + 4 * cp) := by
        rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add]; ring_nf
  have hlog : Nat.log 2 Lg + 1 ≤ m := by
    have h1 : 2 ^ Nat.log 2 Lg ≤ Lg := Nat.pow_log_le_self 2 (by omega)
    have h2 : 2 ^ Nat.log 2 Lg < 2 ^ m := by omega
    have := (Nat.pow_lt_pow_iff_right (by norm_num)).1 h2
    omega
  have hseed : seedBits p Lg ≤ 4 * (16 + 5 * m + 4 * cp) ^ 2 * m := by
    unfold seedBits
    gcongr
  have hsq : (16 + 5 * m + 4 * cp) ^ 2 ≤ 2 * (16 + 5 * m) ^ 2 + 32 * cp ^ 2 := by
    nlinarith [sq_nonneg (16 + 5 * m - 4 * cp : ℤ)]
  have hcp2 : cp ≤ cp ^ 2 := by
    nlinarith [hcp]
  simp only [kel, Acost, Bcost]
  rw [hm]
  have : 4 * (16 + 5 * m + 4 * cp) ^ 2 * m ≤ 4 * (2 * (16 + 5 * m) ^ 2 + 32 * cp ^ 2) * m := by
    gcongr
  nlinarith [hseed, this, hcp2, Nat.zero_le m]

lemma costList_le (Lg m w : ℕ) (hm : Nat.clog 2 (Lg + 1) = m) (hLg : 1 ≤ Lg) :
    ∀ l : List ℕ, (∀ p ∈ l, p.Prime) → l.prod ≤ 2 ^ w →
      costList Lg l ≤ w * Acost m + 4 * w ^ 2 * Bcost m := by
  intro l hl hprod
  have h2 : ∀ p ∈ l, 2 ≤ p := fun p hp => (hl p hp).two_le
  have hlen := list_len_le w l h2 hprod
  have hsum := list_clog_sum w l h2 hprod
  have key : ∀ l : List ℕ, (∀ p ∈ l, 2 ≤ p) →
      costList Lg l ≤ l.length * Acost m + Bcost m * ((l.map (Nat.clog 2)).map (· ^ 2)).sum := by
    intro l
    induction l with
    | nil => simp [costList]
    | cons a l ih =>
      intro h
      have ha := h a List.mem_cons_self
      have := ih (fun p hp => h p (List.mem_cons_of_mem _ hp))
      have hk := kel_le a Lg m ha hm hLg
      simp only [costList, List.length_cons, List.map_cons, List.sum_cons]
      nlinarith
  have h1 := key l h2
  have h3 := sumsq_le (Nat.clog 2) l
  calc costList Lg l ≤ l.length * Acost m + Bcost m * ((l.map (Nat.clog 2)).map (· ^ 2)).sum := h1
    _ ≤ w * Acost m + Bcost m * ((l.map (Nat.clog 2)).sum) ^ 2 := by
        gcongr
    _ ≤ w * Acost m + Bcost m * (2 * w) ^ 2 := by gcongr
    _ = _ := by ring

end RandomCayleyIndependence.ForbiddenSums
