import Erdos1183.CleanClass
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.GCD.BigOperators

/-!
The cubic coefficient of an observed quartic determines the start
modulo the active product. An extra bin at any site then leaves at
most 1 + g / M possible starts modulo the full product.
-/
namespace Erdos1183.Fast
open Finset

def active (S : Finset ℕ) (d : ℕ) : Finset ℕ := S.filter fun p => ¬ p ∣ d

def modulus (S : Finset ℕ) : ℕ := ∏ p ∈ S, p

theorem active_subset (S : Finset ℕ) (d : ℕ) : active S d ⊆ S := filter_subset _ _

theorem split_modulus {S A : Finset ℕ} (h : A ⊆ S) :
    modulus S = modulus A * inactive S A := by
  unfold modulus inactive
  rw [mul_comm]
  exact (prod_sdiff h).symm

theorem mod_pos {S : Finset ℕ} (h : ∀ p ∈ S, Nat.Prime p) :
    0 < modulus S := Finset.prod_pos fun p hp => (h p hp).pos

theorem active_coprime {S : Finset ℕ} (h : ∀ p ∈ S, Nat.Prime p ∧ 64 ≤ p)
    (d : ℕ) : (modulus (active S d)).Coprime (4 * d^3) := by
  apply Nat.Coprime.prod_left
  intro p hp
  obtain ⟨hs, hd⟩ := mem_filter.mp hp
  obtain ⟨hpr, hb⟩ := h p hs
  have hfour : p.Coprime 4 := hpr.coprime_iff_not_dvd.mpr (by
    intro hdiv
    have := Nat.le_of_dvd (by decide : 0 < 4) hdiv
    omega)
  exact hfour.mul_right ((hpr.coprime_iff_not_dvd.mpr hd).pow_right 3)

variable {Q M V g d x y : ℕ}

/-- The phase derivative of order three is independent of the start. -/
def cubic (Q d : ℕ) (b : ZMod Q) (n : ℕ) : ZMod Q :=
  4 * (d : ZMod Q)^3 * n + b

theorem cubic_recover (hV : V ∣ Q) (hc : V.Coprime (4*d^3))
    {b : ZMod Q} (he : cubic Q d b x = cubic Q d b y) :
    x ≡ y [MOD V] := by
  have h : (4*d^3) * x ≡ (4*d^3) * y [MOD Q] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    push_cast
    exact add_right_cancel he
  exact Nat.ModEq.cancel_left_of_coprime hc (h.of_dvd hV)

def bin (Q M n : ℕ) := M * (n % Q) / Q

def residueTag (V g M x : ℕ) : Fin (g/M+1) :=
  ⟨x / V % (g/M+1), Nat.mod_lt _ (Nat.succ_pos _)⟩

theorem tag_congruence (he : x ≡ y [MOD V])
    (ht : residueTag V g M x = residueTag V g M y) :
    x ≡ y [MOD V*(g/M+1)] := by
  have htag : x/V ≡ y/V [MOD g/M+1] := congrArg Fin.val ht
  have hr : x%V = y%V := he
  have hc := (htag.mul_left' V).add_right (x%V)
  rwa [Nat.div_add_mod, hr, Nat.div_add_mod] at hc

theorem same_bin_lt (hQ : 0 < Q) (he : x / Q = y / Q) : x < y + Q := by
  have hx := (Nat.div_lt_iff_lt_mul hQ).mp (Nat.lt_succ_self (x / Q))
  rw [he, Nat.succ_mul] at hx
  exact hx.trans_le (Nat.add_le_add_right (Nat.div_mul_le_self y Q) _)

theorem tag_bound (hQ : 0 < Q) (hM : 0 < M) (hs : Q = V*g)
    (hb : M*x/Q = M*y/Q) : x < y + V*(g/M+1) := by
  have hg : g < (g/M+1)*M :=
    (Nat.div_lt_iff_lt_mul hM).mp (Nat.lt_succ_self _)
  have h : Q ≤ M * (V*(g/M+1)) := by
    rw [hs, mul_comm M, mul_assoc]
    exact Nat.mul_le_mul_left _ hg.le
  have ht := (same_bin_lt hQ hb).trans_le (Nat.add_le_add_left h (M*y))
  rw [← Nat.mul_add] at ht
  exact Nat.lt_of_mul_lt_mul_left ht

theorem phase_recover (hQ : 0 < Q) (hM : 0 < M) (hs : Q = V*g)
    (h : x ≡ y [MOD V]) (hb : bin Q M x = bin Q M y)
    (ht : residueTag V g M (x % Q) = residueTag V g M (y % Q)) :
    x ≡ y [MOD Q] := by
  have hv : V ∣ Q := ⟨g, hs⟩
  have h' : x%Q ≡ y%Q [MOD V] := by
    unfold Nat.ModEq
    rwa [Nat.mod_mod_of_dvd _ hv, Nat.mod_mod_of_dvd _ hv]
  have hc := tag_congruence h' ht
  exact le_antisymm (hc.le_of_lt_add (tag_bound hQ hM hs hb))
    (hc.symm.le_of_lt_add (tag_bound hQ hM hs hb.symm))

theorem quartic_recover (hQ : 0 < Q) (hM : 0 < M) (hs : Q = V*g)
    (hd : V.Coprime (4*d^3)) (u : ℕ) (b : ZMod Q)
    (he : cubic Q d b x = cubic Q d b y)
    (hb : bin Q M (x + u) = bin Q M (y + u))
    (ht : residueTag V g M ((x+u) % Q) = residueTag V g M ((y+u) % Q)) :
    x ≡ y [MOD Q] := by
  have h := cubic_recover (V := V) ⟨_,hs⟩ hd he
  exact Nat.ModEq.add_right_cancel' u (phase_recover hQ hM hs (h.add_right u) hb ht)

theorem quartic_count (hQ : 0 < Q) (hM : 0 < M) (hs : Q = V*g)
    (hd : V.Coprime (4*d^3)) (u : ℕ) (b c : ZMod Q) (z : ℕ) (T : Finset ℕ)
    (hr : ∀ n ∈ T, n < Q) (hc : ∀ n ∈ T, cubic Q d b n = c)
    (hb : ∀ n ∈ T, bin Q M (n + u) = z) :
    T.card ≤ g/M+1 := by
  let tag (x : ℕ) := residueTag V g M ((x+u) % Q)
  have hi : Set.InjOn tag ↑T := by
    intro x hx y hy ht
    have h : x%Q = y%Q := quartic_recover hQ hM hs hd u b
      ((hc x hx).trans (hc y hy).symm) ((hb x hx).trans (hb y hy).symm) ht
    rwa [Nat.mod_eq_of_lt (hr x hx), Nat.mod_eq_of_lt (hr y hy)] at h
  simpa using card_le_card_of_injOn (t := univ) tag (fun _ _ => mem_univ _) hi

end Erdos1183.Fast
