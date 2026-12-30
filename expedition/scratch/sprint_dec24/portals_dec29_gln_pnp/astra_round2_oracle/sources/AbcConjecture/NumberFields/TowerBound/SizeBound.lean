import AbcConjecture.NumberFields.TowerBound.Bounds
import AbcConjecture.NumberFields.Effective.TowerBound

namespace AbcNumberFields.Tower
open E UniformInequality E.TowerBound

def SizesBelow : Prop := ∀ d t : ℕ, 1 ≤ shape d t ∧ shape d t ≤ 2 ^ (UniformInequality.lN E.Cert.s0 d t + 8) ∧ 1 ≤ size d t ∧ size d t ≤ 2 ^ 2 ^ (8 * shape d t)

theorem below_pow_of_le_two_pow {y c a b j : ℕ} (ha : Below 0 y c a) (hb : b ≤ 2 ^ j) : Below 0 (y + j) c (a ^ b) := by
  have ha' : a ≤ 2 ^ 2 ^ (y + c) := ha
  change a ^ b ≤ 2 ^ 2 ^ (y + j + c)
  refine (Nat.pow_le_pow_left ha' b).trans ?_
  rw [← pow_mul, add_right_comm, pow_add 2 (y + c)]
  exact Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_left _ hb)

theorem mOf_succ_bounds (l : ℕ) : l ≤ Cert.mOf l + 1 ∧ Cert.mOf l + 1 ≤ 2 ^ (l + 7) := by
  have e : Cert.mOf l + 1 = 2 ^ (2 * ((l + 6 + 1) / 2)) := by
    rw [Cert.mOf, Cert.mB, Cert.bC, pow_mul, Nat.sub_add_cancel (Nat.one_le_pow _ _ (by norm_num)),
      show 4 = 2 ^ 2 from rfl]
  rw [e]
  exact ⟨Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right two_pos (by omega)), Nat.pow_le_pow_right two_pos (by omega)⟩

theorem towers_le {d r : ℕ} (hr : 1 ≤ r) (hd : d ≤ r) : (17 + 3 * r ^ 2) * d ≤ 2 ^ (100 * r + 8) := by
  have h₁ : 1 ≤ r ^ 2 := Nat.one_le_pow _ _ hr
  calc (17 + 3 * r ^ 2) * d ≤ 2 ^ 5 * r ^ 2 * r := Nat.mul_le_mul (by omega) hd
    _ = 2 ^ 5 * r ^ 3 := by ring
    _ ≤ 2 ^ 5 * (2 ^ r) ^ 3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left Nat.lt_two_pow_self.le 3)
    _ = 2 ^ (5 + r * 3) := by rw [← pow_mul, ← pow_add]
    _ ≤ 2 ^ (100 * r + 8) := Nat.pow_le_pow_right two_pos (by omega)

theorem below_algebraDegreeBound {d r l S : ℕ} (hl : 20 ≤ l) (hr : r ≤ l) (hd : d ≤ l) (hS : Cert.mOf l + 1 = S) :
    Below 0 (S + 2 * S) 40 (kA d r Cert.s0 l (Cert.mOf l) (Cert.kapOf l)) := by
  have hlS : l ≤ S := hS ▸ (mOf_succ_bounds l).1
  have small : ∀ {y a : ℕ}, a ≤ y → Below 0 y 0 a := fun h => below_of_le (h.trans Nat.lt_two_pow_self.le)
  have n₀ := @below_const 0 S (by omega)
  have n := @below_const 0 (S + 2 * S) (by omega)
  have N := ((n₀ 2).mul (((n₀ 8).mul ((small hS.le).pow 2)).mul
    ((small hlS).add (n₀ (Cert.cA + 2) (by decide))))).add (n₀ 1)
  have κ : Below 0 (S + 2 * S) 20 (Cert.kapOf l + 1) :=
    ((below_pow_of_le_two_pow N (Nat.pow_le_pow_right two_pos (show 2 * Cert.mOf l ≤ 2 * S by omega))).of_le
      (kapE_add_one_le _ _)).mono (by decide)
  have P : Below 0 (S + 2 * S) 2 ((8 * d) ^ (d + 1)) :=
    below_pow_of_le_two_pow ((n₀ 8).mul (small (hd.trans hlS)))
      ((show d + 1 ≤ 2 * S by omega).trans Nat.lt_two_pow_self.le)
  have D : Below 0 (S + 2 * S) 0 d := small (by omega)
  have R : Below 0 (S + 2 * S) 0 r := small (by omega)
  have L : Below 0 (S + 2 * S) 0 l := small (by omega)
  have M : Below 0 (S + 2 * S) 0 (Cert.mOf l + 1) := small (by omega)
  exact ((((n 100).mul D).mul (R.pow 4)).mul ((((n 8).mul (M.pow 2)).mul ((L.add (n Cert.s0 (by decide))).add (n 1))).add
    (P.mul κ))).mono (by decide)

theorem integralCoordDegreeBound_pos₂ (k : ℕ) : 0 < integralCoordDegreeBound k :=
  Nat.mul_pos (by positivity) (Nat.add_pos_right _ (Nat.mul_pos (by norm_num) (Nat.pow_pos k.succ_pos)))

theorem sizesBelow : SizesBelow := by
  intro d t
  have e : lN Cert.s0 d t = 100 * rN d t := by rw [lN, rN, Cert.s0_eq]; ring
  have h1 := two_le_rN d t
  have h2 := rN_ge d t
  rw [shape, size, kOf]
  generalize lN Cert.s0 d t = l at e ⊢
  generalize rN d t = r at e h1 h2 ⊢
  obtain ⟨m₁, m₂⟩ := mOf_succ_bounds l
  have K := below_algebraDegreeBound (d := d) (r := r) (l := l) (by omega) (by omega) (by omega) rfl
  have O : _ ≤ 2 ^ 2 ^ (_ + _) := (below_integralCoordDegreeBound (by omega) K.rebase).mono (c' := 100) (by decide)
  exact ⟨le_max_of_le_right (by omega), max_le (e ▸ towers_le (by omega) (by omega))
    (m₂.trans (Nat.pow_le_pow_right two_pos (by omega))), integralCoordDegreeBound_pos₂ _,
    O.trans (Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos (by omega)))⟩

end AbcNumberFields.Tower
