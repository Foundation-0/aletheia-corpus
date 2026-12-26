/- Reading edition
Establishes elementary inequalities for iterates of a fast growth function, including
closure under sums, products, powers and factorials, and assembles explicit level bounds
needed for imported estimates.
-/

import P.GeometricBounds.C.ConeHeightDescentRequirements
import P.GeometricBounds.S.SpecializedFrameHeightsAndDiscriminants

namespace ArithmeticCore.MilnorWood2.Cone.GrowthIterateBounds
open ArithmeticCore.V.Vojta

private theorem self_lt_growth6 {G : ℕ → ℕ} (hG : Good G) (b : ℕ) : b < G b := by
  have : b + 2 ≤ (b + 2) ^ (b + 2) := Nat.le_self_pow (by omega) _
  have := hG.2 b; omega

private theorem self_le_iterate10 {G : ℕ → ℕ} (hG : Good G) (i b : ℕ) : b ≤ G^[i] b := by
  induction i with
  | zero => exact le_rfl
  | succ i ih => rw [Function.iterate_succ_apply']; exact ih.trans (self_lt_growth6 hG _).le

private theorem iterate_le_iterate_of_le_of_le7 {G : ℕ → ℕ} (hG : Good G) {i j b b' : ℕ} (hij : i ≤ j) (hb : b ≤ b') :
    G^[i] b ≤ G^[j] b' := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [Function.iterate_add_apply]
  exact hG.1.iterate i (hb.trans (self_le_iterate10 hG k b'))

private theorem le_iterate_of_le_iterate_of_le5 {G : ℕ → ℕ} (hG : Good G) {i j b x : ℕ} (hx : x ≤ G^[i] b) (hij : i ≤ j) : x ≤ G^[j] b :=
  hx.trans (iterate_le_iterate_of_le_of_le7 hG hij le_rfl)

private theorem pow_le_iterate_succ_of_add_two {G : ℕ → ℕ} (hG : Good G) {i b x y : ℕ} (hx : x ≤ G^[i] b + 2) (hy : y ≤ G^[i] b + 2) :
    x ^ y ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  exact ((Nat.pow_le_pow_left hx y).trans (Nat.pow_le_pow_right (by omega) hy)).trans (hG.2 _)

private theorem pow_le_iterate_succ8 {G : ℕ → ℕ} (hG : Good G) {i b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[i] b) :
    x ^ y ≤ G^[i + 1] b := pow_le_iterate_succ_of_add_two hG (by omega) (by omega)

private theorem mul_le_iterate_succ11 {G : ℕ → ℕ} (hG : Good G) {i b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[i] b) :
    x * y ≤ G^[i + 1] b :=
  le_trans (by nlinarith [Nat.mul_le_mul hx hy]) (pow_le_iterate_succ_of_add_two hG (i := i) (b := b) (y := 2) le_rfl (by omega))

private theorem add_le_iterate_succ11 {G : ℕ → ℕ} (hG : Good G) {i b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[i] b) :
    x + y ≤ G^[i + 1] b :=
  le_trans (by nlinarith) (pow_le_iterate_succ_of_add_two hG (i := i) (b := b) (y := 2) le_rfl (by omega))

private theorem factorial_le_iterate_succ4 {G : ℕ → ℕ} (hG : Good G) {i b x : ℕ} (hx : x ≤ G^[i] b) :
    x.factorial ≤ G^[i + 1] b :=
  x.factorial_le_pow.trans (pow_le_iterate_succ8 hG hx hx)

private theorem growth_le_iterate_succ5 {G : ℕ → ℕ} (hG : Good G) {i b x : ℕ} (hx : x ≤ G^[i] b) : G x ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  exact hG.1 hx

private theorem add_five_le_growth {G : ℕ → ℕ} (hG : Good G) {s : ℕ} (hs : 1 ≤ s) : s + 5 ≤ G s := by
  refine le_trans ?_ (hG.2 s)
  have h2 : (s + 2) ^ 2 ≤ (s + 2) ^ (s + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  nlinarith

theorem import_level_bounds {G : ℕ → ℕ} (hG : Good G) {Q : System} {s n i : ℕ} (hQ : Q.Size2 s) (hn : n ≤ s)
    (hi : i ≤ (n + 3) * Q.W) (hW : 0 < Q.W) :
    0 < (s * ((n + 5) * Q.E + 1) * Q.valuationExponent s + (n + 5) * Q.E + 1) * Q.W ∧
    0 < (s * ((n + 5) * Q.E + 1) * Q.valuationExponent s + i) * Q.W ∧
    s * ((s * ((n + 5) * Q.E + 1) * Q.valuationExponent s + (n + 5) * Q.E + 1) * Q.W) ≤
      (s + 1) * ((s * ((n + 5) * Q.E + 1) * Q.valuationExponent s + i) * Q.W) ∧
    (s * ((n + 5) * Q.E + 1) * Q.valuationExponent s + (n + 5) * Q.E + 1) * Q.W ≤ G^[10] s ∧
    G (s + Q.W + (s * ((n + 5) * Q.E + 1) * Q.valuationExponent s + i) * Q.W) ≤ G^[10] s ∧
    ∀ L ≤ G^[11] s, (s * ((n + 5) * Q.E + 1) * Q.valuationExponent s + (n + 5) * Q.E + 1) * Q.W * L +
      (s * ((n + 5) * Q.E + 1) * Q.valuationExponent s + i) * Q.W * L + L ≤ G^[14] s := by
  obtain ⟨hQBound, -⟩ := hQ
  have hWs : Q.W ≤ s := by omega
  have hNLe : Q.N ≤ s := by omega
  have hELe : Q.E ≤ s := by omega
  have hs1 : 1 ≤ s := by omega
  have hPos : 0 < Q.valuationExponent s := Nat.mul_pos hW (Nat.factorial_pos _)
  set K := (n + 5) * Q.E + 1 with hK
  set lv := Q.valuationExponent s with hlv
  have hsLe : s + 5 ≤ G^[1] s := add_five_le_growth hG hs1
  have l1 : ∀ x, x ≤ s + 5 → x ≤ G^[1] s := fun x hx => hx.trans hsLe
  have hA1 : (Q.N + 1) ^ (s + 1) ≤ G^[2] s := pow_le_iterate_succ8 hG (l1 _ (by omega)) (l1 _ (by omega))
  have hA2 : (Q.N + 1) ^ (s + 1) * (s + 1) ≤ G^[3] s := mul_le_iterate_succ11 hG hA1 (le_iterate_of_le_iterate_of_le5 hG (l1 _ (by omega)) (by norm_num))
  have hFactLe : ((Q.N + 1) ^ (s + 1) * (s + 1)).factorial ≤ G^[4] s := factorial_le_iterate_succ4 hG hA2
  have hL : lv ≤ G^[5] s := mul_le_iterate_succ11 hG (le_iterate_of_le_iterate_of_le5 hG (l1 _ (by omega)) (by norm_num)) hFactLe
  have hK1 : (n + 5) * Q.E ≤ G^[2] s := mul_le_iterate_succ11 hG (l1 _ (by omega)) (l1 _ (by omega))
  have hK2 : K ≤ G^[3] s := add_le_iterate_succ11 hG hK1 (le_iterate_of_le_iterate_of_le5 hG (l1 _ (by omega)) (by norm_num))
  have hsKLe : s * K ≤ G^[4] s := mul_le_iterate_succ11 hG (le_iterate_of_le_iterate_of_le5 hG (l1 _ (by omega)) (by norm_num)) hK2
  have hsKLLe : s * K * lv ≤ G^[6] s := mul_le_iterate_succ11 hG (le_iterate_of_le_iterate_of_le5 hG hsKLe (by norm_num)) hL
  have hM1 : s * K * lv + (n + 5) * Q.E + 1 ≤ G^[7] s := by
    have := add_le_iterate_succ11 hG hsKLLe (le_iterate_of_le_iterate_of_le5 hG hK2 (by norm_num))
    rw [hK] at this; omega
  have hM : (s * K * lv + (n + 5) * Q.E + 1) * Q.W ≤ G^[8] s :=
    mul_le_iterate_succ11 hG hM1 (le_iterate_of_le_iterate_of_le5 hG (l1 _ (by omega)) (by norm_num))
  have hiLe : i ≤ G^[6] s := le_iterate_of_le_iterate_of_le5 hG (hi.trans (mul_le_iterate_succ11 hG (l1 _ (by omega)) (l1 _ (by omega)))) (by norm_num)
  have he : (s * K * lv + i) * Q.W ≤ G^[8] s :=
    mul_le_iterate_succ11 hG (add_le_iterate_succ11 hG hsKLLe hiLe) (le_iterate_of_le_iterate_of_le5 hG (l1 _ (by omega)) (by norm_num))
  have hSumIterateBound2 : s + Q.W + (s * K * lv + i) * Q.W ≤ G^[9] s :=
    add_le_iterate_succ11 hG (le_iterate_of_le_iterate_of_le5 hG (add_le_iterate_succ11 hG (l1 _ (by omega)) (l1 _ (by omega))) (by norm_num)) he
  refine ⟨Nat.mul_pos (by omega) hW, Nat.mul_pos ?_ hW, ?_, le_iterate_of_le_iterate_of_le5 hG hM (by norm_num), growth_le_iterate_succ5 hG hSumIterateBound2, ?_⟩
  · have : 0 < s * K * lv := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) hPos
    omega
  · have h1 : s * K ≤ s * K * lv := Nat.le_mul_of_pos_right _ hPos
    have h2 : s * (s * K * lv + (n + 5) * Q.E + 1) ≤ (s + 1) * (s * K * lv + i) := by
      have : s * (s * K * lv + (n + 5) * Q.E + 1) = s * (s * K * lv) + s * K := by rw [hK]; ring
      rw [this]; nlinarith
    calc s * ((s * K * lv + (n + 5) * Q.E + 1) * Q.W) = s * (s * K * lv + (n + 5) * Q.E + 1) * Q.W := by ring
      _ ≤ (s + 1) * (s * K * lv + i) * Q.W := Nat.mul_le_mul_right _ h2
      _ = (s + 1) * ((s * K * lv + i) * Q.W) := by ring
  · intro L hL2
    have hMGrowth := le_iterate_of_le_iterate_of_le5 hG hM (show 8 ≤ 11 by norm_num)
    have hIterateMono := le_iterate_of_le_iterate_of_le5 hG he (show 8 ≤ 11 by norm_num)
    have := add_le_iterate_succ11 hG (add_le_iterate_succ11 hG (mul_le_iterate_succ11 hG hMGrowth hL2) (mul_le_iterate_succ11 hG hIterateMono hL2)) (le_iterate_of_le_iterate_of_le5 hG hL2 (show 11 ≤ 13 by norm_num))
    exact this

end ArithmeticCore.MilnorWood2.Cone.GrowthIterateBounds
