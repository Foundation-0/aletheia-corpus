/- Reading edition
Develops arithmetic rules for bounds of the form x + 2 ≤ 2^(2^z) and combines them with
explicit estimates for the cut parameters.
-/

import P.Arithmetic.W.WittSubstitutionFiltrationLemmas
import P.Arithmetic.W.WittInverseWeightClearingCondition
import P.Vojta.P.ProductBoundForGrowthIterates

namespace ArithmeticCore.FixedDegree2.SmallParameterEstimate.CutParameters

def TowerConstants2 (z x : ℕ) : Prop := x + 2 ≤ 2 ^ 2 ^ z

theorem double_exp_mul_self (z : ℕ) : 2 ^ 2 ^ z * 2 ^ 2 ^ z = 2 ^ 2 ^ (z + 1) := by
  rw [pow_succ 2 z, mul_two, pow_add]

theorem TowerConstants2.mono {z z' x : ℕ} (h : TowerConstants2 z x) (hz : z ≤ z') : TowerConstants2 z' x :=
  h.trans (Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos hz))

theorem TowerConstants2.of_le2 {z x y : ℕ} (h : TowerConstants2 z x) (hy : y ≤ x) : TowerConstants2 z y :=
  (Nat.add_le_add_right hy 2).trans h

theorem TowerConstants2.add {z a b : ℕ} (ha : TowerConstants2 z a) (hb : TowerConstants2 z b) : TowerConstants2 (z + 1) (a + b) := by
  unfold TowerConstants2 at *
  calc a + b + 2 ≤ (a + 2) * (b + 2) := by nlinarith
    _ ≤ 2 ^ 2 ^ z * 2 ^ 2 ^ z := Nat.mul_le_mul ha hb
    _ = 2 ^ 2 ^ (z + 1) := double_exp_mul_self          z

theorem TowerConstants2.mul {z a b : ℕ} (ha : TowerConstants2 z a) (hb : TowerConstants2 z b) : TowerConstants2 (z + 1) (a * b) := by
  unfold TowerConstants2 at *
  calc a * b + 2 ≤ (a + 2) * (b + 2) := by nlinarith
    _ ≤ 2 ^ 2 ^ z * 2 ^ 2 ^ z := Nat.mul_le_mul ha hb
    _ = 2 ^ 2 ^ (z + 1) := double_exp_mul_self          z

theorem TowerConstants2.pow {z a e w : ℕ} (ha : TowerConstants2 z a) (he : e + 2 ≤ 2 ^ w) : TowerConstants2 (z + w) (a ^ e) := by
  unfold TowerConstants2 at *
  have h1 : a ^ e ≤ (a + 2) ^ e := Nat.pow_le_pow_left (by omega) e
  have h2 : 1 ≤ (a + 2) ^ e := Nat.one_le_pow _ _ (by omega)
  have h3 : 4 ≤ (a + 2) ^ 2 := by nlinarith
  calc a ^ e + 2 ≤ (a + 2) ^ e * 4 := by omega
    _ ≤ (a + 2) ^ e * (a + 2) ^ 2 := Nat.mul_le_mul_left _ h3
    _ = (a + 2) ^ (e + 2) := (pow_add _ _ _).symm
    _ ≤ (2 ^ 2 ^ z) ^ (e + 2) := Nat.pow_le_pow_left ha _
    _ ≤ (2 ^ 2 ^ z) ^ 2 ^ w := Nat.pow_le_pow_right (by positivity) he
    _ = 2 ^ 2 ^ (z + w) := by rw [← pow_mul, ← pow_add]

theorem TowerConstants2.of_le_pow_two {z a X : ℕ} (ha : a ≤ 2 ^ X) (hX : 1 ≤ X) (hz : X + 1 ≤ 2 ^ z) :
    TowerConstants2 z a := by
  unfold TowerConstants2
  have h2 : 2 ≤ 2 ^ X := by simpa using Nat.pow_le_pow_right two_pos hX
  calc a + 2 ≤ 2 ^ X + 2 ^ X := by omega
    _ = 2 ^ (X + 1) := by rw [pow_succ, mul_two]
    _ ≤ 2 ^ 2 ^ z := Nat.pow_le_pow_right two_pos hz

theorem succ_le_two_pow3 (n : ℕ) : n + 1 ≤ 2 ^ n := Nat.lt_two_pow_self

theorem four_mul_cube_lt_two_pow {n : ℕ} (hn : 20 ≤ n) : 4 * n ^ 3 < 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have h1 : 20 * n ^ 2 ≤ n ^ 3 := by rw [pow_succ n 2]; nlinarith
    have h2 : 20 * n ≤ n ^ 2 := by nlinarith
    calc 4 * (n + 1) ^ 3 ≤ 2 * (4 * n ^ 3) := by nlinarith
      _ < 2 * 2 ^ n := by omega
      _ = 2 ^ (n + 1) := by ring

theorem two_pow_mul_factorial_le_two_pow {s K : ℕ} (hs : s ≤ K) :
    2 ^ s * (s + 2).factorial ≤ 2 ^ (K + (K + 1) * (K + 2)) := by
  rw [pow_add]
  refine Nat.mul_le_mul (Nat.pow_le_pow_right two_pos hs) ?_
  calc (s + 2).factorial ≤ (K + 2).factorial := Nat.factorial_le (by omega)
    _ ≤ (K + 2) ^ (K + 2) := Nat.factorial_le_pow _
    _ ≤ (2 ^ (K + 1)) ^ (K + 2) := Nat.pow_le_pow_left (succ_le_two_pow3 _) _
    _ = 2 ^ ((K + 1) * (K + 2)) := (pow_mul _ _ _).symm

theorem twelve_le_two_pow_mul_factorial {s : ℕ} (hs : 0 < s) : 12 ≤ 2 ^ s * (s + 2).factorial := by
  have h1 : 2 ≤ 2 ^ s := by simpa using Nat.pow_le_pow_right two_pos hs
  have h2 : Nat.factorial 3 ≤ (s + 2).factorial := Nat.factorial_le (by omega)
  have h3 : Nat.factorial 3 = 6 := rfl
  nlinarith

theorem cut_parameter_lower_bounds {K k L s r yAux l : ℕ} (hk : 0 < k) (hs : 0 < s) (hr : 0 < r) (hK : s + r ≤ K)
    (hyA : yAux = 2 * L + 40 * (K + 1) ^ 2)
    (hl : l = 80 * k * (K + 1) ^ 4 * (2 ^ s * (s + 2).factorial) * yAux) :
    12 ≤ 2 ^ s * (s + 2).factorial ∧ 2 ≤ K ∧ 40 * (K + 1) ^ 2 ≤ yAux ∧ 80 * (K + 1) ^ 4 * yAux ≤ l ∧
      K * (10 * K + 15 + yAux) + 1 ≤ l ∧ yAux + 4 ≤ l ∧ K * K ≤ l ∧ 20 ≤ l := by
  have hSPos4 := twelve_le_two_pow_mul_factorial hs
  have hYLower7 : 40 * (K + 1) ^ 2 ≤ yAux := by omega
  have hSuccLePow4 : K + 1 ≤ (K + 1) ^ 4 := by
    calc K + 1 = (K + 1) ^ 1 := (pow_one _).symm
      _ ≤ (K + 1) ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hsq : K + 1 ≤ (K + 1) ^ 2 := by nlinarith
  have hLLower5 : 80 * (K + 1) ^ 4 * yAux ≤ l := by
    rw [hl]
    calc 80 * (K + 1) ^ 4 * yAux = 80 * 1 * (K + 1) ^ 4 * 1 * yAux := by ring
      _ ≤ 80 * k * (K + 1) ^ 4 * (2 ^ s * (s + 2).factorial) * yAux := by    gcongr; all_goals omega
  clear hl
  have h10KLe : 10 * K + 15 ≤ yAux := by nlinarith
  have h1 : K * (10 * K + 15 + yAux) ≤ K * (2 * yAux) := Nat.mul_le_mul_left _ (by omega)
  have h2 : K * (2 * yAux) + 1 ≤ 80 * (K + 1) ^ 4 * yAux := by nlinarith
  have h3 : yAux ≤ (K + 1) ^ 4 * yAux := Nat.le_mul_of_pos_left _ (by positivity)
  have h4 : K * K ≤ yAux := by nlinarith
  refine ⟨hSPos4, by omega, hYLower7, hLLower5, by omega, by linarith, by linarith, by linarith⟩

theorem succ_sq_le_two_pow_double (l : ℕ) : (l + 1) ^ 2 ≤ 2 ^ (2 * l) :=
  calc (l + 1) ^ 2 ≤ (2 ^ l) ^ 2 := Nat.pow_le_pow_left (succ_le_two_pow3 l) 2
    _ = 2 ^ (2 * l) := by rw [← pow_mul, mul_comm]

theorem W_add_two_le_two_pow {K l W : ℕ} (hKLeL : K ≤ l) (hPowerLowerBound : 10 * K + 10 ≤ l)
    (hW : W = K * 2 ^ l * (l + 10 * K + 10)) :
    W + 2 ≤ 2 ^ (3 * l + 1) := by
  have h1 : K * (l + 10 * K + 10) + 2 ≤ 2 * (l + 1) ^ 2 := by nlinarith
  have hp : 1 ≤ 2 ^ l := Nat.one_le_two_pow
  have h2 : W + 2 ≤ 2 ^ l * (K * (l + 10 * K + 10) + 2) := by
    have e : W = 2 ^ l * (K * (l + 10 * K + 10)) := by rw [hW]; ring
    generalize K * (l + 10 * K + 10) = X at e ⊢
    generalize 2 ^ l = P at e hp ⊢
    subst e
    nlinarith only [hp]
  calc W + 2 ≤ 2 ^ l * (K * (l + 10 * K + 10) + 2) := h2
    _ ≤ 2 ^ l * (2 * 2 ^ (2 * l)) := Nat.mul_le_mul_left _
        (h1.trans (by have := succ_sq_le_two_pow_double l; omega))
    _ = 2 ^ (3 * l + 1) := by ring

theorem two_pow_mul_le_W {K l W : ℕ} (hK : 1 ≤ K) (hW : W = K * 2 ^ l * (l + 10 * K + 10)) :
    2 ^ l * l ≤ W := by
  rw [hW]
  calc 2 ^ l * l = 1 * 2 ^ l * l := by ring
    _ ≤ K * 2 ^ l * (l + 10 * K + 10) := by gcongr; all_goals omega

theorem cut_degree_sum_le_two_pow_aux {K k L s yAux l : ℕ} (hKLePowL : k ≤ 2 ^ L) (hsK : s ≤ K) (hK : 2 ≤ K)
    (hF : 12 ≤ 2 ^ s * (s + 2).factorial)
    (hyA : yAux = 2 * L + 40 * (K + 1) ^ 2)
    (hl : l = 80 * k * (K + 1) ^ 4 * (2 ^ s * (s + 2).factorial) * yAux) :
    (K + 1) * (3 * l + 2 ^ L + 10 * K + 30) ≤ 2 ^ yAux := by
  generalize hF' : 2 ^ s * (s + 2).factorial = F at hF hl
  have hFLe : F ≤ 2 ^ (K + (K + 1) * (K + 2)) := hF' ▸ two_pow_mul_factorial_le_two_pow hsK
  generalize hP : 2 ^ L = P at hKLePowL
  have hLSuccLeP : L + 1 ≤ P := hP ▸ succ_le_two_pow3 L
  have hsq : 1 ≤ (K + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
  have hYUpper2 : yAux ≤ 42 * (K + 1) ^ 2 * P := by rw [hyA]; nlinarith
  have hlb : l ≤ 3360 * ((K + 1) ^ 6 * F) * (P * P) := by
    rw [hl]
    calc 80 * k * (K + 1) ^ 4 * F * yAux ≤
          80 * P * (K + 1) ^ 4 * F * (42 * (K + 1) ^ 2 * P) := by gcongr
      _ = 3360 * ((K + 1) ^ 6 * F) * (P * P) := by ring
  have h6 : K + 1 ≤ (K + 1) ^ 6 := by
    calc K + 1 = (K + 1) ^ 1 := (pow_one _).symm
      _ ≤ (K + 1) ^ 6 := Nat.pow_le_pow_right (by omega) (by norm_num)
  generalize hG : (K + 1) ^ 6 * F = G at hlb
  have h41KLe : 41 * (K + 1) + 1 ≤ 41 * G := by rw [← hG]; nlinarith
  have hP1 : 1 ≤ P := by omega
  have hA : P ≤ P * P := Nat.le_mul_of_pos_right _ hP1
  have hA1 : 1 ≤ P * P := by nlinarith
  have hsum : 3 * l + P + 10 * K + 30 ≤ 10121 * G * (P * P) := by nlinarith
  have hBigLe : 10121 * (K + 1) ^ 7 * F ≤ 2 ^ (40 * (K + 1) ^ 2) := by
    have h1 : (K + 1) ^ 7 ≤ 2 ^ (7 * K) := by
      rw [pow_mul']; exact Nat.pow_le_pow_left (succ_le_two_pow3 K) 7
    calc 10121 * (K + 1) ^ 7 * F ≤ 2 ^ 14 * 2 ^ (7 * K) * 2 ^ (K + (K + 1) * (K + 2)) := by
          gcongr; norm_num
      _ = 2 ^ (14 + 7 * K + (K + (K + 1) * (K + 2))) := by rw [← pow_add, ← pow_add]
      _ ≤ 2 ^ (40 * (K + 1) ^ 2) := Nat.pow_le_pow_right two_pos (by nlinarith)
  calc (K + 1) * (3 * l + P + 10 * K + 30) ≤ (K + 1) * (10121 * G * (P * P)) :=
        Nat.mul_le_mul_left _ hsum
    _ = 10121 * (K + 1) ^ 7 * F * (P * P) := by rw [← hG]; ring
    _ ≤ 2 ^ (40 * (K + 1) ^ 2) * (P * P) := Nat.mul_le_mul_right _ hBigLe
    _ = 2 ^ yAux := by rw [hyA, ← hP, ← pow_add, ← pow_add]; ring_nf

theorem cut_parameter_bounds {K k L s r yAux l D W T hExtra6 : ℕ} (hk : 0 < k) (hKLePowL : k ≤ 2 ^ L) (hs : 0 < s)
    (hr : 0 < r)
    (hK : s + r ≤ K) (hyA : yAux = 2 * L + 40 * (K + 1) ^ 2)
    (hl : l = 80 * k * (K + 1) ^ 4 * (2 ^ s * (s + 2).factorial) * yAux) (hD : D = l + 10 * K + 10)
    (hW : W = K * 2 ^ l * (l + 10 * K + 10)) (hT : T = l + K * (10 * K + 15 + yAux) + 1)
    (hGateDef : hExtra6 = K * (K * (10 * K + 15 + yAux) + yAux + 5) + 3) :
    1 ≤ K ∧ yAux + 4 ≤ l ∧ D + 1 ≤ T ∧ T ≤ W ∧ (K + 1) ^ K ≤ W ∧ r * T + 3 ≤ r * (l - yAux - 4) + hExtra6 ∧
      20 * k * (K + 1) ^ 2 * (2 ^ s * (s + 2).factorial * (hExtra6 + 12 * (K + 1))) ≤ T ∧
      2 * (s + r) ^ 2 * (D + 1) < 2 ^ l ∧ (K + 1) * (3 * l + 2 ^ L + 10 * K + 30) ≤ 2 ^ yAux := by
  obtain ⟨hSPos4, hK2, hYLower7, hLLower5, hFifth3, hSixthBound, hSubset17, hSixth6⟩ := cut_parameter_lower_bounds (L := L) hk hs hr hK hyA hl
  have hKLeL : K ≤ l := by nlinarith only [hSubset17, hK2]
  have hp2 : 2 ≤ 2 ^ l := by simpa using Nat.pow_le_pow_right two_pos (show 1 ≤ l by omega)
  have hWl := two_pow_mul_le_W (by omega) hW
  refine ⟨by omega, hSixthBound, ?_, ?_, ?_, ?_, ?_, ?_,
    cut_degree_sum_le_two_pow_aux hKLePowL (by omega) hK2 hSPos4 hyA hl⟩
  · rw [hD, hT]; nlinarith only [hK2, Nat.zero_le (K * yAux), Nat.zero_le (K * K)]
  · calc T ≤ 2 * l := by rw [hT]; linarith only [hFifth3]
      _ ≤ 2 ^ l * l := Nat.mul_le_mul_right _ hp2
      _ ≤ W := hWl
  · calc (K + 1) ^ K ≤ (2 ^ K) ^ K := Nat.pow_le_pow_left (succ_le_two_pow3 K) K
      _ = 2 ^ (K * K) := (pow_mul _ _ _).symm
      _ ≤ 2 ^ l := Nat.pow_le_pow_right two_pos hSubset17
      _ ≤ 2 ^ l * l := Nat.le_mul_of_pos_right _ (by omega)
      _ ≤ W := hWl
  · obtain ⟨l', hl'⟩ : ∃ l', l = l' + (yAux + 4) := ⟨l - (yAux + 4), by omega⟩
    have hθ : l - yAux - 4 = l' := by omega
    have hrLeK : r ≤ K := by omega
    have := Nat.mul_le_mul_right (K * (10 * K + 15 + yAux) + yAux + 5) hrLeK
    rw [hT, hθ, hGateDef, hl']
    nlinarith only [this]
  · have h1 : hExtra6 + 12 * (K + 1) ≤ 4 * (K + 1) ^ 2 * yAux := by rw [hGateDef]; nlinarith
    calc 20 * k * (K + 1) ^ 2 * (2 ^ s * (s + 2).factorial * (hExtra6   + 12 * (K + 1)))
        ≤ 20 * k * (K + 1) ^ 2 * (2 ^ s * (s + 2).factorial *           (4 * (K + 1) ^ 2 * yAux)) := by gcongr
      _ = l := by rw [hl]; ring
      _ ≤ T := by omega
  · calc 2 * (s + r) ^ 2 * (D + 1) ≤ 2 * l ^ 2 * (2 * l) := by
          have hPowerLowerBound : 10 * K + 15 ≤ l := by
            nlinarith only [hFifth3, hK2, Nat.zero_le (K * K), Nat.zero_le (K * yAux)]
          gcongr
          · omega
          · omega
      _ = 4 * l ^ 3 := by ring
      _ < 2 ^ l := four_mul_cube_lt_two_pow hSixth6

theorem TowerConstants2.val_add_le {z z' a b : ℕ} (ha : TowerConstants2 z a) (hb : TowerConstants2 z' b) (hz : z' ≤ z) :
    TowerConstants2 (z + 1) (a + b) :=
  ha.add (hb.mono hz)

theorem succ_le_two_pow_of_exponent_le {X a z : ℕ} (h : X + 1 ≤ 2 ^ a) (ha : a ≤ z) : X + 1 ≤ 2 ^ z :=
  h.trans (Nat.pow_le_pow_right two_pos ha)

theorem add_le_two_pow_add {a b x y : ℕ} (ha : a ≤ 2 ^ x) (hb : b ≤ 2 ^ y) (hTwoLeA : 2 ≤ a)
    (hb2 : 2 ≤ b) :
    a + b ≤ 2 ^ (x + y) := by
  rw [pow_add]
  nlinarith

theorem Y_add_two_le_two_pow {K l D W Y : ℕ} (hK : 1 ≤ K) (hDPow : D + 5 ≤ 2 ^ l)
    (hWPlusTwo : W + 2 ≤ 2 ^ (3 * l + 1))
    (hY : Y = (2 ^ l + 1) * (11 * ((K + 1) * (D + 2)) ^ 3) +
      ((W + 2) ^ (4 * K) + 1) * ((K + 2) ^ 3 + (K + 2) * (5 * (K + 1) ^ 2)) + K * (K + 1)) :
    Y + 2 ≤ 2 ^ (12 * K * l + 7 * K + 9) := by
  have hK1 : K + 1 ≤ 2 ^ K := succ_le_two_pow3 K
  have hK2 : K + 2 ≤ 2 ^ (K + 1) := by rw [pow_succ]; omega
  have hProdLePow : (2 ^ l + 1) * (11 * ((K + 1) * (D + 2)) ^ 3) ≤ 2 ^ (12 * K * l + 7 * K + 7) := by
    have h1 : 2 ^ l + 1 ≤ 2 ^ (l + 1) := by
      rw [pow_succ]; have := Nat.one_le_two_pow (n := l); omega
    have h2 : (K + 1) * (D + 2) ≤ 2 ^ (K + l) := by
      rw [pow_add]; exact Nat.mul_le_mul hK1 (by omega)
    calc (2 ^ l + 1) * (11 * ((K + 1) * (D + 2)) ^ 3) ≤
          2 ^ (l + 1) * (2 ^ 4 * (2 ^ (K + l)) ^ 3) := by
          gcongr; norm_num
      _ = 2 ^ (4 * l + 3 * K + 5) := by rw [← pow_mul, ← pow_add, ← pow_add]; ring_nf
      _ ≤ 2 ^ (12 * K * l + 7 * K + 7) := Nat.pow_le_pow_right two_pos (by nlinarith)
  have hBigProdLe : ((W + 2) ^ (4 * K) + 1) * ((K + 2) ^ 3 + (K + 2) * (5 * (K + 1) ^ 2)) ≤
      2 ^ (12 * K * l + 7 * K + 7) := by
    have h1 : (W + 2) ^ (4 * K) + 1 ≤ 2 ^ ((3 * l + 1) * (4 * K) + 1) := by
      have : (W + 2) ^ (4 * K) ≤ 2 ^ ((3 * l + 1) * (4 * K)) :=
        calc (W + 2) ^ (4 * K) ≤ (2 ^ (3 * l + 1)) ^ (4 * K) := Nat.pow_le_pow_left hWPlusTwo _
          _ = 2 ^ ((3 * l + 1) * (4 * K)) := (pow_mul _ _ _).symm
      have h' := Nat.one_le_two_pow (n := (3 * l + 1) * (4 * K))
      rw [pow_succ]; omega
    have h2 : (K + 2) ^ 3 + (K + 2) * (5 * (K + 1) ^ 2) ≤ 2 ^ (3 * K + 6) := by
      have h3 : (K + 2) ^ 3 ≤ 2 ^ (3 * K + 3) := by
        rw [show 3 * K + 3 = (K + 1) * 3 by ring, pow_mul]; exact Nat.pow_le_pow_left hK2 3
      have h4 : (K + 2) * (5 * (K + 1) ^ 2) ≤ 5 * (K + 2) ^ 3 := by nlinarith
      calc (K + 2) ^ 3 + (K + 2) * (5 * (K + 1) ^ 2) ≤ 2 ^ 3 * 2 ^ (3 * K + 3) := by omega
        _ = 2 ^ (3 * K + 6) := by rw [← pow_add]; ring_nf
    calc ((W + 2) ^ (4 * K) + 1) * ((K + 2) ^ 3 + (K + 2) * (5 * (K + 1) ^ 2))
        ≤ 2 ^ ((3 * l + 1) * (4 * K) + 1) * 2 ^ (3 * K + 6) := Nat.mul_le_mul h1 h2
      _ = 2 ^ (12 * K * l + 7 * K + 7) := by rw [← pow_add]; ring_nf
  have hKSqLePow : K * (K + 1) ≤ 2 ^ (12 * K * l + 7 * K + 7) := by
    calc K * (K + 1) ≤ 2 ^ K * 2 ^ K := Nat.mul_le_mul (by omega) hK1
      _ = 2 ^ (2 * K) := by rw [← pow_add]; ring_nf
      _ ≤ 2 ^ (12 * K * l + 7 * K + 7) := Nat.pow_le_pow_right two_pos (by omega)
  have hE : 2 ≤ 2 ^ (12 * K * l + 7 * K + 7) := by
    simpa using Nat.pow_le_pow_right two_pos (show 1 ≤ 12 * K * l + 7 * K + 7 by omega)
  calc Y + 2 ≤ 4 * 2 ^ (12 * K * l + 7 * K + 7) := by omega
    _ = 2 ^ (12 * K * l + 7 * K + 9) := by
      rw [show 12 * K * l + 7 * K + 9 = (12 * K * l + 7 * K + 7) + 2 from (by ring),
        pow_add 2 (12 * K * l + 7 * K + 7) 2]
      ring

theorem combined_exponent_le_tower_bound {K k L s yAux l : ℕ} (hk : 0 < k) (hyA : yAux = 2 * L + 40 * (K + 1) ^ 2)
    (hl : l = 80 * k * (K + 1) ^ 4 * (2 ^ s * (s + 2).factorial) * yAux) :
    163 * l + L + 826 + (12 * K * l + 7 * K + 9) * 10 ^ 20 ≤ mainScaleExponent K k L s := by
  unfold mainScaleExponent
  have hF : 1 ≤ 2 ^ s * (s + 2).factorial := Nat.one_le_iff_ne_zero.mpr (by positivity)
  generalize 2 ^ s * (s + 2).factorial = F at hl hF ⊢
  have h6 : 1 ≤ (K + 1) ^ 6 := Nat.one_le_pow _ _ (by omega)
  have h2 : 1 ≤ (K + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
  have hQ : L + 1 ≤ k * (K + 1) ^ 6 * F * (L + 1) :=
    calc L + 1 = 1 * 1 * 1 * (L + 1) := by ring
      _ ≤ k * (K + 1) ^ 6 * F * (L + 1) := by gcongr; omega
  have hYUpper2 : yAux ≤ 42 * (K + 1) ^ 2 * (L + 1) := by
    rw [hyA]; nlinarith only [h2, Nat.mul_le_mul_right L h2]
  have hlLe : l ≤ 3360 * (k * (K + 1) ^ 6 * F * (L + 1)) := by
    rw [hl]
    calc 80 * k * (K + 1) ^ 4 * F * yAux ≤
          80 * k * (K + 1) ^ 4 * F * (42 * (K + 1) ^ 2 * (L + 1)) := by gcongr
      _ = 3360 * (k * (K + 1) ^ 6 * F * (L + 1)) := by ring
  have hR : 10 ^ 25 * k * (K + 1) ^ 7 * F * (L + 1) =
      10 ^ 25 * ((K + 1) * (k * (K + 1) ^ 6 * F * (L + 1))) := by
    ring
  rw [hR]
  generalize k * (K + 1) ^ 6 * F * (L + 1) = Q at hQ hlLe ⊢
  have hKLeL : K * l ≤ 3360 * ((K + 1) * Q) :=
    calc K * l ≤ (K + 1) * (3360 * Q) := Nat.mul_le_mul (by omega) hlLe
      _ = 3360 * ((K + 1) * Q) := by ring
  have hQR : Q ≤ (K + 1) * Q := Nat.le_mul_of_pos_left _ (by omega)
  have hSuccLeMulQ : K + 1 ≤ (K + 1) * Q := Nat.le_mul_of_pos_right _ (by omega)
  generalize (K + 1) * Q = R at hKLeL hQR hSuccLeMulQ ⊢
  nlinarith only [hKLeL, hQR, hSuccLeMulQ, hQ, hlLe]

theorem TowerConstants2.val_prod_le_add {z z' a b : ℕ} (ha : TowerConstants2 z a) (hb : TowerConstants2 z' b) (hz : z' ≤ z) :
    TowerConstants2 (z + 1) (a * b) :=
  ha.mul (hb.mono hz)

theorem thirty_two_mul_succ_sq_le_two_pow (l : ℕ) : 32 * (l + 1) ^ 2 ≤ 2 ^ (2 * l + 5) := by
  rw [pow_add]; have := succ_sq_le_two_pow_double l; norm_num; omega

theorem expTower {K k L s r yAux l D W ControlAssignment G2 hRenameShift hShiftEq3 Y hFinalSize : ℕ} (hk : 0 < k) (hKLePowL : k ≤ 2 ^ L) (hs : 0 < s)
    (hr : 0 < r)
    (hK : s + r ≤ K) (hyA : yAux = 2 * L + 40 * (K + 1) ^ 2)
    (hl : l = 80 * k * (K + 1) ^ 4 * (2 ^ s * (s + 2).factorial) * yAux) (hD : D = l + 10 * K + 10)
    (hW : W = K * 2 ^ l * (l + 10 * K + 10))
    (hControlBound3 : ControlAssignment ≤ (2 ^ l + 2 + (D + 1) + 2) ^ (2 ^ l + 2 + 11) ^ (2 * 9 ^ 2))
    (hTwoGPos : G2 ≤ (0 + (W + 2 ^ 2 ^ L) + 2) ^ (0 + 11) ^ (2 * 9 ^ 2))
    (hSizeEq10 : hRenameShift = s + r + D + W + (l + K * (10 * K + 15 + yAux) + 1) + ControlAssignment + G2 +
        (W + 2) ^ (4 * K) + 2 ^ 2 ^ L)
    (hGapDef2 : hShiftEq3 = (hRenameShift + 2) ^ 20 + 10 * (K + 1) * (2 ^ 2 ^ L + 1) * W + 2 ^ l + 2 ^ l)
    (hY : Y = (2 ^ l + 1) * (11 * ((K + 1) * (D + 2)) ^ 3) +
      ((W + 2) ^ (4 * K) + 1) * ((K + 2) ^ 3 + (K + 2) * (5 * (K + 1) ^ 2)) + K * (K + 1))
    (hFinalSizeEq : hFinalSize = (hShiftEq3 + 2) ^ 100 + Y) :
    (hFinalSize + 2) ^ (Y + 2) ^ 10 ^ 20 ≤ 2 ^ 2 ^ mainScaleExponent K k L s ∧ (Y + 2) ^ 10 ^ 20 ≤
             2 ^ mainScaleExponent K k L s := by
  obtain ⟨-, hK2, -, -, hFifth3, -, hSubset17, hSixth6⟩ := cut_parameter_lower_bounds (L := L) hk hs hr hK hyA hl
  have hKLeL : K ≤ l := by nlinarith only [hSubset17, hK2]
  have hPowerLowerBound : 10 * K + 15 ≤ l := by nlinarith
                                                  only [hFifth3, hK2, Nat.zero_le (K * K), Nat.zero_le (K * yAux)]
  have hWPlusTwo := W_add_two_le_two_pow hKLeL (by omega) hW
  have hWl := two_pow_mul_le_W (by omega) hW
  have hTwoLLePow : 2 * l ≤ 2 ^ l := by
    have := four_mul_cube_lt_two_pow hSixth6
    have : l ≤ l ^ 3 := by
      calc l = l ^ 1 := (pow_one l).symm
        _ ≤ l ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
    omega
  have hp2 : 2 ≤ 2 ^ l := by omega
  have hDPow : D + 5 ≤ 2 ^ l := by omega
  have hTwoLLeW : 2 * l ≤ W := by
    have : 2 * l ≤ 2 ^ l * l := Nat.mul_le_mul_right l hp2
    omega
  obtain ⟨z, hz⟩ : ∃ z, z = 163 * l + L + 800 := ⟨_, rfl⟩
  have hSuccLePowZ : ∀ a, a ≤ z → a + 1 ≤ 2 ^ z :=
      fun a ha => (Nat.succ_le_succ ha).trans (succ_le_two_pow3 z)
  have hTowerW : TowerConstants2 z W := TowerConstants2.of_le_pow_two (X := 3 * l + 1) (by omega) (by omega) (hSuccLePowZ _ (by omega))
  have hTowerLeW : ∀ a, a ≤ W → TowerConstants2 z a := fun a ha => hTowerW.of_le2 ha
  have t2 : TowerConstants2 z 2 := TowerConstants2.of_le_pow_two (X := 1) (by norm_num) le_rfl (hSuccLePowZ 1 (by omega))
  have hTowerAux : TowerConstants2 z ControlAssignment := by
    have hb : 2 ^ l + 2 + (D + 1) + 2 ≤ 2 ^ (l + 1) := by rw [pow_succ]; omega
    have he : (2 ^ l + 2 + 11) ^ (2 * 9 ^ 2) ≤ 2 ^ (162 * (l + 1)) := by
      have : 2 ^ l + 2 + 11 ≤ 2 ^ (l + 1) := by rw [pow_succ]; omega
      calc (2 ^ l + 2 + 11) ^ (2 * 9 ^ 2) ≤ (2 ^ (l + 1)) ^ (2 * 9 ^ 2) :=
            Nat.pow_le_pow_left this _
        _ = 2 ^ (162 * (l + 1)) := by rw [← pow_mul]; ring_nf
    have hAuxLe : ControlAssignment ≤ 2 ^ ((l + 1) * 2 ^ (162 * (l + 1))) :=
      calc ControlAssignment ≤ (2 ^ (l + 1)) ^ (2 ^ l + 2 + 11) ^ (2 * 9 ^ 2) :=
            hControlBound3.trans (Nat.pow_le_pow_left hb _)
        _ ≤ (2 ^ (l + 1)) ^ 2 ^ (162 * (l + 1)) := Nat.pow_le_pow_right (by positivity) he
        _ = 2 ^ ((l + 1) * 2 ^ (162 * (l + 1))) := (pow_mul _ _ _).symm
    have hOneLePow : 1 ≤ 2 ^ (162 * (l + 1)) := Nat.one_le_two_pow
    have hAddTwoLePow : l + 2 ≤ 2 ^ (l + 1) := succ_le_two_pow3 (l + 1)
    refine TowerConstants2.of_le_pow_two hAuxLe (Nat.mul_pos (by omega) hOneLePow)
        (succ_le_two_pow_of_exponent_le (a := 163 * (l + 1)) ?_ (by omega))
    have e : 2 ^ (163 * (l + 1)) = 2 ^ (l + 1) * 2 ^ (162 * (l + 1)) := by rw [← pow_add]; ring_nf
    rw [e]
    generalize 2 ^ (162 * (l + 1)) = V at hOneLePow ⊢
    calc (l + 1) * V + 1 ≤ (l + 2) * V := by nlinarith only [hOneLePow]
      _ ≤ 2 ^ (l + 1) * V := Nat.mul_le_mul_right _ hAddTwoLePow
  have hGTwoTower : TowerConstants2 z G2 := by
    have hTwoLeDoublePow : 2 ≤ 2 ^ 2 ^ L := by simpa using Nat.pow_le_pow_right two_pos
                                                 (Nat.one_le_two_pow (n := L))
    have hb : 0 + (W + 2 ^ 2 ^ L) + 2 ≤ 2 ^ (3 * l + 1 + 2 ^ L) := by
      have := add_le_two_pow_add (a := W + 2) (b := 2 ^ 2 ^ L) hWPlusTwo le_rfl (by omega) hTwoLeDoublePow
      omega
    obtain ⟨c, hc⟩ : ∃ c, c = 648 := ⟨_, rfl⟩
    have he : (0 + 11) ^ (2 * 9 ^ 2) ≤ 2 ^ c :=
      calc (0 + 11) ^ (2 * 9 ^ 2) ≤ 16 ^ (2 * 9 ^ 2) := Nat.pow_le_pow_left (by norm_num) _
        _ = 2 ^ c := by
          rw [hc, show (16 : ℕ) = 2 ^ 4 from rfl, ← pow_mul]; exact congrArg (fun e => 2 ^ e)
              (by norm_num)
    have hGTwoLePow : G2 ≤ 2 ^ ((3 * l + 1 + 2 ^ L) * 2 ^ c) :=
      calc G2 ≤ (2 ^ (3 * l + 1 + 2 ^ L)) ^ (0 + 11) ^ (2 * 9 ^ 2) :=
            hTwoGPos.trans (Nat.pow_le_pow_left hb _)
        _ ≤ (2 ^ (3 * l + 1 + 2 ^ L)) ^ 2 ^ c := Nat.pow_le_pow_right (by positivity) he
        _ = 2 ^ ((3 * l + 1 + 2 ^ L) * 2 ^ c) := (pow_mul _ _ _).symm
    refine TowerConstants2.of_le_pow_two hGTwoLePow (Nat.mul_pos (by omega) (Nat.two_pow_pos _))
      (succ_le_two_pow_of_exponent_le (a := 3 * l + L + 3 + c) ?_ (by omega))
    have h1 : 3 * l + 2 ≤ 2 ^ (3 * l + L + 2) :=
      (succ_le_two_pow3 (3 * l + 1)).trans (Nat.pow_le_pow_right two_pos (by omega))
    have h2 : 2 ^ L ≤ 2 ^ (3 * l + L + 2) := Nat.pow_le_pow_right two_pos (by omega)
    have h3 : 3 * l + 2 + 2 ^ L ≤ 2 ^ (3 * l + L + 3) := by rw [pow_succ]; omega
    have h4 : 1 ≤ 2 ^ c := Nat.one_le_two_pow
    rw [pow_add]
    generalize (2 : ℕ) ^ c = V at h4 ⊢
    calc (3 * l + 1 + 2 ^ L) * V + 1 ≤ (3 * l + 2 + 2 ^ L) * V := by nlinarith only [h4]
      _ ≤ 2 ^ (3 * l + L + 3) * V := Nat.mul_le_mul_right _ h3
  have hTowerPowW : TowerConstants2 z ((W + 2) ^ (4 * K)) := by
    have hb : (W + 2) ^ (4 * K) ≤ 2 ^ ((3 * l + 1) * (4 * K)) :=
      calc (W + 2) ^ (4 * K) ≤ (2 ^ (3 * l + 1)) ^ (4 * K) := Nat.pow_le_pow_left hWPlusTwo _
        _ = 2 ^ ((3 * l + 1) * (4 * K)) := (pow_mul _ _ _).symm
    refine TowerConstants2.of_le_pow_two hb (Nat.mul_pos (by omega) (by omega))
        (succ_le_two_pow_of_exponent_le (a := 2 * l + 5) ?_ (by omega))
    have h1 : (3 * l + 1) * (4 * K) ≤ (3 * l + 1) * (4 * l) := Nat.mul_le_mul_left _ (by omega)
    have h2 := thirty_two_mul_succ_sq_le_two_pow l
    nlinarith only [h1, h2]
  have hTowerPowL : TowerConstants2 z (2 ^ 2 ^ L) :=
    TowerConstants2.of_le_pow_two le_rfl Nat.one_le_two_pow (succ_le_two_pow_of_exponent_le (a := L + 1)
      (by rw [pow_succ]; have := Nat.one_le_two_pow (n := L); omega) (by omega))
  have tX : TowerConstants2 (z + 8) hRenameShift := by
    rw [hSizeEq10]
    have := (((((((hTowerLeW s (by omega)).val_add_le (hTowerLeW r (by omega)) le_rfl).val_add_le (hTowerLeW D (by omega))
        (by omega)).val_add_le
      hTowerW (by omega)).val_add_le (hTowerLeW (l + K * (10 * K + 15 + yAux) + 1) (by omega)) (by omega)).val_add_le hTowerAux
               (by omega)).val_add_le hGTwoTower (by omega)).val_add_le hTowerPowW
      (by omega)
    exact (this.val_add_le hTowerPowL (by omega)).mono (by omega)
  have hTowerAddTwo : TowerConstants2 (z + 9) (hRenameShift + 2) := tX.val_add_le t2 (by omega)
  have hTowerPow20 : TowerConstants2 (z + 9 + 5) ((hRenameShift + 2) ^ 20) := hTowerAddTwo.pow (by norm_num)
  have t10 : TowerConstants2 z 10 := TowerConstants2.of_le_pow_two (X := 4) (by norm_num) (by norm_num) (hSuccLePowZ 4 (by omega))
  have hDoublePowSuccTower : TowerConstants2 z (2 ^ 2 ^ L + 1) := by
    refine TowerConstants2.of_le_pow_two (X := 2 ^ L + 1) ?_ (by omega)
        (succ_le_two_pow_of_exponent_le (a := L + 2) ?_ (by omega))
    · rw [pow_succ]; have := Nat.one_le_two_pow (n := 2 ^ L); omega
    · rw [pow_add]; have := Nat.one_le_two_pow (n := L); omega
  have hTowerPowl : TowerConstants2 z (2 ^ l) := TowerConstants2.of_le_pow_two le_rfl (by omega) (hSuccLePowZ l (by omega))
  have hTowerProd : TowerConstants2 (z + 3) (10 * (K + 1) * (2 ^ 2 ^ L + 1) * W) :=
    ((t10.mul (hTowerLeW _ (by omega))).val_prod_le_add hDoublePowSuccTower (by omega)).val_prod_le_add hTowerW (by omega)
  have hTowerAux17 : TowerConstants2 (z + 17) hShiftEq3 := by
    rw [hGapDef2]
    exact (((hTowerPow20.val_add_le hTowerProd (by omega)).val_add_le hTowerPowl (by omega)).val_add_le hTowerPowl (by omega)).mono (by omega)
  have hTowerPow100 : TowerConstants2 (z + 18 + 7) ((hShiftEq3 + 2) ^ 100) := (hTowerAux17.val_add_le t2 (by omega)).pow (by norm_num)
  have hYAddTwoLe : Y + 2 ≤ 2 ^ (12 * K * l + 7 * K + 9) := Y_add_two_le_two_pow (by omega) hDPow hWPlusTwo hY
  have hTowerY : TowerConstants2 z Y := by
    refine TowerConstants2.of_le_pow_two (X := 12 * K * l + 7 * K + 9) (by omega) (by omega)
      (succ_le_two_pow_of_exponent_le (a := 2 * l + 5) ?_ (by omega))
    have h1 : 12 * K * l ≤ 12 * l * l := by nlinarith only [hKLeL]
    have h2 := thirty_two_mul_succ_sq_le_two_pow l
    nlinarith only [h1, h2, hKLeL]
  have hTowerFinal : TowerConstants2 (z + 26) hFinalSize := by
    rw [hFinalSizeEq]; exact (hTowerPow100.val_add_le hTowerY (by omega)).mono (by omega)
  have hA : (Y + 2) ^ 10 ^ 20 ≤ 2 ^ ((12 * K * l + 7 * K + 9) * 10 ^ 20) := by
    rw [pow_mul]; exact Nat.pow_le_pow_left hYAddTwoLe _
  have hM := combined_exponent_le_tower_bound hk hyA hl
  have hIndexLe : z + 26 + (12 * K * l + 7 * K + 9) * 10 ^ 20 ≤ mainScaleExponent K k L s := by rw [hz]; linarith
  refine ⟨?_, hA.trans (Nat.pow_le_pow_right two_pos (by linarith))⟩
  calc (hFinalSize + 2) ^ (Y + 2) ^ 10 ^ 20 ≤ (2 ^ 2 ^ (z + 26)) ^ (Y + 2) ^ 10 ^ 20 :=
        Nat.pow_le_pow_left hTowerFinal _
    _ ≤ (2 ^ 2 ^ (z + 26)) ^ 2 ^ ((12 * K * l + 7 * K + 9) * 10 ^ 20) :=
      Nat.pow_le_pow_right (by positivity) hA
    _ = 2 ^ 2 ^ (z + 26 + (12 * K * l + 7 * K + 9) * 10 ^ 20) := by rw [← pow_mul, ← pow_add]
    _ ≤ 2 ^ 2 ^ mainScaleExponent K k L s := Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos hIndexLe)

end ArithmeticCore.FixedDegree2.SmallParameterEstimate.CutParameters
