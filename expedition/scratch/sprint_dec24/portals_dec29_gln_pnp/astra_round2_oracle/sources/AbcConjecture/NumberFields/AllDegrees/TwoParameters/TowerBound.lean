import AbcConjecture.NumberFields.AllDegrees.TwoParameters.Main
import AbcConjecture.NumberFields.TripleExponential.TowerBound
import AbcConjecture.NumberFields.OneSidedEstimates.LinearScale

namespace AbcNumberFields.DegreeFree.Two
open E E.TowerBound UniformInequality BinaryForm BinaryForm.Cert NumberField
open AbcVojtaHyperbolicity (tower)

open Three (below_lift below_of_le_two_pow)
open Tower (below_pow_of_le_two_pow)

theorem slopeExp_le {x n : ℕ} (h₀ : 0 < n) (hn : n ≤ 2 ^ x) : slopeExp n ≤ 2 ^ (3 * x + 56) :=
  calc slopeExp n ≤ 2 ^ 14 * 2 ^ x * (2 ^ 21 * 2 ^ x) ^ 2 :=
        Nat.mul_le_mul (Nat.mul_le_mul (by norm_num) hn)
          (Nat.pow_le_pow_left ((OneSided.linearOrder_mul_le h₀).trans (Nat.mul_le_mul_left _ hn)) 2)
    _ = _ := by ring

theorem below_calculusFactor {x n a k : ℕ} (hx : 20 ≤ x) (h₀ : 0 < n) (hn : n ≤ 2 ^ x) (ha : a ≤ 2 ^ x)
    (hk : Below 0 (2 * x + 100) 0 k) : Below 0 (36 * x + 460) 0 (calculusFactor n a k) := by
  have c := @below_const 0 (2 * x + 100) (by omega)
  have one : ∀ i, 1 ≤ 2 ^ i := fun _ => Nat.one_le_two_pow
  have a₁ : 6 * (3 * a) ^ 2 ≤ 2 ^ (2 * x + 6) :=
    calc _ = 54 * a ^ 2 := by ring
      _ ≤ 2 ^ 6 * (2 ^ x) ^ 2 := Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_left ha 2)
      _ = _ := by ring
  unfold calculusFactor balanceBound Tower.homogBound localFactor machineFactor slopeFactor
  generalize 6 * (3 * a) ^ 2 = b at a₁
  have a₂ : (5 * b ^ 2) ^ 2 ≤ 2 ^ (8 * x + 30) :=
    calc _ = 25 * b ^ 4 := by ring
      _ ≤ 2 ^ 6 * (2 ^ (2 * x + 6)) ^ 4 := Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_left a₁ 4)
      _ = _ := by ring
  have e : (4 * b + 14) * ((2 * b + 3) * b * n) + 10 * (b + 2) ≤ 2 ^ (7 * x + 25) := by
    have h₁ := one (2 * x + 6)
    have h₂ : 2 ^ (2 * x + 6) ≤ 2 ^ (7 * x + 18) := Nat.pow_le_pow_right two_pos (by omega)
    have h₃ : (4 * b + 14) * ((2 * b + 3) * b * n) ≤ 90 * 2 ^ (7 * x + 18) :=
      calc _ ≤ 18 * 2 ^ (2 * x + 6) * (5 * 2 ^ (2 * x + 6) * 2 ^ (2 * x + 6) * 2 ^ x) :=
            Nat.mul_le_mul (by omega) (Nat.mul_le_mul (Nat.mul_le_mul (by omega) a₁) hn)
        _ = _ := by ring
    rw [show 2 ^ (7 * x + 25) = 128 * 2 ^ (7 * x + 18) by ring]
    omega
  have k' : Below 0 (2 * x + 100) 4 (8 * k ^ 2) := (c 8).mul (hk.pow 2)
  have T : Below 0 (9 * x + 145) 0 (Sharp.templateSize b b n (1000 * (8 * k ^ 2) ^ 8)) :=
    below_lift (below_pow_of_le_two_pow
      ((((c 2).mul ((c 1000).mul (k'.pow 8))).add (c 2)).mono (c' := 20) (by decide)) e) (by omega)
  generalize Sharp.templateSize b b n (1000 * (8 * k ^ 2) ^ 8) = R at T
  have c₁ := @below_const 0 (9 * x + 145) (by omega)
  have h2 : Below 0 (x + 4) 0 (2 * (5 * b ^ 2) ^ 2) := by
    refine le_trans (show _ ≤ 2 ^ (8 * x + 30 + 1) by rw [pow_succ 2]; omega) (Nat.pow_le_pow_right two_pos ?_)
    have : x < 2 ^ x := Nat.lt_two_pow_self
    change _ ≤ 2 ^ (x + 4)
    rw [pow_add]
    omega
  have D := Three.below_dictionaryNatBound (y := 9 * x + 145 + 6) (by omega) a₂ (by omega)
    (below_lift (below_pow_of_le_two_pow h2 a₂) (by omega))
    (((c₁ 20).mul (T.pow 4)).mono (c' := 6) (by decide)).rebase
  have m := ((below_lift (((c₁ 2).mul T).mono (c' := 2) (by decide)) (by omega)).mul D).mono (c' := 2) (by decide)
  have Q := ((below_lift (c₁ 200) (by omega)).mul (m.pow 3)).mono (c' := 7) (by decide)
  have M := below_lift (below_pow_of_le_two_pow Q (slopeExp_le h₀ hn)) (show _ ≤ 36 * x + 420 by omega)
  have u := @below_const 0 (36 * x + 420) (by omega) 1
  have A := below_lift (((c (10 ^ 4)).mul (k'.pow 8)).mono (c' := 14) (by decide)) (show _ ≤ 36 * x + 420 by omega)
  have A' := below_lift (((c 100).mul (hk.pow 2)).mono (c' := 4) (by decide)) (show _ ≤ 36 * x + 420 by omega)
  exact below_lift ((A'.mul (((A.mul (((M.add u).mul (below_lift T (by omega))).add u)).pow 2).add u)).mono
    (c' := 20) (by decide)) (by omega)

theorem below_abc {t l : ℕ} (hl : 1488 * (t + 2) = l) :
    abcExp t ≤ 2 ^ (3 * l + 83) ∧ Below 0 (36 * l + 784) 10 (abcFactor t) := by
  have es : certificateShift 3 = 61 := rfl
  have el : lenParam 61 3 (t + 1) = l := by rw [lenParam, ← hl]; ring
  have hr₂ : 2 * maxOrder 3 (t + 1) ≤ l := by rw [maxOrder]; omega
  have hy : 20 ≤ l := by omega
  rw [abcExp, abcFactor, formFactor, formShape, formOrder, Form.formBoundOfCertificate, Form.formBound, Form.formSize, calcSize, es, el]
  clear hl el
  generalize maxOrder 3 (t + 1) = r at hr₂
  have hr : r ≤ l := by omega
  have n₀ := @below_const 0 l hy
  have n₁ := @below_const 0 (2 * l + 60) (by omega)
  have up : ∀ {c x : ℕ}, Below 0 l c x → c ≤ 60 → Below 0 (2 * l + 60) 0 x := fun h hc => below_lift h (by omega)
  have one : 1 ≤ 2 ^ l := Nat.one_le_two_pow
  have L : Below 0 l 0 l := below_of_le Nat.lt_two_pow_self.le
  have R : Below 0 l 0 r := L.of_le hr
  have m0 : 2 * certificateDepth 3 l ≤ 2 ^ (l + 9) := by
    have : 4 ^ ((l + (3 + 4) + 1) / 2) ≤ 2 ^ (l + 8) := by
      rw [show (4 : ℕ) ^ ((l + (3 + 4) + 1) / 2) = (2 ^ 2) ^ ((l + (3 + 4) + 1) / 2) from rfl, ← pow_mul]
      exact Nat.pow_le_pow_right two_pos (by omega)
    rw [certificateDepth, massExp, pow_succ]
    omega
  have M : Below 0 l 11 (certificateDepth 3 l + 1) := (below_of_le (c := 9) (by omega)).add (n₀ 1)
  have T := (n₀ 8).mul (M.pow 2)
  have S : 4 * certificateDepth 3 l + 2 ≤ 2 ^ (l + 11) := by
    rw [pow_add] at m0 ⊢
    omega
  have κ : Below 0 (2 * l + 60) 0 (certificateDegree 3 l) := below_lift (below_pow_of_le_two_pow
    ((((n₀ 2).mul (T.mul (L.add (n₀ (auxConst 3 + 2) (by decide))))).add (n₀ 1)).mono (c' := 30) (by decide)) S)
    (by omega)
  have P : Below 0 l 13 (leadPow 3 (certificateDepth 3 l)) := (n₀ (4 * 3)).mul M
  have A : Below 0 l 20 (aExp 3 61 l (certificateDepth 3 l)) := (P.mul (T.mul (L.of_le (Nat.sub_le _ _)))).mono (by decide)
  have C : Below 0 l 22 (clearExp 61 l (certificateDepth 3 l)) := (M.mul (((n₀ 2).mul T).mul (L.add (n₀ 61)))).mono (by decide)
  have Z : Below 0 (2 * l + 60) 20 (sizeBound 1 3 r 61 l (certificateDepth 3 l) (certificateDegree 3 l)) :=
    ((up ((n₀ (100 * 1 * 3)).mul (R.pow 4)) (by decide)).mul ((up ((P.add C).add A) (by decide)).add
      ((n₁ ((8 * 1) ^ (1 + 1))).mul (((up A (by decide)).add κ).add (n₁ 1))))).mono (by decide)
  have order : certificateDepth 3 l + 1 ≤ 2 ^ (l + 9) := by
    rw [pow_add] at m0 ⊢
    omega
  have shape : max (r ^ 2 + 11) (certificateDepth 3 l + 1) ≤ 2 ^ (l + 9) := by
    have : r ^ 2 ≤ 2 ^ l := (Nat.pow_le_pow_left Nat.lt_two_pow_self.le 2).trans
      (by rw [← pow_mul]; exact Nat.pow_le_pow_right two_pos (by omega))
    exact max_le (by rw [pow_add]; omega) order
  have lift : ∀ {c x : ℕ}, Below 0 l c x → c ≤ 60 → Below 0 (36 * l + 784) 0 x := fun h hc => below_lift h (by omega)
  have B := below_lift (below_calculusFactor (x := l + 9) (by omega) (Nat.succ_pos _) order shape
    (below_lift Z (by omega))) (show _ ≤ 36 * l + 784 by omega)
  exact ⟨(slopeExp_le (Nat.succ_pos _) order).trans (Nat.pow_le_pow_right two_pos (by omega)),
    (((lift ((n₀ 100).mul (((n₀ 3).add R).pow 5)) (by decide)).mul
      ((lift (((n₀ 3).mul A).add (n₀ 9)) (by decide)).add B)).add B).mono (by decide)⟩

theorem abcExp_le_tower (t : ℕ) : abcExp t ≤ 2 ^ (2 ^ 13 * (t + 2)) :=
  le_trans (below_abc rfl).1 (Nat.pow_le_pow_right two_pos (by omega))

theorem abcFactor_le_tower (t : ℕ) : abcFactor t ≤ tower 2 (2 ^ 16 * (t + 2)) :=
  le_trans (below_abc rfl).2 (tower_mono 2 (by omega))

theorem allDegreesConst_le_tower (t : ℕ) : allDegreesConst t ≤ tower 2 (2 ^ 16 * (t + 2)) := by
  obtain ⟨E, C⟩ := below_abc (t := t) rfl
  have E' : Below 0 (36 * (1488 * (t + 2)) + 784) 0 (abcExp t).factorial := below_lift
    ((below_pow_of_le_two_pow (below_of_le_two_pow E le_rfl) E).of_le (Nat.factorial_le_pow _)) (by omega)
  exact le_trans ((((below_const (by omega) 9).mul C).mul E').mono (c' := 20) (by decide)) (tower_mono 2 (by omega))

theorem polylogAt_tower (slope : SlopeLaws) (t : ℕ) :
    PolylogAt (1 / (t + 1)) (2 ^ (2 ^ 13 * (t + 2))) (tower 2 (2 ^ 16 * (t + 2))) := by
  intro F _ _ x h0 h1
  refine (polylogAt_abcFactor slope t F x h0 h1).trans (add_le_add le_rfl
    (((levelLaws _ F).2.1 _ _ (abcFactor_le_tower t)).trans ?_))
  exact (levelLaws _ F).2.2.2.1 _ _ (abcExp_le_tower t)

theorem allDegreesWith_tower (slope : SlopeLaws) :
    AllDegreesWith fun t => tower 2 (2 ^ 16 * (t + 2)) := fun t d F _ _ hd x h0 h1 =>
  (allDegreesWith_allDegreesConst slope t d F hd x h0 h1).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (Nat.cast_le.2 (allDegreesConst_le_tower t)) (add_nonneg zero_le_one (Real.log_nonneg (by
      rw [← Int.cast_abs]
      exact_mod_cast Int.one_le_abs (discr_ne_zero F))))))

end AbcNumberFields.DegreeFree.Two
