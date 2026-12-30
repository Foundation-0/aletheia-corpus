import AbcConjecture.NumberFields.TripleExponential.Main
import AbcConjecture.NumberFields.TowerBound.SizeBound

namespace AbcNumberFields.Three
open E UniformInequality E.TowerBound Elimination
open Tower (below_pow_of_le_two_pow)

theorem below_lift {y c y' a : ℕ} (h : Below 0 y c a) (le : y + c ≤ y') : Below 0 y' 0 a :=
  le_trans h (Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos le))

theorem below_of_le_two_pow {y i a : ℕ} (h : a ≤ 2 ^ i) (le : i ≤ y) : Below 0 y 0 a :=
  below_of_le (h.trans (Nat.pow_le_pow_right two_pos le))

theorem below_dictionaryNatBound {y i a K : ℕ} (hy : 20 ≤ y) (ha : a ^ 2 ≤ 2 ^ i) (hi : i ≤ y)
    (hb : Below 0 y 0 ((2 * a ^ 2) ^ a ^ 2)) (hK : Below 0 y 0 K) : Below 0 (y + 3 * i + 100) 0 (EffectiveCorrespondence.dictionaryNatBound (a ^ 2) a K) := by
  have n := @below_const 0 y hy
  have one : 1 ≤ 2 ^ i := Nat.one_le_two_pow
  have b : Below 0 y 0 (a ^ 2) := below_of_le_two_pow ha hi
  have A : Below 0 y 0 a := b.of_le (Nat.le_self_pow two_ne_zero a)
  have E := ((((n 100).mul (b.add (n 1))).mul hK).mul ((((((n (10 ^ 4)).mul (b.pow 2)).mul hb).mul hK).add (n 1)))).mono
    (c' := 20) (by decide)
  have Ab := (((n 4).mul A).mul (((n 5).add ((b.add (n 2)).mul E)).add ((n 2).mul b))).mono (c' := 30) (by decide)
  have H := below_pow_of_le_two_pow
    (((below_pow_of_le_two_pow (n 3) (show 25 + a ^ 2 ≤ 2 ^ (i + 5) by rw [pow_add]; omega)).mul
      (below_pow_of_le_two_pow E (show a ^ 2 + 2 ≤ 2 ^ (i + 5) by rw [pow_add]; omega))).mono (c' := 22) (by decide))
    (show 8 * a ^ 2 ≤ 2 ^ (i + 3) by rw [pow_add]; omega)
  have up : ∀ {c z : ℕ}, Below 0 y c z → c ≤ 30 → Below 0 (y + 2 * i + 30) 0 z := fun h hc => below_lift h (by omega)
  have Y := (((((((up (n 7) (by decide)).mul (up A (by decide))).mul (below_lift H (by omega))).mul
    (up b (by decide))).mul ((up E (by decide)).pow 3)).mul ((up Ab le_rfl).pow 2))).mono (c' := 20) (by decide)
  have Z := below_pow_of_le_two_pow Y (show 2 * a ^ 2 ≤ 2 ^ (i + 1) by rw [pow_add]; omega)
  have X := (((((n 100).mul b).mul A).mul (E.pow 3)).mul Ab).mono (c' := 40) (by decide)
  exact below_lift ((((below_lift X (show _ ≤ y + 3 * i + 60 by omega)).mul (below_lift Z (by omega))).add
    (below_lift (n 100) (by omega))).mono (c' := 4) (by decide)) (by omega)

theorem scaleOrder_le {j a : ℕ} (ha : a ≤ 2 ^ j) : 200 * LiftsP.scaleOrder a ≤ 2 ^ (j * 3 + 32) := by
  have one : 1 ≤ 2 ^ j := Nat.one_le_two_pow
  rw [pow_add, pow_mul]
  generalize 2 ^ j = P at ha one
  have h₁ : P ≤ P * P := Nat.le_mul_self P
  have h₂ : P * P ≤ P * P * P := Nat.le_mul_of_pos_right _ one
  have hl : LiftsP.liftOrder a ≤ 4096 * (P * P) := by
    have : (108 * a + 72) * (a + 1) ≤ 360 * (P * P) :=
      (Nat.mul_le_mul (show _ ≤ 180 * P by omega) (show _ ≤ 2 * P by omega)).trans_eq (by ring)
    unfold LiftsP.liftOrder mW
    omega
  have hh : LiftsP.liftOrder a * LiftsP.heightOrder a ≤ 4194304 * (P * P * P) :=
    (Nat.mul_le_mul hl (show _ ≤ 1024 * P by unfold LiftsP.heightOrder; omega)).trans_eq (by ring)
  rw [LiftsP.scaleOrder, show P ^ 3 = P * P * P by ring]
  omega

theorem below_machineBound {y j u a k : ℕ} (hy : 20 ≤ y) (ha : a ≤ 2 ^ j) (hu : 2 * j + 1 ≤ 2 ^ u) (hj : u + 2 * j ≤ y)
    (hk : Below 0 y 0 k) : Below 0 (y + 10 * j + 200) 0 (machineBound a k) := by
  have n := @below_const 0 y hy
  have ha2 : a ^ 2 ≤ 2 ^ (2 * j) := by rw [mul_comm, pow_mul]; exact Nat.pow_le_pow_left ha 2
  have h2 : Below 0 u 0 (2 * a ^ 2) :=
    le_trans (show 2 * a ^ 2 ≤ 2 ^ (2 * j + 1) by rw [pow_add]; omega) (Nat.pow_le_pow_right two_pos hu)
  have K := ((n 20).mul (hk.pow 4)).mono (c' := 6) (by decide)
  have D := below_dictionaryNatBound (y := y + 6) (by omega) ha2 (by omega) (below_lift (below_pow_of_le_two_pow h2 ha2) (by omega))
    K.rebase
  have m := ((below_lift (((n 2).mul hk).mono (c' := 2) (by decide)) (by omega)).mul D).mono (c' := 2) (by decide)
  have Q := ((below_lift (n 100) (by omega)).mul (m.pow 3)).mono (c' := 7) (by decide)
  exact below_lift (below_pow_of_le_two_pow Q (scaleOrder_le ha)) (by omega)

theorem below_calcBound {x a k : ℕ} (hx : 20 ≤ x) (ha : a ≤ 2 ^ x) (hk : Below 0 (2 * x + 100) 0 k) :
    Below 0 (50 * x + 500) 0 (calcBound a k) := by
  have n := @below_const 0 (2 * x + 100) (by omega)
  have sq : ∀ {b i : ℕ}, b ≤ 2 ^ i → 6 * b ^ 2 + 1 ≤ 2 ^ (2 * i + 3) := fun {b i} h => by
    have h₁ : b ^ 2 ≤ 2 ^ (2 * i) := by rw [mul_comm, pow_mul]; exact Nat.pow_le_pow_left h 2
    have h₂ : 1 ≤ 2 ^ (2 * i) := Nat.one_le_two_pow
    rw [pow_add]
    omega
  have a₁ := sq ha
  have a₂ : 5 * (6 * a ^ 2) ^ 2 ≤ 2 ^ (2 * (2 * x + 3) + 3) := le_trans (by omega) (sq (Nat.le_of_succ_le a₁))
  have e : 20 * (6 * a ^ 2 + 1) ^ 4 ≤ 2 ^ (5 + (2 * x + 3) * 4) := by
    rw [pow_add, pow_mul]
    exact Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_left a₁ 4)
  have hu : 2 * (2 * (2 * x + 3) + 3) + 1 ≤ 2 ^ (x + 4) := by
    have : x < 2 ^ x := Nat.lt_two_pow_self
    rw [pow_add]
    omega
  have T : Below 0 (10 * x + 140) 0 (templateSize (6 * a ^ 2) (1000 * k ^ 8)) :=
    below_lift (below_pow_of_le_two_pow
      ((((n 2).mul ((n 1000).mul (hk.pow 8))).add (n 2)).mono (c' := 14) (by decide)) e) (by omega)
  have M := below_lift (below_machineBound (by omega) a₂ hu (by omega) T) (show _ ≤ 50 * x + 450 by omega)
  have one := @below_const 0 (50 * x + 450) (by omega) 1
  have A := below_lift (((n (10 ^ 4)).mul (hk.pow 8)).mono (c' := 10) (by decide)) (show _ ≤ 50 * x + 450 by omega)
  exact below_lift (((A.mul (((M.add one).mul (below_lift T (by omega))).add one)).pow 2).mono (c' := 20) (by decide))
    (by omega)

theorem below_size {d r l x : ℕ} (hx : 20 ≤ x) (hl : l ≤ x) (hr : r ≤ l) (hd : d ≤ l) (hm : Cert.mOf l + 1 ≤ 2 ^ x) :
    Below 0 (2 * x + 100) 0 (integralCoordDegreeBound (kA d r Cert.s0 l (Cert.mOf l) (certificateDegree l))) := by
  have small : ∀ {a : ℕ}, a ≤ x → Below 0 x 0 a := fun h => below_of_le (h.trans Nat.lt_two_pow_self.le)
  have n := @below_const 0 x hx
  have M : Below 0 x 0 (Cert.mOf l + 1) := below_of_le hm
  have m2 : 2 * Cert.mOf l ≤ 2 ^ (x + 1) := by rw [pow_add]; omega
  have T := (n 8).mul (M.pow 2)
  have N := ((n 2).mul (T.mul ((small hl).add (n (Cert.cA + 2) (by decide))))).mono (c' := 10) (by decide)
  have up : ∀ {c z : ℕ}, Below 0 x c z → c ≤ 20 → Below 0 (x + (x + 1)) 0 z := fun h hc => below_lift h (by omega)
  have fac : Below 0 (x + (x + 1)) 1 (2 * Cert.mOf l).factorial :=
    (below_pow_of_le_two_pow (below_of_le m2) m2).of_le (Nat.factorial_le_pow _)
  have κ : Below 0 (x + (x + 1)) 20 (certificateDegree l + 1) :=
    ((((up ((((n 2).mul M).add (n 2)).mul N) (by decide)).mul fac).mul (below_pow_of_le_two_pow (N.add (n 1)) m2)).add
      (up (n 1) (by decide))).mono (by decide)
  have P : Below 0 (x + (x + 1)) 2 ((8 * d) ^ (d + 1)) :=
    below_pow_of_le_two_pow ((n 8).mul (small (hd.trans hl)))
      ((show d + 1 ≤ x + 1 by omega).trans Nat.lt_two_pow_self.le)
  have K : Below 0 (x + (x + 1)) 40 (kA d r Cert.s0 l (Cert.mOf l) (certificateDegree l)) :=
    ((up (((n 100).mul (small (hd.trans hl))).mul ((small (hr.trans hl)).pow 4)) (by decide)).mul
      ((up (T.mul (((small hl).add (n Cert.s0 (by decide))).add (n 1))) (by decide)).add (P.mul κ))).mono (by decide)
  exact below_lift (below_integralCoordDegreeBound (by omega) K.rebase) (by omega)

theorem towerBound : Three.TowerBound := by
  intro d t
  have hs := (Tower.sizesBelow d t).2.1
  have el : lN Cert.s0 d t = 8800 * (2 ^ d * (t + 2)) := by rw [lN, Cert.s0_eq]; ring
  have er : rN d t = 88 * (2 ^ d * (t + 2)) := by rw [rN]; ring
  have hP : 2 ^ d ≤ 2 ^ d * (t + 2) := Nat.le_mul_of_pos_right _ (by omega)
  have hdP : d < 2 ^ d := Nat.lt_two_pow_self
  obtain ⟨x, ex⟩ : ∃ x, x = lN Cert.s0 d t + 8 := ⟨_, rfl⟩
  rw [← ex] at hs
  have Z : Below 0 (2 * x + 100) 0 (size d t) :=
    below_size (by omega) (by omega) (by omega) (by omega) ((le_max_right _ _).trans hs)
  have B := below_calcBound (by omega) hs Z
  have small : ∀ {a : ℕ}, a ≤ x → Below 0 (50 * x + 500) 0 a := fun h =>
    below_of_le_two_pow (h.trans Nat.lt_two_pow_self.le) (by omega)
  have R := small (a := rN d t) (by omega)
  have D := small (a := d) (by omega)
  have n := @below_const 0 (50 * x + 500) (by omega)
  have C : Below 0 (50 * x + 500) 20 (rN d t * F.fieldStageConst d (rN d t)) :=
    (R.mul ((n 100).mul (((n 100).mul ((D.add (n 1)).pow 3)).add ((D.add (n 1)).mul (R.pow 4))))).mono (by decide)
  have X : fieldBound calcBound d t + 1 ≤ AbcVojtaHyperbolicity.tower 2 (50 * x + 500 + 30) :=
    ((((C.add B).add ((B.add (n 1)).mul (below_lift Z (by omega)))).add (n 1)).add (n 1)).mono (c' := 30) (by decide)
  have e5 : 5 * 10 ^ 5 * 2 ^ d * (t + 2) = 500000 * (2 ^ d * (t + 2)) := by ring
  exact lt_of_lt_of_le (Nat.lt_succ_self _) (X.trans (tower_mono 2 (by rw [e5]; omega)))

end AbcNumberFields.Three
