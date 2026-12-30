import AbcConjecture.NumberFields.Statement.Explicit
import AbcConjecture.NumberFields.Plan.Final

namespace AbcNumberFields.E
open UniformInequality AbcVojtaHyperbolicity

namespace TowerBound

theorem tower_add_le (h y c : ℕ) : tower h y + c ≤ tower h (y + c) := by
  induction h with
  | zero => exact le_rfl
  | succ h ih =>
    refine le_trans ?_ (Nat.pow_le_pow_right two_pos ih)
    have h1 : c < 2 ^ c := Nat.lt_two_pow_self
    have h2 : 0 < 2 ^ tower h y := Nat.two_pow_pos _
    rw [tower, pow_add]
    nlinarith

theorem tower_mono (h : ℕ) {y y' : ℕ} (hy : y ≤ y') : tower h y ≤ tower h y' := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hy
  exact (Nat.le_add_right _ c).trans (tower_add_le h y c)

theorem le_tower (h y : ℕ) : y ≤ tower h y := by
  simpa using (Nat.le_add_left y _).trans (tower_add_le h 0 y)

def Below (h y c a : ℕ) : Prop := a ≤ 2 ^ 2 ^ tower h (y + c)

variable {h y c c' a b : ℕ}

theorem Below.mono (ha : Below h y c a) (hc : c ≤ c') : Below h y c' a :=
  ha.trans (tower_mono (h + 2) (Nat.add_le_add_left hc y))
theorem Below.of_le (ha : Below h y c a) (hb : b ≤ a) : Below h y c b := hb.trans ha
theorem below_of_le (ha : a ≤ 2 ^ (y + c)) : Below h y c a :=
  ha.trans (Nat.pow_le_pow_right two_pos (le_tower (h + 1) _))
theorem below_const (hy : 20 ≤ y) (a : ℕ) (ha : a ≤ 2 ^ 20 := by norm_num) : Below h y 0 a :=
  below_of_le (ha.trans (Nat.pow_le_pow_right two_pos hy))
theorem Below.pow (ha : Below h y c a) (e : ℕ) : Below h y (c + e) (a ^ e) := by
  refine (Nat.pow_le_pow_left ha e).trans ?_
  rw [← pow_mul, ← add_assoc]
  refine Nat.pow_le_pow_right two_pos (le_trans ?_ (Nat.pow_le_pow_right two_pos (tower_add_le h _ e)))
  rw [pow_add]
  exact Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le
theorem Below.mul (ha : Below h y c a) (hb : Below h y c' b) : Below h y (max c c' + 2) (a * b) :=
  (Below.pow (a := 2 ^ 2 ^ tower h (y + max c c')) le_rfl 2).of_le
    ((Nat.mul_le_mul (ha.mono (le_max_left c c')) (hb.mono (le_max_right c c'))).trans (sq _).ge)
theorem Below.add (ha : Below h y c a) (hb : Below h y c' b) : Below h y (max c c' + 2) (a + b) := by
  refine (Below.pow (a := 2 ^ 2 ^ tower h (y + max c c')) le_rfl 2).of_le
    ((Nat.add_le_add (ha.mono (le_max_left c c')) (hb.mono (le_max_right c c'))).trans ?_)
  rw [sq, ← two_mul]
  exact Nat.mul_le_mul_right _ (Nat.le_self_pow (Nat.two_pow_pos _).ne' 2)
theorem Below.exp (ha : Below h y c a) : Below (h + 1) y c (2 ^ a) := Nat.pow_le_pow_right two_pos ha
theorem Below.up (ha : Below h y c a) : Below (h + 1) y c a := ha.exp.of_le Nat.lt_two_pow_self.le
theorem Below.npow (ha : Below (h + 1) y c a) (hb : Below h y c' b) : Below (h + 1) y (max c c' + 2) (a ^ b) :=
  (Below.mul (a := 2 ^ 2 ^ tower h (y + c)) le_rfl hb).exp.of_le
    ((Nat.pow_le_pow_left ha b).trans (pow_mul 2 _ b).ge)
theorem Below.rebase (ha : Below h y c a) : Below h (y + c) 0 a := ha
theorem Below.below_shift_out_of_top (ha : Below h (y + c) c' a) : Below h y (c + c') a := by
  rwa [Below, ← add_assoc]

variable (hy : 20 ≤ y) {k : ℕ} (hk : Below h y 0 k)
include hy hk

theorem below_integralCoordDegreeBound : Below h y 30 (integralCoordDegreeBound k) := by
  have n := @below_const h y hy
  have k1 := hk.add (n 1)
  have k2 := hk.add (n 2)
  exact (((n 32).mul (k1.pow 2)).mul (((((n 128).mul (k2.pow 2)).mul (k2.pow 5)).add ((n 16).mul (k2.pow 5))).add
    ((n 16).mul (k1.pow 3)))).mono (by decide)

theorem below_dictionaryUniformBound : Below (h + 1) y 80 (EffectiveCorrespondence.dictionaryUniformBound k) := by
  have n₀ := @below_const h y hy
  have n := @below_const (h + 1) y hy
  have b₀ := hk.pow 2
  have b := b₀.up
  have k' := hk.up
  have E := ((((n 100).mul (b.add (n 1))).mul k').mul ((((((n (10 ^ 4)).mul (b.pow 2)).mul
    (((n 2).mul b).npow b₀)).mul k').add (n 1)))).mono (c' := 20) (by decide)
  have A := (((n 4).mul k').mul (((n 5).add ((b.add (n 2)).mul E)).add ((n 2).mul b))).mono (c' := 30) (by decide)
  have H := ((((n 3).npow ((n₀ 25).add b₀)).mul (E.npow (b₀.add (n₀ 2)))).npow ((n₀ 8).mul (hk.pow 2))).mono
    (c' := 30) (by decide)
  have Y := ((((((n 7).mul k').mul H).mul b).mul (E.pow 3)).mul (A.pow 2)).mono (c' := 50) (by decide)
  exact (((((((n 100).mul b).mul k').mul (E.pow 3)).mul A).mul (Y.npow ((n₀ 2).mul b₀))).add (n 100)).mono (by decide)

theorem below_mqF : Below (h + 3) y 100 (mqF EffectiveCorrespondence.dictionaryUniformBound preF k) := by
  have n := @below_const (h + 1) y hy
  have D := (below_dictionaryUniformBound (le_add_right hy) ((below_const hy 20).mul (hk.pow 4)).rebase).below_shift_out_of_top
  exact (((n 100000).mul (((n 2).mul hk.up).mul D)).add (n 100000)).exp.exp.mono (by decide)

theorem below_B0 : Below (h + 6) y 130 (B0 k) := by
  have n := @below_const (h + 6) y hy
  have S : Below (h + 3) y 12 (BlockC.szC (1000 * k ^ 8)) :=
    (((below_const hy 1000).mul (hk.pow 8)).add (below_const hy 4)).exp.exp.exp.mono (by decide)
  have M := (below_mqF (le_add_right hy) S.rebase).below_shift_out_of_top
  exact ((((n (10 ^ 4)).mul (hk.up.up.up.up.up.up.pow 8)).mul
    (((M.add (n 1)).mul S.up.up.up).add (n 1))).pow 2).mono (by decide)

omit hy hk

theorem kapE_add_one_le (S N : ℕ) : Cert.iteratedEliminationBound S N + 1 ≤ (N + 1) ^ 2 ^ S := by
  induction S with
  | zero => simp [Cert.iteratedEliminationBound]
  | succ S ih =>
    rw [Cert.iteratedEliminationBound, Function.iterate_succ_apply', pow_succ 2, pow_mul]
    refine le_trans ?_ (Nat.pow_le_pow_left ih 2)
    rw [Cert.gE, Cert.iteratedEliminationBound]
    nlinarith

theorem below_A0 (d t : ℕ) : Below 7 (lN Cert.s0 d t) 300 (A0 d t) := by
  have e : lN Cert.s0 d t = 100 * rN d t := by rw [lN, rN, Cert.s0_eq]; ring
  have h1 := two_le_rN d t
  have h2 := rN_ge d t
  rw [A0, AOf, kOf, aN]
  generalize lN Cert.s0 d t = l at e ⊢
  generalize rN d t = r at e h1 h2 ⊢
  have hy : 20 ≤ l := by omega
  have n₀ := @below_const 0 l hy
  have n := @below_const 1 l hy
  have L : Below 0 l 0 l := below_of_le Nat.lt_two_pow_self.le
  have R : Below 0 l 0 r := L.of_le (by omega)
  have D : Below 0 l 0 d := L.of_le (by omega)
  have m0 : 2 * Cert.mOf l ≤ 2 ^ (l + 8) := by
    have : 4 ^ ((l + 6 + 1) / 2) ≤ 2 ^ (l + 7) := by
      rw [show 4 = 2 ^ 2 from rfl, ← pow_mul]
      exact Nat.pow_le_pow_right two_pos (by omega)
    rw [Cert.mOf, Cert.mB, Cert.bC, pow_succ]
    omega
  have M : Below 0 l 8 (Cert.mOf l) := below_of_le (by omega)
  have T := (n₀ 8).mul ((M.add (n₀ 1)).pow 2)
  have S : Below 0 l 8 (2 ^ (2 * Cert.mOf l)) := Nat.pow_le_pow_right two_pos m0
  have κ : Below 1 l 30 (Cert.kapOf l + 1) :=
    (((((n₀ 2).mul (T.mul (L.add (n₀ (Cert.cA + 2) (by decide))))).add (n₀ 1)).up.npow S).of_le (kapE_add_one_le _ _)).mono
      (by decide)
  have K : Below 1 l 40 (kA d r Cert.s0 l (Cert.mOf l) (Cert.kapOf l)) :=
    ((((n 100).mul D.up).mul (R.up.pow 4)).mul ((T.mul ((L.add (n₀ Cert.s0 (by decide))).add (n₀ 1))).up.add
      ((((n 8).mul D.up).npow (D.add (n₀ 1))).mul κ))).mono (by decide)
  have O := (below_integralCoordDegreeBound (le_add_right hy) K.rebase).below_shift_out_of_top
  have B := (below_B0 (le_add_right hy) O.rebase).below_shift_out_of_top
  have C : Below 0 l 20 (r * F.fieldStageConst d r) :=
    (R.mul ((n₀ 100).mul (((n₀ 100).mul ((D.add (n₀ 1)).pow 3)).add ((D.add (n₀ 1)).mul (R.pow 4))))).mono (by decide)
  have one := @below_const 7 l hy 1
  exact (((C.up.up.up.up.up.up.up.add B).add ((B.add one).mul O.up.up.up.up.up.up)).add one).mono (by decide)

theorem lN_add_le_two_pow_mul (d t : ℕ) : lN Cert.s0 d t + 302 ≤ 2 ^ (d + 14) * (t + 2) := by
  have h : 0 < 2 ^ d * (t + 2) := by positivity
  have e : lN Cert.s0 d t = 8800 * (2 ^ d * (t + 2)) := by rw [lN, Cert.s0_eq]; ring
  have e' : 2 ^ (d + 14) * (t + 2) = 16384 * (2 ^ d * (t + 2)) := by ring
  omega
end TowerBound
open TowerBound

theorem A0_le_tower (d n : ℕ) : A0 d n ≤ tower 9 (2 ^ (d + 14) * (n + 2)) :=
  le_trans (below_A0 d n) (tower_mono 9 ((Nat.add_le_add_left (by decide) _).trans (lN_add_le_two_pow_mul d n)))

theorem K0_le_tower (n : ℕ) : K0 n ≤ tower 10 (2 ^ 15 * (n + 2)) := by
  have h3 : Below 8 (lN Cert.s0 1 n) 2 3 := below_of_le (by rw [pow_add]; have := Nat.two_pow_pos (lN Cert.s0 1 n); omega)
  exact le_trans ((h3.npow (below_A0 1 n)).mono (c' := 302) (by decide)) (tower_mono 10 (lN_add_le_two_pow_mul 1 n))

theorem uniformTower_of (h : ∀ d n : ℕ, HeightBoundAtDegree d (1 / (n + 1)) (A0 d n)) : UniformTower := fun d n F _ _ hF x h0 h1 =>
  (h d n F hF x h0 h1).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (A0_le_tower d n)) (zero_le_one.trans (one_le_logDiscriminantSize F))))

theorem abcQTower_of (h : ∀ n : ℕ, NatAt (1 / (n + 1)) (K0 n)) : AbcQTower := fun n a b c ha hb hab e =>
  (h n a b c ha hb hab e).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (K0_le_tower n)) (by positivity))

end AbcNumberFields.E
