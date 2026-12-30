import SharpEffectiveABCHall
import SharpProjective
import EffectiveBridge
import Standalone

set_option autoImplicit false
noncomputable section
namespace Door13Application
open Door13 UniqueFactorizationMonoid
namespace G
abbrev Bound := AbcVojtaHyperbolicity.NatAt
end G

theorem block : Real.exp 128 ≤ 2^185 := by
  have he : Real.exp 1 ≤ 27183 / 10000 :=
    Real.exp_one_lt_d9.le.trans (by norm_num)
  have h := pow_le_pow_left₀ (Real.exp_pos _).le he 128
  rw [← Real.exp_nat_mul, mul_one, Nat.cast_ofNat] at h
  exact h.trans (by norm_num)

theorem round_exp {e : ℕ} (he : 3 ≤ e) :
    Real.exp (2^2^e) ≤ (integer e : ℝ) := by
  let w := 2^(2^e-7)
  have h := pow_le_pow_left₀ (Real.exp_pos _).le block w
  rw [← Real.exp_nat_mul, mul_comm, ← pow_mul] at h
  have heq : (128 : ℝ) * w = 2^2^e := by
    exact_mod_cast block_identity he
  rw [heq] at h
  simpa only [integer,bits,w,Nat.cast_pow,Nat.cast_ofNat] using h

theorem real_projective {n l r b e : ℕ} (h : Cert n l r b e) :
    G.Bound (1 / ((n : ℝ)+1)) (integer e) := by
  obtain ⟨hl,hr,hd,hs,hb,hc⟩ := h
  have he : 3 ≤ e := by
    have hw := Nat.le_trans (cost_floor l r b) hc
    have : l ≤ e := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (by omega)
    omega
  intro a d c ha hpos co eq
  unfold AbcVojtaHyperbolicity.natRadical
  rw [← Nat.radical_eq_prod_primeFactors]
  have hlog := SharpProjective.projective_abc_of_Bexp (n := n) (l := l) (r := r)
    (B_exp := b) (E := e) hl hr ⟨hd,hs⟩ hb hc ha hpos co eq
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (round_exp he) (by positivity))
  have hcp : (0 : ℝ) < c := mod_cast (by omega : 0 < c)
  rw [← Real.log_le_log_iff hcp (by positivity), Real.log_mul (Real.exp_ne_zero _) (by positivity),
    Real.log_exp, Real.log_rpow (by positivity), add_comm]
  exact hlog

theorem quadratic : G.Bound (1 / ((0 : ℕ) + 1 : ℝ)) (integer 59) := by
  intro a b c ha hb co eq
  unfold AbcVojtaHyperbolicity.natRadical
  rw [← Nat.radical_eq_prod_primeFactors,
    show (1 + 1 / ((0 : ℕ)+1 : ℝ)) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  exact (Abc.PlainCount.abc_quadratic ha hb co eq).trans
    (mul_le_mul_of_nonneg_right (round_exp (by decide : 3 ≤ 59)) (by positivity))

theorem sharp_real (n : ℕ) : G.Bound (1 / ((n : ℝ)+1)) (K n) := by
  rcases (sharp_minimal n).1 with ⟨l,r,b,h⟩|⟨hz,he⟩
  · exact real_projective h
  · unfold K; rw [he,hz]; exact quadratic

theorem support_iff {m B : ℕ} :
    NatAt m B ↔ DoorTwo.AbcAt m (B^m) := by
  constructor
  · intro h a b c ha hb co eq
    have ht : 0 < a*b*c := Nat.mul_pos (Nat.mul_pos ha hb) (by omega)
    exact h a b c _ (a*b*c) ha hb co eq (Nat.radical_pos _) ht
      (Nat.dvd_radical_pow_self ht.ne')
  · intro h a b c u j ha hb co eq hu hj dvd
    have t := radical_dvd_radical dvd (pow_pos hu j).ne'
    rw [radical_pow _ hj.ne'] at t
    have r := Nat.le_of_dvd hu (dvd_trans t radical_dvd_self)
    exact (h a b c ha hb co eq).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left r _))

theorem projective_input : ProjectiveInput := by
  intro n l r b e h
  apply support_iff.mpr
  apply DoorTwo.fromRealBound (by omega)
  simpa only [G.Bound, AbcVojtaHyperbolicity.NatAt, AbcVojtaHyperbolicity.natRadical,
    Nat.cast_add, Nat.cast_one] using real_projective h

theorem plain_input : PlainInput := by
  apply support_iff.mpr
  apply DoorTwo.fromRealBound (by decide)
  simpa only [G.Bound, AbcVojtaHyperbolicity.NatAt, AbcVojtaHyperbolicity.natRadical,
    Nat.cast_zero, Nat.cast_one, zero_add] using quadratic

theorem sharp_integer (n : ℕ) : NatAt (n+1) (K n) :=
  effective projective_input plain_input n

/-- All listed certificates, including ones at stronger indices, give
    integer constants for the very same NatAt statement. -/
theorem every_endpoint {n j e : ℕ} (hn : n ≤ j)
    (h : Published j e ∨ Achieved j e ∨ StockAchieved j e) :
    G.Bound (1 / ((n : ℝ)+1)) (integer e) ∧ NatAt (n+1) (integer e) := by
  have le : K n ≤ integer e := integer_mono (index_minimum hn h)
  constructor
  · intro a b c ha hb co eq
    refine (sharp_real n a b c ha hb co eq).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    exact_mod_cast le
  · intro a b c u i ha hb co eq hu hi dvd
    exact (sharp_integer n a b c u i ha hb co eq hu hi dvd).trans
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left le _))

theorem displayed_valid : AbcVojtaHyperbolicity.AbcQTower := by
  intro n a b c ha hb co eq
  refine (sharp_real n a b c ha hb co eq).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  have h : K n ≤ AbcVojtaHyperbolicity.tower 10 (2^15*(n+2)) := (exact_height n).2.2.le
  exact_mod_cast h

theorem doorTwo_premise (k : ℕ) : DoorTwo.AbcAt (k+5) (K (k+4)^(k+5)) :=
  support_iff.mp (sharp_integer (k+4))

theorem doorTwo_both {k x y d : ℕ} (hx : 0 < x) (hy : 0 < y) (hd : 0 < d)
    (co : x.Coprime y) (gap : Gap x y d) :
    max (x^3) (y^2) ^ k ≤ hallC k * d^(6*(k+6)) :=
  DoorTwo.hallGap (doorTwo_premise k) hx hy hd co gap

theorem hall_all {k x y d : ℕ} (hx : 0 < x) (hy : 0 < y) (hd : 0 < d) (gap : Gap x y d) :
    max (x^3) (y^2) ^ k * common x y d ^ 6 ≤ hallC k * d^(6*(k+6)) :=
  hall_both projective_input hx hy hd gap

theorem threshold_all {k x y d : ℕ} (hk : 1 ≤ k) (hx : X0 k < x) (hy : 0 < y)
    (hd : 0 < d) (gap : Gap x y d) : x^(k-1) < d^(2*(k+6)) :=
  hall_threshold projective_input hk hx hy hd gap

end Door13Application

#print axioms Door13Application.block
#print axioms Door13Application.round_exp
#print axioms Door13Application.real_projective
#print axioms Door13Application.quadratic
#print axioms Door13Application.sharp_real
#print axioms Door13Application.support_iff
#print axioms Door13Application.projective_input
#print axioms Door13Application.plain_input
#print axioms Door13Application.sharp_integer
#print axioms Door13Application.every_endpoint
#print axioms Door13Application.displayed_valid
#print axioms Door13Application.doorTwo_premise
#print axioms Door13Application.doorTwo_both
#print axioms Door13Application.hall_all
#print axioms Door13Application.threshold_all
