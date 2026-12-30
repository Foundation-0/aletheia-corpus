module

public import AbcConjecture.Foundations.Places.FiberBounds.SectionHeight
public import AbcConjecture.Foundations.Places.FiberBounds.NodeFibers.LinearWords
import AbcConjecture.Foundations.Places.FiberBounds.NodeFibers.EvaluationWord
import AbcConjecture.Foundations.Preliminaries.DefinableSubmodules.RelativeLengthBasic

@[expose] public section

open scoped BigOperators
noncomputable section
namespace AbcFoundations
namespace NodeFibers
open Arith HarderNarasimhan

theorem margin_le_of_le_four_mul_sq {n H m : ℕ} (hn : n ≤ 4 * m ^ 2) (hm : 1 ≤ m) (hH : 1 ≤ H) :
    mg n ≤ 12 * m ^ 2 * Real.log (2 * H * m) := by
  have hm' : (1 : ℝ) ≤ m := Nat.one_le_cast.2 hm
  have hH' : (1 : ℝ) ≤ H := Nat.one_le_cast.2 hH
  have big : (2 * m : ℝ) ≤ 2 * H * m := by nlinarith
  have log : Real.log (2 * (4 * m ^ 2 : ℕ)) ≤ 3 * Real.log (2 * H * m) := by
    rw [show (3 : ℝ) = (3 : ℕ) by norm_num, ← Real.log_pow]
    refine Real.log_le_log (by positivity) (le_trans ?_ (pow_le_pow_left₀ (by positivity) big 3))
    rw [mul_pow]
    push_cast
    linarith [pow_le_pow_right₀ hm' (show 2 ≤ 3 by norm_num)]
  refine (margin_mono₂ hn).trans ((mul_le_mul_of_nonneg_left log (Nat.cast_nonneg _)).trans_eq ?_)
  push_cast
  ring

theorem ht_nonneg (p : ℤ × ℤ) : 0 ≤ ht p := Real.log_natCast_nonneg _

theorem loss_le {j R H : ℕ} (hj : j < 2 * R) (hH : 1 ≤ H) (p : ℤ × ℤ) :
    loss ((j + 1) * (j + 1 + 2 * R - (j + 1) + 1)) (j + 1 + 2 * R) 1 +
        loss (j + 1 + (j + 1 + 2 * R)) (j + 1 + 2 * R) ((2 * H) ^ (2 * R)) +
        loss (j + 1 + (j + 1 + 2 * R)) (j + 1) 1 + loss (j + 1) 1 ((max p.1.natAbs p.2.natAbs : ℕ) ^ j) ≤
      104 * (R + 1) ^ 2 * Real.log (2 * H * (R + 1)) + 2 * (R + 1) * ht p := by
  have hH' : (1 : ℝ) ≤ H := Nat.one_le_cast.2 hH
  have hR : (0 : ℝ) ≤ R := Nat.cast_nonneg R
  have hj' : (j : ℝ) + 1 ≤ 2 * R := by exact_mod_cast hj
  have margin : ∀ n ≤ 4 * (R + 1) ^ 2, mg n ≤ 12 * (R + 1) ^ 2 * Real.log (2 * H * (R + 1)) := fun n hn => by
    exact_mod_cast margin_le_of_le_four_mul_sq hn (Nat.le_add_left 1 R) hH
  have sq : ∀ n : ℕ, n ≤ 10 * R → n ≤ 4 * (R + 1) ^ 2 := fun n hn => by nlinarith
  have m₁ := margin ((j + 1) * (j + 1 + 2 * R - (j + 1) + 1) + (j + 1 + 2 * R)) (by
    rw [Nat.add_sub_cancel_left]
    nlinarith)
  have m₂ := margin _ (sq (j + 1 + (j + 1 + 2 * R) + (j + 1 + 2 * R)) (by omega))
  have m₃ := margin _ (sq (j + 1 + (j + 1 + 2 * R) + (j + 1)) (by omega))
  have m₄ := margin _ (sq (j + 1 + 1) (by omega))
  have linearFormProduct : (j + 1 + 2 * R) * (2 * R) * Real.log (2 * H) ≤ 8 * (R + 1) ^ 2 * Real.log (2 * H * (R + 1)) :=
    mul_le_mul (by nlinarith) (Real.log_le_log (by positivity) (by nlinarith)) (Real.log_nonneg (by linarith))
      (by positivity)
  have ev : j * ht p ≤ 2 * (R + 1) * ht p := mul_le_mul_of_nonneg_right (by linarith) (ht_nonneg p)
  simp only [loss, Real.log_one, Real.log_pow, ← ht.eq_1]
  push_cast
  linarith

variable {A : Arith} (d : Degree A) {k : ℕ} (E : IntegerNodeData A k)

abbrev Red (P : Nat.Primes) : Type := {E' : Data (A.res P).M k // E.IsRed P E'}

def base (C : ℝ) : ℝ := ∑ v, d.D (E.z v) + C * E.RR ^ 2 * Real.log (2 * E.H * E.RR)

theorem track_Gam {C : ℝ} (hC : d.GamRedLaw C) {e : ℕ} (he : e ≤ 2 * E.RR + 1) (hR : 1 ≤ E.RR) :
    ∃ ε, Track d (E.Gam e) (fun P (E' : Red E P) => E'.1.Gam e) ε (2 * base d E C) := by
  obtain ⟨deg, δ, nonneg, sum, near⟩ := hC E e he hR
  rw [Finset.sum_neg_distrib] at deg
  refine ⟨δ, word_Gam E.toData E.fin e, nonneg, fun s => ?_, fun P E' => ?_⟩
  · rw [base]
    linarith [sum s]
  · rw [ValLat.d1_comm, FiniteLengthSystem.d1_of_le (red_Gam_le E P E'.1 E'.2 e), A.reduction_length]
    linarith [near P E'.1 E'.2, nonneg P]

theorem cast_ne_zero (K : Type) [Field K] {p : ℤ × ℤ} (hp : IsCoprime p.1 p.2) : ((p.1 : K), (p.2 : K)) ≠ 0 :=
  fun h => (hp.map (Int.castRingHom K)).ne_zero_or_ne_zero.elim (· (congrArg Prod.fst h)) (· (congrArg Prod.snd h))

theorem totalRange_reduction {P : Nat.Primes} (E' : Red E P) : E'.1.RR = E.RR := by rw [Data.RR, E'.2.2.2, Data.RR]

def level (C : ℝ) (p : ℤ × ℤ) : ℝ := (2 * E.RR + 1) * (2 * base d E C) +
  (104 * (E.RR + 1) ^ 2 * Real.log (2 * E.H * (E.RR + 1)) + 2 * (E.RR + 1) * ht p)

theorem track_step {C : ℝ} (hC : d.GamRedLaw C) {p : ℤ × ℤ} (hp : IsCoprime p.1 p.2) {j : ℕ} (hj : j < 2 * E.RR) :
    ∃ ε, Track d ((E.hn.fib (qq p)).step (E.RR - j))
      (fun P (E' : Red E P) => (E'.1.hn.fib (p.1, p.2)).step (E.RR - j)) ε (level d E C p) := by
  have hR : 1 ≤ E.RR := by omega
  have hH := SectionHeight.one_le_H E hR
  have size : (1 : ℝ) ≤ (2 * E.H) ^ (2 * E.RR) := one_le_pow₀ (by linarith [(Nat.one_le_cast (α := ℝ)).2 hH])
  have height : (1 : ℝ) ≤ (max p.1.natAbs p.2.natAbs : ℕ) ^ j := one_le_pow₀ (Nat.one_le_cast.2 (by
    rcases hp.ne_zero_or_ne_zero with h | h
    exacts [le_max_of_le_left (Int.natAbs_pos.2 h), le_max_of_le_right (Int.natAbs_pos.2 h)]))
  obtain ⟨_, start⟩ := track_Gam d E hC (e := j + 1) (by omega) hR
  obtain ⟨_, middle⟩ := ((start.copies _).img _ le_rfl (normLe_shifts (j + 1) (j + 1 + 2 * E.RR))).comap _ size
    (normLe_lStarInt E (j + 1) _)
  have track := middle.img _ height (normLe_evRow p j)
  rw [qq, fib_step_eq E.toData E.cast (cast_ne_zero ℚ hp) hj]
  refine ⟨_, (track.congr fun P E' => ?_).mono ?_⟩
  · have step := fib_step_eq E'.1 E'.2.1 (cast_ne_zero _ hp) (j := j) (by rwa [totalRange_reduction])
    rwa [E'.2.2.2, totalRange_reduction] at step
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
  have count : ((j + 1 + 2 * E.RR - (j + 1) + 1 : ℕ) : ℝ) = 2 * E.RR + 1 := by
    rw [Nat.add_sub_cancel_left]
    push_cast
    rfl
  rw [level, count]
  linarith [loss_le hj hH p]

end NodeFibers
end AbcFoundations
