module

public import AbcConjecture.Foundations.Places.FiberBounds.PointEvaluation.Forms
public import AbcConjecture.Foundations.Places.VolumeMonotonicity
import AbcConjecture.Foundations.Preliminaries.DefinableSubmodules.RelativeLength

@[expose] public section

open scoped BigOperators
noncomputable section
namespace AbcFoundations
namespace PointEval
open Arith HarderNarasimhan PP.Sub
variable {A : Arith} (d : Degree A) {p : ℤ × ℤ}

theorem one_le_max (h : IsCoprime p.1 p.2) : 1 ≤ max p.1.natAbs p.2.natAbs := by
  by_contra hlt
  have h₁ : p.1 = 0 := by omega
  have h₂ : p.2 = 0 := by omega
  rw [h₁, h₂] at h
  exact not_isCoprime_zero_zero h

theorem ht_of_lt (h : p.1.natAbs < p.2.natAbs) : ht p = Real.log |(p.2 : ℝ)| := by
  rw [ht, max_eq_right h.le, Nat.cast_natAbs, Int.cast_abs]

theorem normLe_evRow (p : ℤ × ℤ) (j : ℕ) :
    NormLe (evRow (qq p) (j + 1)) (((max p.1.natAbs p.2.natAbs : ℕ) : ℝ) ^ j) := fun _ i => by
  have h₁ : |(p.1 : ℝ)| ≤ (max p.1.natAbs p.2.natAbs : ℕ) := by
    rw [← Int.cast_abs, ← Nat.cast_natAbs]
    exact_mod_cast le_max_left _ _
  have h₂ : |(p.2 : ℝ)| ≤ (max p.1.natAbs p.2.natAbs : ℕ) := by
    rw [← Int.cast_abs, ← Nat.cast_natAbs]
    exact_mod_cast le_max_right _ _
  have split : j = i + (j + 1 - 1 - i) := by omega
  conv_rhs => rw [split, pow_add]
  simp only [evRow, qq, Rat.cast_mul, Rat.cast_pow, Rat.cast_intCast, abs_mul, abs_pow]
  gcongr

theorem degTw_mulLin_le (ν : Twist A) (h : IsCoprime p.1 p.2) {e : ℕ} {S : A.M.Sub (Fin e)} (hS : A.Word S) :
    d.degTw ν (img (mulLin p.2 (-p.1) e) S) ≤ d.degTw ν S - FiniteLengthSystem.lg S * ht p + 2 * mg (2 * e + 1) := by
  obtain ⟨s, hs⟩ := exists_split_mulLin h.symm.neg_right e
  have div := d.div_le hS h
  rw [← Int.cast_neg, ← intCastMatrix_mulLin, d.ratVolume_cast hS, d.vol_split ν hs hS] at div
  linarith

theorem vol_evRow_le (h : IsCoprime p.1 p.2) {j : ℕ} {S : A.M.Sub (Fin (j + 1))} (hS : A.Word S) :
    d.vol S (evRow p (j + 1)) ≤ j * ht p * FiniteLengthSystem.lg (img (evRow p (j + 1)) S) + 2 * mg (j + 2) := by
  have pos : (0 : ℝ) < (max p.1.natAbs p.2.natAbs : ℕ) := by exact_mod_cast one_le_max h
  have K := d.ratVolume_le hS (pow_pos pos j) (normLe_evRow p j)
  rw [← intCastMatrix_evRow, d.ratVolume_cast hS, Real.log_pow, Fintype.card_fin, Fintype.card_unit] at K
  rw [ht]
  linarith

def toTower (s : ℚ) (R e : ℕ) : Matrix (Fin (2 * R + 1)) (Fin e) ℚ :=
  fun i j => if (i : ℕ) = 2 * R - j then s ^ (j - 2 * R) else 0

theorem normLe_toTower {s : ℚ} (hs : |s| ≤ 1) (R e : ℕ) : NormLe (toTower s R e) 1 := fun i j => by
  rw [toTower]
  split_ifs
  · exact_mod_cast (abs_pow s _).trans_le (pow_le_one₀ (abs_nonneg s) hs)
  · simp

theorem map_toTower_le {z : A.M.F} {R : ℕ} (hz : IsIntegerLabel z R) (s : ℚ) (e : ℕ) :
    (directSumSub fun j : Fin e => z.step (R - j)).map (toTower s R e) ≤ towerSub z R := by
  rintro _ ⟨x, hx, rfl⟩
  refine (mem_directSumSub _ _).2 fun i => act_mem fun j => ?_
  rw [toTower]
  split_ifs with h
  · refine Submodule.smul_mem _ _ ?_
    rcases le_total (j : ℕ) (2 * R) with hj | hj
    · rw [h, Nat.cast_sub hj, show ((2 * R : ℕ) : ℝ) - j - R = R - j by push_cast; ring]
      exact (mem_directSumSub _ _).1 hx j
    · rw [h, Nat.sub_eq_zero_of_le hj, Nat.cast_zero, zero_sub, hz.2.1]
      exact mem_top _
  · rw [zero_smul]
    exact Submodule.zero_mem _

theorem evRow_eq_tower {a b : ℚ} (ha : a ≠ 0) (hb : b ≠ 0) (R j : ℕ) : evRow (a, b) (j + 1) =
    (b ^ j * (a / b) ^ R) • (towerRow (b / a) R * toTower (a / b) R (j + 1)) := by
  ext u i
  have hi : (i : ℕ) ≤ j := Nat.lt_succ_iff.1 i.2
  have hs : a / b ≠ 0 := div_ne_zero ha hb
  have entry : (towerRow (b / a) R * toTower (a / b) R (j + 1)) u i = (a / b) ^ ((i : ℤ) - R) := by
    rw [Matrix.mul_apply, Finset.sum_eq_single ⟨2 * R - i, by omega⟩
      (fun l _ hl => by rw [toTower, ite_eq_right fun e => hl (Fin.ext e), mul_zero]) (by simp),
      towerRow, toTower, ite_eq_left rfl, ← inv_div a b, inv_zpow', ← zpow_natCast, ← zpow_add₀ hs]
    congr 1
    simp only
    omega
  rw [Matrix.smul_apply, entry, smul_eq_mul, mul_assoc, ← zpow_natCast (a / b) R, ← zpow_add₀ hs, add_sub_cancel,
    zpow_natCast, evRow, add_tsub_cancel_right, div_pow, pow_sub₀ _ hb hi]
  ring

theorem vol_evRow_le_bFin (h₀ : p.1 ≠ 0) (h : p.1.natAbs < p.2.natAbs) {z : A.M.F} {R : ℕ} (fin : A.Fin' z)
    (hz : IsIntegerLabel z R) {j : ℕ} {S : A.M.Sub (Fin (j + 1))} (hS : A.Word S)
    (le : S ≤ directSumSub fun i : Fin (j + 1) => z.step (R - i)) :
    d.vol S (evRow p (j + 1)) ≤
      (j * ht p - R * Real.log |((p.2 / p.1 : ℚ) : ℝ)|) * FiniteLengthSystem.lg (img (evRow p (j + 1)) S) +
      d.bFin (towerSub z R) (towerRow (p.2 / p.1) R) (img (evRow p (j + 1)) S) + 3 * mg (2 * R + 1 + (j + 1)) := by
  have ha : (p.1 : ℚ) ≠ 0 := Int.cast_ne_zero.2 h₀
  have hb : (p.2 : ℚ) ≠ 0 := Int.cast_ne_zero.2 (by omega)
  have hs : |(p.1 / p.2 : ℚ)| ≤ 1 := by
    rw [abs_div, div_le_one (abs_pos.2 hb), ← Int.cast_abs, ← Int.cast_abs, Int.cast_le,
      ← Int.natCast_natAbs, ← Int.natCast_natAbs, Nat.cast_le]
    exact h.le
  have inf := d.ratVolume_le_bFin_add (word_towerSub fin R) hS (t := towerRow (p.2 / p.1) R) (t' := evRow (qq p) (j + 1))
    (mul_ne_zero (pow_ne_zero j hb) (pow_ne_zero R (div_ne_zero ha hb))) (normLe_toTower hs R _)
    ((map_mono _ le).trans (map_toTower_le hz _ _))
    (by rw [← evRow_eq_tower ha hb, qq, sub_self, comap_zero]; exact le_top)
  have log : Real.log |((p.2 ^ j * (p.1 / p.2) ^ R : ℚ) : ℝ)| =
      j * ht p - R * Real.log |((p.2 / p.1 : ℚ) : ℝ)| := by
    have ha' : (p.1 : ℝ) ≠ 0 := by exact_mod_cast ha
    have hb' : (p.2 : ℝ) ≠ 0 := by exact_mod_cast hb
    push_cast
    simp only [ht_of_lt h, Real.log_abs, Real.log_mul (pow_ne_zero j hb') (pow_ne_zero R (div_ne_zero ha' hb')),
      Real.log_pow, Real.log_div ha' hb', Real.log_div hb' ha']
    ring
  rw [log, ← intCastMatrix_evRow, d.ratVolume_cast hS, Fintype.card_fin, Fintype.card_fin] at inf
  linarith

theorem Gamma_le_tensorDirectSum {k : ℕ} (E : IntegerNodeData A k) {v : Fin k} (h : E.gz v = 1) (e : ℕ) :
    E.Gam e ≤ directSumSub fun j : Fin e => (E.z v).step (E.R v - j) := by
  refine (iInf_le _ v).trans_eq ?_
  rw [E.cast, ← intCastMatrix_formMat, h, formMat_one, intCastMatrix₂, Matrix.map_one _ Int.cast_zero Int.cast_one, PP.Sub.map_one]

theorem margin_le (R : ℕ) : (2 * R : ℕ) * (5 * mg (4 * R + 1)) ≤ 200 * (R : ℝ) ^ 2 * Real.log (2 * R) := by
  rcases R.eq_zero_or_pos with rfl | hR
  · simp
  have h : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have h₁ : Real.log (2 * (4 * R + 1)) ≤ 4 * Real.log (2 * R) := by
    have : (R : ℝ) ≤ R ^ 4 := le_self_pow₀ h (by norm_num)
    calc Real.log (2 * (4 * R + 1)) ≤ Real.log ((2 * R) ^ 4) := Real.log_le_log (by positivity) (by linarith)
      _ = 4 * Real.log (2 * R) := by rw [Real.log_pow]; norm_num
  have h₂ : mg (4 * R + 1) ≤ 5 * R * (4 * Real.log (2 * R)) := by
    rw [mg, show ((4 * R + 1 : ℕ) : ℝ) = 4 * R + 1 by push_cast; ring]
    exact mul_le_mul (by linarith) h₁ (Real.log_nonneg (by linarith)) (by positivity)
  push_cast
  nlinarith

end PointEval
end AbcFoundations
