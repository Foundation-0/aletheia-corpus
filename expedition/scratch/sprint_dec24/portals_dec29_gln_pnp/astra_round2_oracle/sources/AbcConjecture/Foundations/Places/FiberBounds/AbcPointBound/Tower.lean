module

public import AbcConjecture.Foundations.Places.FiberBounds.AbcPointBound.RealPlace
import AbcConjecture.Foundations.Places.VolumeMonotonicity.Basic

@[expose] public section

open scoped BigOperators
noncomputable section
namespace AbcFoundations
namespace AbcPoint
open Arith PP.Sub Matrix
variable {A : Arith} {y z : A.M.F} {R₀ R₁ e : ℕ}

def gate (x : ℚ) (R₀ e j : ℕ) : Matrix (Fin (2 * R₀ + 1)) (Fin e) ℚ := of fun k i =>
  if k.1 = 2 * R₀ - i.1 then i.1.choose j / 2 ^ e * x⁻¹ ^ (i.1 - 2 * R₀) else 0
def scale (c x : ℚ) (R₀ e j : ℕ) : ℚ := 2 ^ e * c ^ ((e : ℤ) - 1 - j) * x ^ ((j : ℤ) - R₀)

theorem normLe_gate_one {x : ℚ} (hx : 1 ≤ x) (j : ℕ) : NormLe (gate x R₀ e j) 1 := fun k i => by
  rw [← Rat.cast_abs, ← Rat.cast_one, Rat.cast_le, gate, of_apply]
  split_ifs
  · have h₁ : (i.1.choose j : ℚ) ≤ 2 ^ e := by
      exact_mod_cast (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right two_pos i.2.le)
    have hx₀ : 0 ≤ x⁻¹ := inv_nonneg.2 (zero_le_one.trans hx)
    rw [abs_of_nonneg (by positivity)]
    exact (mul_le_of_le_one_left (by positivity) (div_le_one_of_le₀ h₁ (by positivity))).trans
      (pow_le_one₀ hx₀ (inv_le_one_of_one_le₀ hx))
  · simp

theorem map_coef_gate_le_towerSub (hy : HarderNarasimhan.IsIntegerLabel y R₀) (x : ℚ) (j : ℕ) : (coef y R₀ e).map (gate x R₀ e j) ≤ towerSub y R₀ := by
  refine map_tensorDirectSum_le fun k i h => ?_
  have hk : k.1 = 2 * R₀ - i.1 := by_contra fun hk => h (ite_eq_right hk)
  rcases le_total i.1 (2 * R₀) with hi | hi
  · refine y.anti (le_of_eq ?_)
    rw [hk, Nat.cast_sub hi]
    push_cast
    ring
  · rw [hk, Nat.sub_eq_zero_of_le hi, Nat.cast_zero, zero_sub, hy.2.1]
    exact le_top

theorem taylor_eq {a c : ℚ} (ha : a ≠ 0) (hc : c ≠ 0) {q : ℕ} (h : q ≤ e) (j : Fin q) (i : Fin e) :
    taylor a c q e j i = scale c (c / a) R₀ e j * (towerRow (c / a) R₀ * gate (c / a) R₀ e j) () i := by
  have hx : c / a ≠ 0 := div_ne_zero hc ha
  rw [taylor_apply h, mul_apply, Finset.sum_eq_single ⟨2 * R₀ - i.1, by omega⟩
    (fun k _ hk => by rw [gate, of_apply, ite_eq_right fun e => hk (Fin.ext e), mul_zero]) (by simp),
    gate, of_apply, ite_eq_left rfl, towerRow, scale]
  rcases lt_or_ge i.1 j.1 with hij | hij
  · simp [Nat.choose_eq_zero_of_lt hij]
  have e₁ : a ^ (i.1 - j.1) = c ^ ((i : ℤ) - j) * (c / a) ^ ((j : ℤ) - i) := by
    rw [← neg_sub (i : ℤ), _root_.zpow_neg, ← _root_.inv_zpow, ← mul_zpow, inv_div, mul_div_cancel₀ _ hc,
      ← Nat.cast_sub hij, zpow_natCast]
  have e₂ : c ^ ((e : ℤ) - 1 - j) = c ^ ((i : ℤ) - j) * c ^ (e - 1 - i.1) := by
    rw [← zpow_natCast, ← zpow_add₀ hc]
    congr 1
    omega
  have e₃ : (c / a) ^ ((j : ℤ) - i) = (c / a) ^ ((j : ℤ) - R₀) * (c / a) ^ (((2 * R₀ - i.1 : ℕ) : ℤ) - R₀) *
      (c / a)⁻¹ ^ (i.1 - 2 * R₀) := by
    rw [inv_pow, ← zpow_natCast, ← _root_.zpow_neg, ← zpow_add₀ hx, ← zpow_add₀ hx]
    congr 1
    omega
  rw [e₁, e₂, e₃]
  field_simp

theorem log_scale {a c : ℕ} (ha : 0 < a) (hc : 0 < c) (j : ℕ) : Real.log (scale c (c / a) R₀ e j) =
    e * Real.log 2 + (e - 1 - j) * Real.log c + (j - R₀) * Real.log (c / a) := by
  rw [scale]
  push_cast
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_pow,
    Real.log_zpow, Real.log_zpow]
  push_cast
  rfl

variable (d : Degree A) {Γ : A.M.Sub (Fin e)}

theorem at_infty {a c : ℕ} (ha : 0 < a) (hac : a ≤ c) (he : 2 * R₁ ≤ e) (hΓ : A.Word Γ) (fy : A.Fin' y)
    (hy : HarderNarasimhan.IsIntegerLabel y R₀) (fz : A.Fin' z) (le : Γ ≤ coef y R₀ e)
    (top : Γ.map (taylor (a : ℚ) c (2 * R₁) e) ⊔ HarderNarasimhan.filtrationLattice z R₁ = ⊤) {m : ℝ}
    (inf4 : d.ratVolume (towerSub y R₀) (towerRow (c / a) R₀) ≤ y.mean * Real.log (c / a) + m) : ∃ q : ℚ, 0 < q ∧
    d.ratVolume (subDirectSum Γ (HarderNarasimhan.filtrationLattice z R₁)) (fromCols (taylor (a : ℚ) c (2 * R₁) e) (q • 1)) -
        FiniteLengthSystem.lg (HarderNarasimhan.filtrationLattice z R₁) * Real.log q ≤
      ∑ j, stepColength z R₁ j * (e * Real.log 2 + (e - 1 - j) * Real.log c - (R₀ - j - y.mean) * Real.log (c / a)) -
        d.bInf z y R₁ R₀ (c / a) + 2 * R₁ * (m + 3 * mg (4 * R₀ + 3)) +
        3 * mg ((2 * R₀ + 2) * (2 * R₁) + (e + 2 * R₁)) := by
  have hc : 0 < c := ha.trans_le hac
  have hx : (1 : ℚ) ≤ c / a := (one_le_div (by positivity)).2 (by exact_mod_cast hac)
  have pos : ∀ j : Fin (2 * R₁), 0 < scale c (c / a) R₀ e j := fun j => by rw [scale]; positivity
  have onto := map_towerSub hy (x := c / a) (by positivity)
  obtain ⟨q, hq, hn⟩ := exists_scale (towerRow (c / a) R₀) pos
  refine ⟨q, hq, ?_⟩
  have mon := ratVolume_rows_le d hΓ (word_towerSub fy R₀) onto (U := fun j : Fin (2 * R₁) => z.step (R₁ - j))
    (fun j => fz.2 _) (q := q) (fun j => (pos j).ne') (fun j => normLe_gate_one hx j)
    (fun j => (map_mono _ le).trans (map_coef_gate_le_towerSub hy _ j))
    (taylor_eq (by positivity) (by positivity) he)
    (by rw [map_fromCols, map_smul_of_isUnit hq.ne'.isUnit, PP.Sub.map_one]; exact top)
  have rows := Finset.sum_le_sum fun (j : Fin (2 * R₁)) (_ : j ∈ Finset.univ) =>
    ratVolume_row_le d (word_towerSub fy R₀) onto (fz.2 (R₁ - j)) (pos j) hq (hn j)
  have b : d.bInf z y R₁ R₀ (c / a) = ∑ j : Fin (2 * R₁), (d.bFin (towerSub y R₀) (towerRow (c / a) R₀)
      (z.step (R₁ - j)) - (1 - stepColength z R₁ j) * (y.mean * Real.log (c / a))) := by
    rw [Degree.bInf, sum_levels R₁ fun i => d.bFin (towerSub y R₀) (towerRow (c / a) R₀) (z.step i) -
      FiniteLengthSystem.lg (z.step i) * (y.mean * Real.log |((c / a : ℚ) : ℝ)|), abs_of_pos (by positivity)]
    simp only [stepColength, sub_sub_cancel, Rat.cast_div, Rat.cast_natCast]
  simp only [Fintype.card_fin] at mon rows
  rw [show 2 * (2 * R₀ + 1) + 1 = 4 * R₀ + 3 by ring] at rows
  have count : 2 * R₁ * (m + 3 * mg (4 * R₀ + 3)) = ∑ _j : Fin (2 * R₁), (m + 3 * mg (4 * R₀ + 3)) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul, Nat.cast_two]
  rw [HarderNarasimhan.filtrationLattice, HarderNarasimhan.length_directSumSub, Finset.sum_mul, b, count, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib,
    sub_le_iff_le_add, add_right_comm, ← Finset.sum_add_distrib]
  refine mon.trans (add_le_add (rows.trans (Finset.sum_le_sum fun j _ => ?_)) le_rfl)
  rw [log_scale ha hc, stepColength]
  linarith

end AbcPoint
end AbcFoundations
