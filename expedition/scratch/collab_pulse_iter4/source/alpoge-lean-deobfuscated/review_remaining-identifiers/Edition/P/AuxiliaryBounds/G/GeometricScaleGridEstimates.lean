/- Reading edition
Builds a finite geometric grid of scales with ratio (1 + η/2)/(1 − η/4), proving
monotonicity, separation, cardinality at most 2/η, and Riemann‑sum approximations of L and
L² integrals.
-/

module

public import P.AuxiliaryBounds.L.LogWindowEnergyDecomposition

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open scoped BigOperators
noncomputable section

namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.GrowthScaleModels.ScaleAssembly
open _root_.AuxiliaryTheory

theorem geometric_sub_log_sum_bounds {a ρ : ℝ} (ha : 0 ≤ a) (hρ : 0 < ρ) (K : ℕ) :
    ∑ k ∈ Finset.range K, a * ρ ^ k * Real.log ρ ≤ a * ρ ^ K - a ∧
      a * ρ ^ K - a ≤ ρ * ∑ k ∈ Finset.range K, a * ρ ^ k * Real.log ρ := by
  have hl : Real.log ρ ≤ ρ - 1 := Real.log_le_sub_one_of_pos hρ
  have hu : ρ - 1 ≤ ρ * Real.log ρ := by
    linarith [mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos hρ) hρ.le, mul_inv_cancel₀ hρ.ne']
  induction K with
  | zero => simp
  | succ n ih =>
    have hp : 0 ≤ a * ρ ^ n := mul_nonneg ha (pow_nonneg hρ.le n)
    simp only [Finset.sum_range_succ, show a * ρ ^ (n + 1) = a * ρ ^ n * ρ by ring]
    exact ⟨by linarith [ih.1, mul_le_mul_of_nonneg_left hl hp], by linarith [ih.2, mul_le_mul_of_nonneg_left hu hp]⟩

def scaleRatio (η : ℝ) : ℝ := (1 + η / 2) / (1 - η / 4)
def count2 (θ η : ℝ) : ℕ := ⌊Real.log θ⁻¹ / PrimeCoordinates.logWindowWidth η⌋₊
def scaleAt (θ η L : ℝ) (k : ℕ) : ℝ := θ * L * scaleRatio η ^ k / (1 - η / 4)
def scales (θ η L : ℝ) : Finset ℝ := (Finset.range (count2 θ η)).image (scaleAt θ η L)

variable {θ η L : ℝ}

theorem ratio_and_dyadic_scale_bounds (hη : 0 < η) (hEtaLtQuarter : η < 1 / 4) : 1 < scaleRatio η ∧ scaleRatio η ≤ 1 + η ∧ η / 2 ≤ PrimeCoordinates.logWindowWidth η := by
  have hd : 0 < 1 - η / 4 := by linarith
  have r₁ : 1 < scaleRatio η := by rw [scaleRatio, lt_div_iff₀ hd]; linarith
  have r₃ : (scaleRatio η)⁻¹ ≤ 1 - η / 2 := by rw [scaleRatio, inv_div, div_le_iff₀ (by linarith)]; nlinarith
  exact ⟨r₁, by rw [scaleRatio, div_le_iff₀ hd]; nlinarith, (show η / 2 ≤ 1 - (scaleRatio η)⁻¹ by linarith).trans (Real.one_sub_inv_le_log_of_pos (by linarith : 0 < scaleRatio η))⟩

theorem lo_scale_at (hEtaLtQuarter : η < 1 / 4) (k : ℕ) : PrimeCoordinates.lo η (scaleAt θ η L k) = θ * L * scaleRatio η ^ k := by
  unfold PrimeCoordinates.lo scaleAt; exact div_mul_cancel₀ _ (ne_of_gt (by linarith))

theorem hi_scale_at (k : ℕ) : PrimeCoordinates.hi2 η (scaleAt θ η L k) = θ * L * scaleRatio η ^ (k + 1) := by
  rw [PrimeCoordinates.hi2, scaleAt, pow_succ]
  generalize scaleRatio η ^ k = p; rw [scaleRatio]; ring

theorem strict_mono_scale_at (h0 : 1 / 2 ≤ θ) (hη : 0 < η) (hEtaLtQuarter : η < 1 / 4) (hL : 0 < L) :
    StrictMono (scaleAt θ η L) := by
  intro a b hab
  unfold scaleAt
  exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left (pow_lt_pow_right₀ (ratio_and_dyadic_scale_bounds hη hEtaLtQuarter).1 hab)
    (mul_pos (by linarith) hL)) (by linarith)

theorem ratio_pow_count_and_count_bounds (h0 : 1 / 2 ≤ θ) (h1 : θ < 1) (hη : 0 < η) (hEtaLtQuarter : η < 1 / 4) :
    θ * scaleRatio η ^ count2 θ η ≤ 1 ∧ 1 - η ≤ θ * scaleRatio η ^ count2 θ η ∧ (count2 θ η : ℝ) ≤ 2 / η := by
  obtain ⟨r₁, r₂, hw₂⟩ := ratio_and_dyadic_scale_bounds hη hEtaLtQuarter
  have hθ : 0 < θ := by linarith
  have hρ : 0 < scaleRatio η := by linarith
  have wpos : 0 < PrimeCoordinates.logWindowWidth η := by linarith
  have inv : Real.log θ⁻¹ = -Real.log θ := Real.log_inv θ
  have two : θ⁻¹ ≤ 2 := by rw [inv_eq_one_div, div_le_iff₀ hθ]; linarith
  have fl : (count2 θ η : ℝ) * PrimeCoordinates.logWindowWidth η ≤ Real.log θ⁻¹ := (le_div_iff₀ wpos).1 (Nat.floor_le (div_nonneg (by rw [inv]; linarith [Real.log_neg hθ h1]) wpos.le))
  have hLogInvLtNextScale : Real.log θ⁻¹ < ((count2 θ η : ℝ) + 1) * PrimeCoordinates.logWindowWidth η := (div_lt_iff₀ wpos).1 (Nat.lt_floor_add_one _)
  have hLogScaledTheta : ∀ k : ℕ, Real.log (θ * scaleRatio η ^ k) = Real.log θ + k * PrimeCoordinates.logWindowWidth η := fun k => by rw [show PrimeCoordinates.logWindowWidth η = Real.log (scaleRatio η) from rfl, Real.log_mul hθ.ne' (pow_pos hρ k).ne', Real.log_pow]
  have hpos : 0 < θ * scaleRatio η ^ count2 θ η := by positivity
  refine ⟨?_, ?_, ?_⟩
  · have h := (Real.log_le_iff_le_exp hpos).1 (show Real.log (θ * scaleRatio η ^ count2 θ η) ≤ 0 by rw [hLogScaledTheta]; linarith)
    rwa [Real.exp_zero] at h
  · have h : 0 < Real.log (θ * scaleRatio η ^ (count2 θ η + 1)) := by rw [hLogScaledTheta]; push_cast; linarith
    have h' := (Real.lt_log_iff_exp_lt (by positivity)).1 h
    rw [Real.exp_zero, pow_succ, ← mul_assoc] at h'
    have e : 1 < θ * scaleRatio η ^ count2 θ η * (1 + η) := by linarith [mul_le_mul_of_nonneg_left r₂ hpos.le]
    nlinarith [mul_pos (sub_pos.2 e) (show (0 : ℝ) < 1 - η by linarith), mul_nonneg hpos.le (sq_nonneg η)]
  · rw [le_div_iff₀ hη]
    linarith [mul_le_mul_of_nonneg_left hw₂ (Nat.cast_nonneg (α := ℝ) (count2 θ η)), Real.log_le_sub_one_of_pos (inv_pos.2 hθ)]

variable (h0 : 1 / 2 ≤ θ) (h1 : θ < 1) (hη : 0 < η) (hEtaLtQuarter : η < 1 / 4) (hL : 0 < L)
include h0 h1 hη hEtaLtQuarter hL

theorem scale_bounds_of_mem : ∀ l ∈ scales θ η L, L / 2 ≤ l ∧ PrimeCoordinates.hi2 η l ≤ L := by
  intro l hl
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hl
  obtain ⟨r₁, -, -⟩ := ratio_and_dyadic_scale_bounds hη hEtaLtQuarter
  have hThetaLPos : 0 < θ * L := mul_pos (by linarith) hL
  have mono : scaleRatio η ^ (k + 1) ≤ scaleRatio η ^ count2 θ η := pow_le_pow_right₀ r₁.le (Finset.mem_range.1 hk)
  refine ⟨?_, ?_⟩
  · rw [scaleAt, le_div_iff₀ (by linarith)]
    nlinarith [le_mul_of_one_le_right hThetaLPos.le (one_le_pow₀ r₁.le (n := k)), mul_le_mul_of_nonneg_right h0 hL.le, mul_pos hL hη]
  · rw [hi_scale_at]
    nlinarith [mul_le_mul_of_nonneg_left mono hThetaLPos.le, mul_le_mul_of_nonneg_left (ratio_pow_count_and_count_bounds h0 h1 hη hEtaLtQuarter).1 hL.le]

omit h1 in
theorem hi_le_lo_of_lt : ∀ l ∈ scales θ η L, ∀ l' ∈ scales θ η L, l < l' → PrimeCoordinates.hi2 η l ≤ PrimeCoordinates.lo η l' := by
  intro l hl l' hl' hlt
  obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hl
  obtain ⟨k', -, rfl⟩ := Finset.mem_image.1 hl'
  have step : scaleRatio η ^ (k + 1) ≤ scaleRatio η ^ k' :=
    pow_le_pow_right₀ (ratio_and_dyadic_scale_bounds hη hEtaLtQuarter).1.le ((strict_mono_scale_at h0 hη hEtaLtQuarter hL).lt_iff_lt.1 hlt)
  rw [hi_scale_at, lo_scale_at hEtaLtQuarter]
  exact mul_le_mul_of_nonneg_left step (mul_pos (by linarith) hL).le

omit hL in
theorem card_scales_le : ((scales θ η L).card : ℝ) ≤ 2 / η := by
  have hc : (scales θ η L).card ≤ count2 θ η := Finset.card_image_le.trans (Finset.card_range _).le
  exact le_trans (by exact_mod_cast hc) (ratio_pow_count_and_count_bounds h0 h1 hη hEtaLtQuarter).2.2

omit h1 in
theorem sum_lo_eq_sum_geometric (f : ℝ → ℝ) :
    ∑ l ∈ scales θ η L, f (PrimeCoordinates.lo η l) = ∑ k ∈ Finset.range (count2 θ η), f (θ * L * scaleRatio η ^ k) := by
  unfold scales
  rw [Finset.sum_image (Set.injOn_of_injective (strict_mono_scale_at h0 hη hEtaLtQuarter hL).injective)]
  exact Finset.sum_congr rfl fun k _ => by rw [lo_scale_at hEtaLtQuarter]

theorem abs_sum_lo_mul_dyadic_scale_sub_le : |∑ l ∈ scales θ η L, PrimeCoordinates.lo η l * PrimeCoordinates.logWindowWidth η - (1 - θ) * L| ≤ 3 * η * L := by
  obtain ⟨r₁, r₂, -⟩ := ratio_and_dyadic_scale_bounds hη hEtaLtQuarter
  obtain ⟨u₁, hBound46, -⟩ := ratio_pow_count_and_count_bounds h0 h1 hη hEtaLtQuarter
  have hThetaLPos : 0 ≤ θ * L := (mul_pos (by linarith) hL).le
  rw [sum_lo_eq_sum_geometric h0 hη hEtaLtQuarter hL (· * PrimeCoordinates.logWindowWidth η)]
  change |∑ k ∈ Finset.range (count2 θ η), θ * L * scaleRatio η ^ k * Real.log (scaleRatio η) - (1 - θ) * L| ≤ 3 * η * L
  obtain ⟨g₁, g₂⟩ := geometric_sub_log_sum_bounds hThetaLPos (by linarith : 0 < scaleRatio η) (count2 θ η)
  set S := ∑ k ∈ Finset.range (count2 θ η), θ * L * scaleRatio η ^ k * Real.log (scaleRatio η)
  have S₀ : 0 ≤ S := Finset.sum_nonneg fun k _ => mul_nonneg (mul_nonneg hThetaLPos (pow_nonneg (by linarith) k)) (Real.log_nonneg r₁.le)
  have a₄ : η * S ≤ η * L := mul_le_mul_of_nonneg_left (by linarith [mul_le_mul_of_nonneg_right u₁ hL.le]) hη.le
  rw [abs_le]
  constructor <;> linarith [mul_pos hη hL, mul_le_mul_of_nonneg_right u₁ hL.le, mul_le_mul_of_nonneg_right hBound46 hL.le, mul_le_mul_of_nonneg_right r₂ S₀]

theorem abs_sum_lo_sq_mul_dyadic_scale_sub_le :
    |∑ l ∈ scales θ η L, PrimeCoordinates.lo η l ^ 2 * PrimeCoordinates.logWindowWidth η - (1 - θ ^ 2) / 2 * L ^ 2| ≤ 3 * η * L ^ 2 := by
  obtain ⟨r₁, r₂, w⟩ := ratio_and_dyadic_scale_bounds hη hEtaLtQuarter
  obtain ⟨u₁, hBound46, -⟩ := ratio_pow_count_and_count_bounds h0 h1 hη hEtaLtQuarter
  rw [sum_lo_eq_sum_geometric h0 hη hEtaLtQuarter hL (· ^ 2 * PrimeCoordinates.logWindowWidth η)]
  obtain ⟨g₁, g₂⟩ := geometric_sub_log_sum_bounds (sq_nonneg (θ * L)) (pow_pos (by linarith : 0 < scaleRatio η) 2) (count2 θ η)
  have two : ∑ k ∈ Finset.range (count2 θ η), (θ * L) ^ 2 * (scaleRatio η ^ 2) ^ k * Real.log (scaleRatio η ^ 2) =
      2 * ∑ k ∈ Finset.range (count2 θ η), (θ * L * scaleRatio η ^ k) ^ 2 * PrimeCoordinates.logWindowWidth η := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Real.log_pow, show PrimeCoordinates.logWindowWidth η = Real.log (scaleRatio η) from rfl, ← pow_mul, mul_comm 2 k, pow_mul]
    push_cast; ring
  have e : (θ * L) ^ 2 * (scaleRatio η ^ 2) ^ count2 θ η = (θ * scaleRatio η ^ count2 θ η) ^ 2 * L ^ 2 := by rw [← pow_mul, mul_comm 2 (count2 θ η), pow_mul]; ring
  rw [two, e] at g₁ g₂
  set T := ∑ k ∈ Finset.range (count2 θ η), (θ * L * scaleRatio η ^ k) ^ 2 * PrimeCoordinates.logWindowWidth η
  set u := θ * scaleRatio η ^ count2 θ η
  have T₀ : 0 ≤ T := Finset.sum_nonneg fun k _ => mul_nonneg (sq_nonneg _) (by linarith)
  have q₁ : u ^ 2 ≤ 1 := by nlinarith
  have q₂ : 1 - 2 * η ≤ u ^ 2 := by nlinarith [mul_self_le_mul_self (by linarith : (0 : ℝ) ≤ 1 - η) hBound46]
  have q₃ : scaleRatio η ^ 2 ≤ 1 + 3 * η := by nlinarith [mul_le_mul r₂ r₂ (by linarith : (0 : ℝ) ≤ scaleRatio η) (by linarith)]
  have T₁ : T ≤ L ^ 2 / 2 := by linarith [sq_nonneg (θ * L), mul_le_mul_of_nonneg_right q₁ (sq_nonneg L)]
  rw [abs_le]
  constructor <;> linarith [sq_nonneg (θ * L), mul_pos hη (pow_pos hL 2), mul_le_mul_of_nonneg_left T₁ hη.le, mul_le_mul_of_nonneg_right q₁ (sq_nonneg L),
    mul_le_mul_of_nonneg_right q₂ (sq_nonneg L), mul_le_mul_of_nonneg_right q₃ (by linarith : (0 : ℝ) ≤ 2 * T)]

end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.GrowthScaleModels.ScaleAssembly
