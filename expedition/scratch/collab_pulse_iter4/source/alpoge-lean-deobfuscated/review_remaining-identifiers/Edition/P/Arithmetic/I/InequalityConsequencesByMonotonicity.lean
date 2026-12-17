/- Reading edition
Shows the general explicit inequality is monotone in its exceptional bound and error term.
It restricts to the diagonal and derives three tower-type consequences by comparing
logarithmic and growth error terms.
-/

import P.Arithmetic.L.LocalJacobianHeightTransferBounds
import P.Arithmetic.P.PairHeightTransferPreliminaries

noncomputable section
namespace ArithmeticCore.ExplicitTowerBounds
open NumberField ArithmeticCore.Complete2 ArithmeticCore.Complete2.IdealSheafHeightBounds ArithmeticCore.V.AtlasAssembly ArithmeticCore.EffectiveHeights.LiftedPairHeightBounds

namespace InequalityConsequences

theorem placeBound_mono {e e' : ℕ → ℕ → ℕ → ℕ} {err err' : ℕ → ℕ → ℕ → ℝ → ℝ} (h : ParameterizedAtlasPlaceBound e err)
    (he : ∀ g n d, e g n d ≤ e' g n d) (hErrLe21 : ∀ g n d L, 0 ≤ L → err g n d L ≤ err' g n d L) :
    ParameterizedAtlasPlaceBound e' err' := by
  intro g n k _ _ V q s 𝒜 K A φ κ a m σ hS hK hφ hκ hA hm hσ ha F _ _ _ P hP
  exact (h g n k V q s 𝒜 K A φ κ a m σ hS hK hφ hκ hA hm hσ ha F P hP).imp (exceptional_mono (he _ _ _))
    fun hb b T Y W c u v hCoprimeBound hc => (hb b T Y W c u v hCoprimeBound hc).trans
      (add_le_add le_rfl (hErrLe21 _ _ _ _ (log_abs_discr_nonneg36 F)))

theorem restrict_diagonal_bound {e : ℕ → ℕ → ℕ → ℕ} {err : ℕ → ℕ → ℕ → ℝ → ℝ} {e' : ℕ → ℕ → ℕ} {err' : ℕ → ℕ → ℝ → ℝ}
    (h : ParameterizedAtlasPlaceBound e err) (he : ∀ g d, e g g d ≤ e' g d) (hErrLe21 : ∀ g d L, 0 ≤ L → err g g d L ≤ err' g d L) :
    IdealSheafHeightBounds.AtlasHeightInequality e' err' := by
  intro g k _ _ V q s 𝒜 K A φ κ a m σ hS hK hφ hκ hA hm hσ ha F _ _ _ P hP
  exact (h g g k V q s 𝒜 K A φ κ a m σ hS hK hφ hκ hA hm hσ ha F P hP).imp (exceptional_mono (he _ _))
    fun hb b T Y W c u v hCoprimeBound hc => (hb b T Y W c u v hCoprimeBound hc).trans
      (add_le_add le_rfl (hErrLe21 _ _ _ (log_abs_discr_nonneg36 F)))

theorem add_nat_cast_mono {a b : ℕ} (L : ℝ) (h : a ≤ b) : L + a ≤ L + b := by
  gcongr

theorem log_le_log2_add_one (N : ℕ) : Real.log N ≤ Nat.log 2 N + 1 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  have h₁ : (N : ℝ) ≤ 2 ^ (Nat.log 2 N + 1) := by exact_mod_cast (Nat.lt_pow_succ_log_self one_lt_two N).le
  have h₂ := Real.log_le_log (by exact_mod_cast hN) h₁
  rw [Real.log_pow] at h₂
  have h₃ : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have h₄ : (0 : ℝ) ≤ (Nat.log 2 N + 1 : ℕ) := Nat.cast_nonneg _
  have h₅ := mul_le_mul_of_nonneg_left h₃ h₄
  push_cast at h₂ h₅
  linarith

theorem add_mul_log_le (s N d : ℕ) :
    (d : ℝ) + d * (1 + 2 * Real.log N) ≤ d * ((s + 2 * Nat.log 2 N + 4 : ℕ) : ℝ) := by
  have h := log_le_log2_add_one N
  have hs : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have hc : (2 : ℝ) + 2 * Real.log N ≤ ((s + 2 * Nat.log 2 N + 4 : ℕ) : ℝ) := by
    push_cast
    linarith
  calc (d : ℝ) + d * (1 + 2 * Real.log N) = d * (2 + 2 * Real.log N) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg d)

theorem mul_add_le_of_add_le {X T Y d : ℕ} {L : ℝ} (hL : 0 ≤ L) (h : X + T ≤ Y) :
    (X : ℝ) * (d * (1 + Real.log d) ^ X + L) + d * T ≤ (Y : ℝ) * (d * (1 + Real.log d) ^ Y + L) := by
  have hc : 1 ≤ 1 + Real.log d := le_add_of_nonneg_right (Real.log_natCast_nonneg d)
  have h1 : (d : ℝ) * (1 + Real.log d) ^ X + L ≤ d * (1 + Real.log d) ^ Y + L := by
    have := pow_le_pow_right₀ hc (show X ≤ Y by omega)
    gcongr
  have h2 : (d : ℝ) ≤ d * (1 + Real.log d) ^ Y + L :=
    le_add_of_le_of_nonneg (le_mul_of_one_le_right (Nat.cast_nonneg d) (one_le_pow₀ hc)) hL
  have h3 : (X : ℝ) + T ≤ Y := by exact_mod_cast h
  generalize (d : ℝ) * (1 + Real.log d) ^ Y + L = M at h1 h2
  have hM : 0 ≤ M := (Nat.cast_nonneg d).trans h2
  rw [mul_comm (d : ℝ) T]
  calc _ ≤ X * M + T * M := by gcongr
    _ = (X + T) * M := by ring
    _ ≤ _ := by gcongr

theorem add_le_of_weighted_le {S Y s x d : ℕ} (h : S + (d + 1) * (s + x + 4) ≤ Y) : S + s ≤ Y := by
  have h₁ : s ≤ (d + 1) * (s + x + 4) := (show s ≤ s + x + 4 by omega).trans (Nat.le_mul_of_pos_left _ d.succ_pos)
  generalize (d + 1) * (s + x + 4) = M at h h₁
  omega

theorem log_error_le_of_le {S Y s N d : ℕ} {L : ℝ} (h : S + (d + 1) * (s + 2 * Nat.log 2 N + 4) ≤ Y) :
    L + S + d * (1 + 2 * Real.log N) ≤ L + Y := by
  have h₁ := add_mul_log_le s N d
  have h₂ : ((S + (d + 1) * (s + 2 * Nat.log 2 N + 4) : ℕ) : ℝ) ≤ Y := by exact_mod_cast h
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_succ] at h₂
  have hc : (0 : ℝ) ≤ ((s + 2 * Nat.log 2 N + 4 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  generalize ((s + 2 * Nat.log 2 N + 4 : ℕ) : ℝ) = c at h₁ h₂ hc
  nlinarith

theorem add_le_of_padded_le {X Y s x : ℕ} (h : X + (s + x + 4) ≤ Y) : X + s ≤ Y := by
  omega

theorem growth_error_le_of_le {X Y s N d : ℕ} {L : ℝ} (hL : 0 ≤ L) (h : X + (s + 2 * Nat.log 2 N + 4) ≤ Y) :
    (X : ℝ) * (d * (1 + Real.log d) ^ X + L) + d + d * (1 + 2 * Real.log N) ≤
      (Y : ℝ) * (d * (1 + Real.log d) ^ Y + L) := by
  have h₁ := mul_add_le_of_add_le (d := d) hL h
  have h₂ := add_mul_log_le s N d
  linarith

theorem first_bound_of_inequality (hB : TowerBoundsForTransferCosts)
    (h : ParameterizedAtlasPlaceBound (fun g n d => tangentMinorTowerBound (g + d) (adjustedLevel g n) + size (expProjectiveSizeBound g + endpointCutWeight (expProjectiveSizeBound g) 3))
      fun g n d L => L + tangentMinorTowerBound (g + d) (adjustedLevel g n) + d * (1 + 2 * Real.log (combinedTransferCost g : ℕ))) :
    ExplicitTowerBounds.ExplicitAtlasPlaceBound :=
  placeBound_mono h (fun g n d => add_le_of_weighted_le (hB g n d).2.1) fun g n d _ _ => log_error_le_of_le (hB g n d).2.1

theorem tower_bound_of_inequality {F : ℕ → ℕ → ℕ} {G : ℕ → ℕ} (hFG : ∀ g d, F (g + d) g ≤ G (g + d))
    (h : ParameterizedAtlasPlaceBound (fun g n d => F (g + d) n) fun g n d L => L + F (g + d) n) : SharpIdealAtlasInequality G :=
  restrict_diagonal_bound h hFG fun g d L _ => add_nat_cast_mono L (hFG g d)

theorem extracted_bound_of_inequality (hB : TowerBoundsForTransferCosts)
    (h : ParameterizedAtlasPlaceBound (fun g n _ => finalTowerBound g n + size (expProjectiveSizeBound g + endpointCutWeight (expProjectiveSizeBound g) 3)) fun g n d L =>
      finalTowerBound g n * (d * (1 + Real.log d) ^ finalTowerBound g n + L) + d + d * (1 + 2 * Real.log (combinedTransferCost g : ℕ))) :
    DegreeUniformAtlasHeightBound :=
  placeBound_mono h (fun g n d => add_le_of_padded_le (hB g n d).1) fun g n d _ hL => growth_error_le_of_le hL (hB g n d).1

end InequalityConsequences

open InequalityConsequences in
theorem inequality_consequences : InequalityConsequences := fun hB =>
  ⟨fun h => have hS := first_bound_of_inequality hB h
    ⟨hS, tower_bound_of_inequality (F := atlasTowerBound) (G := uniformTowerBound) (fun g d => (hB g g d).2.2) hS⟩, extracted_bound_of_inequality hB⟩

end ArithmeticCore.ExplicitTowerBounds
