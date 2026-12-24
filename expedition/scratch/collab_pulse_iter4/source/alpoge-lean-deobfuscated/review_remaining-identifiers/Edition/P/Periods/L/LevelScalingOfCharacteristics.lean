/- Reading edition
Defines the embedding of level M characteristics into level cM ones and shows theta values
with characteristics are unchanged under this rescaling.
-/

import P.Periods.C.ConcreteEstimateInterfaces
import P.Periods.T.ThetaJetSeriesConvergence

namespace PeriodLatticeRealization.ConcreteEstimates.LevelScaling

open Transcendence.K

variable {g M N c : ℕ}

def scaleIndex (c₀ : 0 < c) (h : c * M = N) (b : LayeredIndex (Fin g) M) : LayeredIndex (Fin g) N :=
  (fun i => ⟨c * b.1 i, h ▸ Nat.mul_lt_mul_of_pos_left (b.1 i).2 c₀⟩,
    fun i => ⟨c * b.2 i, h ▸ Nat.mul_lt_mul_of_pos_left (b.2 i).2 c₀⟩)

theorem point_scale_index (c₀ : 0 < c) (h : c * M = N) (b : LayeredIndex (Fin g) M) : point2 (scaleIndex c₀ h b) = point2 b := by
  subst h
  have c₁ : (c : ℝ) ≠ 0 := by exact_mod_cast c₀.ne'
  ext i <;> simp only [point2, scaleIndex, Nat.cast_mul] <;> rw [mul_div_mul_left _ _ c₁]

theorem theta_scaled_level_eq (c₀ : 0 < c) (h : c * M = N) (Ω : Matrix (Fin g) (Fin g) ℂ) (b : LayeredIndex (Fin g) M)
    (x : V (Fin g)) : scaledThetaCoordinate M Ω b ((c : ℝ) • x) = scaledThetaCoordinate N Ω (scaleIndex c₀ h b) x := by
  have e : (M : ℝ) • (c : ℝ) • x = (N : ℝ) • x := by rw [smul_smul, ← h]; push_cast; ring_nf
  simp only [scaledThetaCoordinate, trivialAbelianVariety, jetMatrix, Matrix.of_apply, point_scale_index, e]

theorem theta_char_eq_level_zero (c₀ : 0 < c) (h : c * 8 = N) {Ω : Matrix (Fin g) (Fin g) ℂ} (hPos22 : Ω.IsSymm)
    (b : LayeredIndex (Fin g) 8) : thetaNullValue 8 Ω b = trivialAbelianVariety N Ω 0 (scaleIndex c₀ h b) := by
  simp [thetaNullValue, trivialAbelianVariety, jetMatrix, point_scale_index, sym, jets_none_eq_theta hPos22, PiIExponential.ex_zero]

end PeriodLatticeRealization.ConcreteEstimates.LevelScaling
