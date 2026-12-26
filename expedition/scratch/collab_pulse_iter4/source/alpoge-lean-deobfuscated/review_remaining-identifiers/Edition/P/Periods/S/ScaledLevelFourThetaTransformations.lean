/- Reading edition
Shows that level-four theta coordinates evaluated at four times the argument are
holomorphic of weight 256 and satisfy the corresponding integral translation law.
-/

import P.Periods.C.CombinedThetaCoordinateIndex

namespace PeriodLatticeRealization.ConcreteEstimates.LawExists

open Transcendence.K Torsion5 AbelianVarietyGalois

variable {g : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

theorem scaled_theta_add_integral_shift (h : CellAssignment Ω) (a : V (Fin g)) (l : (Fin g → ℤ) × (Fin g → ℤ)) :
    scaledTranslatedThetaChar 4 Ω (4 • (a + localShiftPoint l)) = ex (256 * sym a (localShiftPoint l)) • scaledTranslatedThetaChar 4 Ω (4 • a) := by
  have e1 : 4 • localShiftPoint l = localShiftPoint (4 • l) := by
    ext i <;> simp [localShiftPoint]
  have e2 : ∀ x : V (Fin g), 4 • x = (4 : ℝ) • x := fun x => by
    rw [← Nat.cast_smul_eq_nsmul ℝ]; norm_num
  rw [smul_add, e1, h.thetaTorsion_add_lattice (m := 4) (by decide) (4 • a) (4 • l), ← e1, e2 a, e2 (localShiftPoint l),
    sym_smul_left2, sym_smul_right2]
  congr 2
  push_cast; ring

theorem scaled_theta_holomorphic_weight_256 (h : CellAssignment Ω) (b : LayeredIndex (Fin g) 4) : IsHolomorphicAtIdentity Ω 256 fun a => scaledTranslatedThetaChar 4 Ω (4 • a) b := by
  obtain ⟨f, hf, e⟩ := h.holomorphic.translateWitt h (point2 b)
  refine ⟨fun z => f ((16 : ℂ) • z), by fun_prop, fun a => ?_⟩
  have hSmulSixteen : ((4 : ℕ) : ℝ) • (4 • a) = (16 : ℝ) • a := by
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul]; norm_num
  simp only [scaledTranslatedThetaChar]
  rw [hSmulSixteen, e, Prod.smul_fst, complexify_smul, periodMap_smul, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, smul_eq_mul]
  congr 2
  push_cast; ring

end PeriodLatticeRealization.ConcreteEstimates.LawExists
