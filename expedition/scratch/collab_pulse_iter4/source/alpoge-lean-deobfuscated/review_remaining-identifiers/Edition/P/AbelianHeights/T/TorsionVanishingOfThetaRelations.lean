/- Reading edition
Proves that a homogeneous polynomial of degree k vanishing on level-N theta values at all
torsion points of order N·k! vanishes on the theta values at every point z.
-/

import P.AbelianHeights.T.ThetaCharacteristicNonvanishing

noncomputable section

namespace ArithmeticCore.AbelianHeights2.ThetaNonvanishing3

open Complex Matrix Transcendence.K PeriodLatticeRealization MvPolynomial

theorem homogeneous_vanishing_on_torsion_extends (g N k : ℕ) (hN : 0 < N) (hN2 : 2 ∣ N) (τ : Matrix (Fin g) (Fin g) ℂ)
    (G : MvPolynomial (ThetaCharacteristic g N) ℂ) (hτ : sourceSiegel τ) (hG : G.IsHomogeneous k)
    (hEvalZero : ∀ p q, eval (thetaVector N τ (scaledPeriodVector τ (N * k.factorial) p q)) G = 0) (z : Fin g → ℂ) :
    eval (thetaVector N τ z) G = 0 := by
  have h : CellAssignment τ := hτ
  by_contra hz
  set G' : MvPolynomial (ThetaCharacteristic g N) ℂ :=
    bind₁ (fun c => C (ex (charFirstVector N c ⬝ᵥ charSecondVector N c)) * X c) G with hDegreeEq9
  have hG' : G'.IsHomogeneous k := by
    simpa using hG.aeval (fun c => C (ex (charFirstVector N c ⬝ᵥ charSecondVector N c)) * X c)
      (fun c => (isHomogeneous_X ℂ c).C_mul _)
  have ev : ∀ a : V (Fin g), eval (trivialAbelianVariety N τ a) G' =
      ex (hcLe2 a.1 ⬝ᵥ remaining_condition τ a) ^ k * eval (thetaVector N τ (remaining_condition τ a)) G := by
    intro a
    rw [← eval_smul_of_is_homogeneous15 hG, hDegreeEq9]
    change eval₂Hom (RingHom.id ℂ) (trivialAbelianVariety N τ a) (bind₁ _ G) = _
    rw [eval₂Hom_bind₁]
    change eval (fun c => eval (trivialAbelianVariety N τ a)
      (C (ex (charFirstVector N c ⬝ᵥ charSecondVector N c)) * X c)) G = _
    refine congrArg (fun x => eval x G) ?_
    funext c
    simp only [eval_mul, eval_C, eval_X, Pi.smul_apply, smul_eq_mul, thetaVector, theta_value_eq_ex_mul_theta_series h,
      ← mul_assoc, ← ex_add2]
    congr 2
    ring
  obtain ⟨a0, rfl⟩ := exists_point_with_condition h z
  set H : MvPolynomial (Fin 1 × LayeredIndex (Fin g) N) ℂ := rename (fun c : ThetaCharacteristic g N => ((0 : Fin 1), c)) G'
    with hHDef
  have hw : H.IsWeightedHomogeneous (fun v : Fin 1 × LayeredIndex (Fin g) N => (Pi.single v.1 1 : Fin 1 → ℕ)) fun _ => k := by
    intro d hd
    have hH : H.IsHomogeneous k := hG'.rename_isHomogeneous
    have := hH hd
    funext j
    simp only [Finsupp.weight_apply, Finsupp.sum, Pi.one_apply, smul_eq_mul, mul_one] at this
    rw [← this, Finsupp.weight_apply, Finsupp.sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Pi.smul_apply, Subsingleton.elim v.1 j, Pi.single_eq_same, smul_eq_mul, mul_one]
  obtain ⟨l, hl⟩ := simultaneous_torsion_nonvanishing g N (N * k.factorial) k 1 τ {H} h (even_iff_two_dvd.2 hN2)
    (Nat.mul_pos hN (Nat.factorial_pos k)).ne' dvd_rfl
    (by rw [Finset.sum_singleton]; exact (totalDegree_rename_le _ _).trans hG'.totalDegree_le)
    (by
      intro H' hSingletonMem
      rw [Finset.mem_singleton] at hSingletonMem
      subst hSingletonMem
      refine ⟨⟨fun _ => k, hw⟩, fun _ => a0, ?_⟩
      rw [hHDef, eval_rename]
      change eval (trivialAbelianVariety N τ a0) G' ≠ 0
      rw [ev]
      exact mul_ne_zero (pow_ne_zero _ (ex_ne_zero2 _)) hz)
  have hEvalH := hl H (Finset.mem_singleton_self _)
  rw [hHDef, eval_rename] at hEvalH
  change eval (trivialAbelianVariety N τ (scaledShiftPoint (N * k.factorial) (l 0))) G' ≠ 0 at hEvalH
  rw [ev, remainingCondition_torsion, hEvalZero, mul_zero] at hEvalH
  exact hEvalH rfl

end ArithmeticCore.AbelianHeights2.ThetaNonvanishing3
