/- Reading edition
Uses the normalized number field height formula and an auxiliary hypothesis to derive a
dual height condition at twice the original bound for positive even parameters.
-/

import P.Heights.C.CanonicalHeightReductionStatements
import P.Heights.L.LiftingAlgebraicComplexCoordinates
import P.Periods.Q.QuadraticThetaJetsAndFrameDeterminants
import P.AdditionalResults.L.LevelTwoThetaNondegeneracy
set_option autoImplicit false

theorem CanonicalHeights2.P.dual_height_bound_of_even_parameter (he : CanonicalHeights2.HeightNormalization) (hk : CanonicalHeights2.ProjectiveHeightLaws) : CanonicalHeights2.DualBoundOfThetaHeight := by
  intro g e W c ε θ hTheta R H hR ev hEval L _ _ i y hy
  obtain ⟨κ, hy⟩ := hy
  obtain ⟨j, hj⟩ := AlgebraicComplexLifts.exists_lift_number_field_embedding e i
  choose ζ hζ hZetaEq8 using fun b : Transcendence.K.LayeredIndex (Fin g) R => AlgebraicComplexLifts.exists_root_of_pow_eq e (by positivity : 0 < 2 * R ^ 2) (PeriodLatticeRealization.theta_phase_pow_eq_one2 b)
  have hValueEq : ∀ b : Transcendence.K.LayeredIndex (Fin g) R, Transcendence.K.point2 b = Torsion5.withTensor (Torsion5.hpq2 b) := fun b =>
    Prod.ext (funext fun i => by simp [Transcendence.K.point2, Torsion5.withTensor, Torsion5.hpq2]) (funext fun i => by simp [Transcendence.K.point2, Torsion5.withTensor, Torsion5.hpq2])
  have eq : ∀ b, κ * i (y b) = PeriodLatticeRealization.thetaCharacteristicPhase b * Transcendence.K.thetaChar W (Transcendence.K.point2 b) := fun b =>
    (congrFun hy b).symm.trans (PeriodLatticeRealization.theta_constant_eq_phase_mul_char hTheta.sg.1 b)
  have hKappaNe : κ ≠ 0 := fun q => Transcendence.K.CellAssignment.thetaTorsion_ne_zero hTheta.sg ev hR.ne' 0 (funext fun b => by
    have := eq b
    rw [q, zero_mul] at this
    have h0 : Transcendence.K.thetaChar W (Transcendence.K.point2 b) = 0 := (mul_eq_zero.1 this.symm).resolve_left (Complex.exp_ne_zero _)
    simp only [Transcendence.K.scaledTranslatedThetaChar, Transcendence.K.translateWitt, smul_zero, zero_add, h0, mul_zero, Pi.zero_apply])
  obtain ⟨n, ⟨σ⟩⟩ := Finite.exists_equiv_fin (Transcendence.K.LayeredIndex (Fin g) R)
  have val : ∀ b, Torsion5.levelThetaCoord 4 ε θ ((1 / 4 : ℚ) • Torsion5.hpq2 (σ.symm (σ b))) 0 = θ (Torsion5.hpq2 b) := fun b => by
    have p0 : Torsion5.hpq2 (0 : Transcendence.K.LayeredIndex (Fin g) 4) = 0 := Prod.ext (funext fun i => by simp [Torsion5.hpq2]) (funext fun i => by simp [Torsion5.hpq2])
    have e0 : ε 0 = 1 := e.injective (by rw [hTheta.ex]; simp [Transcendence.K.ex])
    have e1 : (4 : ℕ) • (1 / 4 : ℚ) • Torsion5.hpq2 b = Torsion5.hpq2 b := by
      rw [← Nat.cast_smul_eq_nsmul ℚ, smul_smul]
      norm_num
    have e2 : Torsion5.hyPolar 0 (Torsion5.hpq2 b) = 0 := by simp [Torsion5.hyPolar]
    rw [σ.symm_apply_apply, Torsion5.levelThetaCoord, p0, e1, add_zero, e2, e0, one_mul]
  have hz : CanonicalHeights2.ht (fun b => ζ b * θ (Torsion5.hpq2 b)) ≤ H :=
    ((hk (Fin n × Transcendence.K.LayeredIndex (Fin g) 4) _ (fun p => Torsion5.levelThetaCoord 4 ε θ ((1 / 4 : ℚ) • Torsion5.hpq2 (σ.symm p.1)) p.2) fun b => ζ b * θ (Torsion5.hpq2 b)).2.2.2.2.2.1
      fun b => .inr ⟨(σ b, 0), ζ b, hζ b, congrArg (ζ b * ·) (val b).symm⟩).trans (hEval n fun k => (1 / 4 : ℚ) • Torsion5.hpq2 (σ.symm k))
  have hy' : CanonicalHeights2.ht (j ∘ y) ≤ H := by
    rcases AlgebraicComplexLifts.eq_zero_or_exists_eq_smul e (y := j ∘ y) (z := fun b => ζ b * θ (Torsion5.hpq2 b)) (c := c) hKappaNe
      (fun b => by rw [Function.comp_apply, hj, eq, map_mul, hZetaEq8, hValueEq, hTheta.exceptionRateNNReal]; ring) with q | q
    · exact ((hk _ _ (fun b => ζ b * θ (Torsion5.hpq2 b)) (j ∘ y)).2.2.2.2.2.1 fun b => .inl (congrFun q b)).trans hz
    · exact ((hk _ _ (j ∘ y) (j ∘ y)).2.1 _ q).trans_le hz
  rw [he _ L j y] at hy'
  rw [mul_div_assoc]
  linarith
