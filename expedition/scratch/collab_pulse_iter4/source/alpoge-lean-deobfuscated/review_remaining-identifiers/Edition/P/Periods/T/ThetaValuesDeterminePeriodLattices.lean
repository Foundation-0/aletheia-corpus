/- Reading edition
Uses simultaneous torsion nonvanishing and homogeneous polynomial relations to show that
proportional theta values at suitable levels determine complex-linearly equivalent period
lattices.
-/

import P.Periods.L.LinearityOfMapsBetweenProjectiveEmbeddings
import P.Periods.L.LocalConeInclusionByPolynomialEquations
import P.Periods.L.LevelTwoThetaDifferentialCriterion

namespace PeriodLatticeRealization

open Transcendence.K Matrix MvPolynomial Filter Topology

variable {g M : ℕ} {ι : Type} [Fintype ι] {f f' : (Fin g → ℂ) → ι → ℂ} {Λ Λ' : AddSubgroup (Fin g → ℂ)}
  {Ω Ω' : Matrix (Fin g) (Fin g) ℂ}

open Transcendence.K.PiIExponential in
private theorem thetaValue_torsion_eq_smul_of_thetaNull_eq {N : ℕ} (h : CellAssignment Ω) (h' : CellAssignment Ω') (M₀ : M ≠ 0) (hN : N ∣ M) {κ : ℂ}
    (k : thetaNullValue M Ω = κ • thetaNullValue M Ω') (l : (Fin g → ℤ) × (Fin g → ℤ)) :
    trivialAbelianVariety N Ω (scaledShiftPoint M l) = κ • trivialAbelianVariety N Ω' (scaledShiftPoint M l) := by
  have e (W : Matrix (Fin g) (Fin g) ℂ) : Transcendence.K.scaledTranslatedThetaChar M W 0 = thetaNullValue M W :=
    funext fun b => by simp [Transcendence.K.scaledTranslatedThetaChar, translateWitt, sym, ex_zero, thetaNullValue]
  have key := (h.thetaTorsion_zero_eq_smul_iff h' M₀ κ).1 (by rwa [e, e])
  obtain ⟨j, hj⟩ := hN
  have N₀ : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (left_ne_zero_of_mul (hj ▸ M₀))
  have j₀ : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (right_ne_zero_of_mul (hj ▸ M₀))
  funext b
  obtain ⟨u, hu⟩ : ∃ u, point2 b = (M : ℝ)⁻¹ • localShiftPoint u := ⟨(j : ℤ) • up b, by
    rw [torsionPoint_eq_inv_smul, latticePoint_zsmul, smul_smul, hj]
    congr 1
    push_cast
    field_simp⟩
  have sum : scaledShiftPoint M l + point2 b = (M : ℝ)⁻¹ • localShiftPoint (l + u) := by rw [scaledShiftPoint, hu, ← smul_add, ← latticePoint_add]
  rw [Pi.smul_apply, theta_const_eq_translate h, theta_const_eq_translate h', translateWitt, translateWitt, sum, key, smul_eq_mul, mul_left_comm]

omit [Fintype ι] in
private theorem exists_torsion_point_nonvanishing {N n : ℕ} (h : CellAssignment Ω) (hN : Even N) (M₀ : M ≠ 0) (T : Finset ι)
    (hM : N * (T.card * n).factorial ∣ M) {P : ι → MvPolynomial (LayeredIndex (Fin g) N) ℂ}
    (hP : ∀ b ∈ T, (P b).IsHomogeneous n ∧ ∃ a, eval (trivialAbelianVariety N Ω a) (P b) ≠ 0) :
    ∃ l, ∀ b ∈ T, eval (trivialAbelianVariety N Ω (scaledShiftPoint M l)) (P b) ≠ 0 := by
  classical
  obtain ⟨l, hl⟩ := simultaneous_torsion_nonvanishing g N M (T.card * n) 1 Ω (T.image fun b => rename (Prod.mk 0) (P b)) h hN M₀ hM
    ((Finset.sum_image_le_of_nonneg fun _ _ => Nat.zero_le _).trans ((Finset.sum_le_card_nsmul _ _ n fun b hb =>
      (hP b hb).1.rename_isHomogeneous.totalDegree_le).trans_eq (smul_eq_mul ..)))
    fun H hH => by
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hH
      obtain ⟨hom, a, ha⟩ := hP b hb
      refine ⟨⟨fun _ => n, fun d hd => funext fun j => ?_⟩, fun _ => a, by rwa [eval_rename]⟩
      rw [← hom.rename_isHomogeneous hd]
      simp [Finsupp.weight_apply, Finsupp.sum, Pi.single_apply, eq_iff_true_of_subsingleton]
  refine ⟨l 0, fun b hb => ?_⟩
  have := hl _ (Finset.mem_image_of_mem _ hb)
  rwa [eval_rename] at this

private theorem eval_theta_level_two_eq_zero (h : CellAssignment Ω) {n : ℕ} {Q : MvPolynomial (LayeredIndex (Fin g) 2) ℂ} (hQ : Q.IsHomogeneous n)
    (k : ∀ a, eval (trivialAbelianVariety 2 Ω a) Q = 0) (w : Fin g → ℂ) : eval (thetaLevel 2 Ω w) Q = 0 := by
  obtain ⟨P, hP⟩ := h.exists_differential_equiv_rat
  obtain ⟨a, rfl⟩ := hP ▸ P.surjective w
  obtain ⟨c, c₀, hc⟩ := exists_scale_theta_level_two h a
  simpa [hc, eval_smul_of_isHomogeneous hQ, c₀] using k ((2 : ℝ) • a)

theorem exists_lattice_equiv_of_thetaNull_proportional {L : Type} [Field L] [NumberField L] (z : AlgebraicThetaPoint g M L) (M₀ : M ≠ 0) (hM : twiceFactorialPeriodBound g ∣ M)
    (h : CellAssignment Ω') {κ : ℂ} (k : thetaNullValue M z.Ω = κ • thetaNullValue M Ω') :
    ∃ T : (Fin g → ℂ) ≃ₗ[ℂ] (Fin g → ℂ), (∀ v, T v ∈ periodLattice3 Ω' ↔ v ∈ periodLattice3 z.Ω) ∧
      ∀ w, ∃ a : ℂ, thetaLevel 2 z.Ω w = a • thetaLevel 2 Ω' (T w) := by
  have hZ := z.siegelProof
  have level {n : ℕ} (hn : n ≤ (4 ^ g + 1) * projectionBoundConstant g 2) : 2 * n.factorial ∣ M :=
    (mul_dvd_mul_left 2 (Nat.factorial_dvd_factorial hn)).trans hM
  have hDiv := thetaValue_torsion_eq_smul_of_thetaNull_eq hZ h M₀ ((dvd_mul_right _ _).trans hM : 2 ∣ M) k
  have hKappaNe : κ ≠ 0 := fun q => trivialAbelianVariety_ne_zero hZ even_two two_ne_zero _ (by rw [hDiv 0, q, zero_smul])
  have hHalf (l) : ∃ a, (2 : ℝ) • a = scaledShiftPoint M l ∧ ∃ c : ℂ, thetaLevel 2 z.Ω (remaining_condition z.Ω a) = c • thetaLevel 2 Ω' (remaining_condition Ω' a) ∧
      (l = 0 → a = 0) := by
    obtain ⟨c, c₀, hc⟩ := exists_scale_theta_level_two hZ ((2 : ℝ)⁻¹ • scaledShiftPoint M l)
    obtain ⟨c', -, hc'⟩ := exists_scale_theta_level_two h ((2 : ℝ)⁻¹ • scaledShiftPoint M l)
    rw [smul_inv_smul₀ two_ne_zero] at hc hc'
    refine ⟨_, smul_inv_smul₀ two_ne_zero _, c⁻¹ * (κ * c'), ?_, fun q => by simp [q, scaledShiftPoint, PiIExponential.latticePoint_zero]⟩
    rw [mul_smul, mul_smul, ← hc', ← hDiv, hc, inv_smul_smul₀ c₀]
  obtain ⟨e, d, ρ, hd, free, -, hρ⟩ := projective_chart_bounds_hold relation_gradient_kernel theta_height_at_division_points simultaneous_torsion_nonvanishing g 2 M L z even_two
    (level_two_tangent_criterion g) M₀ (level (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))
  have he : Function.Injective e := fun s t q => X_injective (R := ℂ) (sub_eq_zero.1
    (free _ 1 ((isHomogeneous_X ℂ s).sub (isHomogeneous_X ℂ t)) fun a => by simp [q]))
  let Q (b : LayeredIndex (Fin g) 2) : MvPolynomial (LayeredIndex (Fin g) 2) ℂ := ∑ m, C (z.i (ρ b m)) * ∏ j, X ((m j).elim b e)
  have hom (b) : (Q b).IsHomogeneous d := IsHomogeneous.sum _ _ _ fun m _ => IsHomogeneous.C_mul (by
    simpa using IsHomogeneous.prod Finset.univ _ (fun _ => 1) fun j _ => isHomogeneous_X ℂ ((m j).elim b e)) _
  classical
  obtain ⟨l, hl⟩ := exists_torsion_point_nonvanishing (n := d - 1) hZ even_two M₀ {b | b ∉ Set.range e}
    (level (Nat.mul_le_mul ((Finset.card_le_univ _).trans (by simp [← mul_pow])) (d.sub_le 1 |>.trans hd)))
    (P := fun b => pderiv b (Q b)) fun b hb => ⟨(hom b).pderiv, (hρ b (Finset.mem_filter.1 hb).2).2⟩
  obtain ⟨a, ha, c, hc, -⟩ := hHalf l
  obtain ⟨a₀, -, c₀, hc₀, zero⟩ := hHalf 0
  have hEq := (theta_level_two_lattice_property hZ).eventually_proportional_of_relations (theta_level_two_lattice_property h) he (d := d) (Q := Q) hc fun b hb => by
    refine ⟨hom b, fun i hi => ?_, eval_theta_level_two_eq_zero hZ (hom b) (hρ b hb).1, eval_theta_level_two_eq_zero h (hom b) fun a => ?_, ?_⟩
    · rw [show Q b = rename (·.elim b e) (∑ m, C (z.i (ρ b m)) * ∏ j, X (m j)) by simp [Q]] at hi
      obtain ⟨_ | o, -, rfl⟩ := mem_vars_rename _ _ hi
      exacts [Or.inl rfl, Or.inr ⟨o, rfl⟩]
    · have := PolyIntegerPoints.relation_extends_from_torsion simultaneous_torsion_nonvanishing h even_two M₀
        (level (hd.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))) (fun o => o.elim b e) (fun m => z.i (ρ b m))
        (fun l => by
          have q : eval _ (Q b) = 0 := (hρ b hb).1 (scaledShiftPoint M l)
          rw [hDiv, eval_smul_of_isHomogeneous (hom b), mul_eq_zero_iff_left (pow_ne_zero _ hKappaNe)] at q
          simpa [Q] using q) a
      simpa [Q] using this
    · obtain ⟨t, -, ht⟩ := exists_scale_theta_level_two hZ a
      have := hl b (Finset.mem_filter.2 ⟨Finset.mem_univ _, hb⟩)
      rw [← ha, ht, eval_smul_of_isHomogeneous (hom b).pderiv] at this
      exact right_ne_zero_of_mul this
  exact (theta_level_two_lattice_property hZ).exists_linear_period_map (theta_level_two_lattice_property h)
    ((theta_level_two_lattice_property hZ).proportional_of_eventually_proportional (theta_level_two_lattice_property h) hEq) ⟨c₀, by
      have origin (W : Matrix (Fin g) (Fin g) ℂ) : remaining_condition W 0 = 0 := by
        funext i
        simp [remaining_condition, hcLe2, mulVec, dotProduct]
      rwa [zero rfl, origin, origin] at hc₀⟩

theorem periodLattice_equiv_of_thetaNull_proportional {L : Type} [Field L] [NumberField L] (z : AlgebraicThetaPoint g M L) (M₀ : M ≠ 0) (hM : twiceFactorialPeriodBound g ∣ M)
    (h : CellAssignment Ω') {κ : ℂ} (k : thetaNullValue M z.Ω = κ • thetaNullValue M Ω') : ComplexLinearlyEquivalent (periodLattice3 z.Ω) (periodLattice3 Ω') :=
  (exists_lattice_equiv_of_thetaNull_proportional z M₀ hM h k).imp fun _ hT => hT.1

end PeriodLatticeRealization
