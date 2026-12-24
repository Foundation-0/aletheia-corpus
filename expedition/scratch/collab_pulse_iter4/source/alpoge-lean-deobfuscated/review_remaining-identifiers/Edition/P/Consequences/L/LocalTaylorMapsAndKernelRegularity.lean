/- Reading edition
Extends Taylor evaluation to local rings by clearing denominators, verifies parameter and
basis expansions, and proves that subtracting the reciprocal parameter makes the kernel
regular.
-/

module

public import P.Consequences.K.KernelSumsAndVanishingMoments

@[expose] public section

noncomputable section
namespace ArithmeticResults.Curves2
namespace KernelLocalDataExistence

open Polynomial BasisCoordinateAlgebra IntegralBasisEvaluation CoordinateSubalgebraLocalRings AdmissibleCoordinateSubalgebra KernelMomentCriterion

variable {k K : Type} [Field k] [Field K] [Algebra k K] {𝓑 : IntegralBasisData k K} {ι : Type} [DecidableEq ι]
  {P : IndependentCurveCopies 𝓑.D (𝓑.Index2 ⊕ ι)} (Y : IndependentDifferentialExtension P) (p : 𝓑.Index2 ⊕ ι)

abbrev pointLocalRing : Subalgebra P.L Y.E := localRing2 Y (evalIdeal Y p) (evalIdeal_isMaximal Y p).isPrime

theorem constant_coeff_ne_zero_of_not_mem {s : coordinateSubalgebra Y} (hs : s ∉ evalIdeal Y p) :
    PowerSeries.constantCoeff (taylorEvaluationHom Y p s) ≠ 0 := by
  rw [constantCoeff_taylor_eq_value]
  exact fun h => hs ((mem_evalIdeal_iff Y).2 h)

def localDenominator (f : pointLocalRing Y p) : coordinateSubalgebra Y := Classical.choose f.2

theorem denominator_not_mem_point_ideal (f : pointLocalRing Y p) : localDenominator Y p f ∉ evalIdeal Y p := (Classical.choose_spec f.2).1

theorem denominator_mul_mem_coordinate_ring (f : pointLocalRing Y p) : (localDenominator Y p f : Y.E) * f ∈ coordinateSubalgebra Y := (Classical.choose_spec f.2).2

def localTaylor (f : pointLocalRing Y p) : PowerSeries P.L :=
  taylorEvaluationHom Y p ⟨_, denominator_mul_mem_coordinate_ring Y p f⟩ * (taylorEvaluationHom Y p (localDenominator Y p f))⁻¹

theorem local_taylor_mul_denominator (f : pointLocalRing Y p) {s : coordinateSubalgebra Y}
    (hOneMul2 : (s : Y.E) * f ∈ coordinateSubalgebra Y) : localTaylor Y p f * taylorEvaluationHom Y p s = taylorEvaluationHom Y p ⟨_, hOneMul2⟩ := by
  set d := localDenominator Y p f
  have hd := constant_coeff_ne_zero_of_not_mem Y p (denominator_not_mem_point_ideal Y p f)
  have e : (⟨_, denominator_mul_mem_coordinate_ring Y p f⟩ : coordinateSubalgebra Y) * s = ⟨_, hOneMul2⟩ * d := Subtype.ext (by push_cast; ring)
  have e' := congrArg (taylorEvaluationHom Y p) e
  rw [map_mul, map_mul] at e'
  calc localTaylor Y p f * taylorEvaluationHom Y p s
      = taylorEvaluationHom Y p ⟨_, denominator_mul_mem_coordinate_ring Y p f⟩ * taylorEvaluationHom Y p s * (taylorEvaluationHom Y p d)⁻¹ := by rw [localTaylor]; ring
    _ = taylorEvaluationHom Y p ⟨_, hOneMul2⟩ * (taylorEvaluationHom Y p d * (taylorEvaluationHom Y p d)⁻¹) := by rw [e']; ring
    _ = taylorEvaluationHom Y p ⟨_, hOneMul2⟩ := by rw [PowerSeries.mul_inv_cancel _ hd, mul_one]

theorem local_taylor_eq_of_mul_eq (f : pointLocalRing Y p) {s : coordinateSubalgebra Y} (hs : s ∉ evalIdeal Y p)
    (hOneMul2 : (s : Y.E) * f ∈ coordinateSubalgebra Y) (z : PowerSeries P.L) (hz : z * taylorEvaluationHom Y p s = taylorEvaluationHom Y p ⟨_, hOneMul2⟩) :
    localTaylor Y p f = z := by
  have hs' := constant_coeff_ne_zero_of_not_mem Y p hs
  calc localTaylor Y p f = localTaylor Y p f * taylorEvaluationHom Y p s * (taylorEvaluationHom Y p s)⁻¹ := by
        rw [mul_assoc, PowerSeries.mul_inv_cancel _ hs', mul_one]
    _ = z := by rw [local_taylor_mul_denominator Y p f hOneMul2, ← hz, mul_assoc, PowerSeries.mul_inv_cancel _ hs', mul_one]

theorem one_not_mem_point_ideal : (1 : coordinateSubalgebra Y) ∉ evalIdeal Y p := by
  rw [mem_evalIdeal_iff, map_one]; exact one_ne_zero

theorem local_taylor_algebra_map (c : P.L) : localTaylor Y p (algebraMap P.L (pointLocalRing Y p) c) = algebraMap P.L _ c := by
  have hOneMul2 : ((1 : coordinateSubalgebra Y) : Y.E) * (algebraMap P.L (pointLocalRing Y p) c : Y.E) ∈ coordinateSubalgebra Y := by
    rw [OneMemClass.coe_one, one_mul]; exact (coordinateSubalgebra Y).algebraMap_mem c
  refine local_taylor_eq_of_mul_eq Y p _ (one_not_mem_point_ideal Y p) hOneMul2 _ ?_
  rw [map_one, mul_one, ← AlgHom.commutes (taylorEvaluationHom Y p) c]
  congr 1
  refine Subtype.ext ?_
  change _ = ((1 : coordinateSubalgebra Y) : Y.E) * ((algebraMap P.L (pointLocalRing Y p) c : pointLocalRing Y p) : Y.E)
  rw [OneMemClass.coe_one, one_mul]
  rfl

theorem denominator_mul_not_mem_point_ideal (f g : pointLocalRing Y p) : localDenominator Y p f * localDenominator Y p g ∉ evalIdeal Y p :=
  (evalIdeal_isMaximal Y p).isPrime.mul_notMem (denominator_not_mem_point_ideal Y p f) (denominator_not_mem_point_ideal Y p g)

def localTaylorAlgHom : pointLocalRing Y p →ₐ[P.L] PowerSeries P.L where
  toFun := localTaylor Y p
  map_one' := by simpa using local_taylor_algebra_map Y p 1
  map_mul' f g := by
    have hm : ((localDenominator Y p f * localDenominator Y p g : coordinateSubalgebra Y) : Y.E) * ((f * g : pointLocalRing Y p) : Y.E) =
        ((localDenominator Y p f : Y.E) * f) * ((localDenominator Y p g : Y.E) * g) := by push_cast; ring
    refine local_taylor_eq_of_mul_eq Y p (f * g) (denominator_mul_not_mem_point_ideal Y p f g) (hm ▸ mul_mem (denominator_mul_mem_coordinate_ring Y p f)
      (denominator_mul_mem_coordinate_ring Y p g)) _ ?_
    rw [map_mul, show localTaylor Y p f * localTaylor Y p g * (taylorEvaluationHom Y p (localDenominator Y p f) * taylorEvaluationHom Y p (localDenominator Y p g)) =
      (localTaylor Y p f * taylorEvaluationHom Y p (localDenominator Y p f)) * (localTaylor Y p g * taylorEvaluationHom Y p (localDenominator Y p g)) by ring,
      local_taylor_mul_denominator Y p f (denominator_mul_mem_coordinate_ring Y p f),
      local_taylor_mul_denominator Y p g (denominator_mul_mem_coordinate_ring Y p g), ← map_mul]
    congr 1
    exact Subtype.ext (by simp only [MulMemClass.coe_mul]; exact hm.symm)
  map_zero' := by simpa using local_taylor_algebra_map Y p 0
  map_add' f g := by
    have hm : ((localDenominator Y p f * localDenominator Y p g : coordinateSubalgebra Y) : Y.E) * ((f + g : pointLocalRing Y p) : Y.E) =
        (localDenominator Y p g : Y.E) * ((localDenominator Y p f : Y.E) * f) + (localDenominator Y p f : Y.E) * ((localDenominator Y p g : Y.E) * g) := by
      push_cast; ring
    have hmem : (localDenominator Y p g : Y.E) * ((localDenominator Y p f : Y.E) * f) + (localDenominator Y p f : Y.E) * ((localDenominator Y p g : Y.E) * g)
        ∈ coordinateSubalgebra Y :=
      add_mem (mul_mem (localDenominator Y p g).2 (denominator_mul_mem_coordinate_ring Y p f)) (mul_mem (localDenominator Y p f).2 (denominator_mul_mem_coordinate_ring Y p g))
    refine local_taylor_eq_of_mul_eq Y p (f + g) (denominator_mul_not_mem_point_ideal Y p f g) (hm ▸ hmem) _ ?_
    rw [map_mul, add_mul, show localTaylor Y p f * (taylorEvaluationHom Y p (localDenominator Y p f) * taylorEvaluationHom Y p (localDenominator Y p g)) =
      (localTaylor Y p f * taylorEvaluationHom Y p (localDenominator Y p f)) * taylorEvaluationHom Y p (localDenominator Y p g) by ring,
      show localTaylor Y p g * (taylorEvaluationHom Y p (localDenominator Y p f) * taylorEvaluationHom Y p (localDenominator Y p g)) =
      (localTaylor Y p g * taylorEvaluationHom Y p (localDenominator Y p g)) * taylorEvaluationHom Y p (localDenominator Y p f) by ring,
      local_taylor_mul_denominator Y p f (denominator_mul_mem_coordinate_ring Y p f),
      local_taylor_mul_denominator Y p g (denominator_mul_mem_coordinate_ring Y p g), ← map_mul, ← map_mul, ← map_add]
    congr 1
    exact Subtype.ext (by simp only [MulMemClass.coe_mul, AddMemClass.coe_add]; ring)
  commutes' c := local_taylor_algebra_map Y p c

theorem local_taylor_of_mem_coordinate_ring {f : Y.E} (hf : f ∈ coordinateSubalgebra Y) :
    localTaylor Y p ⟨f, mem_local_ring_of_mem Y _ hf⟩ = taylorEvaluationHom Y p ⟨f, hf⟩ := by
  have hOneMul2 : ((1 : coordinateSubalgebra Y) : Y.E) * f ∈ coordinateSubalgebra Y := by rw [OneMemClass.coe_one, one_mul]; exact hf
  refine local_taylor_eq_of_mul_eq Y p _ (one_not_mem_point_ideal Y p) hOneMul2 _ ?_
  rw [map_one, mul_one]
  congr 1
  exact Subtype.ext (by change f = ((1 : coordinateSubalgebra Y) : Y.E) * f; rw [OneMemClass.coe_one, one_mul])

theorem local_taylor_parameter_eq_X : localTaylor Y p ⟨_, mem_local_ring_of_mem Y _ (paramValue_mem_coord_subalgebra Y p)⟩ = PowerSeries.X := by
  rw [local_taylor_of_mem_coordinate_ring Y p (paramValue_mem_coord_subalgebra Y p)]
  have e : (⟨Y.chartDisplacement p, paramValue_mem_coord_subalgebra Y p⟩ : coordinateSubalgebra Y) = ⟨_, aeval_mem Y (X - C (P.x p 𝓑.t))⟩ :=
    Subtype.ext (param_value_eq_aeval Y p)
  rw [e, IntegralBasisEvaluation.taylorEvaluationHom, evalPolynomialOverMv_poly, TaylorSeriesHom.taylorRingHom_of_deriv_eq_one 𝓑.D (P.x p) 𝓑.hTrans4]
  simp

theorem coeff_local_taylor_basis (l : Fin (𝓑.m + 1)) (n : ℕ) :
    PowerSeries.coeff n (localTaylor Y p ⟨_, mem_local_ring_of_mem Y _ (basis_mem_coordinateSubalgebra Y l)⟩) =
      ((n.factorial : ℚ)⁻¹) • P.x p (𝓑.D^[n] (𝓑.ω l)) := by
  rw [local_taylor_of_mem_coordinate_ring Y p (basis_mem_coordinateSubalgebra Y l), IntegralBasisEvaluation.taylorEvaluationHom, evalPolynomialOverMv_basis, TaylorSeriesHom.taylorRingHom_apply2, TaylorSeriesHom.coeff_taylor_series]

theorem kernel_numerator_not_mem_point_ideal : (⟨_, localUnit_mem_coord_subalgebra Y p⟩ : coordinateSubalgebra Y) ∉ evalIdeal Y p := by
  rw [mem_evalIdeal_iff, eval_localUnit_eq_one]; exact one_ne_zero

theorem div_parameter_mem_of_constant_zero (f : pointLocalRing Y p) (h : PowerSeries.constantCoeff (localTaylor Y p f) = 0) :
    (f : Y.E) / Y.chartDisplacement p ∈ pointLocalRing Y p := by
  have hn : coordinateEvaluation Y p ⟨_, denominator_mul_mem_coordinate_ring Y p f⟩ = 0 := by
    have := congrArg PowerSeries.constantCoeff (local_taylor_mul_denominator Y p f (denominator_mul_mem_coordinate_ring Y p f))
    rw [map_mul, h, zero_mul, constantCoeff_taylor_eq_value] at this
    exact this.symm
  obtain ⟨c, hc, hce⟩ := localUnit_mul_sub_eval_dvd Y p ⟨_, denominator_mul_mem_coordinate_ring Y p f⟩
  rw [hn, map_zero, zero_mul, sub_zero] at hce
  have hProdEq : (localDenominator Y p f : Y.E) * f * localUnitPolynomial Y p = Y.chartDisplacement p * c := hce
  have hs : localDenominator Y p f * ⟨localUnitPolynomial Y p, localUnit_mem_coord_subalgebra Y p⟩ ∉ evalIdeal Y p :=
    (evalIdeal_isMaximal Y p).isPrime.mul_notMem (denominator_not_mem_point_ideal Y p f) (kernel_numerator_not_mem_point_ideal Y p)
  have hm : (localDenominator Y p f : Y.E) * localUnitPolynomial Y p * (f / Y.chartDisplacement p) ∈ coordinateSubalgebra Y := by
    rw [show (localDenominator Y p f : Y.E) * localUnitPolynomial Y p * (f / Y.chartDisplacement p) =
      (localDenominator Y p f : Y.E) * f * localUnitPolynomial Y p / Y.chartDisplacement p by ring, hProdEq, mul_div_cancel_left₀ _ (param_value_ne_zero Y p)]
    exact hc
  exact ⟨_, hs, hm⟩

theorem kernel_sub_inv_parameter_mem : Y.kernel p - (Y.chartDisplacement p)⁻¹ ∈ pointLocalRing Y p := by
  obtain ⟨c, hc, hce⟩ := localUnit_mul_sub_eval_dvd Y p ⟨_, localUnit_mem_coord_subalgebra Y p⟩
  rw [eval_localUnit_eq_one, map_one, one_mul] at hce
  refine ⟨⟨_, localUnit_mem_coord_subalgebra Y p⟩, kernel_numerator_not_mem_point_ideal Y p, ?_⟩
  change localUnitPolynomial Y p * (Y.kernel p - (Y.chartDisplacement p)⁻¹) ∈ coordinateSubalgebra Y
  rw [kernel_eq_local_unit_div_param_value, show localUnitPolynomial Y p * (localUnitPolynomial Y p / Y.chartDisplacement p - (Y.chartDisplacement p)⁻¹) =
    (localUnitPolynomial Y p * localUnitPolynomial Y p - localUnitPolynomial Y p) / Y.chartDisplacement p by ring, hce, mul_div_cancel_left₀ _ (param_value_ne_zero Y p)]
  exact hc

theorem kernel_mem_other_local_ring {𝔪 : Ideal (coordinateSubalgebra Y)} (hMax14 : 𝔪.IsMaximal) (hNonzero : 𝔪 ≠ evalIdeal Y p) :
    Y.kernel p ∈ localRing2 Y 𝔪 hMax14.isPrime := by
  obtain ⟨b, hb, hbNotMem⟩ := SetLike.not_le_iff_exists.1 fun hle =>
    hNonzero ((evalIdeal_isMaximal Y p).eq_of_le hMax14.ne_top hle).symm
  obtain ⟨c, hc, hce⟩ := localUnit_mul_sub_eval_dvd Y p b
  rw [(mem_evalIdeal_iff Y).1 hb, map_zero, zero_mul, sub_zero] at hce
  refine ⟨b, hbNotMem, ?_⟩
  rw [kernel_eq_local_unit_div_param_value, mul_div_assoc', hce, mul_div_cancel_left₀ _ (param_value_ne_zero Y p)]
  exact hc

theorem inv_other_parameter_mem {p' : 𝓑.Index2 ⊕ ι} (h : p ≠ p') : (Y.chartDisplacement p')⁻¹ ∈ pointLocalRing Y p := by
  refine ⟨⟨_, paramValue_mem_coord_subalgebra Y p'⟩, ?_, ?_⟩
  · rw [mem_evalIdeal_iff, eval_paramValue]
    exact sub_ne_zero.2 (copy_eval_t_ne_of_ne h)
  · change Y.chartDisplacement p' * (Y.chartDisplacement p')⁻¹ ∈ coordinateSubalgebra Y
    rw [mul_inv_cancel₀ (param_value_ne_zero Y p')]
    exact one_mem _

theorem coordinate_ring_mem_point_local_ring {f : Y.E} (hf : f ∈ coordinateSubalgebra Y) : f ∈ pointLocalRing Y p :=
  mem_local_ring_of_mem Y _ hf

def kernelLocalData : KernelLocalData Y where
  Λ := Option {𝔪 : Ideal (coordinateSubalgebra Y) // 𝔪.IsMaximal}
  O v := v.elim (boundedDenominatorSubalgebra Y) fun 𝔪 => localRing2 Y 𝔪.1 𝔪.2.isPrime
  pt := ⟨fun p => some ⟨evalIdeal Y p, evalIdeal_isMaximal Y p⟩, fun p q h =>
    evalIdeal_injective Y (congrArg Subtype.val (Option.some_injective _ h))⟩
  inf := none
  pt_ne_inf _ := Option.some_ne_none _
  const f hf := by
    have hB := mem_of_mem_all_local_rings Y fun 𝔪 hMax14 => hf (some ⟨𝔪, hMax14⟩)
    exact polynomial_correction_is_constant Y 0 hB (by simpa using hf none)
  bounded_images_form_sublattice j v f hf := by
    cases v with
    | none => exact pd_mem_boundedDenominatorSubalgebra Y j hf
    | some 𝔪 => exact pd_mem_local_ring Y j 𝔪.2.isPrime hf
  kernelMem p v hWitness hinf := by
    cases v with
    | none => exact absurd rfl hinf
    | some 𝔪 => exact kernel_mem_other_local_ring Y p 𝔪.2 fun h => hWitness (by congr 1; exact Subtype.ext h)
  kernel_sub_inv_mem p := kernel_sub_inv_parameter_mem Y p
  kernel_sum_mem_iff r := kernel_sum_mem_iff_eval_sum_zero Y r
  inf_split r h hh hsum :=
    polynomial_correction_is_constant Y r (mem_of_mem_all_local_rings Y fun 𝔪 hMax14 => hh (some ⟨𝔪, hMax14⟩) (Option.some_ne_none _)) hsum
  tensorEval p := localTaylorAlgHom Y p
  paramValue_ne_zero p := param_value_ne_zero Y p
  paramValue_mem_coord_subalgebra p := coordinate_ring_mem_point_local_ring Y p (paramValue_mem_coord_subalgebra Y p)
  inv_mem _ _ h := inv_other_parameter_mem Y _ h
  hOmegaMem17 p l := coordinate_ring_mem_point_local_ring Y p (basis_mem_coordinateSubalgebra Y l)
  tensorEval_param_eq_X p := local_taylor_parameter_eq_X Y p
  coeff_tensorEval p l n := coeff_local_taylor_basis Y p l n
  div_mem p f hf := div_parameter_mem_of_constant_zero Y p f hf

end KernelLocalDataExistence

theorem exists_local_ring_system : KernelLocalDataExistence := fun _ _ _ _ _ _ _ _ _ _ Y => ⟨KernelLocalDataExistence.kernelLocalData Y⟩

end ArithmeticResults.Curves2
