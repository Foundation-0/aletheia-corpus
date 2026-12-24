/- Reading edition
Shows that the values of quasi-periodic theta functions modulo scalars are realized on a
compact set and that injectivity bounds heights linearly. Concludes that suitable torsion
multiples admit a bounded height sequence.
-/

import P.Periods.T.ThetaFormsOverBoundedGaloisExtensions
import P.Periods.T.ThetaAdditionFormulas

namespace PeriodLatticeRealization

open AbelianVarietyGalois Transcendence.K Matrix MvPolynomial Height Module

attribute [local instance] MvPolynomial.gradedAlgebra in
private theorem exists_logHeight_le_mulVec_add {L ι β : Type} [Field L] [NumberField L] [Fintype ι] [Fintype β] (i : L →+* ℂ)
    (M : Matrix β ι L) (S : Set (ι → L)) (h : ∀ y : ι → ℂ, (∀ P : MvPolynomial ι ℂ,
      (∀ z ∈ S, ∀ t : ℂ, eval (t • (i ∘ z)) P = 0) → eval y P = 0) → M.map i *ᵥ y = 0 → y = 0) :
    ∃ C, ∀ z ∈ S, logHeight z ≤ logHeight (M *ᵥ z) + C := by
  let _ := i.toAlgebra
  let T : Set (MvPolynomial ι L) := {P | (∃ n, P.IsHomogeneous n) ∧ ∀ z ∈ S, eval z P = 0}
  let p : β → MvPolynomial ι L := fun b => ∑ l, C (M b l) * X l
  have hp (b) : (p b).IsHomogeneous 1 := IsHomogeneous.sum _ _ _ fun l _ => (isHomogeneous_X L l).C_mul _
  have value (z : ι → L) : (fun b => eval z (p b)) = M *ᵥ z := funext fun b => by simp [p, mulVec, dotProduct]
  have radical (l) : X l ∈ (Ideal.span T ⊔ Ideal.span (Set.range p)).radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := ℂ)]
    intro y hy
    rw [h y (fun P hP => ?_) (funext fun b => ?_), aeval_X, Pi.zero_apply]
    · obtain ⟨B, π₀, π, -, l₂, l₃, l₄⟩ := Torsion5.Algebraization.exists_coefficient_projections (σ := ι) i
      rw [← sum_homogeneousComponent P, map_sum]
      refine Finset.sum_eq_zero fun d _ => l₄ _ _ fun b => hy _ (Ideal.mem_sup_left (Ideal.subset_span ⟨⟨d, ?_⟩, ?_⟩))
      · exact fun m hm => homogeneousComponent_isHomogeneous d P fun c => hm (by rw [l₂, c, map_zero])
      · exact fun z hz => (l₃ ..).trans ((congrArg _ (Torsion5.eval_component_zero_of_smul_zero (hP z hz) d)).trans (map_zero _))
    · simpa [p, mulVec, dotProduct, RingHom.algebraMap_toAlgebra] using
        hy _ (Ideal.mem_sup_right (Ideal.subset_span ⟨b, rfl⟩))
  choose n hn using radical
  have power (l) : X l ^ (∑ l, n l + 1) ∈ Ideal.span T ⊔ Ideal.span (Set.range p) :=
    Ideal.pow_mem_of_pow_mem _ (hn l) ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ l)).trans
      (Nat.le_succ _))
  generalize ∑ l, n l = r at power
  choose u hu v hWitness sum using fun l => Submodule.mem_sup.1 (power l)
  choose q hq using fun l => Ideal.mem_span_range_iff_exists_fun.1 (hWitness l)
  obtain ⟨c, hc⟩ := logHeight_eval_ge' (N := 1) (q := fun a : ι × β => homogeneousComponent r (q a.1 a.2))
    fun a => homogeneousComponent_isHomogeneous r _
  refine ⟨-c, fun z hz => ?_⟩
  have key := hc p (x := z) fun l => by
    have zero : eval z (homogeneousComponent (r + 1) (u l)) = 0 :=
      (Ideal.span_le (I := RingHom.ker (eval z))).2 (fun P hP => hP.2 z hz) (homogeneousComponent_mem_of_mem
        (Ideal.homogeneous_span _ _ fun P hP => hP.1) (hu l) _)
    have part (b) : homogeneousComponent (r + 1) (q l b * p b) = homogeneousComponent r (q l b) * p b := by
      rw [← decomposition.decompose'_apply, ← decomposition.decompose'_apply]
      exact DirectSum.coe_decompose_mul_add_of_right_mem (homogeneousSubmodule ι L) (hp b)
    have e := congrArg (fun P => eval z (homogeneousComponent (r + 1) P)) (sum l)
    simp only [← hq, map_add, map_sum, part, zero, zero_add, map_mul,
      homogeneousComponent_eq_self (isHomogeneous_X_pow l (r + 1)), map_pow, eval_X] at e
    exact e
  rw [value] at key
  push_cast at key
  linarith

variable {K L β : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] {g k N m : ℕ}

private theorem exists_compact_theta_representatives {Ω : Matrix (Fin g) (Fin g) ℂ} {M q : ℕ} {ι : Type} {ψ : ι → V (Fin g) → ℂ}
    {f : (Fin g → ℂ) → β → ℂ} (hPos22 : CellAssignment Ω) (E : IsProjectiveLatticeEmbedding f (periodLattice3 Ω)) (M₀ : M ≠ 0) (h : ∀ l, IsWeightedAutomorphic M Ω q (ψ l)) :
    ∃ C, IsCompact C ∧ ∀ x, ∃ a ∈ C, ∃ c : ℂ, (ψ · x) = c • (ψ · a) := by
  obtain ⟨R, hR⟩ := hPos22.exists_differential_equiv_rat
  obtain ⟨C, hC, cover⟩ := E.compact
  have M₁ : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 M₀
  refine ⟨_, (hC.image R.symm.continuous).smul (M : ℝ), fun x => ?_⟩
  obtain ⟨w, hw, l, hl⟩ := cover (R ((M : ℝ)⁻¹ • x))
  have el : R (localShiftPoint (l ∘ Sum.inl, l ∘ Sum.inr)) = R ((M : ℝ)⁻¹ • x) - w :=
    (congrFun hR _).trans ((diagonalEqualizer.stepFiber.period_map_int_eq_fromCols_mulVec Ω l).trans hl)
  generalize (l ∘ Sum.inl, l ∘ Sum.inr) = v at el
  have ex' : x = (M : ℝ) • R.symm w + (M : ℝ) • localShiftPoint v := by
    rw [← smul_add, ← smul_inv_smul₀ M₁ x]
    refine congrArg _ (R.injective ?_)
    rw [map_add, el, R.apply_symm_apply, add_sub_cancel]
  refine ⟨_, Set.smul_mem_smul_set ⟨w, hw, rfl⟩, (ex (q * sym ((M : ℝ) • localShiftPoint v) ((M : ℝ) • R.symm w)))⁻¹,
    (eq_inv_smul_iff₀ (PiIExponential.ex_ne_zero _)).2 (funext fun j => ?_)⟩
  have := congrFun ((h j).period v) ((M : ℝ) • R.symm w)
  rwa [translateWitt, ← ex', Complex.ofReal_natCast] at this

omit [NumberField K] [NumberField L] in
private theorem ThetaTraceModel.eq_zero_of_mulVec_eq_zero3 (Y : ThetaTraceModel K L g k N m) (N₀ : N ≠ 0) (hN : Even N) {y : Fin m → ℂ}
    (hy : ∀ P : MvPolynomial (Fin m) ℂ, (∀ x (t : ℂ), eval (t • (Y.form · x)) P = 0) → eval y P = 0)
    (zero : Y.matrix.map Y.i *ᵥ y = 0) : y = 0 := by
  by_contra y₀
  obtain ⟨R, hR⟩ := Y.siegelProof.exists_differential_equiv_rat
  have E := theta_level_projective_immersion Y.siegelProof hN N₀
  choose f hf e using fun l => (Y.isSection l).holomorphic
  obtain ⟨F, hF⟩ : ∃ F : (Fin g → ℂ) → Fin m → ℂ, ∀ z l, F z l = f l z := ⟨_, fun _ _ => rfl⟩
  have hDiff : Differentiable ℂ F := differentiable_pi.2 (by simpa only [hF] using hf)
  obtain ⟨W, hW⟩ : ∃ W : (Fin m → ℂ) →L[ℂ] (LayeredIndex (Fin g) N → ℂ), ∀ v, W v = Y.factor • Y.matrix.map Y.i *ᵥ v :=
    ⟨(Y.factor • (Y.matrix.map Y.i).mulVecLin).toContinuousLinearMap, fun _ => rfl⟩
  have value (a) : (Y.form · a) = ex (N ^ 2 * (hcLe2 a.1 ⬝ᵥ remaining_condition Y.Ω a)) • F (R a) := funext fun l => by
    simp [e, hF, hR]
  have comp : thetaLevel N Y.Ω = W ∘ F := funext fun z => by
    obtain ⟨a, rfl⟩ := R.surjective z
    refine smul_right_injective _ (PiIExponential.ex_ne_zero (N ^ 2 * (hcLe2 a.1 ⬝ᵥ remaining_condition Y.Ω a))) ?_
    simp only [Function.comp_apply]
    rw [← map_smul, ← value, hR, ← Y.siegelProof.shifted_eq_exp_smul, hW]
    funext b
    rw [Transcendence.K.scaledTranslatedThetaChar, ← theta_const_eq_translate Y.siegelProof, Y.scaled_form_eq]
    rfl
  have ne (z) : W (F z) ≠ 0 := (congrFun comp z).symm.trans_ne (E.ne_zero z)
  have compact : ∃ C, IsCompact C ∧ C ⊆ Set.univ ∧ ∀ z ∈ Set.univ, ∃ w ∈ C, ∃ c : ℂ, F z = c • F w := by
    obtain ⟨C, hC, cover⟩ := exists_compact_theta_representatives Y.siegelProof E (mul_ne_zero two_ne_zero Y.ne_zero) Y.isSection
    refine ⟨_, hC.image R.continuous, Set.subset_univ _, fun z _ => ?_⟩
    obtain ⟨x, rfl⟩ := R.surjective z
    obtain ⟨a, ha, c, hc⟩ := cover x
    rw [value, value, ← eq_inv_smul_iff₀ (PiIExponential.ex_ne_zero _), smul_smul, smul_smul] at hc
    exact ⟨_, ⟨a, ha, rfl⟩, _, hc⟩
  have cone : Cone Set.univ F := ⟨isOpen_univ, isPreconnected_univ,
    analyticOnNhd_of_differentiableOn2 isOpen_univ hDiff.differentiableOn, fun z _ o => ne z (by rw [o, map_zero]), compact,
    fun z _ t c ht => E.hNondegenerate16 z t c (by
      rw [comp, (W.hasFDerivAt.comp z (hDiff z).hasFDerivAt).fderiv, ContinuousLinearMap.comp_apply, ht, map_smul,
        Function.comp_apply])⟩
  obtain ⟨z, -, c, rfl⟩ := cone.exists_defining_polynomials y₀ fun P hP => hy P fun x t => by
    rw [value, smul_smul]
    exact hP (R x) trivial _
  refine ne z ((smul_eq_zero.1 ?_).resolve_left (left_ne_zero_of_smul y₀))
  rw [← map_smul, hW, zero, smul_zero]

theorem exists_torsion_multiple_height_sequence : OrbitCoordinatesWithQuadraticGrowth := by
  intro K _ A σ g k N m X P N₀ hDvdN dense
  have hN : Even N := even_iff_two_dvd.2 (.trans (by decide) hDvdN)
  choose z hz using fun j : ℕ => show ∃ z, X.toChartAtlas.IsChartCoordinates (j • P).schemeHom z from
    Torsion5.ProjectiveCoordCover.exists_coords_of_local_ring ⟨X.toChartAtlas.1, X.toChartAtlas.2, X.toChartAtlas.3, X.toChartAtlas.4, X.toChartAtlas.5, X.toChartAtlas.6, X.toChartAtlas.7,
      X.toChartAtlas.8⟩ (j • P).schemeHom
  obtain ⟨L, _, _, _, _, Y, -, -, -, rfl⟩ := X.exists_bounded_galois_realization N₀ (.trans (by decide) hDvdN) le_rfl dense hz
  obtain ⟨o, -, -, -, hy, -⟩ := Y.exists_theta_orbit_and_conjugates N₀ hN
  obtain ⟨η, hη⟩ := o.exists_root_datum N₀ (.trans (by decide) hDvdN)
  obtain ⟨C, hC⟩ := exists_logHeight_le_mulVec_add Y.i Y.matrix (Set.range fun j => algebraMap K L ∘ Y.z j)
    fun y h zero => Y.eq_zero_of_mulVec_eq_zero3 N₀ hN (fun Q hQ => h Q fun _ ⟨j, e⟩ t => by
      obtain ⟨κ, hKappaNe, hκ⟩ := Y.hMatchesClass j
      have := hQ (j • Y.a) (t * κ⁻¹)
      rwa [hκ, mul_smul, inv_smul_smul₀ hKappaNe, RingHom.coe_comp, Function.comp_assoc, show _ ∘ Y.z j = _ from e] at this)
      zero
  refine ⟨Y.z, hz, η + |C|, fun ε hε => ((hη ε hε).and (Filter.eventually_ge_atTop 1)).mono fun j ⟨bound, hj⟩ => ?_⟩
  have d : (0 : ℝ) < finrank ℚ K := Nat.cast_pos.2 finrank_pos
  have d' : (1 : ℝ) ≤ finrank K L := Nat.one_le_cast.2 finrank_pos
  have hLogHeight : logHeight (algebraMap K L ∘ Y.z j) = finrank K L * logHeight (Y.z j) := by
    have := Computable2.NormBound2.logHeight_div_finrank_map (algebraMap K L) (Y.z j)
    rw [← finrank_mul_finrank ℚ K L, Nat.cast_mul, div_eq_div_iff (by positivity) d.ne'] at this
    exact mul_right_cancel₀ d.ne' (this.trans (by ring))
  have key := hC _ ⟨j, rfl⟩
  rw [← hy, hLogHeight] at key
  have j₁ : (1 : ℝ) ≤ j ^ 2 := one_le_pow₀ (Nat.one_le_cast.2 hj)
  nlinarith [le_abs_self C, mul_le_mul_of_nonneg_left j₁ (abs_nonneg C),
    mul_le_mul_of_nonneg_right d' (logHeight_nonneg (Y.z j))]

end PeriodLatticeRealization
