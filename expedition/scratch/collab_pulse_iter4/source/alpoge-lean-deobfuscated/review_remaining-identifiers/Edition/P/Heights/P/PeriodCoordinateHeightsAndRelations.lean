/- Reading edition
Converts normalized coordinate height bounds into logarithmic height bounds over number
fields and combines these estimates with geometric and arithmetic hypotheses to establish
the relation condition.
-/

import P.Heights.P.PeriodRepresentationsAndHeightTransfer
import P.Heights.L.LiftingAlgebraicComplexCoordinates
import P.Heights.E.ExceptionalPrimesAndDiscriminantBounds
import P.Heights.R.RootsOfUnityAndAckermannHeightEstimates
set_option autoImplicit false

noncomputable section
namespace CanonicalHeights2.P.FieldPredicate
open Module NumberField
open ArithmeticCore.AbelianHeights2 (AbelianVariety2 ImportedTopFormModel)

theorem bound_of_combined_polynomial_families (he : CanonicalHeights2.HeightNormalization) (hk : CanonicalHeights2.ProjectiveHeightLaws) : ForAllThetaData fun {g} _ W ε θ => ∀ (R : ℕ) (H : ℝ), HasUniformTupleHeightBound (Torsion5.levelThetaCoord 4 ε θ) H → ∀ (L : Type) [Field L] [NumberField L]
    (i : L →+* ℂ) (y : Transcendence.K.LayeredIndex (Fin g) R → L), PeriodLatticeRealization.LatticeDescription i y (PeriodLatticeRealization.thetaNullValue R W) → Height.logHeight y ≤ finrank ℚ L * H := by
  intro g e W c ε θ hFinMod R H hFieldHyp L _ _ i y hy
  obtain ⟨κ, hKappa, hy⟩ := hy
  obtain ⟨j, hj⟩ := AlgebraicComplexLifts.exists_lift_number_field_embedding e i
  have hValueEq : ∀ b : Transcendence.K.LayeredIndex (Fin g) R, Transcendence.K.point2 b = Torsion5.withTensor (Torsion5.hpq2 b) := fun b =>
    Prod.ext (funext fun i => by simp [Transcendence.K.point2, Torsion5.withTensor, Torsion5.hpq2]) (funext fun i => by simp [Transcendence.K.point2, Torsion5.withTensor, Torsion5.hpq2])
  have eq : ∀ b, κ * i (y b) = Transcendence.K.thetaChar W (Transcendence.K.point2 b) := fun b => (congrFun hy b).symm
  obtain ⟨n, ⟨σ⟩⟩ := Finite.exists_equiv_fin (Transcendence.K.LayeredIndex (Fin g) R)
  have val : ∀ b, Torsion5.levelThetaCoord 4 ε θ ((1 / 4 : ℚ) • Torsion5.hpq2 (σ.symm (σ b))) 0 = 1 * θ (Torsion5.hpq2 b) := fun b => by
    have p0 : Torsion5.hpq2 (0 : Transcendence.K.LayeredIndex (Fin g) 4) = 0 := Prod.ext (funext fun i => by simp [Torsion5.hpq2]) (funext fun i => by simp [Torsion5.hpq2])
    have e0 : ε 0 = 1 := e.injective (by rw [hFinMod.ex]; simp [Transcendence.K.ex])
    have e1 : (4 : ℕ) • (1 / 4 : ℚ) • Torsion5.hpq2 b = Torsion5.hpq2 b := by
      rw [← Nat.cast_smul_eq_nsmul ℚ, smul_smul]
      norm_num
    have e2 : Torsion5.hyPolar 0 (Torsion5.hpq2 b) = 0 := by simp [Torsion5.hyPolar]
    rw [σ.symm_apply_apply, Torsion5.levelThetaCoord, p0, e1, add_zero, e2, e0]
  have hz : CanonicalHeights2.ht (fun b : Transcendence.K.LayeredIndex (Fin g) R => θ (Torsion5.hpq2 b)) ≤ H :=
    ((hk (Fin n × Transcendence.K.LayeredIndex (Fin g) 4) _ (fun p => Torsion5.levelThetaCoord 4 ε θ ((1 / 4 : ℚ) • Torsion5.hpq2 (σ.symm p.1)) p.2) fun b => θ (Torsion5.hpq2 b)).2.2.2.2.2.1
      fun b => .inr ⟨(σ b, 0), 1, isOfFinOrder_iff_pow_eq_one.2 ⟨1, one_pos, one_pow 1⟩,
        (one_mul _).symm.trans ((val b).symm.trans (one_mul _).symm)⟩).trans (hFieldHyp n fun k => (1 / 4 : ℚ) • Torsion5.hpq2 (σ.symm k))
  have hy' : CanonicalHeights2.ht (j ∘ y) ≤ H := by
    rcases AlgebraicComplexLifts.eq_zero_or_exists_eq_smul e (y := j ∘ y) (z := fun b => θ (Torsion5.hpq2 b)) (c := c) hKappa
      (fun b => by rw [Function.comp_apply, hj, eq, hValueEq, hFinMod.exceptionRateNNReal]; try ring) with q | q
    · exact ((hk _ _ (fun b : Transcendence.K.LayeredIndex (Fin g) R => θ (Torsion5.hpq2 b)) (j ∘ y)).2.2.2.2.2.1 fun b => .inl (congrFun q b)).trans hz
    · exact ((hk _ _ (j ∘ y) (j ∘ y)).2.1 _ q).trans_le hz
  rw [he _ L j y] at hy'
  exact (div_le_iff₀' (Nat.cast_pos.2 finrank_pos)).1 hy'

theorem mono {K : Ground2} [NumberField K] {A : AbelianVariety2 K} {ω : ImportedTopFormModel K A.functionField2 A.dim} {H H' : ℝ} (l : H ≤ H')
    (h : ArithmeticCore.AbelianHeights2.UniformExplicitBoundsForm.HeightBelow2 K A ω H) : ArithmeticCore.AbelianHeights2.UniformExplicitBoundsForm.HeightBelow2 K A ω H' :=
  ⟨h.1.imp fun _ q => ⟨q.1, q.2.1, q.2.2.trans l⟩, fun 𝒩 n => (h.2 𝒩 n).imp fun _ q => ⟨q.1, q.2.1, q.2.2.trans l⟩⟩

end CanonicalHeights2.P.FieldPredicate

open Module NumberField CanonicalHeights2.P.FieldPredicate in
theorem CanonicalHeights2.P.rel (torsion_field_descent_of_inputs : CanonicalHeights2.PeriodSetupWithInertiaControl) (normalized_log_discr_diff_bound : CanonicalHeights2.DiscriminantBoundOfInertia) (realization_of_degree_and_period_data : CanonicalHeights2.BoundedIntegralThetaChartData) (cast_val_of_dvd : CanonicalHeights2.PeriodRepresentationOfChartBounds) (small_point_threshold_and_theta_bound : CanonicalHeights2.ThetaHeightBoundByFieldDegree) (badLocus : CanonicalHeights2.BadReductionLogNormBound) (height_consequence_of_dual_frobenius : CanonicalHeights2.RegularFormBoundOfThetaHeight) (can : CanonicalHeights2.EmbeddingCanonicalHeightAgreement)
    (reg : CanonicalHeights2.GramDeterminantAndGenerationBounds) (transfer_of_smul_mem_closure : CanonicalHeights2.GeneratesOfMultipleInClosure) (slot_degree_growth_bounds : CanonicalHeights2.TowerGrowthBounds) (ack_discriminant_bounds_of_growth : CanonicalHeights2.SmallPointNumericalBounds) (he : CanonicalHeights2.HeightNormalization) (hk : CanonicalHeights2.ProjectiveHeightLaws) (periodPoints2 : CanonicalHeights2.MainStatement2) (model_bound_of_growth_and_coordinates : CanonicalHeights2.PeriodCoordinatesSatisfyDomain)
    (fd : PeriodLatticeRealization.UniformExplicitBoundsForm.independentCharsStatement) : CanonicalHeights2.BoundedSeminormKernelGenerators := by
  intro hHyp2 hFieldDesc K _ A m c hCanonical
  obtain ⟨s, z, hTraceBounds, topGram, hRatioBound⟩ := torsion_field_descent_of_inputs K A m c
  have := s.fd.1
  have : NumberField s.k := ⟨⟩
  have d0 : 0 < finrank ℚ K := finrank_pos
  have gp := Nat.pos_of_ne_zero hCanonical
  have M0 : 0 < levelBound2 (8 * A.dim) := Nat.mul_pos four_pos (Nat.factorial_pos _)
  obtain ⟨⟨f, free⟩, dep⟩ := @fd s.e.toAlgebra _ _ s.k _ z topGram M0.ne' dvd_rfl
  obtain ⟨n, n0, ln, law, hLawSpec⟩ := @realization_of_degree_and_period_data s.e.toAlgebra _ _ s.k _ z topGram M0.ne' dvd_rfl f free
  have rep := z.hMatchesClass
  rw [hTraceBounds] at free dep law hLawSpec rep
  obtain ⟨hWitness⟩ := cast_val_of_dvd K A m c s f n n0 free dep law hLawSpec
  obtain ⟨-, T, _, x, τ, ρ, pt⟩ := periodPoints2 _ s.e s.W s.κ s.ε s.θ s.hFinMod
  obtain ⟨Z, hOneLeY, y2, hCubeAux, hDeltaFourth, hAuxiliary, hAddBound, hRouting, hStep, hDimEq⟩ := exists_aux_bound_of_ack_estimates slot_degree_growth_bounds.1 slot_degree_growth_bounds.2.1 slot_degree_growth_bounds.2.2.1 slot_degree_growth_bounds.2.2.2.2.1 gp d0 s.fd.2
    (model_bound_of_growth_and_coordinates K A m c s T x τ ρ pt hCanonical).le.1 (errorSubspace.ack_five_ack_five_le_ack_eight A.dim) ((ack_discriminant_bounds_of_growth A.dim).1 gp).2.1 ((ack_discriminant_bounds_of_growth A.dim).2 _ d0)
  have last : ∀ t : ℝ, IsContentGenerator {P | c.canonicalHeight8 P ≤ t} → Poly.Over A (((2 * finrank ℚ K) ^ ack 32 A.dim : ℕ) * t) := fun t G => by
    obtain ⟨a1, J⟩ := small_point_threshold_and_theta_bound K A m c s hCanonical t G
    rw [show (2 * finrank ℚ K : ℝ) ^ ack 11 A.dim = ((2 * finrank ℚ K) ^ ack 11 A.dim : ℕ) by push_cast; rfl] at a1 J
    have t0 : 0 ≤ t := le_of_not_gt fun h =>
      absurd (a1.trans (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) h.le)) (not_le.2 one_pos)
    obtain ⟨S, g1, g2⟩ := badLocus K A m c s hCanonical t _ t0 G J
    have hNormPos : ∀ w : IsDedekindDomain.HeightOneSpectrum (𝓞 K), 0 < Ideal.absNorm w.asIdeal := fun w =>
      Nat.pos_of_ne_zero fun e => w.ne_bot (Ideal.absNorm_eq_zero_iff.1 e)
    have hBoundSpec2 := normalized_log_discr_diff_bound K s.k (levelBound2 (8 * A.dim) * ∏ w ∈ S, Ideal.absNorm w.asIdeal) s.le (Nat.mul_pos M0 (Finset.prod_pos fun w _ => hNormPos w))
      fun w γ hw hγ ⟨p, hp, e, h1, h2⟩ => by
        obtain ⟨v, v1, v2, v3⟩ := errorSubspace.sum_product_of_injective_placement e
        have hWNotMem : w ∉ S := fun q => hw (w.asIdeal.mem_of_dvd (Nat.cast_dvd_cast
          ((Finset.dvd_prod_of_mem (fun w : IsDedekindDomain.HeightOneSpectrum (𝓞 K) => Ideal.absNorm w.asIdeal) q).mul_left _))
          (Ideal.absNorm_mem _))
        have nd : ∀ n : ℕ, (n : 𝓞 K) ∉ w.asIdeal → ¬ p ∣ n := fun n a d => a ((h1 _).2 (by simpa using (v3 n).1 d))
        have hNatNotMem : ∀ n : ℕ, ¬ p ∣ n → (n : 𝓞 K) ∉ w.asIdeal := fun n a q => by
          have hNormLtOne : ‖e n‖ < 1 := by simpa using (h1 _).1 q
          rw [← v2, (v3 n).2 a] at hNormLtOne
          exact lt_irrefl _ hNormLtOne
        exact hRatioBound (toAbsoluteGaloisGroup le_rfl (AlgEquiv.ofRingEquiv (f := γ.toRingEquiv) hγ)) p hp.out (fun q => nd _ hw (q.mul_right _))
          (fun n P a b => g1 w hWNotMem γ hγ ⟨p, hp, e, h1, h2⟩ n P (hNatNotMem n a) b) fun n ζ a b =>
            roots_eq_of_dist_lt_one v v1 ((v3 n).2 a) (η := γ ζ) b (by rw [← map_pow, b, map_one]) fun q => by
              rw [v2] at q ⊢
              exact h2 ζ q
    refine ⟨a1.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Nat.pow_le_pow_right (Nat.mul_pos two_pos d0)
      (ack_mono_left A.dim (by norm_num : 11 ≤ 32)))) t0), fun ω r => mono ?_
        (@hHyp2 s.e.toAlgebra K s.k _ _ A _ _ _ _ _ _ n hWitness hCanonical ω _ r (height_consequence_of_dual_frobenius K A m c s hCanonical _ J ω r))⟩
    exact fin hOneLeY y2 hCubeAux hDeltaFourth hAuxiliary hAddBound hRouting hStep hDimEq t0 a1 g2 (log_mul_prod_le_add_sum_log S (fun w => Ideal.absNorm w.asIdeal) hNormPos M0) hBoundSpec2
      (bound_of_combined_polynomial_families he hk _ s.e s.W s.κ s.ε s.θ s.hFinMod _ _ J s.k z.i z.y rep) ln
  refine ⟨fun P G => last _ (transfer_of_smul_mem_closure K A _ _ 1 one_ne_zero (fun P' h => ?_) G), last, fun r P l G => ?_⟩
  · rw [one_smul, Set.mem_singleton_iff.1 h]
    exact AddSubgroup.subset_closure (le_refl (c.canonicalHeight8 P))
  · obtain ⟨-, t, N, hBoundSpec, b, h⟩ := reg _ c.canonicalHeight8 _ r P (can K A m c s).1.2 (Nat.pow_pos (Nat.mul_pos two_pos d0)) (hFieldDesc K A m c).1 l
    obtain ⟨hFirst, hSecond⟩ := last t (transfer_of_smul_mem_closure K A _ _ N hBoundSpec (by
      rintro _ ⟨i, rfl⟩
      exact h i) G)
    exact ⟨hFirst.trans b, fun ω q => mono b (hSecond ω q)⟩
