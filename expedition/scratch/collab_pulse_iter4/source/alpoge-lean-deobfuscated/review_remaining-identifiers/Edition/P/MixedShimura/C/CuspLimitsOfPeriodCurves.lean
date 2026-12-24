/- Reading edition
Studies curves of period matrices tending to a cusp along the imaginary axis, deriving
height bounds on compacts, limits of coordinates and rank data, and symplectic relations
between coordinate-equivalent points.
-/

import P.MixedShimura.P.PackedStagesAndCenteredEmbeddings
import P.MixedShimura.L.LevelGroupActionAndDimensionLemmas
set_option autoImplicit false
noncomputable section
namespace MixedShimura2.Special2.OrbitCountingAndSpecialization
open Matrix Complex Siegel2 Filter Topology Metric
open Siegel2.AnalyticUniformization (Point3 sym ParameterFiberPair StepFiber IsEquivariantSheetCover upperHalf actFiber act5)
open Siegel2.FrobeniusProjectiveFiltration (integralHull integralClosureSubring baseKernel val intPolyEval ImportedModel SeparatedByPoints IsSaturated2 diagonalEqualizer HasPermutationExpansion)
open Siegel2.uniformHeightOrSubspace (AuxVar2 toFamily2 intToComplex IsCharacteristicCover placeDividesInt Control IsHeightBounded3 complexify2 shiftedRenamedPoly netParams IsFiniteUpToGroup IsUpperRayLift upperRay IsSpanQuotient upper_companion isAlgebraicAlongCurve hasExpAsymptotic IsAdaptedPoint reindex_finSuccEquiv_apply mem_closure_of_nat_mul_mem)
variable {g r M m n : ℕ}
open Siegel2.uniformHeightOrSubspace.R (iff_analytic_mem_closure exists_limit_along_imag_axis tendsto_zero_of_pos_growth tendsto_mul_I eventually_mem_upperHalfPlane_comap_im)

theorem compact_set_height_bound (l : auxiliaryForms) {K : Set (CoordinateFamily (g + r))} (h : K ⊆ siegelBlockMatrices g r) (hK : IsCompact K) : ∃ B, ∀ T ∈ K, Control B (inducedMap T) := by
  have c1 : ∀ a j, Continuous fun T : CoordinateFamily (g + r) => periodGraphInclusion T a j := by
    rintro (a | a) j
    exacts [continuous_apply_apply a j, continuous_const]
  have c2 : Continuous (periodBasisMatrix (g := g) (r := r)) := continuous_matrix (by
    rintro a (j | j)
    · exact c1 a j
    · refine Fin.addCases (fun i => ?_) (fun i => ?_) j
      · simp only [periodBasisMatrix, fromCols_apply_inr, of_apply, Fin.addCases_left]; exact (c1 _ _).star
      · simp only [periodBasisMatrix, fromCols_apply_inr, of_apply, Fin.addCases_right]; exact continuous_const)
  have hContinuousOnK : ContinuousOn (inducedMap (g := g) (r := r)) K := fun T hT => ((c2.continuousAt.mul continuousAt_const).mul
    (ContinuousAt.comp (f := periodBasisMatrix) (continuousAt_matrix_inv _ (by
      rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ (l.hMFourth g r T (h hT)).1)) c2.continuousAt)).continuousWithinAt
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn (E := SymplecticIndex (g + r) → SymplecticIndex (g + r) → ℂ) (f := fun T => inducedMap T) hContinuousOnK
  exact ⟨B, fun T hT i j => ((norm_le_pi_norm (inducedMap T i) j).trans
    (norm_le_pi_norm (G := fun _ => SymplecticIndex (g + r) → ℂ) (inducedMap T) i)).trans (hB T hT)⟩
theorem cusp_limit_of_bounded_coords (hFiniteOrbits : GeometricAndArithmeticHypotheses) (l : auxiliaryForms) {𝒯 : Finset (Finset (LayeredIndex g M))} (blockSumEmbedding : ThetaFamilyStructure g r M 𝒯) (hq : ∀ U, U ∈ 𝒯 ↔ IsCharacteristicCover U)
    {U : Finset (PreservesUpper g r M)} (hU : isCoveringSet U) {c₀ : LayeredIndex g M} {β : ℂ → CoordinateFamily (g + r)} {B : ℝ}
    (h : ∀ᶠ t : ℝ in atTop, β (t * I) ∈ siegelBlockMatrices g r ∧ (∀ c, ‖F.embed2 (MixedShimura2.co M) (none, c₀) (β (t * I)) c‖ ≤ B) ∧
      ∃ x : ℂ, ‖x‖ ≤ B ∧ x * ∏ c ∈ U, F.embed2 (MixedShimura2.co M) (none, c₀) (β (t * I)) c = 1) : hasBoundedReturns β := by
  obtain ⟨K, k1_2, k2, hProperCover⟩ := blockSumEmbedding.proper (closedBall 0 B ∩ {x | 1 ≤ B * ‖∏ c ∈ U, x c‖})
    ((isCompact_closedBall _ _).inter_right (isClosed_le continuous_const (by fun_prop))) fun x hx => by
      have : ∀ c ∈ U, x c ≠ 0 := Finset.prod_ne_zero_iff.1 fun e => by
        have := hx.2
        rw [Set.mem_setOf_eq, e, norm_zero, mul_zero] at this
        linarith
      obtain ⟨⟨U₀, u1, hLeMul3⟩, hMemT6⟩ := hU
      exact ⟨⟨U₀, (hq _).2 u1, Finset.prod_ne_zero_iff.2 fun c hc => this _ (hLeMul3 c hc)⟩,
        fun o => (hMemT6 o).imp fun c hc => this _ hc⟩
  obtain ⟨B', hB⟩ := compact_set_height_bound l k1_2 k2
  refine ⟨B', (h.mono fun t ⟨h1, h2, x, h3, h4⟩ => ?_).frequently⟩
  have e : (MixedShimura2.co M (β (t * I)) (none, c₀))⁻¹ • MixedShimura2.co M (β (t * I)) = F.embed2 (MixedShimura2.co M) (none, c₀) (β (t * I)) :=
    funext fun c => (div_eq_inv_mul _ _).symm
  obtain ⟨γ, g1, T', g2, hTPrimeCondition⟩ := hProperCover _ h1 (MixedShimura2.co M (β (t * I)) (none, c₀))⁻¹ (by
    rw [e]
    exact ⟨mem_closedBall_zero_iff.2
      ((pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans h3)).2 h2), by
      rw [Set.mem_setOf_eq, ← norm_one (α := ℂ), ← h4, norm_mul]
      exact mul_le_mul_of_nonneg_right h3 (norm_nonneg _)⟩)
  refine ⟨γ⁻¹, fixes_low_inv l (fixes_low_of_mem_level_group l g1), ?_⟩
  rw [hTPrimeCondition, arithmetic_action_inv_apply2 hFiniteOrbits l (fixes_low_of_mem_level_group l g1) (k1_2 g2)]
  exact hB _ g2
theorem rank_structure_tendsto_cusp (b1 : hBOne) {β : ℂ → CoordinateFamily (g + r)} {b : CoordinateFamily (g + r)} (h : isCuspLimit β b) (y : SymplecticIndex (g + r) → ℚ) :
    Tendsto (fun t : ℝ => rankStructure (β (t * I)) y) atTop (𝓝 (rankStructure b y)) :=
  (((b1 g r).1 _ h.1).2.2.1 y).continuousAt.tendsto.comp h.2
theorem coefficients_eq_mul_of_normalized_limit (b1 : hBOne) {𝒯 : Finset (Finset (LayeredIndex g M))} (blockSumEmbedding : ThetaFamilyStructure g r M 𝒯) {c₀ : LayeredIndex g M} {β : ℂ → CoordinateFamily (g + r)}
    {b : CoordinateFamily (g + r)} (hb : isCuspLimit β b) {x : ℝ → PreservesUpper g r M → ℂ} {a : PreservesUpper g r M → ℂ}
    (hx : ∀ c, Tendsto (fun t => x t c) atTop (𝓝 (a c))) (h : ∀ᶠ t : ℝ in atTop, MixedShimura2.co M (β (t * I)) (none, c₀) ≠ 0 ∧
      ∀ c, x t c = F.embed2 (MixedShimura2.co M) (none, c₀) (β (t * I)) c) :
    MixedShimura2.co M b (none, c₀) ≠ 0 ∧ ∀ c, MixedShimura2.co M b c = MixedShimura2.co M b (none, c₀) * a c := by
  have h1 : ∀ c, MixedShimura2.co M b c = MixedShimura2.co M b (none, c₀) * a c := fun c =>
    tendsto_nhds_unique_of_eventuallyEq (rank_structure_tendsto_cusp b1 hb _) ((rank_structure_tendsto_cusp b1 hb _).mul (hx c)) (h.mono fun t ht => by
      change MixedShimura2.co M _ c = MixedShimura2.co M _ (none, c₀) * x t c
      rw [ht.2, F.embed2, mul_div_cancel₀ _ ht.1])
  refine ⟨fun h0 => ?_, h1⟩
  obtain ⟨c, hc⟩ := (blockSumEmbedding.off _ hb.1).2 none
  exact hc (by rw [h1, h0, zero_mul])
theorem exists_symplectic_of_coordinate_relation (hFiniteOrbits : GeometricAndArithmeticHypotheses) (l : auxiliaryForms) (hDvd21 : 64 ∣ M) {𝒯 : Finset (Finset (LayeredIndex g M))} (blockSumEmbedding : ThetaFamilyStructure g r M 𝒯) {T T' : CoordinateFamily (g + r)}
    (h : T ∈ siegelBlockMatrices g r) (h' : T' ∈ siegelBlockMatrices g r) (e : NonzeroScalarProportional (MixedShimura2.co M T) (MixedShimura2.co M T')) : ∃ κ, HasLocalProductExpansion M κ ∧ T' = act2 κ.1 T := by
  obtain ⟨γ, hγ, e⟩ := blockSumEmbedding.sep _ h _ h' e
  have d : 32 ∣ 2 * M := Dvd.dvd.mul_left (Dvd.dvd.trans (by norm_num) hDvd21) 2
  rcases (blockSumEmbedding.hLiftCongr γ hγ).1 with c | ⟨rfl, c⟩
  · exact ⟨γ, ⟨hγ, GaloisActionOnDomainPoints.sameValueAt.of_dvd3 c d⟩, e⟩
  let ε : SubFamily (g + 0) := ⟨-1, SymplecticGroup.neg_mem (one_mem _)⟩
  have q : intToRat ε.1 = -1 := by ext i j; simp [ε, intToRat, one_apply]
  have a : ∀ x, act2 ε.1 x = x := fun x => by rw [(hFiniteOrbits.f.hLTwo _).1, q]; exact ((hFiniteOrbits.f.hLTwo _).2.2.1 x).2
  have i : FixesLowVectors ε := fun j => j.elim0
  refine ⟨γ * ε, ⟨mul_mem hγ ((blockSumEmbedding.mem ε).2 ⟨i, fun x _ => ⟨1, one_ne_zero, by rw [a, one_smul]⟩⟩), ?_⟩,
    by rw [arithmeticAction_mul_apply hFiniteOrbits l i (fixes_low_of_mem_level_group l hγ) h, a, e]⟩
  have : castBlock (γ * ε).1 = -castBlock γ.1 := by rw [Submonoid.coe_mul, show ε.1 = -1 from rfl, mul_neg, mul_one]; rfl
  rw [this]
  exact GaloisActionOnDomainPoints.congr_iff_limMatrix_eq.2 (by rw [map_neg, GaloisActionOnDomainPoints.congr_iff_limMatrix_eq.1 (GaloisActionOnDomainPoints.sameValueAt.of_dvd3 c d), map_neg, neg_neg])

section
variable {𝕃 : Type} [Field 𝕃] [CharZero 𝕃] {I : RefinementWitness g r M m} {c₀ : LayeredIndex g M} {T : Fin (n + 1) → 𝕃} {ξ : Fin m → 𝕃}
  {c Y : ℕ} {poly9 : MvPolynomial (Fin (n + 1)) ℤ} {𝒮 : Set (TM g r n m)} {Γ : Subgroup (SubFamily (augmentedCoordinates g r))}
  {ρ : Bool → Γ →* SubFamily (g + r)} {C' X Z N : ℕ} {t : CaseIndex g r M} {S : Fin m → ℂ} {ev : integralClosureSubring T →+* ℂ} {s : ℝ} {y : Fin n → ℂ}
  {β : ℂ → StepFiber (augmentedCoordinates g r) (Fin m)}
theorem curve_second_coordinate_bound (D : Datum2 I C' t S X Z T ξ ev N) (C : countingCurveCriterion I c₀ T ξ c Y poly9 𝒮 Γ ρ) (B : IsUpperRayLift 𝒮 s y β) (i : Fin m) :
    isAlgebraicAlongCurve s y fun u => (β u).2 i :=
  iff_analytic_mem_closure.2 ⟨fun u hu => analyticAt_pi_iff.1 (analyticAt_snd.comp (B.1 u hu)) i, fun u hu => (counting_point_properties D C (B.2 u hu)).2.1 i⟩
theorem exists_limit_coords_cusp (b1 : hBOne) (pu : Siegel2.uniformHeightOrSubspace.AlgebraicFunctionHasExpOrder) {𝒯 : Finset (Finset (LayeredIndex g M))} (blockSumEmbedding : ThetaFamilyStructure g r M 𝒯) (D : Datum2 I C' t S X Z T ξ ev N)
    (C : countingCurveCriterion I c₀ T ξ c Y poly9 𝒮 Γ ρ) (B : IsUpperRayLift 𝒮 s y β) : ∃ a : Fin m → ℂ,
    (∀ i, Tendsto (fun x : ℝ => (β (x * Complex.I)).2 i) atTop (𝓝 (a i))) ∧ ∀ j b, isCuspLimit (fun u => principalSymmetricBlock j (β u).1) b →
      MixedShimura2.co M b (none, c₀) ≠ 0 ∧ ∀ k, MixedShimura2.co M b k = MixedShimura2.co M b (none, c₀) * a (cond j (I.u' k) (I.u k)) := by
  choose a ha using fun j => exists_limit_along_imag_axis pu (curve_second_coordinate_bound D C B j)
  exact ⟨a, ha, fun j b hb => coefficients_eq_mul_of_normalized_limit b1 blockSumEmbedding hb (fun k => ha _)
    ((tendsto_mul_I.eventually eventually_mem_upperHalfPlane_comap_im).mono fun x hx => (counting_criterion_coordinates C j (B.2 _ hx)).2)⟩
end

theorem hVolumeLim (hFiniteOrbits : GeometricAndArithmeticHypotheses) (l : auxiliaryForms) (b1 : hBOne) (hM : isBoundedMeasurable2) (pu : Siegel2.uniformHeightOrSubspace.AlgebraicFunctionHasExpOrder) : CurveAlgebraicityStatement := by
  intro g r M m n lw 𝕃 _ _ _ I c₀ C' t S X Z T ξ ev N c Y poly9 𝒮 Γ ρ s y k β hBeta R D C P i
  refine ⟨curve_second_coordinate_bound D C (P.monoElt i), fun ⟨q, hq, hz⟩ => ?_⟩
  obtain ⟨c', 𝒯, hFamilyCondition, hT⟩ := lw.2.1 g (.inl rfl)
  have blockSumEmbedding := hM g r M c' 𝒯 hFamilyCondition
  obtain ⟨a, ha, lc⟩ := exists_limit_coords_cusp b1 pu blockSumEmbedding D C (P.monoElt i)
  have z0 : a I.z = 0 := tendsto_nhds_unique (ha _) (tendsto_zero_of_pos_growth hz hq)
  have pt : ∀ᶠ x : ℝ in atTop, (upperRay s y (x * Complex.I), β i (x * Complex.I)) ∈ 𝒮 :=
    (tendsto_mul_I.eventually eventually_mem_upperHalfPlane_comap_im).mono fun x hx => (P.monoElt i).2 _ hx
  have ty : ∀ᶠ x : ℝ in atTop, Is I C' X (β i (x * Complex.I)).2 t := pt.mono fun x hx => (counting_point_properties D C hx).1
  rcases t with ⟨U, c₁⟩ | ⟨Z₀, o, c₁⟩
  · have hBetaEventuallyBounded : ∀ᶠ x : ℝ in atTop, ∀ j, ‖(β i (x * Complex.I)).2 j‖ ≤ ‖a‖ + 1 :=
      (((tendsto_pi_nhds.2 ha).norm).eventually_le_const (lt_add_one ‖a‖)).mono fun x hx j =>
        (norm_le_pi_norm _ j).trans hx
    have ex : ∀ j, ∃ b, isCuspLimit (fun u => principalSymmetricBlock j (β i u).1) b := fun j => (P.lim i j).1 (cusp_limit_of_bounded_coords hFiniteOrbits l blockSumEmbedding hT D.ty.1 (c₀ := c₀)
      (((pt.and ty).and hBetaEventuallyBounded).mono fun x ⟨⟨p, q⟩, w⟩ => by
        obtain ⟨p1, -, hStep16⟩ := counting_criterion_coordinates C j p
        refine ⟨p1, fun c => (congrArg norm (hStep16 c)).symm.trans_le (w _), _, w (cond j I.χ' I.χ),
          (congrArg _ (Finset.prod_congr rfl fun c _ => (hStep16 c).symm)).trans ?_⟩
        cases j
        exacts [q.2.1, q.2.2.1]))
    obtain ⟨b, hb⟩ := ex false
    obtain ⟨b', hb'⟩ := ex true
    obtain ⟨e1, e2⟩ := lc _ b hb
    obtain ⟨f1, f2⟩ := lc _ b' hb'
    have hEqOnPairs : ∀ c, a (I.u c) = a (I.u' c) := fun c => by
      have := tendsto_nhds_unique_of_eventuallyEq ((ha (I.u c)).sub (ha (I.u' c))) ((ha I.z).mul (ha (I.ρ c)))
        (ty.mono fun x hx => hx.2.2.2.2 c)
      rwa [z0, zero_mul, sub_eq_zero] at this
    obtain ⟨κ, k1_2, k2⟩ := exists_symplectic_of_coordinate_relation hFiniteOrbits l lw.1 blockSumEmbedding hb.1 hb'.1 ⟨_, div_ne_zero f1 e1, funext fun c => by
      rw [Pi.smul_apply, smul_eq_mul, e2 c, f2 c, cond_false, cond_true, hEqOnPairs, ← mul_assoc, div_mul_cancel₀ _ e1]⟩
    exact ⟨κ, k1_2, b, hb, k2 ▸ hb'⟩
  · refine ⟨1, fun h1 => ?_⟩
    obtain ⟨b, hb, tb⟩ := (P.lim i true).2 h1
    obtain ⟨-, hTypeCondition, -, -, -, -, -, -, ⟨b₀, hb₀⟩, -⟩ := D.ty
    obtain ⟨U, u1, hLeMul3⟩ := hFamilyCondition.base.ratIndicator b hb
    obtain ⟨c, hMemT6, u4⟩ := ((hT U).1 u1).2 b₀
    have e0 : a (I.u (none, c)) = 0 := by
      by_cases hDataZ : (none, c) ∈ Z₀
      · exact tendsto_nhds_unique_of_eventuallyEq (ha _) tendsto_const_nhds (ty.mono fun x hx => hx.2.2.2.2.2.1 _ hDataZ)
      have := tendsto_nhds_unique_of_eventuallyEq ((ha (I.u (none, c))).pow (o (none, c₁)))
        (((ha I.z).pow (o (none, c))).mul (ha (I.ρ (none, c)))) (ty.mono fun x hx => (hx.2.2.2.2.2.2.1 _ hDataZ).1)
      rwa [z0, zero_pow ((hb₀ c u4).resolve_left hDataZ).ne', zero_mul, pow_eq_zero_iff hTypeCondition.ne'] at this
    have hCoordTendsto : ∀ c, Tendsto (fun x : ℝ => thetaConstantAtLevel M (tau2 (principalSymmetricBlock true (β i (x * Complex.I)).1)) c) atTop (𝓝 (thetaConstantAtLevel M b c)) := fun c =>
      ((hFamilyCondition.base.holomorphic c).continuousOn b hb).tendsto.comp
        (tendsto_nhdsWithin_iff.2 ⟨tb, pt.mono fun x hx => (counting_criterion_coordinates C true hx).1.2⟩)
    have := tendsto_nhds_unique_of_eventuallyEq (hCoordTendsto c) ((hCoordTendsto c₀).mul (ha (I.u (none, c)))) ((pt.and ty).mono fun x hx => by
      obtain ⟨p1, p2, hStep16⟩ := counting_criterion_coordinates C true hx.1
      have e := fun c => (((b1 g r).1 _ p1).2.2.2 M (none, c)).2
      change thetaConstantAtLevel M _ c = thetaConstantAtLevel M _ c₀ * _
      rw [← hx.2.2.2.2.2.1, show (β i (x * Complex.I)).2 (I.u' (none, c)) = _ from hStep16 _, ← e c, ← e c₀, F.embed2,
        mul_div_cancel₀ _ p2])
    rw [e0, mul_zero] at this
    exact Finset.prod_ne_zero_iff.1 hLeMul3 c hMemT6 this
end MixedShimura2.Special2.OrbitCountingAndSpecialization
