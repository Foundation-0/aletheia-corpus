/- Reading edition
Combines many structural hypotheses with valuation bounds on p-power roots and specialized
matrices to deduce the step disc proximity property.
-/

import P.PureShimura.F.FrameOverLiftingCompatibility

set_option autoImplicit false
noncomputable section
namespace PureShimura2.LatticeModel.Y
open Matrix K A MvPowerSeries IsLocalRing
open TriBits (map_ringHom2 nonsing_inv bounded_det2 bounded_mul4 isLatticeAutomorphism_one isWeightTriangular_map isWeightTriangular_mul inv10 inv_map pScaling_map)
open Witness hiding lattice_automorphism_top
open normProduct (IsBoundedIsogeny translateWitt ratMatrixToComplex GaussianRayAgreement)
variable {D : Datum2} {𝒞 : D.ThetaFamilyData} {p N : ℕ} [Fact p.Prime] {e : Environment D 𝒞 p} {P Q P' Q' : CoordinateFamily e} {r : IsRegularCoweight e.toLoc} {Λ : FiniteGrowthAlgebra.AuxVar2 e.l}
theorem rowSchedule {g : SquareMatrix e.s.N ℂ} {T : SquareMatrix e.s.N e.w.V} (q : intCast_mulVec_eq e T = (p : ℂ) ^ N • g) (i j) : e.v.ν (g i j) ≤ p ^ N := by
  have := valuation_le_one4 (T i j)
  rwa [show (T i j : ℂ) = p ^ N * g i j from congrFun₂ q i j, map_mul, map_pow, e.v.hp.2, inv_pow,
    inv_mul_le_iff₀ (pow_pos (Nat.cast_pos.2 (fact_prime (p := p)).pos) _), mul_one] at this
theorem exists_root_of_pow_eq {n : ℕ} (n0 : 0 < n) : ∃ t : e.w.V, t ^ n = p ∧ t ≠ 0 ∧ e.v.ν t < 1 ∧ e.v.ν t = (p : ℝ) ^ (-1 / n : ℝ) ∧
    ∀ d < n, (p : ℝ)⁻¹ < e.v.ν t ^ d := by
  obtain ⟨t, q⟩ := IsAlgClosed.exists_pow_nat_eq (p : ℂ) n0
  have u : e.v.ν t ^ n = (p : ℝ)⁻¹ := by rw [← map_pow, q, e.v.hp.2]
  have l : e.v.ν t < 1 := (pow_lt_one_iff_of_nonneg (e.v.ν.nonneg t) n0.ne').1 (u ▸ weight_polynomial_matrix_bound (e := e.toLoc))
  have z : t ≠ 0 := fun z => (fact_prime (p := p)).ne_zero (Nat.cast_eq_zero.1 (by rw [← q, z, zero_pow n0.ne']))
  refine ⟨⟨t, (e.hMemIff14 t).2 l.le⟩, Subtype.ext (by simpa using q), fun w => z (congrArg Subtype.val w), l, ?_,
    fun d c => u ▸ pow_lt_pow_right_of_lt_one₀ (e.v.ν.pos z) l c⟩
  rw [div_eq_mul_inv, Real.rpow_mul (Nat.cast_nonneg p), Real.rpow_neg_one, ← u, Real.pow_rpow_inv_natCast (e.v.ν.nonneg t) n0.ne']
theorem exists_singleStepContraction_with_bounded_entries (E : StructuralHypotheses e) (hOrderAux : PowerSeriesLiftProperties) {frobenius_power_series_extension : UniqueFrobeniusPowerSeriesExtension} (hLocal42 : holdsAtLocal frobenius_power_series_extension e.toLoc) {fdDatum : isogenyCompatibleStructures} (fd : baseCase fdDatum e) {rcDatum : forwardStepIntegrality} (rc : baseCase rcDatum e) {main_of_components5 : congruenceLiftsToTubes}
    (reflection_self : baseCase main_of_components5 e) {exists_poincare_approximants : congruenceBaseChangeInvariance} (selectByKeyOrder : baseCase exists_poincare_approximants e) {delta5 : FrobeniusGaugeHorizontality} (nb : holdsAtLocal delta5 e.toLoc) (hSourceSlot : PureShimura2.E.SourceSlot D) (ψ : LocalHypotheses e) (𝔟 : firstCoordsSubmodule r N)
    (st : 𝔟.HasLocalProductExpansion P' Q') (hPLevel : P'.a ∈ levelCongruenceSet D p 3) (hIndependentAux2 : Q'.a ∈ levelCongruenceSet D p 3) (Δ : IsUniformizerLike Λ P) (Δ' : IsUniformizerLike Λ Q) (hBasisP : IntegralChangeOfBasis P P') (hBasisQ : IntegralChangeOfBasis Q Q')
    (pr : Pair p e.H e.μ Λ r.φ₁ (2 * N) 𝔟.G (𝔟.G'.map (r.φ₁ ^ N : _ →+* _)) (frobTwist r.φ₁ 𝔟.G 𝔟.Γ N)) (hProdMem3 : isDefinedAtLevel (2 * N) Λ (frobTwist r.φ₁ 𝔟.G 𝔟.Γ N))
    {ξ : FormalCoordinateData Δ.m e.W →+* FormalCoordinateData 1 e.W} {baseHom2 : FormalCoordinateData Δ'.m e.W →+* FormalCoordinateData 1 e.W} {κ κ'} (a : isLatticeAutomorphism e.H Λ κ) (a' : isLatticeAutomorphism e.H Λ κ') (f' : isWeightTriangular e.H e.μ κ')
    (hXiSpec4 : isDefinedAtLevel 0 Λ κ) (exists_inverse : isDefinedAtLevel 0 Λ κ') (m : AsympMonotone (Ideal.span {(p : e.W)}) constantCoeff (constantCoeff.comp ξ))
    (m' : AsympMonotone (Ideal.span {(p : e.W)}) constantCoeff (constantCoeff.comp baseHom2)) (t : LiesOverIdeal Δ.c r P' 𝔟.h 𝔟.G (ξ.comp Δ.F) (κ * Δ.k.map ξ))
    (t' : LiesOverIdeal Δ'.c r Q' (e.iteratedTwist 𝔟.b N 𝔟.h') (𝔟.G'.map (r.φ₁ ^ N : _ →+* _)) (baseHom2.comp Δ'.F) (κ' * Δ'.k.map baseHom2)) {j n : ℕ}
    (hChartExp : r.AdmissibleTwist Λ j (frobTwist r.φ₁ 𝔟.G 𝔟.Γ N)) (l : 2 * j < n) (mono : Monotone r.A) (mem : ∀ d s, r.ι s ∈ r.A d) {u π : r.A (2 * j)}
    (hu : u.1 = p * r.τ⁻¹.1 ^ (2 * j)) (hπ : π.1 = p * r.τ⁻¹.1 ^ j) (pd : isChartPlace p (Ideal.span {u}) π)
    (periodVariable : ∀ t : e.w.V, e.v.ν t.1 < 1 → (p : ℝ)⁻¹ < e.v.ν t.1 ^ (2 * j) → ∃ ev, r.consistentBlockSum (2 * j) t ev) :
    ∃ U U' ev altEval g, Δ.On2 (p ^ (-1 / n : ℝ)) U ev 1 ∧ Δ'.On2 (p ^ (-1 / n : ℝ)) U' altEval g ∧ SingleStepContraction (p ^ (2 * N)) U U' ∧
      ∀ i j, e.v.ν (g i j) ≤ p ^ (2 * N) ∧ e.v.ν (g⁻¹ i j) ≤ p ^ (2 * N) := by
  have h3 := E.monic_relation_bound
  obtain ⟨s, s1, s0, s2, mulVec_eq_zero_of_det_ne_zero, hSlotMem⟩ := exists_root_of_pow_eq (e := e) (Nat.zero_lt_of_lt l)
  obtain ⟨ev, v⟩ := periodVariable s s2 (hSlotMem _ l)
  rw [← mulVec_eq_zero_of_det_ne_zero]
  have sp : s ∣ p := s1 ▸ dvd_pow_self s (Nat.zero_lt_of_lt l).ne'
  have hSMemMaximalIdeal : s ∈ maximalIdeal e.w.V := (e.w.V.valuation_lt_one_iff _).2 (e.toLoc.lowerTail.2 s2)
  obtain ⟨i, hi⟩ : ∃ i : FormalCoordinateData 1 e.W →+* r.A (2 * j), (r.A (2 * j)).subtype.comp i = r.ι := ⟨r.ι.codRestrict _ (mem _), rfl⟩
  have hIApply : ∀ x, i x = ⟨r.ι x, mem _ x⟩ := fun x => Subtype.ext (RingHom.congr_fun hi x)
  have iX : ∀ b, ev (i (X b)) = s := fun b => by
    rw [Subsingleton.elim b 0, hIApply, ← v.2.2.2 (r.scale2.2.2 ▸ mem _ _)]; exact congrArg ev (Subtype.ext r.scale2.2.2.symm)
  have iC : (ev.comp i).comp C = e.ι := RingHom.ext fun x => (congrArg ev (hIApply _)).trans (v.2.2.1 x _)
  have n : AsympMonotone (Ideal.span {s}) (e.ι.comp constantCoeff) (ev.comp i) := controlled_approx_of_same_point hOrderAux fact_prime E.wittProperty (hLocW E) iC.symm (fun b => by simp)
    fun b => (iX b).symm ▸ Ideal.mem_span_singleton_self s
  have hEvalCompSpec : isGoodSpecialization (ev.comp i) := ⟨fun b => (iX b).symm ▸ hSMemMaximalIdeal, e.K.subtype, iC.symm ▸ rfl⟩
  have hPiMulTauPow : π.1 * r.τ.1 ^ j = p := by rw [hπ, mul_assoc, ← mul_pow, Units.inv_mul, one_pow, mul_one]
  have n' : ev π ∈ Ideal.span {s} := Ideal.mem_span_singleton.2 ((mul_dvd_mul_iff_right (pow_ne_zero j s0)).1 (by
    rw [← pow_succ', ← iX 0, ← map_pow ev _ j, ← map_mul, show π * i (X 0) ^ j = p from Subtype.ext (by
      rw [hIApply]; exact (congrArg (π.1 * · ^ j) r.scale2.2.2.symm).trans hPiMulTauPow),
      map_natCast, iX, ← s1]
    exact pow_dvd_pow s (by omega)))
  have hDeltaSpec : ∀ {P : CoordinateFamily e} (Δ : IsUniformizerLike Λ P), Δ.c ∈ e.𝒜 3 ∧ isLatticeAutomorphism e.H ⊤ Δ.k := fun Δ =>
    ⟨Δ.properties_of_route.2.elim fun _ w => w.2.1, Δ.iso.1, fun _ _ _ => trivial⟩
  obtain ⟨Z, hZSpec, hZAux, hZMem⟩ := id hChartExp
  obtain ⟨quotMap, Y, hQuotMapSpec, ty, fl⟩ := exists_bounded_index_lift (E.K Λ) Δ'.ok.1 pd (i.comp baseHom2) (Z := fun b => ⟨_, mono (by omega) (hZMem b)⟩) (map_ringHom2 a' i) (isWeightTriangular_map f' i)
    (fun b w => hZSpec b fun z => w (Subtype.ext (by simp [z]))) (Γ := (frobTwist r.φ₁ 𝔟.G 𝔟.Γ N).map i) fun b b' w => Subtype.ext ((by
      rw [Matrix.map_mul, ((E.K Λ).hRelation3 _ _ pd.2.2.1 pd.2.2.2.1).map_ex]
      convert hZAux
      · exact funext fun b => (mul_assoc π.1 _ _).symm.trans (congrArg (· * Z b) hPiMulTauPow)
      · rw [← hi]; rfl : isWeightTriangular e.H e.μ (Matrix.map (_ * _) (r.A (2 * j)).subtype)) b b' w)
  obtain ⟨hYSpec, y2, -⟩ := ((E.K Λ).ty _ _ _ Δ'.ok.1 _ _ _ _ _ pd hQuotMapSpec).2 Y ty
  have ty' := pull (E.K Λ) Δ'.ok.1 (E.K ⊤) (bounded_descent_of_flatness (hDeltaSpec Δ').1) (hDeltaSpec Δ').2 (derivation_compat_of_discriminant E nb Δ' _) pd hQuotMapSpec ty
  have lv := fun M q U U' F F' => lift_step (M := M) E hOrderAux hLocal42 fd rc reflection_self selectByKeyOrder ψ 𝔟 q st hPLevel hIndependentAux2 (hDeltaSpec Δ).1 (hDeltaSpec Δ').1 ⟨⟨finiteness_consequence_of_top pr.wn.1, finiteness_consequence_of_top pr.wn.2⟩, upper_top pr.up, pr.stabilizer_proj_eq_of_cond_indep⟩
    t t' ⟨Z, fun b w => ⟨(hZSpec b w).1, trivial⟩, hZAux, hZMem⟩ le_rfl hi hu hπ pd (fun w => hQuotMapSpec (Δ'.F w)) (fun _ => transport_replace_frobenius_data ty' _ _)
      (U := U) (U' := U') (F := F) (F' := F') (s := s) (ev := ev)
  obtain ⟨Γ', hGammaSpec2⟩ := pr.up.2.1
  generalize frobTwist r.φ₁ 𝔟.G 𝔟.Γ N = Γ at *
  obtain ⟨g₀, hGZeroSpec, q0⟩ := (hProdMem3.mul hXiSpec4) _ hEvalCompSpec
  obtain ⟨g₂, g2, hGTwoEq⟩ := exists_inverse _ hEvalCompSpec
  rw [pow_zero, one_smul] at hGTwoEq
  have g1 := mul_mem (mul_mem (mem_G_of_aut_congr_one E (map_ringHom2 hYSpec ev) fun b b' => (Ideal.span_singleton_le_iff_mem _).2 hSMemMaximalIdeal (by
    obtain ⟨w, z⟩ := Ideal.mem_span_singleton'.1 (y2 b b')
    rw [← map_one3 ev, ← Matrix.map_sub _ (map_sub ev), map_apply, ← z, map_mul]
    exact Ideal.mul_mem_left _ _ n')) (inv_mem_and_lie e.hH.1 g2).1) hGZeroSpec
  have hMappedProductEq : intCast_mulVec_eq e ((Y * (κ'.map i)⁻¹ * (Γ * κ).map i).map ev) = (p : ℂ) ^ (2 * N) • (intCast_mulVec_eq e (Y.map ev) * g₂⁻¹ * g₀) := by
    rw [Matrix.map_mul, Matrix.map_mul, map_mul, map_mul, ← Matrix.mul_smul, ← hGTwoEq, inv_map (bounded_det2 (map_ringHom2 a' i))]
    exact congrArg₂ (_ * · * ·) (inv_map (bounded_det2 (map_ringHom2 (map_ringHom2 a' i) ev)) _) q0
  generalize intCast_mulVec_eq e (Y.map ev) * g₂⁻¹ * g₀ = g at g1 hMappedProductEq
  have hEq10 := (isUnit_iff_isUnit_det _).1 (inv_mem_and_lie e.hH.1 g1).2.1
  have n0 : (p : ℂ) ^ (2 * N) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (fact_prime (p := p)).ne_zero)
  have hMappedInverseEq : intCast_mulVec_eq e (((κ⁻¹ * Γ').map i * (κ'.map i * Y⁻¹)).map ev) = (p : ℂ) ^ (2 * N) • g⁻¹ := by
    rw [← nonsing_inv_mul_cancel_left _ (intCast_mulVec_eq e _) hEq10, ← Matrix.mul_one (_ • _), Matrix.smul_mul, ← Matrix.mul_smul]
    refine congrArg _ (smul_right_injective _ n0 ?_)
    simp only
    rw [← Matrix.smul_mul, ← hMappedProductEq, ← map_mul, ← Matrix.map_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (Matrix.map _ _), ← Matrix.map_mul,
      Matrix.mul_assoc Γ, mul_nonsing_inv_cancel_left _ _ (bounded_det2 a), hGammaSpec2, map_smul_matrix2, map_one3, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul,
      Matrix.mul_assoc, nonsing_inv_mul_cancel_left _ _ (bounded_det2 (map_ringHom2 a' i)), mul_inv3 hYSpec, map_smul_matrix2, map_one3, smul_smul, ← pow_add, ← two_mul]
    exact (map_smul_matrix2 _ _ _).trans (by rw [map_one3]; simp)
  have e2 : (Δ'.k.map quotMap)⁻¹ * Y * Δ'.k.map (i.comp baseHom2) * ((κ' * Δ'.k.map baseHom2)⁻¹ * Γ * (κ * Δ.k.map ξ)).map i =
      (Δ'.k.map quotMap)⁻¹ * (Y * (κ'.map i)⁻¹ * Γ.map i * (κ * Δ.k.map ξ).map i) := by
    simp only [Matrix.mul_inv_rev, Matrix.map_mul, Matrix.mul_assoc, inv_map (bounded_det2 a'), inv_map (bounded_det2 (map_ringHom2 (hDeltaSpec Δ').2 baseHom2))]
    rw [show (Δ'.k.map baseHom2).map i = Δ'.k.map (i.comp baseHom2) from rfl, mul_nonsing_inv_cancel_left _ _ (bounded_det2 (map_ringHom2 (hDeltaSpec Δ').2 _))]
  rw [e2] at lv
  have pm : e.ι p ∈ Ideal.span {s} := map_natCast e.ι p ▸ Ideal.mem_span_singleton.2 sp
  have n₂ : AsympMonotone (Ideal.span {s}) (e.ι.comp (constantCoeff.comp baseHom2)) (ev.comp quotMap) := congMod_trans (fun w => n (baseHom2 w)) (comp7 ev hQuotMapSpec n')
  have c1 := specialization_bounds_of_asymp E s2 sp (ε := ev.comp (i.comp ξ)) (congMod_trans (comp7 e.ι m pm) fun w => n (ξ w))
  have c2 := specialization_bounds_of_asymp E s2 sp (congMod_trans (comp7 e.ι m' pm) n₂)
  obtain ⟨⟨_, -, -, f1, -⟩, E₀, hEZeroSpec, w₀⟩ := t
  obtain ⟨E₁, o₁, w₁⟩ := t'.2
  obtain ⟨U, r1, u1⟩ := exists_rel_of_close_reduction h3 (P := P') (heightBound_of_chart (hDeltaSpec Δ).1 (by rw [← w₀]; exact eq_refl2) hPLevel hEZeroSpec) (x' := ev.comp (i.comp (ξ.comp Δ.F)))
    (close_reductions_iff.1 (valuation_sub_lt_one_of_congr s2 fun w => n (ξ (Δ.F w)))) (1 * intCast_mulVec_eq e (Δ.k.map (ev.comp (i.comp ξ))))
  obtain ⟨U', r2, hUSpec⟩ := exists_rel_of_close_reduction h3 (P := Q') (heightBound_of_chart (hDeltaSpec Δ').1 (by rw [← w₁]; exact eq_refl2) hIndependentAux2 o₁) (x' := ev.comp (quotMap.comp Δ'.F))
    (close_reductions_iff.1 (valuation_sub_lt_one_of_congr s2 fun w => n₂ (Δ'.F w))) (g⁻¹ * intCast_mulVec_eq e (Δ'.k.map (ev.comp quotMap)))
  obtain ⟨y, b, F, e1, k1_2, hFConclusion⟩ := chartPoint_exists_witness u1
  obtain ⟨y', b', F', hYPrimeEq, k2, hFPrimeConclusion⟩ := chartPoint_exists_witness hUSpec
  replace lv := fun M q => lv M q _ _ _ _ (isWeightTriangular_mul (inv10 (isWeightTriangular_map Δ'.iso.2.1 _) (bounded_det2 (map_ringHom2 (hDeltaSpec Δ').2 _))) (isWeightTriangular_mul fl (isWeightTriangular_map f1 i))) v n n'
    (trans_eq3 r1 e1) (trans_eq3 r2 hYPrimeEq) k1_2 k2 hFConclusion hFPrimeConclusion
  obtain ⟨α, hk, hAlphaSpec, -, w⟩ := lv 1 (Nat.coprime_one_left p)
  refine ⟨_, _, _, _, g⁻¹, ⟨trans6 h3 hBasisP (trans_eq3 r1 e1), c1.1, c1.2, s2, one_mem _, eq_of_heightBound u1 e1⟩,
    ⟨trans6 h3 hBasisQ (trans_eq3 r2 hYPrimeEq), c2.1, c2.2, s2, (inv_mem_and_lie e.hH.1 g1).1, eq_of_heightBound hUSpec hYPrimeEq⟩, ⟨α, hk, hAlphaSpec, eq_of_congruent_all_coprime h3 fun M _ q => ?_,
      smul_right_injective _ n0 ?_⟩, fun b b' => ⟨rowSchedule hMappedInverseEq b b', (nonsing_inv_nonsing_inv _ hEq10).symm ▸ rowSchedule hMappedProductEq b b'⟩⟩
  · obtain ⟨β, -, -, cg, w'⟩ := lv M q
    rw [eq_of_frame_mul_eq hSourceSlot (Δ'.c.fr _ _ _ hFPrimeConclusion).2.1 (smul_right_injective _ n0 (w.trans w'.symm))]
    exact sameValueAt_symm (congr_of_dvd4 (mul_dvd_mul_left 3 (dvd_pow_self M two_ne_zero)) cg)
  simp only
  rw [Matrix.mul_assoc, ← Matrix.mul_smul, w, Matrix.map_mul (L := κ), ← Matrix.mul_assoc _ (κ.map i), Matrix.mul_assoc _ (Γ.map i),
    ← Matrix.map_mul (L := Γ), ← Matrix.mul_assoc, Matrix.mul_assoc g⁻¹, ← map_mul,
    show Δ'.k.map (ev.comp quotMap) = (Δ'.k.map quotMap).map ev from rfl, ← Matrix.map_mul,
    mul_nonsing_inv_cancel_left _ _ (bounded_det2 (map_ringHom2 (hDeltaSpec Δ').2 _)), Matrix.map_mul, map_mul, hMappedProductEq, Matrix.smul_mul, Matrix.mul_smul,
    nonsing_inv_mul_cancel_left _ _ hEq10, Matrix.smul_mul, Matrix.one_mul]
  rfl
theorem step_disc_proximity_of_inputs (ty : UniqueFrobeniusLift) (nat : TransportNaturalUnderChartMaps) (hgZero2 : HasInvariantPlacementSize) (fb : factorization3) (idealUnit : FiniteGrowthAlgebra.domainAutomorphismProperties) (output : boundedFiberWitnesses) (red : AdaptedPolynomialBasis) (hOrderAux : PowerSeriesLiftProperties) (frobenius_power_series_extension : UniqueFrobeniusPowerSeriesExtension) (delta5 : FrobeniusGaugeHorizontality)
    (transcendenceRank2 : PairIterationProperties) (arithmetic_action_preserves_curve : transcendentalRatioDiscVariation) (den : TwistedIterateChartBound) (recoversCoordinates_of_inputs : StripFiltrationProperties) (model_bound_of_growth_and_coordinates : PeriodCoordinatesSatisfyDomain) (fdDatum : isogenyCompatibleStructures) (exists_poincare_approximants : congruenceBaseChangeInvariance) (rcDatum : forwardStepIntegrality) (main_of_components5 : congruenceLiftsToTubes) (sigma_equivariant : transferAcrossDomain)
    (hStructure12 : stepDependsOnlyOnData) : stepDiscProximity := fun D 𝒞 g selectionMatrix => by
  obtain ⟨c0, -, arithmetic_action_preserves_curve⟩ := arithmetic_action_preserves_curve g.toTaggedSlotIndex
  obtain ⟨c1, -, den⟩ := den c0 g.toTaggedSlotIndex
  obtain ⟨c2, -, E⟩ := holds_of_components ty nat hgZero2 fb idealUnit output red D 𝒞 g selectionMatrix
  obtain ⟨pairConstant, -, hProd5⟩ := formRelation_main_properties ty nat hgZero2 fb idealUnit output red D 𝒞 g selectionMatrix
  obtain ⟨permutationConstant, -, hLocal42⟩ := frobenius_power_series_extension _ _ g.H g.hH.1
  obtain ⟨nbConstant, -, nb⟩ := delta5 _ _ g.H g.hH.1
  obtain ⟨structureConstant, -, transcendenceRank2⟩ := transcendenceRank2 _ _ g.H g.hH.1
  obtain ⟨towerConstant, -, recoversCoordinates_of_inputs⟩ := recoversCoordinates_of_inputs g.toTaggedSlotIndex
  obtain ⟨fdConstant, -, fd⟩ := fdDatum D 𝒞 g selectionMatrix
  obtain ⟨selectionConstant, -, selectByKeyOrder⟩ := exists_poincare_approximants D 𝒞 g selectionMatrix
  obtain ⟨rcConstant, -, rc⟩ := rcDatum D 𝒞 g selectionMatrix
  obtain ⟨auxConstant, -, reflection_self⟩ := main_of_components5 D 𝒞 g selectionMatrix
  obtain ⟨cd, -, sigma_equivariant⟩ := sigma_equivariant D 𝒞 g selectionMatrix
  obtain ⟨ce, -, hStructure12⟩ := hStructure12 D 𝒞 g selectionMatrix
  obtain ⟨c, hc⟩ : ∃ c, c = c0 + c1 + c2 + pairConstant + permutationConstant + nbConstant + structureConstant + towerConstant + fdConstant + selectionConstant + rcConstant + auxConstant + cd + ce + 1 := ⟨_, rfl⟩
  refine ⟨c, by omega, ?_⟩
  rintro p _ e rfl l r ψ N P h b h' Q Λ Δ Δ' m ⟨𝔞, P₁, Q₁, n1, hQSpec, ⟨h₂, mQ⟩, sl, st⟩ x x'
  replace E := E p e rfl (by omega)
  obtain ⟨hPairFamily, hProd5⟩ := hProd5 p e rfl (by omega)
  replace hPairFamily := fun P Q n => (hPairFamily P Q n).1
  replace hLocal42 : holdsAtLocal frobenius_power_series_extension e.toLoc := fun Λ => hLocal42 Λ p e.μ fact_prime (by omega) (Witness.coe_add_le_add2 e.toTaggedSlotIndex)
  replace nb : holdsAtLocal delta5 e.toLoc := fun Λ => nb Λ p e.μ fact_prime (by omega) (Witness.coe_add_le_add2 e.toTaggedSlotIndex)
  replace transcendenceRank2 := transcendenceRank2 Λ p e.μ fact_prime (by omega) (Witness.coe_add_le_add2 e.toTaggedSlotIndex)
  obtain ⟨⟨k₁, k1_2, -, m1⟩, ⟨k₂, k2, -, hSecondMembership⟩, -⟩ := id st
  obtain ⟨rfl, s1⟩ := ((hProd5 _ _ _ m).2.2.2.2.1 _ _ _ m1).1 n1
  obtain ⟨-, s2⟩ := ((hProd5 _ _ _ hSecondMembership).2.2.2.2.1 _ _ _ mQ).1 hQSpec
  obtain ⟨a1, -, a3⟩ := arithmetic_action_preserves_curve p e.toLoc rfl (by omega) r Λ 𝔞.b
  obtain ⟨k₃, hKSpec, _, w'⟩ := a1 h' x'
  obtain ⟨-, mulVec_eq_zero_of_det_ne_zero, w⟩ := properties_of_route E hOrderAux hPairFamily Δ m
  have hSlotMem : e.sameIntegralCoset 𝔞.h' (h' * k₃) := sameIntegralCoset_trans (sameIntegralCoset_symm sl) ⟨k₃, FiniteGrowthAlgebra.G_mono le_top hKSpec, rfl⟩
  obtain ⟨G, G', Γ, hGammaSpec3, d1, d2⟩ := a3 N _ _ _ _ x w w' (budget E 𝔞.ok (sameIntegralCoset_trans (sameIntegralCoset_trans (sameIntegralCoset_symm mulVec_eq_zero_of_det_ne_zero) s1) (sameIntegralCoset_symm ⟨k₁, k1_2, rfl⟩)) hSlotMem)
  obtain ⟨j, hChartExp, hDenSpec⟩ := den p e.toLoc rfl (by omega) r Λ N _ _ _ _ _ _ hGammaSpec3
  obtain ⟨_, _, γ, w, w', q, hGammaSpec, ar, -⟩ := id hGammaSpec3
  obtain ⟨pr, rfl, rfl, -⟩ := (transcendenceRank2 _ _ N _ _ _ E.wittProperty hGammaSpec).2.2 1 _ _ _ _ r.scale2.1 ar
  have hPrSpec := (transcendenceRank2 _ _ N _ _ _ (hOrderAux p 1 _ _ fact_prime E.wittProperty (hLocW E)).2.2.1 pr).1
  have w₃ := canRoute_iterate (N := N) (mem_G_of_doubleCoset x) w'
  rw [mul_supported _ (pow_comp_of_semiconj (permutationTags hOrderAux fact_prime r.scale2.1) N)] at w₃
  obtain ⟨ξ, κ, P', hXiSpec, -, hFirstIndexBound, hFirstCostBound, hFirstSizeBound, hFirstBound, hSecondBound, t⟩ := exists_adjusted_point_of_route (r := r) E hOrderAux nb hLocal42 hPairFamily Δ m mulVec_eq_zero_of_det_ne_zero pr.wn.1 w
  obtain ⟨baseHom2, κ', Q', f1, f2, hSecondIndexBound, hSecondCostBound, hSecondSizeBound, hQFirstBound, hQSecondBound, t'⟩ := exists_adjusted_point_of_route (r := r) E hOrderAux nb hLocal42 hPairFamily Δ' mQ
    (sameIntegralCoset_trans (sameIntegralCoset_trans (sameIntegralCoset_symm s2) (sameIntegralCoset_symm ⟨k₂, k2, rfl⟩)) (sameIntegralCoset_iterate hSlotMem)) hPrSpec.wn.2 w₃
  obtain ⟨𝔟, e1, e2, hBSpec, st'⟩ := sigma_equivariant p e rfl (by omega) r ψ N 𝔞 _ _ P' Q' _ _ _ st (E.trans (hPairFamily _ _ n1) hFirstSizeBound) (E.trans hQSpec hSecondSizeBound) hSecondBound
    (canRoute_top w') hSlotMem hQSecondBound
  obtain ⟨mono, mem, -, ad⟩ := recoversCoordinates_of_inputs p e.toLoc rfl (by omega) r
  obtain ⟨u, π, hu, hπ, pd, periodVariable, -⟩ := ad (2 * j) j le_rfl
  obtain ⟨_, _, _, _, β, -, a2, -, -, -, -, a7⟩ := ar
  have hProdMem3 := (level_three_bound_of_box_bound E hOrderAux (a2 β (by simp)).1 (by rw [(a2 β (by simp)).2, map_one]; exact one_mem _)).mul (isDefinedAtLevel_const (N := N) (γ := γ)
    (mul_mem (inv_mem_and_lie e.hH.1 w'.1).1 w.1) (by rw [← Matrix.mul_smul, ← q, nonsing_inv_mul_cancel_left _ _ (hEq10 w'.1)]; rfl))
  rw [← a7, zero_add] at hProdMem3
  have := exists_singleStepContraction_with_bounded_entries (fdDatum := fdDatum) (rcDatum := rcDatum) (main_of_components5 := main_of_components5) (exists_poincare_approximants := exists_poincare_approximants) (n := c * p ^ (N + 1)) E hOrderAux hLocal42 (fd p e rfl (by omega))
    (rc p e rfl (by omega)) (reflection_self p e rfl (by omega)) (selectByKeyOrder p e rfl (by omega)) nb (model_bound_of_growth_and_coordinates D _ selectionMatrix e.hundred_le_lam).1 ψ ⟨_, _, _, _, _, _, liftedPairData_top hGammaSpec3⟩
    (hStructure12 p e rfl (by omega) r ψ N 𝔟 _ _ _ e1 e2 hBSpec st') hFirstBound hQFirstBound Δ Δ' hFirstSizeBound.1 hSecondSizeBound.1 hPrSpec ((isDefinedAtLevel_one_of_route E hOrderAux (mem_G_of_doubleCoset x) pr.wn.1 w).frobTwist r.scale2.1 hProdMem3)
    hXiSpec f1 f2 hFirstIndexBound hSecondIndexBound hFirstCostBound hSecondCostBound t t' hChartExp (by
      have := hDenSpec d1 d2
      have : c1 * p ^ N < c * p ^ N := Nat.mul_lt_mul_of_pos_right (by omega) (pow_pos (fact_prime (p := p)).pos N)
      have := Nat.mul_le_mul_left (c * p ^ N) (fact_prime (p := p)).two_le
      rw [pow_succ, ← mul_assoc]; omega) mono mem hu hπ pd periodVariable
  rwa [Nat.cast_mul, Nat.cast_pow] at this

end PureShimura2.LatticeModel.Y
