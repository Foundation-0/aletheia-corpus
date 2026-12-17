/- Reading edition
Combines uniform height bounds, orbit counting, projection estimates and torsion
generation inputs to derive the chart analyticity implication for a given scheme.
-/

import P.PureShimura.P.PadicIntegralGLConjugation

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura2.EffectiveLieBound.IsCheapDecodable
open Matrix PureShimura2.L PureShimura2.E.TorsionApproximation Finset
open Transfer4 (queryKey Lower2 logT)
open E (toPadicSquareMatrix)
open GeometricPointStabilizers (EntriesBounded2 hHeightAux4 indexMap2 toFamily2)
open PadicLevelBounds (pairConsistencyIndicator FiniteGrowthAlgebra padicGL shiftedCoordEval std_properties)
open PadicLevelBounds.Ab (FinitenessEstimates)
open A (hNBoundReal norm_mulVec_le_of_norm_le_one norm_add_le_of_le4 norm_sub_le_of_le_of_le unitBallSubring integralAuto_iff)
open PrimePowerGaloisDescent (norm_intMatrix_le_one norm_le_of_prime_pow_dvd norm_and_inv_le_one mul_inv_and_inv_mul_of_isUnit)

theorem relfinrank_bounds_of_orbit_card (ta : FixesCombinedOffsets) (hOrbitBound3 : heightsStatementFromUniform) (hbMem : UnipotentConjugationSeparation) (hIgnore : LocalAlignmentMatrices) (hNormSmul : PrimeToPTorsionGeneration) (st : BoundedDiagonalTorsion) (S : Scheme2) : ChartAnalyticityImplication S := fun hBase ty D => by
  classical
  obtain ⟨c₁, ta⟩ := PrimePowerGaloisDescent.tor ta D
  obtain ⟨c₂, hOrbitBound3⟩ := hOrbitBound3 D
  obtain ⟨c₀, hc⟩ : ∃ c₀, c₀ = (2 * D.n + 3).factorial * (killingMatrix2 D.L ℤ).det.natAbs := ⟨_, rfl⟩
  refine ⟨c₁ + (c₁ + 2) * c₂ + 1 + c₀ + 2 * D.n, fun k y R U t B _ G p v σ E x w 𝔱 δ₀ hDelta0 h => ?_⟩
  obtain ⟨-, N₀, z, f, d₁, n0, ta⟩ := ta h
  have nm := (PrimePowerGaloisDescent.sup_eq_and_ad_mem st G h).2 _ ((ta.ker _).1.2 (ad_mulVec_self _))
  obtain ⟨witness, r₀, γ, c, e', δ, mk, hModel, hRest⟩ := h
  rw [hDelta0] at mk
  obtain ⟨d₂, d2, d3, hOrbitBound3⟩ := hOrbitBound3 𝔱 x _ z f d₁ hModel.tor.1 ta
  obtain ⟨N₁, n1, hN1Spec⟩ := G.map9.2
  obtain ⟨tg, ce, -⟩ := st D U y G.map9.1.1
  have hMemImage : ∀ M, logT p M → std_properties (w M) ∈ FinitenessEstimates D := fun M q => ((canonical_heights_holds3 D 3).2 _ (((canonical_heights_holds3 D 3).1 _).1 (hModel.action_entry_compatible M q).1).1).2.2
  have h1 : ∀ M, logT p M → ∀ a ∈ toFamily2 D U, queryKey (w M).1 *ᵥ a ∈ toFamily2 D U := fun M q => by
    rw [← ((hNormSmul D).choose_spec y U t B G (ty D U y G.map9.1).1).2.2.1]
    refine (Submodule.span_le (p := (D.shiftDerivation _).comap (queryKey (w M).1).mulVecLin)).2 ?_
    rintro _ ⟨a, i, b, j, rfl⟩
    exact Submodule.subset_span ⟨_, (hRest.2.2.1 M q).2 a i, _, (hRest.2.2.1 M q).2 b j, harm.monoElt (hMemImage M q).1 a b⟩
  obtain ⟨𝒢, hG⟩ : ∃ 𝒢 : Submonoid (FiniteGrowthAlgebra D.n), ∀ g, g ∈ 𝒢 ↔ g ∈ FinitenessEstimates D ∧ g.1 *ᵥ matrixCentralizer t = matrixCentralizer t :=
    ⟨⟨⟨{g | g ∈ FinitenessEstimates D ∧ g.1 *ᵥ matrixCentralizer t = matrixCentralizer t}, fun a b => ⟨mul_mem a.1 b.1, by rw [Units.val_mul, ← mulVec_mulVec, b.2, a.2]⟩⟩,
      one_mem _, one_mulVec _⟩, fun _ => Iff.rfl⟩
  obtain ⟨𝔅, hB⟩ : ∃ 𝔅 : Set pairConsistencyIndicator, ∀ l, l ∈ 𝔅 ↔ ¬ l.1 ∣ d₁ * d₂ * N₁ * c₀ * p ∧ ∃ W, HasBoundedProjectiveCoords p w W ∧
    ¬ UniformPowerComparison (2 * D.n) (hsCompat l (toFamily2 D U)) ((hsCompat l 𝔱).map W.mulVecLin) (R.ϱ l σ) := ⟨_, fun _ => Iff.rfl⟩
  have hPrimeLarge : ∀ l ∈ 𝔅, 2 * D.n + 3 < l.1 ∧ l.1 ≠ p := fun l m => ⟨not_le.1 fun a => ((hB l).1 m).1
    (((hc ▸ (l.2.dvd_factorial.2 a).mul_right _ : l.1 ∣ c₀).mul_left _).mul_right _), fun a => ((hB l).1 m).1 (a ▸ dvd_mul_left _ _)⟩
  have key : ∀ l ∈ 𝔅, ∀ M : ℕ, 0 < M → M.Coprime l → ∃ u : padicGL D.n l, (IsBoundedConjugator u ∧ ∀ M : ℕ, 0 < M → M.Coprime l → ∃ α ∈ 𝒢, u⁻¹ * shiftedCoordEval l α ∈ rangeSubfield2 D.n l ∧
        ∀ l' : pairConsistencyIndicator, l' ≠ l → shiftedCoordEval l' α ∈ rangeSubfield2 D.n l' ∧ ‖(shiftedCoordEval l' α).1 - 1‖ ≤ ‖(M : ℚ_[l'])‖) ∧
      (∃ s ∈ FinitenessEstimates D, ∃ (q : ℕ) (A : _), (∀ b ∈ 𝔱, s.1 *ᵥ b = b) ∧ q.Coprime (l * M) ∧ Lower2 q s.1 ∧ (q : ℚ) • (s.1 - 1) = (M : ℚ) • queryKey A ∧
        ¬ ‖(u⁻¹ * shiftedCoordEval l s * u).1‖ ≤ 1) ∧ ∀ N, logT p N → l.1 ^ (2 * D.n) ∣ N →
      ‖u⁻¹.1 * ((shiftedCoordEval l (std_properties (w N)))⁻¹.1 * toPadicSquareMatrix (queryKey (γ N)) * (shiftedCoordEval l (std_properties (w N))).1) * u.1‖ ≤ 1 := fun l m M M0 countable_mvPolynomial2 => by
    obtain ⟨nd, W, hNd, hWSpec⟩ := (hB l).1 m
    obtain ⟨W', hWAuxSpec, hDistGeo, -, -, ternaryWeights⟩ := hIgnore D _ _ y R σ p v r₀ γ c E e' x w 𝔱 δ₀ δ witness mk hModel l (hPrimeLarge l m).2
    obtain rfl := projectiveCoords_unique hNd hWAuxSpec v.hp.1 witness (hPrimeLarge l m).2
    have hCompat := PrimePowerGaloisDescent.mem_of_projective_coords hNd v.hp.1 witness (hPrimeLarge l m).2 _ fun M q => PrimePowerGaloisDescent.cast_mem_stabilizer (h1 M q)
    simp only [hc, l.2.dvd_mul, not_or] at nd
    obtain ⟨s, q, A, s1, s2, mulVec_eq_zero_of_det_ne_zero, exists_lower_bound_of_four_places, hFrame7, hBoundSpec6⟩ := hOrbitBound3 l M nd.1.1.1.2 M0 countable_mvPolynomial2
    obtain ⟨s, rfl⟩ := (isUnit_iff_isUnit_det s).2 exists_lower_bound_of_four_places.2.1.isUnit
    have hCoprime := levelStepCount.1 (gl_conj_mem_variation exists_lower_bound_of_four_places (l.2.coprime_iff_not_dvd.1 (mulVec_eq_zero_of_det_ne_zero.of_dvd_right (dvd_mul_right _ _)).symm))
    obtain ⟨π, pj⟩ := PrimePowerGaloisDescent.blockProjectionMatrix (l := l) tg.1.2.1 hN1Spec nd.1.1.2
    obtain ⟨r1, r2⟩ := R.lim σ γ mk l
    obtain ⟨Z, hTraceBounds, topGram, hThreeTermRatio⟩ := hbMem _ D.L l ⟨_, D.mem⟩ (by have := (hPrimeLarge l m).1; omega) (by
        rw [← killingMatrix_mapMatrix (Int.castRingHom ℚ_[l]), ← RingHom.map_det, eq_intCast]
        exact (Padic.norm_int_le_one _).antisymm (not_lt.1 fun a => nd.1.2.2 (Int.natCast_dvd.1 (Padic.norm_intCast_lt_one_iff.1 a))))
      _ π _ (W⁻¹ * R.ϱ l σ * W) (shiftedCoordEval l s).1 (PrimePowerGaloisDescent.truncWittVars_of_not_dvd ta nd.1.1.1.1) pj (PrimePowerGaloisDescent.cast_mem_normalizer_padicSpan nm) (PrimePowerGaloisDescent.heightAux_mul (PrimePowerGaloisDescent.heightAux_mul (PrimePowerGaloisDescent.heightAux_inv hDistGeo) r1) hDistGeo)
      (integralAuto_iff.2 ⟨isAut_map_ringHom (Rat.castHom ℚ_[l]) s1.1, hCoprime.1, _, (shiftedCoordEval l s).mul_inv, hCoprime.2⟩)
      (PrimePowerGaloisDescent.mulBound (l := l) ta ▸ PrimePowerGaloisDescent.padicSpan_le (S := LinearMap.eqLocus (mulVecLin _) .id ⊓ LinearMap.eqLocus (mulVecLin _) .id) fun b a =>
        ⟨show (W⁻¹ * R.ϱ l σ * W) *ᵥ indexMap2 b = indexMap2 b by rw [← mulVec_mulVec, ← mulVec_mulVec, ternaryWeights b a, mulVec_mulVec, (mul_inv_and_inv_mul_of_isUnit hDistGeo.1.1).2, one_mulVec],
          (PrimePowerGaloisDescent.ratMatrix_mulVec_cast2 _ b).trans (congrArg indexMap2 (s2 b a))⟩) (PrimePowerGaloisDescent.mulBound (l := l) ta ▸ hBoundSpec6) fun a => hWSpec fun b q => by
        obtain ⟨⟨b, q'⟩, e⟩ := LinearMap.injective_iff_surjective.1 (show Function.Injective (W.mulVecLin.restrict hCompat) from fun _ _ e =>
          Subtype.ext (mulVec_injective_iff_isUnit.2 hDistGeo.1.1 (congrArg Subtype.val e))) ⟨b, q⟩
        obtain rfl : W *ᵥ b = _ := congrArg Subtype.val e
        obtain ⟨b₀, hb0Spec, hTagCapacity⟩ := a b q'
        refine ⟨W *ᵥ b₀, ⟨hCompat _ hb0Spec.1, _, PrimePowerGaloisDescent.mulBound (l := l) ta ▸ hb0Spec.2, rfl⟩, ?_⟩
        rw [← mulVec_sub]
        refine (norm_mulVec_le_of_norm_le_one (norm_and_inv_le_one hDistGeo).1 _).trans (hTagCapacity.trans (mul_le_mul_of_nonneg_left (le_trans (le_of_eq ?_) (norm_mulVec_le_of_norm_le_one (norm_and_inv_le_one hDistGeo).2 _)) (by positivity)))
        rw [mulVec_sub, mulVec_mulVec, mulVec_mulVec, mulVec_mulVec, (mul_inv_and_inv_mul_of_isUnit hDistGeo.1.1).2, one_mulVec]
    obtain ⟨u, hu⟩ := topGram.isUnit_exp
    simp only [← hu, ← coe_units_inv, hNBoundReal zero_le_one, hNBoundReal (pow_nonneg l.1.cast_nonneg D.n)] at hThreeTermRatio
    refine ⟨u, ⟨⟨hThreeTermRatio.1, hThreeTermRatio.2.1⟩, fun M M0 countable_mvPolynomial2 => ?_⟩, ⟨s, s1, q, A, s2, mulVec_eq_zero_of_det_ne_zero, exists_lower_bound_of_four_places, hFrame7, hThreeTermRatio.2.2.2⟩, fun N lv coordWeight => ?_⟩
    · have hPowPos : (0 : ℝ) < l.1 ^ D.n := pow_pos (Nat.cast_pos.2 l.2.pos) _
      obtain ⟨α, ⟨a1, ⟨j, a2⟩, i, A', a3⟩, hAlpha, -, hFinal⟩ := hBase D _ y l M Z tg M0 countable_mvPolynomial2 hTraceBounds topGram _ (inv_pos.2 hPowPos)
      obtain ⟨α, rfl⟩ := (isUnit_iff_isUnit_det α).2 a2.2.1.isUnit
      have nd : ∀ l' : pairConsistencyIndicator, l' ≠ l → ∀ j, ¬ l'.1 ∣ l.1 ^ j := fun l' a j b =>
        a (Subtype.ext ((Nat.prime_dvd_prime_iff_eq l'.2 l.2).1 (l'.2.dvd_of_dvd_pow b)))
      refine ⟨α, (hG α).2 ⟨a1, hAlpha _ (ce ▸ G.fix_advice.1.1)⟩, mem_of_norm_sub_one_lt_one ?_, fun l' a => ⟨gl_conj_mem_variation a2 (nd l' a j), hPolar (by rwa [Nat.cast_pow]) (nd l' a i)⟩⟩
      rw [Units.val_mul, ← u.inv_mul, ← mul_sub, hu]
      exact (norm_mul_le_of_le hThreeTermRatio.2.1 le_rfl).trans_lt ((lt_inv_mul_iff₀ hPowPos).1 (by rw [mul_one]; exact (norm_lt_iff_entries (inv_pos.2 hPowPos)).2 hFinal))
    · obtain ⟨ω, o⟩ : ∃ ω, ω = shiftedCoordEval l (std_properties (w N)) := ⟨_, rfl⟩
      have weight_one : ‖ω.1‖ ≤ 1 ∧ ‖ω⁻¹.1‖ ≤ 1 ∧ ‖W - ω.1‖ ≤ ‖(N : ℚ_[l])‖ := o ▸ ⟨norm_intMatrix_le_one _, norm_intMatrix_le_one _, (hNBoundReal (norm_nonneg _)).1 (hNd N lv)⟩
      rw [← o, show ω⁻¹.1 * toPadicSquareMatrix (queryKey (γ N)) * ω.1 = W⁻¹ * R.ϱ l σ * W + ω⁻¹.1 * ((W - ω.1) * W⁻¹ * R.ϱ l σ * W - (R.ϱ l σ * (W - ω.1) +
        (R.ϱ l σ - toPadicSquareMatrix (queryKey (γ N))) * ω.1)) by
          simp only [sub_mul, mul_sub, mul_add, (mul_inv_and_inv_mul_of_isUnit hDistGeo.1.1).1, ← mul_assoc, Units.inv_mul, one_mul]; abel, mul_add, add_mul]
      exact norm_add_le_of_le4 hThreeTermRatio.2.2.1 (norm_conj_le_of_scaled ⟨hThreeTermRatio.1, hThreeTermRatio.2.1⟩ (((norm_mul_le_of_norm_le_one weight_one.2.1 _).trans (norm_sub_le_of_le_of_le ((hProd5 (norm_and_inv_le_one hDistGeo).1 _).trans ((hProd5 (norm_and_inv_le_one r1).1 _).trans
        ((hProd5 (norm_and_inv_le_one hDistGeo).2 _).trans weight_one.2.2))) (norm_add_le_of_le4 ((norm_mul_le_of_norm_le_one (norm_and_inv_le_one r1).1 _).trans weight_one.2.2) ((hProd5 weight_one.1 _).trans
          ((hNBoundReal (norm_nonneg _)).1 (r2 N lv.1)))))).trans ((norm_le_of_prime_pow_dvd coordWeight).trans_eq (mul_one _).symm)))
  have hPowCardLe : ∀ T : Finset pairConsistencyIndicator, ↑T ⊆ 𝔅 → 2 ^ T.card ≤ E := fun T hT => by
    choose! u u1 hLeMul3 hMemCover2 using fun l (m : l ∈ T) => key l (hT m) (3 * ∏ a ∈ T.erase l, a.1 ^ (2 * D.n + 1))
      (Nat.mul_pos three_pos (prod_pos fun a _ => pow_pos a.2.pos _)) (((Nat.coprime_primes Nat.prime_three l.2).2 (by
        have := (hPrimeLarge l (hT m)).1; omega)).mul_left (wittAdditionPullback (notMem_erase l T) _))
    clear key
    obtain ⟨N, hN⟩ : ∃ N, N = 3 * ∏ a ∈ T, a.1 ^ D.n := ⟨_, rfl⟩
    have lv : logT p N := hN ▸ PrimePowerGaloisDescent.logT_three_mul v.hp.1 witness (v.hp.1.coprime_iff_not_dvd.1 (wittAdditionPullback (l := ⟨p, v.hp.1⟩) (fun a => (hPrimeLarge _ (hT a)).2 rfl) _).symm)
    have hNSqValid : logT p (N ^ 2) := ⟨pow_pos lv.1 _, lv.2.1.pow two_ne_zero, lv.2.2.pow_left _⟩
    have hPowDvd : ∀ l ∈ T, l.1 ^ D.n ∣ N := fun l m => hN ▸ (dvd_prod_of_mem (fun a : pairConsistencyIndicator => a.1 ^ D.n) m).mul_left _
    obtain ⟨g, g1, g2⟩ := exists_pow_eval_lower_bound 𝒢 u T u1
    obtain ⟨𝒮, hS⟩ : ∃ 𝒮 : Submonoid (FiniteGrowthAlgebra D.n), ∀ s, s ∈ 𝒮 ↔ s ∈ FinitenessEstimates D ∧ (∀ b ∈ 𝔱, s.1 *ᵥ b = b) ∧ ∃ d : ℕ, d.Coprime N ∧ Lower2 d s.1 :=
      ⟨⟨⟨{s | s ∈ FinitenessEstimates D ∧ (∀ b ∈ 𝔱, s.1 *ᵥ b = b) ∧ ∃ d : ℕ, d.Coprime N ∧ Lower2 d s.1}, fun ⟨a, b, _, c, d⟩ ⟨a', b', _, c', d'⟩ =>
        ⟨mul_mem a a', fun x m => by rw [Units.val_mul, ← mulVec_mulVec, b' x m, b x m], _, c.mul_left c', lower_mul2 d d'⟩⟩,
        one_mem _, fun _ _ => one_mulVec _, 1, N.coprime_one_left, one_pos, by simp, 1, 1, by simp [queryKey], by simp [queryKey]⟩, fun _ => Iff.rfl⟩
    have hProd := exists_element_with_prescribed_unboundedness 𝒮 u T fun l m => by
      obtain ⟨s, s1, q, A, s2, mulVec_eq_zero_of_det_ne_zero, exists_lower_bound_of_four_places, hFrame7, hBoundSpec6⟩ := hLeMul3 l m
      have coordWeight : ∀ a ∈ T, a ≠ l → a.1 ^ (2 * D.n + 1) ∣ _ := fun a b c =>
        (dvd_prod_of_mem (fun a : pairConsistencyIndicator => a.1 ^ (2 * D.n + 1)) (mem_erase.2 ⟨c, b⟩)).mul_left 3
      have hCoprimeT : ∀ a ∈ T, q.Coprime a := fun a b => mulVec_eq_zero_of_det_ne_zero.of_dvd_right ((eq_or_ne a l).elim (fun e => e ▸ dvd_mul_right _ _) fun c =>
        ((dvd_pow_self _ (by omega)).trans (coordWeight a b c)).mul_left _)
      exact ⟨s, (hS s).2 ⟨s1, s2, q, hN ▸ (mulVec_eq_zero_of_det_ne_zero.of_dvd_right ((dvd_mul_right _ _).mul_left _)).mul_right
        (Nat.Coprime.prod_right fun a b => (hCoprimeT a b).pow_right _), exists_lower_bound_of_four_places⟩, hBoundSpec6, fun a b c =>
          conj_mem_variation (u1 a b).1 (coordWeight a b c) (hPolar hFrame7 (a.2.coprime_iff_not_dvd.1 (hCoprimeT a b).symm))⟩
    clear hLeMul3 hB hIgnore hOrbitBound3 ta hNormSmul st hbMem
    obtain ⟨ω, o⟩ : ∃ ω, ω = std_properties (w (N ^ 2)) := ⟨_, rfl⟩
    have weight_one : ∀ l : pairConsistencyIndicator, shiftedCoordEval l ω ∈ rangeSubfield2 D.n l := fun l => o ▸ levelStepCount.2 ⟨norm_intMatrix_le_one _, norm_intMatrix_le_one _⟩
    have hMem := (hG _).1 (mul_mem ((hG ω).2 (o ▸ ⟨hMemImage _ hNSqValid, (funext fun i => ((Int.castRingHom ℚ).map_mulVec _ t i).symm).trans
      (congrArg matrixCentralizer (hRest.2.2.1 _ hNSqValid).1)⟩)) g1)
    have hNormBound : ∀ l : pairConsistencyIndicator, ‖(N : ℚ_[l])‖ * ‖(shiftedCoordEval l (ω * g)).1‖ ≤ 1 ∧ ‖(N : ℚ_[l])‖ * ‖(shiftedCoordEval l (ω * g))⁻¹.1‖ ≤ 1 := fun l => by
      rw [map_mul]
      by_cases m : l ∈ T
      · have k : ∀ r : ℝ, 0 ≤ r → r ≤ l.1 ^ D.n → ‖(N : ℚ_[l])‖ * r ≤ 1 := fun r a b => (mul_le_mul (norm_le_of_prime_pow_dvd (hPowDvd l m)) b a (by positivity)).trans_eq (by
          rw [Padic.norm_p, ← mul_pow, inv_mul_cancel₀ (Nat.cast_ne_zero.2 l.2.ne_zero), one_pow])
        exact ⟨k _ (norm_nonneg _) (ackermann_bound_add_one_le_of_lt (inv_mem (weight_one l)) (norm_left_le_of_mul (inv_mem ((g2 l).1 m)) (by simpa using (u1 l m).1.1))),
          k _ (norm_nonneg _) (norm_left_le_of_mul (weight_one l) (ackermann_bound_add_one_le_of_lt ((g2 l).1 m) (by simpa only [_root_.mul_inv_rev, inv_mul_cancel_right, mul_inv_cancel_right] using (u1 l m).1.2)))⟩
      · exact (levelStepCount.1 (mul_mem (weight_one l) ((g2 l).2 m))).imp (mul_le_one₀ (PadicLevelBounds.AdelicCongruence.norm_natCast_le_one7 N) (norm_nonneg _)) (mul_le_one₀ (PadicLevelBounds.AdelicCongruence.norm_natCast_le_one7 N) (norm_nonneg _))
    obtain ⟨A₁, e1⟩ := exists_int_of_padic_norm_le fun l => (norm_pair_quad_smul N (ω * g).1).trans_le (hNormBound l).1
    obtain ⟨A₂, e2⟩ := exists_int_of_padic_norm_le fun l => (norm_pair_quad_smul N (ω * g)⁻¹.1).trans_le (hNormBound l).2
    obtain ⟨A₃, hA3Spec⟩ := exists_int_of_padic_norm_le (X := (ω * g)⁻¹.1 * queryKey (γ (N ^ 2)) * (ω * g).1) fun l => by
      rw [pair_quad_conj, map_mul]
      by_cases m : l ∈ T
      · have := (hProd5 (levelStepCount.1 ((g2 l).1 m)).1 _).trans ((norm_mul_le_of_norm_le_one (levelStepCount.1 ((g2 l).1 m)).2 _).trans (hMemCover2 l m _ hNSqValid (pow_mul' l.1 _ _ ▸ pow_dvd_pow_of_dvd (hPowDvd l m) 2)))
        simpa only [← o, _root_.mul_inv_rev, inv_inv, Units.val_mul, mul_assoc, Units.mul_inv_cancel_left] using this
      · have := levelStepCount.1 (mul_mem (weight_one l) ((g2 l).2 m))
        exact (hProd5 this.1 _).trans ((norm_mul_le_of_norm_le_one this.2 _).trans (norm_intMatrix_le_one _))
    have := hRest.2.2.2 N _ lv hMem.1 hMem.2 ⟨lv.1, (ω * g).det_ne_zero, A₁, A₂, e1, coe_units_inv (ω * g) ▸ e2⟩
      ⟨A₃, by rw [hA3Spec, ← mul_assoc, Units.mul_inv_cancel_left]⟩
    rw [← card_powerset, ← Nat.cast_le (α := ℕ∞), ← Set.encard_coe_eq_coe_finsetCard]
    refine le_trans (Set.encard_le_encard fun J m => ?_) ((Set.encard_image_le
      (fun Λ : Set (SquareMatrix D.n ℚ) => T.filter fun l => ¬ ∀ B ∈ Λ, ‖(u l)⁻¹.1 * toPadicSquareMatrix B‖ ≤ 1) _).trans this)
    obtain ⟨s, s1, s2⟩ := hProd J (mem_powerset.1 m)
    obtain ⟨mulVec_eq_zero_of_det_ne_zero, exists_lower_bound_of_four_places, d, hFrame7, hBoundSpec6⟩ := (hS s).1 s1
    have hProdEq : s.1 * queryKey (w (N ^ 2))⁻¹.1 * (ω * g).1 = (s * g).1 := congrArg Units.val (show s * (std_properties (w (N ^ 2)))⁻¹ * (ω * g) = s * g by
      rw [← o, mul_assoc, inv_mul_cancel_left])
    have hConjEq : ∀ l, (u l)⁻¹.1 * toPadicSquareMatrix (s * g).1 = ((u l)⁻¹ * shiftedCoordEval l s * u l * ((u l)⁻¹ * shiftedCoordEval l g)).1 := fun l =>
      congrArg Units.val (show (u l)⁻¹ * shiftedCoordEval l (s * g) = _ by simp [mul_assoc])
    refine ⟨_, ⟨s.1, d, mulVec_eq_zero_of_det_ne_zero, exists_lower_bound_of_four_places, hFrame7, hBoundSpec6, rfl⟩, Finset.ext fun l => mem_filter.trans ⟨fun a => by_contra fun b => a.2 ?_, fun a =>
      ⟨mem_powerset.1 m a, fun b => (s2 l (mem_powerset.1 m a)).2 a (norm_left_le_of_mul ((g2 l).1 (mem_powerset.1 m a)) (hConjEq l ▸ b _
        ⟨1, 1, N.coprime_one_left, by rw [hProdEq]; simp [queryKey]⟩))⟩⟩⟩
    rintro X ⟨d', A, c, e⟩
    obtain n0 | n0 := D.n.eq_zero_or_pos
    · exact (matrix_norm_le_iff zero_le_one).2 fun i => (n0 ▸ i).elim0
    have := (hProd5 (norm_intMatrix_le_one A) _).trans (levelStepCount.1 (mul_mem ((s2 l a.1).1 b) ((g2 l).1 a.1))).1
    rwa [← hConjEq, mul_assoc, show toPadicSquareMatrix _ * toPadicSquareMatrix _ = _ from (map_mul (ratMatrixCastHom ℚ_[l]) _ _).symm, ← hProdEq, ← e, Nat.cast_smul_eq_nsmul, map_nsmul, mul_smul_comm,
      ← Nat.cast_smul_eq_nsmul ℚ_[l], norm_smul, PrimePowerGaloisDescent.norm_natCast_eq_one_of_not_dvd4 (l.2.coprime_iff_not_dvd.1
        (c.of_dvd_right ((dvd_pow_self _ n0.ne').trans (hPowDvd l a.1))).symm), one_mul] at this
  have fin : 𝔅.Finite := by_contra fun i => let ⟨T, a, b⟩ := Set.Infinite.exists_subset_card_eq i E
    (hPowCardLe T a).not_gt (b ▸ Nat.lt_two_pow_self)
  obtain ⟨Y, hY⟩ : ∃ Y, Y = B + E + 2 := ⟨_, rfl⟩
  have hN0Le : N₀ ≤ Y ^ c₁ := n0.trans (Nat.pow_le_pow_left (by omega) _)
  have y2 : N₀ + 2 ≤ Y ^ (c₁ + 2) := by
    have := Nat.mul_le_mul_left (Y ^ c₁) (Nat.pow_le_pow_left (show 2 ≤ Y by omega) 2)
    have := Nat.pow_pos (n := c₁) (show 0 < Y by omega)
    rw [pow_add]; omega
  refine ⟨d₁ * d₂ * N₁ * c₀, fin.toFinset.image (·.1), Nat.mul_pos (Nat.mul_pos (Nat.mul_pos ta.evalRight.1 d2) hN1Spec.1) (hc ▸ Nat.mul_pos
    (Nat.factorial_pos _) (Int.natAbs_pos.2 fun z => killing_det_ne_zero (R := ℚ) D.mem ((Int.cast_det (killingMatrix2 D.L ℤ)).symm.trans (by rw [z, Int.cast_zero])))), ?_,
    (Nat.pow_le_pow_right two_pos card_image_le).trans (hPowCardLe _ fin.coe_toFinset.le), fun l _ W a b c x m => ?_⟩
  · rw [← hY, pow_add, pow_add, pow_add, pow_add, pow_mul, pow_one]
    exact (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (ta.evalRight.2.1.trans hN0Le) (d3.trans (Nat.pow_le_pow_left y2 _))) (by omega))
      (Nat.lt_pow_self (by omega)).le).trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega)))
  · obtain ⟨x₀, p, q⟩ := not_not.1 (fun k => b (mem_image.2 ⟨⟨l, Fact.out⟩, fin.mem_toFinset.2 ((hB _).2 ⟨a, W, c, k⟩), rfl⟩)) x m
    exact ⟨x₀, p, q.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (Nat.one_le_cast.2 (Fact.out : l.Prime).pos) (by omega)) (norm_nonneg _))⟩
end PureShimura2.EffectiveLieBound.IsCheapDecodable
