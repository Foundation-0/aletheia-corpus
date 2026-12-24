/- Reading edition
Establishes explicit-exponent prime stabilizer factorizations over a bounded Galois
splitting field and derives the effective special-point stabilizer contraction statement.
-/

import P.PureShimura.G.GaloisProductEigenBounds

set_option autoImplicit false
noncomputable section
namespace PureShimura2.heightSubmodule.SpecialPointStabilizer
open Matrix Complex Polynomial PureShimura2.L PureShimura2.H PureShimura2.H.SpecialPointTorsion
open PureShimura2.N.PowerSeriesHeightBounds (isBoundedDatum isIntegral_natCast4)
open PureShimuraBounds2 (A ScaleAtLeast65536)
open PureShimuraBounds2.Setup6 (up hundred_le_lam constantLift ack_iterate_mono_index)
variable {D : Datum2} {y : Vec2 D.n ℝ}

set_option maxHeartbeats 800000 in
theorem effective_stabilizer_factorization (idealUnit : Siegel2.F.domainAutomorphismProperties) (kf : PureShimuraBounds2.heightSubmodule.boundedFieldGaloisStatement) (paired_common_condition_proof : PureShimuraBounds2.heightSubmodule.BoundedExistenceStatement) {R N₀ : ℕ} (sd : PureShimuraBounds2.isBoundedDatum D R) (hCommY2 : PureShimuraBounds2.ThetaCoordinateBounds.fiberTranslationCentralizer D R y) (hPos13 : 0 < N₀)
    (hNNeZero2 : N₀ ≤ R) {K : ComplexSubfield} [FiniteDimensional ℚ K] [IsGalois ℚ K] (rk : Module.finrank ℚ K ≤ A 9 R) (hIMem5 : I ∈ K)
    (hcAux7 : ∀ i, permutationTags y i ∈ K) (θ : K) (t0 : PureShimuraBounds2.flagWeightsSatisfy (A 1 R) θ) (t1 : IsIntegral ℤ θ)
    (t2 : Function.Injective fun τ : K ≃ₐ[ℚ] K => (τ θ : ℂ)) : ∃ c ≤ A 60 R, ∀ Z N : ℕ, 2 ≤ Z →
    0 < N → N ≤ 2 ^ Z → ∃ (l q : ℕ) (O : ValuationSubring ℂ), l.Prime ∧ Z < l ∧ ¬ l ∣ N ∧ l ∣ q ∧ 0 < q ∧ q ≤ Z ^ c ∧
      O.valuation (l : ℂ) < 1 ∧ O.valuation (N₀ : ℂ) = 1 ∧ ∀ σ : ℂ ≃+* ℂ, ∃ g, DomainSizeBound D q g ∧ modularAction D g y = y ∧
        (∀ i j, isBoundedDatum K q (ratMatrixToComplex g i j)) ∧ (∀ v, (∀ σ : ℂ ≃+* ℂ, IsSignEigenvector D y (σ ∘ v)) → ∃ l, isBoundedDatum K q l ∧ ratMatrixToComplex g *ᵥ v = l • v) ∧
        Commute (ratMatrixToComplex g) (D.complexAdjoint y) ∧
        Module.End.IsSemisimple (toLinAlgEquiv' (ratMatrixToComplex g)) ∧ ∃ π, ∃ H ∈ matrixSubring _ O.toSubring, ∃ H' ∈ matrixSubring _ O.toSubring, π ≠ 0 ∧
          O.valuation (σ π) < 1 ∧ H * H' = 1 ∧ ratMatrixToComplex g = H * (segmentProfile D y π).map σ ∧ ratMatrixToComplex g⁻¹ = (segmentProfile D y π⁻¹).map σ * H' ∧
          (D.bracket2 y).map σ ∈ matrixSubring _ O.toSubring ∧ (D.pm y).map σ ∈ matrixSubring _ O.toSubring := by
  have c := hCommY2.1
  have exists_model_with_given_periods := sd.1
  have nR : D.n ≤ R := sd.2.1.1
  obtain ⟨s, sl, k1_2, k2, hSProp⟩ := exists_galois_product_fixing idealUnit c K hIMem5 hcAux7
  replace sl := sl.trans rk
  have hK := exists_restrict_galois K
  have hMinpolyEq := minpoly.isIntegrallyClosed_eq_field_fractions' ℚ t1
  have hConjIntegral : ∀ τ : K ≃ₐ[ℚ] K, IsIntegral ℤ (τ θ : ℂ) ∧ aeval (τ θ : ℂ) (minpoly ℤ θ) = 0 := fun τ =>
    ⟨t1.map ((K.val.comp (τ : K →ₐ[ℚ] K)).restrictScalars ℤ), (aeval_algHom_apply
      ((K.val.comp (τ : K →ₐ[ℚ] K)).restrictScalars ℤ) θ _).trans (by rw [minpoly.aeval, map_zero])⟩
  have r1 : ∀ (O : ValuationSubring ℂ) (a : ℤ), O.valuation ((minpoly ℤ θ).eval a : ℤ) < 1 →
      ∃ τ : K ≃ₐ[ℚ] K, O.valuation (a - τ θ) < 1 := fun O a h => by
    by_contra! k
    have e := congrArg (fun z : K => O.valuation z) ((Normal.splits inferInstance θ).eval_eq_prod_roots_of_monic
      ((minpoly.monic (t1.tower_top (A := ℚ))).map (algebraMap ℚ K)) a)
    refine h.not_ge (le_of_le_of_eq ?_ (e.symm.trans (congrArg O.valuation ?_)))
    · refine Multiset.prod_induction (fun z : K => 1 ≤ O.valuation z) _ (fun a b p q => (one_le_mul p q).trans_eq
        (map_mul _ _ _).symm) (map_one _).ge (Multiset.forall_mem_map_iff.2 fun r m => ?_)
      obtain ⟨τ, rfl⟩ := minpoly.exists_algEquiv_of_root' (Algebra.IsAlgebraic.isAlgebraic θ)
        ((eval_map_algebraMap _ r).symm.trans (isRoot_of_mem_roots m))
      exact k τ
    · rw [hMinpolyEq, Polynomial.map_map, eval_intCast_map, eq_intCast]
      rfl
  obtain ⟨fd, hRootsBound⟩ : (minpoly ℤ θ).natDegree ≤ A 1 R ∧ ∀ z : ℂ, aeval z (minpoly ℤ θ) = 0 → PureShimuraBounds2.flagWeightsSatisfy (A 1 R) z := by
    obtain ⟨P, P0, hPDegLe, hPBound, hPAevalZero⟩ := t0
    have hMinpolyDvd := minpoly.isIntegrallyClosed_dvd t1 hPAevalZero
    exact ⟨(natDegree_le_of_dvd hMinpolyDvd P0).trans hPDegLe, fun z e => ⟨P, P0, hPDegLe, hPBound, aeval_eq_zero_of_dvd_aeval_eq_zero hMinpolyDvd e⟩⟩
  have hMonic := minpoly.monic t1
  have hDegPos := minpoly.natDegree_pos t1
  clear hMinpolyEq
  generalize minpoly ℤ θ = f at hConjIntegral r1 fd hRootsBound hMonic hDegPos
  obtain ⟨c₁, c1, h1⟩ := paired_common_condition_proof (A 4 R) f (hundred_le_lam exists_model_with_given_periods) (up fd) (squareZeroMap exists_model_with_given_periods hMonic fd hRootsBound) hMonic hDegPos
  replace c1 : c₁ ≤ A 34 R := c1.trans_eq PureShimuraBounds2.Setup6.A_comp_eq_add
  obtain ⟨T, hTLe, hDegLeT, toPoint2, hRootNormLe⟩ : ∃ T ≤ A 4 R, f.natDegree ≤ T ∧ (∀ i, |f.coeff i| ≤ T) ∧ ∀ z : ℂ, aeval z f = 0 → ‖z‖ + 1 ≤ T :=
    ⟨_, le_rfl, up fd, squareZeroMap exists_model_with_given_periods hMonic fd hRootsBound, fun z e => by
      have u := (PureShimuraBounds2.K.everyAtom.algebraic_height_properties _ z (hRootsBound z e)).1
      have v : ((A 1 R + 2 : ℕ) : ℝ) ≤ A 4 R := Nat.cast_le.2 (up (PureShimuraBounds2.Setup6.ad exists_model_with_given_periods le_rfl (constantLift exists_model_with_given_periods (by decide))))
      push_cast at v
      linarith⟩
  obtain ⟨N₁, N2, hN1Pos, sk⟩ : ∃ N₁ ≤ A 4 R, 0 < N₁ ∧ ∀ z ∈ K, PureShimuraBounds2.flagWeightsSatisfy (A 2 R) z → isBoundedDatum K N₁ z :=
    ⟨_, PureShimuraBounds2.Setup6.toPoint2 exists_model_with_given_periods (PureShimuraBounds2.Setup6.ad exists_model_with_given_periods le_rfl (constantLift exists_model_with_given_periods (by decide))), Nat.factorial_pos (A 2 R + 1),
      fun z m h => ⟨m, ((kf _ (hundred_le_lam exists_model_with_given_periods)).2.2.1 z h).2⟩⟩
  have h2 := fun i j => And.intro (sk _ (k1_2 i j).1 (PureShimuraBounds2.heightSubmodule.bounded_projector_entries sd hCommY2.2 i j).1) (sk _ (k1_2 i j).2 (PureShimuraBounds2.heightSubmodule.bounded_projector_entries sd hCommY2.2 i j).2)
  have h3 := fun τ τ' : K ≃ₐ[ℚ] K => (sk _ (inv_mem (sub_mem (τ θ).2 (τ' θ).2))
    (PureShimuraBounds2.AlgebraicHeight.bounded_inv (PureShimuraBounds2.heightSubmodule.bounded_sub9 exists_model_with_given_periods (hRootsBound _ (hConjIntegral τ).2) (hRootsBound _ (hConjIntegral τ').2)))).2.1
  obtain ⟨e₀, hE0Le, he₀⟩ : ∃ e ≤ A 35 R, (1 + N₀ * N₁ + 1) * c₁ = e := ⟨_, by repeat' first | exact PureShimuraBounds2.Setup6.standardProductBasis ‹_› | exact PureShimuraBounds2.Setup6.up ‹_› | exact PureShimuraBounds2.Setup6.constantLift exists_model_with_given_periods (by decide) | with_reducible first | apply PureShimuraBounds2.Setup6.ad exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.segmentProfile exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.scale2 exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.toPoint2 exists_model_with_given_periods, rfl⟩
  obtain ⟨e₂, E2, he₂⟩ : ∃ e ≤ A 40 R, e₀ + ((T + 1) * T + e₀ * T + (T + e₀ + 1)) + 1 = e := ⟨_, by repeat' first | exact PureShimuraBounds2.Setup6.standardProductBasis ‹_› | exact PureShimuraBounds2.Setup6.up ‹_› | exact PureShimuraBounds2.Setup6.constantLift exists_model_with_given_periods (by decide) | with_reducible first | apply PureShimuraBounds2.Setup6.ad exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.segmentProfile exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.scale2 exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.toPoint2 exists_model_with_given_periods, rfl⟩
  refine ⟨((T + 1) * T + e₂ * T + (2 + e₂) + 2 + N₁ + 2 + 2 + (D.n + 1)) * s.length, by repeat' first | exact PureShimuraBounds2.Setup6.standardProductBasis ‹_› | exact PureShimuraBounds2.Setup6.up ‹_› | exact PureShimuraBounds2.Setup6.constantLift exists_model_with_given_periods (by decide) | with_reducible first | apply PureShimuraBounds2.Setup6.ad exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.segmentProfile exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.scale2 exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.toPoint2 exists_model_with_given_periods, fun Z N z n0 n1 => ?_⟩
  have hLtTwoPow : N₀ * N₁ < 2 ^ (N₀ * N₁) := Nat.lt_two_pow_self
  obtain ⟨l, a₀, l1, hFirstBound, hRoutingCount, a1, a2, a3⟩ := h1 (Z + N₀ * N₁) (N * (N₀ * N₁) : ℕ) (by omega) (by positivity) (by
    rw [Nat.abs_cast, pow_add]; exact_mod_cast Nat.mul_le_mul n1 hLtTwoPow.le)
  rw [Int.natCast_dvd_natCast] at hRoutingCount
  obtain ⟨a, hASpec, hMulLeftLe, ack_iterate_bound⟩ := exists_large_eval_dvd hDegLeT toPoint2 z (e := e₀) (x := a₀) (by
    rw [← Int.natCast_natAbs] at a1
    rw [← he₀, pow_mul]
    exact le_trans (by exact_mod_cast a1) (Nat.pow_le_pow_left (add_le_pow_add_succ3 z (pow_one Z).ge (selectByKeyOrder z (N₀ * N₁))) c₁)) a2
  rw [he₂] at hMulLeftLe
  replace a3 := a3.trans ack_iterate_bound
  have hs : ∀ w : ℂ, aeval w f = 0 → 1 ≤ ‖a - w‖ ∧ ‖a - w‖ ≤ (2 * a.natAbs : ℕ) := fun w e => by
    have u := hRootNormLe w e
    have v : (T : ℝ) ≤ a.natAbs := Nat.cast_le.2 hASpec
    have x : ‖(a : ℂ)‖ = a.natAbs := by rw [Complex.norm_intCast, Nat.cast_natAbs, Int.cast_abs]
    rw [Nat.cast_mul, Nat.cast_ofNat]
    exact ⟨by linarith [norm_sub_norm_le (a : ℂ) w], by linarith [norm_sub_le (a : ℂ) w]⟩
  replace a2 : f.eval a ≠ 0 := fun e => by
    have := (hs a ((aeval_algebraMap_apply_eq_algebraMap_eval a f).trans (by rw [e, map_zero]))).1
    rw [sub_self, norm_zero] at this
    exact this.not_gt one_pos
  clear a1 ack_iterate_bound
  obtain ⟨m₀, hm⟩ : ∃ m₀, (f.eval a).natAbs * (2 * a.natAbs) = m₀ := ⟨_, rfl⟩
  have m0 : 0 < m₀ := hm ▸ mul_pos (Int.natAbs_pos.2 a2) (by omega)
  obtain ⟨O, hOneLeI, hThreeLeTwoPow, hOneLeCo⟩ := sum_product_of_injective_placement l1
  have v1 := hThreeLeTwoPow N₁ fun d => hRoutingCount ((d.mul_left _).mul_left _)
  have io : ∀ (σ : ℂ ≃+* ℂ) (x : ℂ), IsIntegral ℤ (N₁ * x) → σ x ∈ O := fun σ x h => (O.valuation_le_one_iff _).1 (by
    simpa [v1] using (O.valuation_le_one_iff _).2 (hOneLeCo _ (h.map σ.toRingHom.toIntAlgHom)))
  have hMemSubring : ∀ σ : ℂ ≃+* ℂ, D.bracket2 y ∈ matrixSubring _ (O.toSubring.comap σ.toRingHom) ∧ D.pm y ∈ matrixSubring _ (O.toSubring.comap σ.toRingHom) :=
    fun σ => ⟨mem_matrix_subring_iff.2 fun i j => io σ _ (h2 i j).1.2.1, mem_matrix_subring_iff.2 fun i j => io σ _ (h2 i j).2.2.1⟩
  obtain ⟨τ₀, h0⟩ := r1 O a (by
    obtain ⟨b, e⟩ := a3
    rw [e, Int.cast_mul, map_mul]
    exact (mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 (intCast_mem _ b))).trans_lt hOneLeI)
  have q0 : 0 < m₀ * 2 * N₁ * 2 * 2 * (D.n + 1) := by positivity
  have hDvd : m₀ ∣ m₀ * 2 * N₁ * 2 * 2 * (D.n + 1) := ⟨2 * N₁ * 2 * 2 * (D.n + 1), by ring⟩
  refine ⟨l, (m₀ * 2 * N₁ * 2 * 2 * (D.n + 1)) ^ s.length, O, l1, by have := mul_pos hPos13 hN1Pos; omega, fun d => hRoutingCount (d.mul_right _),
    dvd_pow ((hm ▸ (Int.natCast_dvd.1 a3).mul_right _ : l ∣ m₀).trans hDvd) (k2 1).exists.choose.pos.ne', pow_pos q0 _,
    (Nat.pow_le_pow_left (mul_le_pow_add4 (mul_le_pow_add4 (mul_le_pow_add4 (mul_le_pow_add4 (mul_le_pow_add4 (hm.ge.trans (mul_le_pow_add4 (natAbs_eval_le_pow hDegLeT toPoint2 z hMulLeftLe) (mul_le_pow_add4 (selectByKeyOrder z 2) hMulLeftLe))) (selectByKeyOrder z 2)) (selectByKeyOrder z _)) (selectByKeyOrder z 2))
      (selectByKeyOrder z 2)) (selectByKeyOrder z _)) _).trans_eq (pow_mul ..).symm, hOneLeI,
    hThreeLeTwoPow _ fun d => hRoutingCount ((d.mul_right _).mul_left _), fun σ => ?_⟩
  obtain ⟨τ, hτ⟩ := hK σ
  obtain ⟨i₀, hIndexMem, hIndexSpec⟩ := k2 τ
  obtain ⟨π, hπ⟩ : ∃ π : ℂ, π = a - (τ⁻¹ * τ₀) θ := ⟨_, rfl⟩
  have p1 : π ∈ K := hπ ▸ sub_mem (intCast_mem _ a) (SetLike.coe_mem _)
  have p2 : IsIntegral ℤ π := hπ ▸ (isIntegral_intCast a).sub (hConjIntegral _).1
  obtain ⟨ρ, hRhoIntegral, hNatAbsEq⟩ : ∃ ρ : ℂ, IsIntegral ℤ ρ ∧ ((f.eval a).natAbs : ℂ) = π * ρ := by
    obtain ⟨ρ, e⟩ := sub_dvd_eval_sub (a : integralClosure ℤ ℂ) ⟨_, (hConjIntegral (τ⁻¹ * τ₀)).1⟩ (f.map (Int.castRingHom _))
    obtain ⟨u, hu⟩ := Int.dvd_natAbs.2 (dvd_refl (f.eval a))
    have z : eval (⟨_, (hConjIntegral (τ⁻¹ * τ₀)).1⟩ : integralClosure ℤ ℂ) (f.map (Int.castRingHom _)) = 0 :=
      (eval_map_algebraMap f _).trans (Subtype.ext ((aeval_algHom_apply (integralClosure ℤ ℂ).val _ f).symm.trans (hConjIntegral _).2))
    rw [eval_intCast_map, z, sub_zero] at e
    exact ⟨ρ * u, ρ.2.mul (isIntegral_intCast u), by
      rw [← Int.cast_natCast, hu, Int.cast_mul, ← mul_assoc, hπ]; exact congrArg (· * _) (congrArg Subtype.val e)⟩
  have hPiNeZero3 : π ≠ 0 := left_ne_zero_of_mul (hNatAbsEq ▸ Nat.cast_ne_zero.2 (Int.natAbs_ne_zero.2 a2))
  have hSigmaPi : ∀ (σ' : ℂ ≃+* ℂ) (τ' : K ≃ₐ[ℚ] K), (∀ a : K, σ' a = τ' a) → σ' π = a - (τ' * (τ⁻¹ * τ₀)) θ := fun σ' τ' h => by
    rw [hπ, map_sub, map_intCast, h]; rfl
  have hPiBounded : isBoundedDatum K m₀ π ∧ isBoundedDatum K m₀ π⁻¹ := by
    have hh : ∀ σ' : ℂ ≃+* ℂ, 1 ≤ ‖σ' π‖ ∧ ‖σ' π‖ ≤ (2 * a.natAbs : ℕ) := fun σ' => (hK σ').elim fun τ' h => by
      rw [hSigmaPi σ' τ' h]
      exact hs _ (hConjIntegral _).2
    refine ⟨isBoundedDatum.up ⟨p1, (isIntegral_natCast4 _).mul p2, fun σ' => (hh σ').2⟩ (hm ▸ dvd_mul_left _ _) m0,
      isBoundedDatum.up (D := (f.eval a).natAbs) ⟨inv_mem p1, by rwa [hNatAbsEq, mul_right_comm, mul_inv_cancel₀ hPiNeZero3, one_mul], fun σ' => ?_⟩
        (hm ▸ dvd_mul_right _ _) m0⟩
    rw [map_inv₀, norm_inv]
    exact (inv_le_one_of_one_le₀ (hh σ').1).trans (Nat.one_le_cast.2 (Int.natAbs_pos.2 a2))
  have cc' : ∀ a b (σ σ' : ℂ ≃+* ℂ), Commute ((segmentProfile D y a).map σ) ((segmentProfile D y b).map σ') := fun a b σ σ' =>
    (congrArg (Commute · _) (Matrix.ext fun i j => σ'.apply_symm_apply _)).mp
      ((commute_scaledProfile b (commute_segmentProfile_map c (σ.trans σ'.symm) a)).map σ'.mapMatrix)
  have hMatUnit := finite_generic_specializations (cc' π π⁻¹) fun σ => (map_mul σ.mapMatrix _ _).symm.trans (by rw [(scaledProfile_isAut_inverse c.1 hPiNeZero3).2, map_one])
  have hBoundedImage : ∀ b, b = π ∨ b = π⁻¹ → ∃ g, (HasBoundedDenominator D ((m₀ * 2 * N₁ * 2 * 2 * (D.n + 1)) ^ s.length) g ∧
      ∀ i j, isBoundedDatum K ((m₀ * 2 * N₁ * 2 * 2 * (D.n + 1)) ^ s.length) (ratMatrixToComplex g i j)) ∧ modularAction D g y = y ∧
      ratMatrixToComplex g = (s.map fun σ : ℂ ≃+* ℂ => (segmentProfile D y b).map σ).prod ∧ ∀ H, H = ((s.eraseIdx i₀).map fun σ : ℂ ≃+* ℂ =>
        (segmentProfile D y b).map σ).prod → H ∈ matrixSubring _ O.toSubring ∧ ratMatrixToComplex g = (segmentProfile D y b).map σ * H := fun b hb => by
    have hPropBoth : ∀ P : ℂ → Prop, P π → P π⁻¹ → P b ∧ P b⁻¹ := fun P p q => by
      obtain rfl | rfl := hb
      exacts [⟨p, q⟩, ⟨q, (inv_inv π).symm ▸ p⟩]
    have hMemBoth := hPropBoth (· ∈ K) p1 (inv_mem p1)
    obtain ⟨g, g1, g2, hComp10⟩ := hSProp b hMemBoth.1 (hPropBoth (· ≠ 0) hPiNeZero3 (inv_ne_zero hPiNeZero3)).1
    have hMulClosed := hPropBoth (isBoundedDatum K m₀) hPiBounded.1 hPiBounded.2
    have m1 := boundedDatum_list_prod (s.map fun σ : ℂ ≃+* ℂ => (segmentProfile D y b).map σ)
      (List.forall_mem_map.2 fun σ' _ i j => boundedDatum_map σ' (boundedDatum_profile hMulClosed.1 hMulClosed.2 h2 m0 hN1Pos i j))
    rw [List.length_map, ← hComp10] at m1
    refine ⟨g, ⟨⟨g1, fun i j => (den_dvd_of_boundedDatum (pow_pos q0 _) (m1 i j)).1⟩, m1⟩, g2, hComp10,
      fun H e => ⟨e ▸ list_prod_mem (List.forall_mem_map.2 fun σ' m => ?_), ?_⟩⟩
    · obtain ⟨i, p, ne, rfl⟩ := List.mem_eraseIdx_iff_getElem.1 m
      obtain ⟨τ', h'⟩ := hK s[i]
      have d : (τ₀ θ : ℂ) - (τ' * (τ⁻¹ * τ₀)) θ ≠ 0 := fun e => ne (congrArg Fin.val (hIndexSpec ⟨i, p⟩ (by
        rwa [show τ = τ' from mul_right_cancel ((mul_inv_cancel_left τ τ₀).trans (t2 (sub_eq_zero.1 e)))])))
      have u : O.valuation (s[i] π) = 1 := by
        have u1 := (O.valuation_le_one_iff _).2 (io (.refl ℂ) _ (h3 τ₀ (τ' * (τ⁻¹ * τ₀))))
        have hValEq := ((O.valuation_le_one_iff _).2 (hOneLeCo _ ((hConjIntegral τ₀).1.sub (hConjIntegral (τ' * (τ⁻¹ * τ₀))).1))).antisymm
          ((inv_le_one₀ (O.valuation.pos_iff.2 d)).1 ((map_inv₀ _ _).symm.trans_le u1))
        rw [hSigmaPi _ _ h', ← sub_add_sub_cancel _ (τ₀ θ : ℂ), O.valuation.map_add_eq_of_lt_right (h0.trans_eq hValEq.symm), hValEq]
      have w := hPropBoth (· ∈ O.toSubring.comap s[i].toRingHom) ((O.valuation_le_one_iff _).1 u.le)
        ((O.valuation_le_one_iff _).1 ((congrArg _ (map_inv₀ s[i] π)).trans_le (by rw [map_inv₀, u, inv_one])))
      exact mem_matrix_subring_iff.2 fun i j => (mem_matrix_subring_iff.1 (scaling_matrix_mem_subring w.1 w.2 (hMemSubring _).1 (hMemSubring _).2) i j :)
    · rw [ratMatrixToComplex, hComp10, e, ← (((List.getElem_cons_eraseIdx_perm i₀.2).map _).prod_eq' (List.pairwise_map.2
        (List.pairwise_of_forall (cc' b b)))), List.map_cons, List.prod_cons]
      exact congrArg (· * _) (Matrix.ext fun i j => (hIndexMem ⟨_, mem_matrix_subring_iff.1 (scaling_matrix_mem_subring (S := K.toSubring) hMemBoth.1 hMemBoth.2
        (mem_matrix_subring_iff.2 fun i j => (k1_2 i j).1) (mem_matrix_subring_iff.2 fun i j => (k1_2 i j).2)) i j⟩).trans (hτ _).symm)
  obtain ⟨g, g1, g2, hComp10, hComp11⟩ := hBoundedImage π (.inl rfl)
  obtain ⟨g', f1, -, hCompInv, hGInvSpec⟩ := hBoundedImage π⁻¹ (.inr rfl)
  obtain rfl : g⁻¹ = g' := inv_eq_right_inv (map_injective (Rat.cast_injective (α := ℂ)) (((map_mul
    (Rat.castHom ℂ).mapMatrix g g').trans ((congrArg₂ _ hComp10 hCompInv).trans (hMatUnit s))).trans (map_one (Rat.castHom ℂ).mapMatrix).symm))
  refine ⟨g, ⟨g1.1, f1.1, fun t h => funext fun i => Rat.cast_injective (α := ℂ) (((Rat.castHom ℂ).map_mulVec g t i).trans
    (congrFun (?_ : ratMatrixToComplex g *ᵥ _ = Rat.castHom ℂ ∘ t) i))⟩, g2, g1.2, fun v u => hComp10 ▸ exists_eigenvalue_product q0 (hPiBounded.1.up hDvd q0) (hPiBounded.2.up hDvd q0) u s,
      hComp10 ▸ Commute.list_prod_left _ _ (List.forall_mem_map.2 fun σ' _ => commute_segmentProfile_map c σ' π), ?_, π, _, (hComp11 _ rfl).1, _, (hGInvSpec _ rfl).1, hPiNeZero3, by
      rwa [hSigmaPi σ τ hτ, mul_inv_cancel_left], hMatUnit _, (hComp11 _ rfl).2.trans (Commute.list_prod_right _ _
        (List.forall_mem_map.2 fun σ' _ => cc' π π σ σ')).eq, (hGInvSpec _ rfl).2, mem_matrix_subring_iff.2 fun i j => (mem_matrix_subring_iff.1 (hMemSubring σ).1 i j :),
          mem_matrix_subring_iff.2 fun i j => (mem_matrix_subring_iff.1 (hMemSubring σ).2 i j :)⟩
  · have z : segmentProfile D y π *ᵥ (Rat.castHom ℂ ∘ t) = Rat.castHom ℂ ∘ t := by
      rw [scaledProfile_eigenvector π (s := 0) (by
        rw [iSmulAd, smul_mulVec, show Rat.castHom ℂ ∘ t = permutationTags (countable_algebraicClosure_rat t) from funext fun i => (ofReal_ratCast _).symm, ad_complexify,
          ← complexify_mulVec2, h y c.1, zero_smul]
        exact funext fun _ => mul_zero _)]
      simp [selectCoordinateBlock]
    rw [hComp10]
    refine List.prod_induction (fun M => M *ᵥ _ = Rat.castHom ℂ ∘ t) (fun M M' p q => by rw [← mulVec_mulVec, q, p])
      (one_mulVec _) (List.forall_mem_map.2 fun σ _ => funext fun i => ?_)
    have := σ.toRingHom.map_mulVec (segmentProfile D y π) (Rat.castHom ℂ ∘ t) i
    rw [z, show σ.toRingHom ∘ Rat.castHom ℂ ∘ t = Rat.castHom ℂ ∘ t from funext fun j => map_ratCast σ _] at this
    exact this.symm.trans (map_ratCast σ _)
  · rw [hComp10]
    generalize s = s'
    induction s' with
    | nil => exact (congrArg _ (map_one _)).mpr Module.End.isSemisimple_id
    | cons σ s' ih =>
      rw [List.map_cons, List.prod_cons, map_mul]
      exact .mul_of_commute ((Commute.list_prod_right _ _ (List.forall_mem_map.2 fun σ' _ => cc' π π σ σ')).map _)
        (isSemisimple_map_scaling_matrix c.1 π σ) ih

theorem effective_stabilizer_contraction (idealUnit : Siegel2.F.domainAutomorphismProperties) (kf : PureShimuraBounds2.heightSubmodule.boundedFieldGaloisStatement) (paired_common_condition_proof : PureShimuraBounds2.heightSubmodule.BoundedExistenceStatement) : PureShimuraBounds2.heightSubmodule.scaledIntegralityTransitivity := fun D R y N₀ sd hCommY2 hPos13 hNNeZero2 => by
  have exists_model_with_given_periods := sd.1
  have c := hCommY2.1
  obtain ⟨⟨_, rk, -⟩, _, -, θ, t0, t1, t2⟩ := kf R exists_model_with_given_periods
  have hThetaMem : θ ∈ PureShimuraBounds2.heightSubmodule.ValuedField R := t2 ▸ IntermediateField.mem_adjoin_simple_self ℚ θ
  obtain ⟨c₀, c0, h⟩ := effective_stabilizer_factorization idealUnit kf paired_common_condition_proof sd hCommY2 hPos13 hNNeZero2 rk (IntermediateField.subset_adjoin _ _ (isAlgebraic_imaginary_unit exists_model_with_given_periods))
    (fun i => IntermediateField.subset_adjoin _ _ (PureShimuraBounds2.K.P.height_bound_map ofRealHom (hCommY2.2 (i, ())))) ⟨θ, hThetaMem⟩
    (PureShimuraBounds2.K.P.bound_of_injective_map (algebraMap _ ℂ) t0) ((isIntegral_algebraMap_iff (B := ℂ)).1 t1) fun τ τ' e => AlgEquiv.coe_algHom_injective
      (IntermediateField.algHom_ext_of_eq_adjoin ℚ t2.symm fun x m => by obtain rfl := m; exact Subtype.ext e)
  obtain ⟨-, q, O, -, -, -, -, q0, hQProp, -, -, h'⟩ := h 2 1 le_rfl one_pos (by norm_num)
  obtain ⟨α, g1, g2, hComp10, -, hG2Prop, s, π, H, h1, H', h2, hPiNeZero3, p1 : O.valuation π < 1, i, e : _ = H * segmentProfile D y π, -⟩ := h' (.refl ℂ)
  have hQLe : q ≤ A 61 R := hQProp.trans (PureShimuraBounds2.Setup6.scale2 exists_model_with_given_periods (constantLift exists_model_with_given_periods (by decide)) c0)
  have dg : ∀ v (μ : ℂ), ratMatrixToComplex α *ᵥ v = μ • v → ∀ σ : ℂ ≃+* ℂ, IsSignEigenvector D y (σ ∘ v) := fun v μ b σ =>
    eigenvector_sign_of_valuation c.1 h1 h2 i e hG2Prop hPiNeZero3 p1 (μ := σ μ) (funext fun j => by
      have := σ.toRingHom.map_mulVec (ratMatrixToComplex α) v j
      rw [b, show (ratMatrixToComplex α).map σ.toRingHom = ratMatrixToComplex α from Matrix.ext fun i j => map_ratCast σ _] at this
      exact this.symm.trans (map_mul σ _ _))
  refine ⟨α, ⟨q, up hQLe, q0, g1⟩, fun i j => PureShimuraBounds2.AlgebraicHeight.alg_bound_mono ((den_dvd_of_boundedDatum q0 (hComp10 i j)).2 exists_model_with_given_periods hQLe) (ack_iterate_mono_index (by decide)),
    ⟨g1.1.1, g2, s.iSup_eigenspace_eq_top, O, _, (one_lt_inv₀ (O.valuation.pos_iff.2 hPiNeZero3)).2 p1, fun v μ v0 a b =>
      (eigenvalue_integral_of_conj h1 h2 i v0 (inv_ne_zero hPiNeZero3) (by rw [← congrArg (segmentProfile D y π *ᵥ ·) a, mulVec_mulVec, (scaling_matrix_mul_projections c.1 π).2.1, smul_mulVec, a])
        (e ▸ b)).trans (map_inv₀ _ _)⟩, c₀, up c0, fun Z N z n0 n1 => ?_⟩
  obtain ⟨l, q, O, a1, a2, a3, hMulLeftLe, ack_iterate_bound, hAckFourSix, a7, hAckSixEight, h⟩ := h Z N z n0 n1
  refine ⟨l, q, O, a1, a2, a3, hMulLeftLe, ack_iterate_bound, hAckFourSix, a7, hAckSixEight, fun σ => ?_⟩
  obtain ⟨g, g1, g2, -, hComp11, -, -, π, H, h1, H', h2, -, p1, -, e1, e2, p, q⟩ := h σ
  have hMapSmul : ∀ (b : ℂ) (M : SquareMatrix D.n ℂ), σ.mapMatrix (b • M) = σ b • σ.mapMatrix M := fun b M =>
    Matrix.ext fun i j => map_mul σ _ _
  have k1_2 := congrArg σ.mapMatrix (scaling_matrix_mul_projections c.1 π).1
  have k2 := congrArg σ.mapMatrix (scaling_matrix_mul_projections c.1 π⁻¹).2.2
  simp only [map_mul, map_add, map_sub, map_one, hMapSmul, inv_inv] at k1_2 k2
  simp only [RingEquiv.mapMatrix_apply] at k1_2 k2
  refine ⟨g, g1, ⟨g2, fun v μ b => hComp11 v (dg v μ b)⟩, fun i j => ⟨?_, ?_⟩⟩
  · rw [e1, mul_assoc, k1_2, mul_smul_comm, Matrix.smul_apply, smul_eq_mul, map_mul]
    exact (mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 (mem_matrix_subring_iff.1 (mul_mem h1 p) i j))).trans_lt p1
  · rw [e2, ← mul_assoc, k2]
    exact mem_matrix_subring_iff.1 (mul_mem (add_mem (smul_mem_matrix_subring ((O.valuation_le_one_iff _).1 p1.le) q)
      (sub_mem (sub_mem (one_mem _) p) q)) h2) i j

end PureShimura2.heightSubmodule.SpecialPointStabilizer
