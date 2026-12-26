/- Reading edition
Shows that weight-support and gate conditions on a matrix descend from its image under an
injective ring map, given regularity of p and saturation of p-divisibility.
-/

import P.PureShimura.C.ChartStatementProofs
import P.PureShimura.D.DigitPolynomialHenselUniqueness

set_option autoImplicit false
noncomputable section
namespace PureShimura2.IsPrimrecBoundedIndex
open Matrix Filter PureShimura2.LatticeModel PureShimura2.LatticeModel.TriBits
open Transfer4 (WeightedLieData)
variable {n l m p : ℕ} {H : WeightedLieData n l} {μ : Fin l → ℤ} {Λ : FiniteGrowthAlgebra.AuxVar2 l} {R S : Type} [CommRing R] [CommRing S] {η : R →+* S}

theorem filteredWindow : AnalyticCurveStatement := fun p _ _ _ _ _ _ _ _ _ V _ hp pa P hPProp hPSecond _ intervalProjection2 n d u =>
  have := pa.2
  exists_regular_denominator4 hp pa.1 P (fun c => hPProp.ne (by simpa using (V.valuation_eq_one_iff _).1 c)) hPSecond intervalProjection2 n d u
theorem weight_support_of_map_injective (G : TaggedIndex H μ S) (i : Function.Injective η) {g : SquareMatrix n R} (a : isLatticeAutomorphism H Λ (g.map η)) : isLatticeAutomorphism H Λ g := by
  refine ⟨⟨(isUnit_iff_isUnit_det _).2 (.of_mul_eq_one g.det (i ?_)), fun x => Matrix.map_injective i ?_⟩,
    fun r c e => a.2 r c ((map_ne_zero_iff _ i).2 e)⟩
  · have := congrArg (fun M => (M * g.map η).det) (transpose_killing_eq_killing_inv a)
    simp only [nonsing_inv_mul_cancel_right _ _ (bounded_det2 a), det_mul, det_transpose] at this
    rw [map_mul, map_one, RingHom.map_det, RingHom.mapMatrix_apply]
    exact G.k.mul_left_cancel (by linear_combination this)
  · simpa only [Matrix.map_mul, ← ad_map_ringHom, ← map_mulVec_comp3] using a.1.2 (η ∘ x)
theorem gate_input_of_map_injective (G : TaggedIndex H μ S) (r : IsRegular (p : S)) (sat : ∀ z, (p : S) ∣ η z → (p : R) ∣ z) (i : Function.Injective η)
    {M : SquareMatrix n R} (a : HasIndexFactorization p H μ Λ (M.map η)) : HasIndexFactorization p H μ Λ M := by
  obtain ⟨k, k1_2, k2⟩ := a
  choose g hg using fun i j => pow_dvd_of_map_pow_dvd2 r sat _ (M i j) ⟨k i j, (congrFun₂ k2 i j).trans (diagonal_mul _ k i j)⟩
  have e : M = hCofWeight p H μ R * of g := Matrix.ext fun i j => by rw [hCofWeight, diagonal_mul]; exact hg i j
  rw [e, Matrix.map_mul, pScaling_map] at k2
  exact ⟨_, weight_support_of_map_injective G i (pScaling_mul_left_cancel r k2 ▸ k1_2), e⟩
theorem residuePowerLifting : ResiduePowerLifting := fun _ _ H s => by
  obtain ⟨c, c0, g⟩ := curve_point_gives_solution s
  obtain ⟨c', -, g'⟩ := parameterFiber _ _ H s
  refine ⟨c + c', by omega, fun Λ p μ hp l w m R S _ _ a b η o hOProp r h gammaOrbit lc e => ?_⟩
  have o' := withinBounds_zero gammaOrbit
  have := o.pad.2
  have := o'.pad.2
  have := Fact.mk hp
  obtain ⟨baseWitness, G⟩ := g p μ hp (by omega) w
  replace G := G S _ o'.pad.2 (Ideal.mem_span_singleton_self _)
  have p2 : p ≠ 2 := by omega
  have T := dividedPowerData_of_regular hp p2 o.pad.1
  have T' := dividedPowerData_of_regular hp p2 o'.pad.1
  obtain ⟨P, -, -, -, -, hExtend⟩ := etaleChartLifting_holds p m R a.t hp r
  obtain ⟨r', inj, -⟩ := hExtend S η h lc
  have pS := Ideal.mem_span_singleton_self (p : S)
  have hd : ∀ i f, b.d i (η f) = η (a.d i f) := fun i f => (o.chain_of_normal pS (b.d i) f).trans (by simp [(e _).1, o'.dt])
  have hB : ∀ i, ad H.L S (b.A i) = (ad H.L R (a.A i)).map η := fun i => (congrArg _ (funext (e i).2).symm).trans (ad_map_ringHom η _)
  have hj : ∀ u, o'.adjointConnection.jets u = (o.adjointConnection.jets u).map η := fun u => by
    induction u with
    | nil => exact (Matrix.map_one _ (map_zero η) (map_one η)).symm
    | cons i u ih =>
      rw [natSmulCancels.jets, natSmulCancels.jets, ih, Matrix.map_add _ (map_add η), Matrix.map_mul]
      exact congrArg₂ _ (Matrix.ext fun _ _ => hd _ _) (congrArg _ (hB i))
  obtain ⟨k, k1_2, k2⟩ := gammaOrbit.wn
  have hScaledBound : ∀ E, 0 < E → ∀ j, o.adjointConnection.FactorialDivisible p j (8 * E + j / E) := fun E hEPos5 j I y u v =>
    (radius2 T' o'.adjointConnection o'.intervalProjection2 o'.dt (fun f => Ideal.mem_span_singleton.1 (gammaOrbit.pad.2 f)) (fun i => o'.chain_of_normal pS (b.d i))
      (fun i => (gammaOrbit.flat i).trans (congrArg (· * b.G) (ad_sum_smul_map _))) (G' := k⁻¹ * hCofWeight p H (-μ) S) (by
        have := G.neg2.shift_mul_shift_neg (p := p)
        rw [neg_neg] at this
        rw [k2, mul_assoc, ← mul_assoc _ _ k, this, smul_mul_assoc, one_mul, mul_smul_comm, nonsing_inv_mul _ (bounded_det2 k1_2),
          ← Nat.cast_pow, Nat.cast_smul_eq_nsmul]) E hEPos5 j I y u v).elim fun Q q => dual_apply_sum_mul_eval hp o'.pad.1 lc.2.2.1
      (Finset.prod_ne_zero_iff.2 fun i _ => (I i).factorial_ne_zero) (by rw [← q, hj, map_nsmul]; rfl)
  refine ⟨fun E hEPos5 => ⟨8 * E, fun I => ?_⟩, fun a1 a2 φ hPhiProp => ?_⟩
  · choose Q q using hScaledBound E hEPos5 _ I rfl
    exact ⟨of Q, o.jets_eq _ ▸ Matrix.ext q⟩
  obtain ⟨φ', hPhiHom, cm⟩ := exists_frobenius_lift4 hp r' o.intervalProjection2 r'.intervalProjection2 hPhiProp
  have hPhiComm : ∀ f, φ' (η f) = η (φ f) := DFunLike.congr_fun cm
  obtain ⟨⟨G', hGSpec, -⟩, f2⟩ := g' Λ p μ hp (by omega) w m S b gammaOrbit S φ' (.id S) o'.pad hPhiHom
  obtain ⟨wn, fl, -⟩ := f2 G' hGSpec
  replace fl : ∀ i, G'.map (b.d i) + G' * ad H.L S (b.A i) =
      ad H.L S (∑ j, b.d i (η (φ (a.t j))) • fun c => η.comp φ (a.A j c)) * G' := fun i => by
    have := fl (b.d i)
    simp only [isGaugeCompatible, RingHom.id_apply, o'.dt, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true] at this
    simpa only [RingHom.comp_apply, RingHom.id_apply, ← hPhiComm, (e _).1, (e _).2] using this
  have : IsAddTorsionFree R := ⟨fun k z x y t => (T.eq_one_of_pow_eq_one_of_reduction k z).1 (by simpa only [nsmul_eq_mul] using t)⟩
  have hDecodable : ∀ y, HasBoundedAnnihilatingPolynomial η y → IsAlmostIntegral2 p η y := fun y ⟨_, q0, q⟩ =>
    decodable_of_algebraic P o'.pad.1 lc.2.2.1 inj hausdorff_factor_out_pi_powers.1 (lc.discriminant_ne_zero_of_adjoint P) lc.2.1 lc.2.2.2 q0 q
  have pd := isChartPlace_span_p hp p2 o'.pad
  obtain ⟨-, _, f, hFProp, hFSecond⟩ := id r
  obtain ⟨_, _, -, al⟩ := etale_coordinates_properties hFProp hFSecond
  have hEntriesDecodable : ∀ i j, IsAlmostIntegral2 p η (G' i j) := by
    obtain ⟨Y, y, rfl⟩ := hGSpec
    obtain ⟨v, hVFirst, hVSecond, -⟩ := o.exists_unique_coords hp pd (x := η.comp φ) (x' := b.φ.comp η) (frobenius_congr_mod_p gammaOrbit.pad.2 hPhiProp)
    simp only [RingHom.comp_apply, (e _).1] at hVFirst
    rw [((o'.change_support_weight_bound hp pd y.1 (u := -v) fun i => show φ' (b.t i) = b.φ (b.t i) + p * -v i by
      rw [hVFirst, ← (e i).1, hPhiComm]; ring).2 _).1 y, ← (upper_companion o.adjointConnection o'.adjointConnection o.dt hd hB _ _ _).2,
      show ((RingHom.id S).comp b.φ).comp η = _ from hVSecond.symm]
    exact decodable_taylorMatrix_entries hp p2 P (orbitPoint hp pd) rfl (fun _ _ => mem_span_pow_iff_dvd2.1) o.adjointConnection φ (fun i => IsAlmostIntegral2.isBetweenAt_of_affine P o'.pad.1 lc.2.2.1 (hVFirst i ▸ hDecodable _ (a1 i)))
      fun i j => hDecodable _ (a2 i j)
  choose G₀ hG using exists_preimage_of_estimates hp o'.pad.1 lc.2.2.1 P AsympMonotone.T.mem_one_of_forall_height_one_localization al (lc.discriminant_ne_zero_of_adjoint P) lc.2.1 lc.2.2.2 hEntriesDecodable (weightOneMinor T T' o.adjointConnection o'.adjointConnection o.intervalProjection2 r'.intervalProjection2 o.dt
    hd hB (fun f => Ideal.mem_span_singleton.1 (hPhiProp f)) (fun i => o.chain_of_normal (Ideal.mem_span_singleton_self _) (a.d i))
    (fun i => (fl i).trans (congrArg (· * G') (ad_sum_smul_map _))) hScaledBound)
  obtain rfl : (of G₀).map η = G' := Matrix.ext hG
  refine ⟨of G₀, φ', ⟨⟨o.pad, hPhiProp⟩, o.intervalProjection2, o.dt, o.sub, o.hgIntegrable, hOProp, fun i => Matrix.map_injective inj ?_,
    gate_input_of_map_injective G o'.pad.1 lc.2.2.1 inj wn⟩, hPhiHom, cm, hGSpec⟩
  beta_reduce
  rw [Matrix.map_add _ (map_add η), Matrix.map_mul, Matrix.map_mul, ← hB, ← ad_map_ringHom]
  refine Eq.trans (congrArg (· + _) (Matrix.ext fun _ _ => (hd _ _).symm)) ((fl i).trans ?_)
  congr 2; ext; simp [hd]

end PureShimura2.IsPrimrecBoundedIndex
