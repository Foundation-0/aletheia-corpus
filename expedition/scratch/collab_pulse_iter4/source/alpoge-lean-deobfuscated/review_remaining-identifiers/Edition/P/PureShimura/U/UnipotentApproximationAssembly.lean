/- Reading edition
Proves base-change invariance of fixed subspaces and conjugate ℓ-adic power approximation,
then combines Lie domain and quantitative inputs to establish the unipotent approximation
input.
-/

import P.PureShimura.P.PadicStabilizerOpennessAndApproximation

set_option autoImplicit false
noncomputable section
namespace PureShimura2.EffectiveLieBound.A
open Matrix Filter Topology IsUltrametricDist PureShimura2.L PureShimura2.E.TorsionApproximation Module
open NormedSpace (exp)
open E (toPadicSquareMatrix UniformResiduesBelowDepth FormAlgebra)
open GeometricPointStabilizers (centralizerSet UnipotentApproximationInput)
open E.LevelThreeApproximation (fourPermutations)
variable {l : ℕ} [Fact l.Prime] {D : Datum2} {π π' : SquareMatrix D.n ℚ}

theorem exists_rational_approx_conj_pow (r : IsTranslationBound D.L π π') (mk : extendLie D.n) {M : ℕ} (M0 : 0 < M) (c : M.Coprime l) {y : Vec2 D.n ℝ} (hy : y ∈ D.X)
    (ny : ad D.L ℝ y * ratMatrixCastHom ℝ π = ratMatrixCastHom ℝ π * ad D.L ℝ y) {s s' : SquareMatrix D.n ℚ_[l]} (i : s * s' = 1)
    (as : MixedShimura2 D.L (ratMatrixCastHom ℚ_[l] π) (ratMatrixCastHom ℚ_[l] π') s) {a : Vec2 D.n ℚ_[l]} (haMem16 : a ∈ LinearMap.range (ratMatrixCastHom ℚ_[l] π).mulVecLin) (add7 : ‖a‖ ≤ 1)
    (h : ∀ b ∈ LinearMap.range (ratMatrixCastHom ℚ_[l] π).mulVecLin, (ad D.L ℚ_[l] a *ᵥ ad D.L ℚ_[l] a *ᵥ b = 0 → ad D.L ℚ_[l] a *ᵥ b = 0) ∧
      (ad D.L ℚ_[l] a *ᵥ b = 0 → s *ᵥ b = b ∧ ∀ b' ∈ LinearMap.range (ratMatrixCastHom ℚ_[l] π).mulVecLin, ad D.L ℚ_[l] a *ᵥ b' = 0 →
        ad D.L ℚ_[l] b *ᵥ b' = 0)) {ε : ℝ} (e : 0 < ε) :
    ∃ τ ∈ UniformResiduesBelowDepth D l M, ∃ (j : ℕ) (v v' w : SquareMatrix D.n ℚ_[l]), 0 < j ∧ v * v' = 1 ∧ MixedShimura2 D.L (ratMatrixCastHom ℚ_[l] π) (ratMatrixCastHom ℚ_[l] π') v ∧ ‖v - 1‖ < ε ∧
      MixedShimura2 D.L (ratMatrixCastHom ℚ_[l] π) (ratMatrixCastHom ℚ_[l] π') w ∧ ‖w - 1‖ < ε ∧ ratMatrixCastHom ℚ_[l] τ = v * s ^ j * v' * w := by
  have progression2 := r.map ℚ_[l]
  obtain ⟨b, b1, dec⟩ := exists_splitting_bound (progression2.uniform_points_of_bounds a haMem16) fun x m => (h x m).1
  have hProjectionProperty : ∀ (K : Type) [Field K] (P P' : SquareMatrix D.n K), IsTranslationBound D.L P P' → (killingMatrix2 D.L K).det ≠ 0 → ∀ x,
      ad D.L K ((P + P' * (1 - P)) *ᵥ x) * P = P * ad D.L K ((P + P' * (1 - P)) *ᵥ x) := fun K _ P P' r u x => by
    rw [add_mulVec, ← mulVec_mulVec, ad_add, add_mul, mul_add, r.sub, (r.ad_proj_mul_proj_eq_zero u _).1, (r.ad_proj_mul_proj_eq_zero u _).2]
  let V : Submodule ℝ (Vec2 D.n ℝ) := (hNLeMul3 (ratMatrixCastHom ℝ π) 0).toSubmodule.comap (adLinear D.L ℝ)
  obtain ⟨Θ, hΘ⟩ : ∃ Θ, Θ = π + π' * (1 - π) := ⟨_, rfl⟩
  have hThetaMapEq : ratMatrixCastHom ℝ Θ = ratMatrixCastHom ℝ π + ratMatrixCastHom ℝ π' * (1 - ratMatrixCastHom ℝ π) := by rw [hΘ, map_add, map_mul, map_sub, map_one]
  have ty : ratMatrixCastHom ℝ Θ *ᵥ y = y := by
    rw [hThetaMapEq, add_mulVec, ← mulVec_mulVec, sub_mulVec, one_mulVec, (r.map ℝ).hCenter _ ((r.map ℝ).act2 ny), add_sub_cancel]
  have hThetaContinuous : Continuous fun t : Vec2 D.n ℝ => ratMatrixCastHom ℝ Θ *ᵥ t := continuous_const.matrix_mulVec continuous_id
  have hSubtypeTendsto := (hThetaContinuous.subtype_mk (p := (· ∈ V)) fun t => ⟨hThetaMapEq ▸ hProjectionProperty ℝ _ _ (r.map ℝ) (killing_det_ne_zero D.mem) t, mul_zero _⟩).tendsto' y
    ⟨y, ny, mul_zero _⟩ (Subtype.ext ty)
  have hProjectedDistTendsto : Tendsto (fun t => ‖ratMatrixCastHom ℚ_[l] π *ᵥ t - a‖) (𝓝 a) (𝓝 0) :=
    ((continuous_const.matrix_mulVec continuous_id).sub continuous_const).norm.tendsto' a 0
      (norm_eq_zero.2 (sub_eq_zero.2 (progression2.mem_hom_iff_intertwines.1 haMem16)))
  obtain ⟨t, ⟨⟨x, -, hx, hXCondition, hXProperty⟩, pd⟩, d1, d2⟩ := exists_rat_point_near ((hSubtypeTendsto.eventually (eventually_exists_annihilated_point (V := V) hy (fun x a z b => by
      show ad D.L ℝ (ad D.L ℝ x *ᵥ z) ∈ hNLeMul3 _ _
      rw [ad_bracket_eq_commutator]; exact sub_mem ((hNLeMul3 (ratMatrixCastHom ℝ π) 0).mul_mem' a b) ((hNLeMul3 (ratMatrixCastHom ℝ π) 0).mul_mem' b a)) _ univ_mem)).and
      ((hThetaContinuous.tendsto' y y ty).eventually (eventually_posDef_near_period (connectedComponentIn_subset _ _ hy))))
    (((hProjectedDistTendsto.const_mul (b ^ 4)).eventually (gt_mem_nhds ((mul_zero _).trans_lt (pow_pos (hrZeroCond (l := l)) 3)))).and
      ((hProjectedDistTendsto.const_mul b).eventually (gt_mem_nhds ((mul_zero _).trans_lt e))))
  simp only [cast_mulVec_cast] at hXProperty pd
  obtain ⟨v, ⟨hVCondition, ev⟩, coordWeight⟩ := exists_conjugating_of_close_centralizers haMem16 ⟨_, rfl⟩ progression2.uniform_points_of_bounds b1 add7 (fun x m z m' => ((h x m.1).2 m.2).2 z m'.1 m'.2) dec d1.le
  obtain ⟨v', hMulInv12, -⟩ := exists_integral_inverse hVCondition
  have hLift35 := stabilizer_of_exp_subspace hVCondition fun x m => progression2.ad_mem_of_fixed (progression2.mem_hom_iff_intertwines.1 m)
  have hReverseMulOne := mul_eq_one_comm.1 hMulInv12
  have hThetaAtT := hΘ ▸ hProjectionProperty ℚ _ _ r (killing_det_ne_zero D.mem) t
  have hFixedKernelProperty : ∀ z, ratMatrixCastHom ℚ_[l] π *ᵥ z = z → (ad D.L ℚ_[l] fun i => ((Θ *ᵥ t) i : ℚ_[l])) *ᵥ z = 0 →
      ∃ u ∈ LinearMap.range (ratMatrixCastHom ℚ_[l] π).mulVecLin ⊓ tensor2 D.L a, v *ᵥ u = z := fun z m hz => ev.ge ⟨progression2.mem_hom_iff_intertwines.2 m, by
    rwa [← progression2.act' (by rw [← cast_ad_eq, ← map_mul, hThetaAtT, map_mul]) m, cast_mulVec_cast, mulVec_mulVec, hΘ, mul_add, ← mul_assoc, r.o, zero_mul, add_zero,
      r.id, ← cast_mulVec_cast] at hz⟩
  obtain ⟨τ, hTauMem, j, w, hTau15, hHomog12, hLtBound2, hTauProperty⟩ := exists_rational_approx_pow_stabilizer r mk M0 c hx hThetaAtT hXCondition.1 hXProperty pd (s := v * s * v') (s' := v * s' * v')
    (by rw [mul_assoc, mul_assoc v s', ← mul_assoc v', hReverseMulOne, one_mul, mul_assoc, ← mul_assoc s, i, one_mul, hMulInv12])
    ((hLift35.mul as).mul (hLift35.inv2 hMulInv12)) (fun z m hz => by
      obtain ⟨u, mu, rfl⟩ := hFixedKernelProperty z m hz
      refine ⟨by rw [mulVec_mulVec, mul_assoc, hReverseMulOne, mul_one, ← mulVec_mulVec, ((h u mu.1).2 mu.2).1], fun z' m' hz' => ?_⟩
      obtain ⟨u', mu', rfl⟩ := hFixedKernelProperty z' m' hz'
      rw [← hVCondition.1.monoElt, ((h u mu.1).2 mu.2).2 u' mu'.1 mu'.2, mulVec_zero]) e
  exact ⟨τ, hTauMem, j, v, v', w, hTau15, hMulInv12, hLift35, coordWeight.trans_lt d2, hHomog12, hLtBound2, by rw [hTauProperty, conj_pow3 hMulInv12 hReverseMulOne]⟩

omit [Fact l.Prime] in
theorem mem_baseChange_fixed_iff_mulVec_eq {K : Type} [Field K] [CharZero K] {U : RationalSubspace D.n} (h : ∀ x, x ∈ U ↔ π *ᵥ x = x) {z : Vec2 D.n K} :
    z ∈ Submodule.span K ((fun (x : Vec2 D.n ℚ) i => (x i : K)) '' (U : Set _)) ↔ ratMatrixCastHom K π *ᵥ z = z :=
  ⟨fun m => (Submodule.span_le (p := LinearMap.eqLocus (ratMatrixCastHom K π).mulVecLin LinearMap.id)).2 (by
    rintro _ ⟨x, m, rfl⟩; exact (cast_mulVec_cast π x).trans (by rw [(h x).1 m]; rfl)) m,
    fun e => mem_span_iff_functionals.2 fun φ => (h _).2 (by rw [← dual_comp_cast_mulVec, e])⟩

omit [Fact l.Prime] in
theorem unipotent_approximation_input (overflow_le_bucket_capacity : F.SpecialLieStructure) (minLie : F.MinimalLieDomainProperties) (rowSchedule : adInCongruenceSpan) (gatherAt : Siegel2.AdaptedPolynomialBasis) (routing_lower_bound : Siegel2.GramDeterminantBounds) : UnipotentApproximationInput := by
  intro D U y l _ M Z₀ ht M0 c mZ hSmulMem6 ε₀ e₀
  have p0 := (Fact.out : l.Prime).pos
  obtain ⟨π, π', r, mU, hProjectionCondition⟩ := exists_projection_pair overflow_le_bucket_capacity minLie ht
  have progression2 := r.map ℚ_[l]
  have ny := (r.map ℝ).left_combined_of_linear_input (killing_det_ne_zero D.mem) (y := y) fun x => (mem_baseChange_fixed_iff_mulVec_eq mU).1 (ad_mulVec_mem_of_generators ht.1.2.2 _ ((mem_baseChange_fixed_iff_mulVec_eq mU).2 ((r.map ℝ).pp x)))
  obtain ⟨C, hC⟩ : ∃ C : Submonoid (SquareMatrix D.n ℚ_[l]), ∀ g, g ∈ C ↔
      g ∈ closure (correctedSubmonoid D.L (ratMatrixCastHom ℚ_[l] π) (ratMatrixCastHom ℚ_[l] π') (modular_uniform_below_budget l D M) : Set (SquareMatrix D.n ℚ_[l])) :=
    ⟨(correctedSubmonoid D.L _ _ (modular_uniform_below_budget l D M)).topologicalClosure, fun _ => Iff.rfl⟩
  obtain ⟨ε, e, e1, hNearOneMemC⟩ : ∃ ε > 0, ε ≤ 1 ∧ ∀ g, MixedShimura2 D.L (ratMatrixCastHom ℚ_[l] π) (ratMatrixCastHom ℚ_[l] π') g → ‖g - 1‖ < ε → g ∈ C := by
    obtain ⟨ε, e, H⟩ := exists_nbhd_approx_by_congruence (l := l) r M0 fun x m => rowSchedule D U y π π' ht r mU hProjectionCondition x ((mU x).2 m)
    refine ⟨min ε 1, lt_min e one_pos, min_le_right _ _, fun g a d => (hC g).2 (Metric.mem_closure_iff.2 fun ε' e' => ?_)⟩
    obtain ⟨g', ⟨_, ⟨γ, m, rfl⟩, k⟩, d'⟩ := H g a (d.le.trans (min_le_left _ _)) ε' e'
    exact ⟨g', ⟨_, ⟨_, intCast_mem_residues_of_congruence p0 m, (E.LevelThreeApproximation.ratCast_intCast_eq_cast γ).symm⟩, k⟩, by rwa [dist_comm, dist_eq_norm]⟩
  have hInverseMemC : ∀ g g', MixedShimura2 D.L (ratMatrixCastHom ℚ_[l] π) (ratMatrixCastHom ℚ_[l] π') g → ‖g - 1‖ < ε → g * g' = 1 → g' ∈ C := fun g g' a d i => by
    obtain ⟨_, i', -, n'⟩ := exists_inverse_norm_le_one (d.trans_le e1)
    rw [← left_inv_eq_right_inv (mul_eq_one_comm.1 i) i'] at n'
    refine hNearOneMemC g' (a.inv2 i) ?_
    rw [norm_sub_rev, show 1 - g' = (g - 1) * g' by rw [sub_mul, i, one_mul]]
    exact (hProd5 n' _).trans_lt d
  have main : ∀ Z, ratMatrixCastHom ℚ_[l] π *ᵥ Z = Z → IsNilpotent (ad D.L ℚ_[l] Z) → IsNilpotent.exp (ad D.L ℚ_[l] Z) ∈ C := fun Z mZ nil => by
    obtain ⟨h, li, t, hTProperty⟩ := exists_grading_element_of_nilpotent D.mem progression2 mZ nil
    obtain ⟨a, haMem16, ha⟩ := exists_regular_element_of_nondegenerate progression2.uniform_points_of_bounds (fun y m k => eq_zero_of_killing_nondegenerate (killing_det_ne_zero D.mem) fun x => by
      rw [← progression2.mem_hom_iff_intertwines.1 m, ← progression2.bounded_generated_field_properties, killing_symm]; exact k _ ⟨_, rfl⟩) (h := ratMatrixCastHom ℚ_[l] π *ᵥ h) ⟨_, rfl⟩
    obtain ⟨k, hk⟩ := (eventually_norm_pow_mul_lt (l := l) ‖a‖ one_pos).exists
    have t0 : (l : ℚ_[l]) ^ k ≠ 0 := pow_ne_zero k relativeMass
    have hAdPowEqOnFixed : ∀ (j : ℕ) b, ratMatrixCastHom ℚ_[l] π *ᵥ b = b → ad D.L ℚ_[l] (ratMatrixCastHom ℚ_[l] π *ᵥ h) ^ j *ᵥ b = ad D.L ℚ_[l] h ^ j *ᵥ b := fun j => by
      induction j with
      | zero => simp
      | succ j ih => intro b m; rw [pow_succ, pow_succ, ← mulVec_mulVec, ← mulVec_mulVec, progression2.act' li.1 m, ih _ (progression2.monoElt li.1 m)]
    have hWeightAction : ∀ (s : SquareMatrix D.n ℚ_[l]) (u : ℚ_[l]), harm D.L s → (∀ k, ∀ w ∈ LaurentPoly (ad D.L ℚ_[l] h) k, s *ᵥ w = u ^ k • w) →
        MixedShimura2 D.L (ratMatrixCastHom ℚ_[l] π) (ratMatrixCastHom ℚ_[l] π') s := fun s u as hs => ⟨as, matrix_ext_of_eigenspaces_top t fun k w m => by
      rw [← mulVec_mulVec, ← mulVec_mulVec, hs k w m, mulVec_smul]
      exact hs k _ (mem_eigenspace_iff3.2 (by rw [mulVec_mulVec, li.1, ← mulVec_mulVec, mem_eigenspace_iff3.1 m, mulVec_smul])), ext_iff_mulVec.2 fun x => by
      rw [← mulVec_mulVec, hs 0 _ (mem_eigenspace_iff3.2 (by rw [mulVec_mulVec, li.2]; simp)), zpow_zero, one_smul]⟩
    obtain ⟨s, as, hs⟩ := exists_aut_scaling_eigenspaces t (relativeMass (l := l))
    obtain ⟨s', hInverseCondition, hs'⟩ := exists_aut_scaling_eigenspaces t (inv_ne_zero (relativeMass (l := l)))
    have i : s * s' = 1 := matrix_ext_of_eigenspaces_top t fun k w m => by
      rw [← mulVec_mulVec, hs' k w m, mulVec_smul, hs k w m, smul_smul, ← _root_.mul_zpow, inv_mul_cancel₀ relativeMass, _root_.one_zpow,
        one_smul, one_mulVec]
    have hWeightActionWithInverse : ∀ (s s' : SquareMatrix D.n ℚ_[l]) (u : ℚ_[l]), s * s' = 1 → harm D.L s → (∀ k, ∀ w ∈ LaurentPoly (ad D.L ℚ_[l] h) k, s *ᵥ w = u ^ k • w) →
        ∃ j, 0 < j ∧ s ^ j ∈ C := fun s s' u i as hs => by
      obtain ⟨τ, m, j, v, v', w, hTau15, hMulInv12, hLift35, coordWeight, hHomog12, hLtBound2, e2⟩ := exists_rational_approx_conj_pow r (R.finite_order_congruent_four_eq_id gatherAt routing_lower_bound _) M0 c ht.1.1 ny i (hWeightAction s u as hs)
        (Submodule.smul_mem _ ((l : ℚ_[l]) ^ k) haMem16) (by rw [norm_smul, norm_pow]; exact hk.le) (fun b hBCondition => by
          simp only [ad_smul, smul_mulVec, mulVec_smul, smul_eq_zero_iff_right t0]
          refine ⟨(ha b hBCondition).1, fun z => ⟨?_, ((ha b hBCondition).2 z).2⟩⟩
          obtain ⟨j, hj⟩ := ((ha b hBCondition).2 z).1
          rw [hs 0 b (mem_eigen_zero_of_pow_mulVec_zero t j (hAdPowEqOnFixed j b (progression2.mem_hom_iff_intertwines.1 hBCondition) ▸ hj)), zpow_zero, one_smul]) e
      obtain ⟨w', hWProperty, -⟩ := exists_inverse_norm_le_one (hLtBound2.trans_le e1)
      have := C.mul_mem (hInverseMemC v v' hLift35 coordWeight hMulInv12) (C.mul_mem (C.mul_mem ((hC _).2 (subset_closure ⟨_, ⟨τ, m, rfl⟩,
        e2 ▸ ((hLift35.mul ((hWeightAction s u as hs).pow j)).mul (hLift35.inv2 hMulInv12)).mul hHomog12, 1, IsSmallCentralElement.one2, (mul_one _).symm⟩)) (hInverseMemC w w' hHomog12 hLtBound2 hWProperty))
        (hNearOneMemC v hLift35 coordWeight))
      rw [e2, mul_assoc _ w, hWProperty, mul_one, mul_assoc _ v', mul_eq_one_comm.1 hMulInv12, mul_one, ← mul_assoc, mul_eq_one_comm.1 hMulInv12,
        one_mul] at this
      exact ⟨j, hTau15, this⟩
    obtain ⟨j, hTau15, hSPowMemC⟩ := hWeightActionWithInverse s s' _ i as hs
    obtain ⟨j', hInvExponent, hInversePowMemC⟩ := hWeightActionWithInverse s' s _ (mul_eq_one_comm.1 i) hInverseCondition hs'
    have e2 : ∀ i : ℕ, s ^ i *ᵥ Z = (l : ℚ_[l]) ^ (2 * i) • Z := fun i => by
      induction i with
      | zero => simp
      | succ i ih => rw [pow_succ s, ← mulVec_mulVec, hs 2 Z hTProperty, mulVec_smul, ih, smul_smul, zpow_ofNat, ← pow_add, add_comm, mul_add]
    obtain ⟨N, hN⟩ := eventually_atTop.1 (eventually_norm_pow_mul_lt (l := l) ‖Z‖ (lt_min e (pow_pos (hrZeroCond (l := l)) 2)))
    have d := hN (2 * (j * j' * N)) ((Nat.le_mul_of_pos_left N (mul_pos hTau15 hInvExponent)).trans (Nat.le_mul_of_pos_left _ two_pos))
    rw [← norm_pow, ← norm_smul, ← e2] at d
    obtain ⟨h1, h2, -⟩ := exp_ad_mem_and_estimates (L := D.L) (progression2.mem_hom_iff_intertwines.2 (by rw [e2, mulVec_smul, mZ])) (d.le.trans (min_le_right _ _))
    have m1 := hNearOneMemC _ (stabilizer_of_exp_subspace h1 fun x m => progression2.ad_mem_of_fixed (progression2.mem_hom_iff_intertwines.1 m)) (h2.trans_lt (d.trans_le (min_le_left _ _)))
    have hPowMulPowOne := pow_mul_pow_eq_one (j * j' * N) i
    rw [(isAut_pow as _).ad_mulVec_eq_conj hPowMulPowOne, exp_conj_nilpotent nil hPowMulPowOne] at m1
    have hSPowIterMemC := C.pow_mem hSPowMemC (j' * N)
    have hInversePowIterMemC := C.pow_mem hInversePowMemC (j * N)
    rw [← pow_mul, ← mul_assoc] at hSPowIterMemC hInversePowIterMemC
    rw [mul_comm j'] at hInversePowIterMemC
    have := C.mul_mem hInversePowIterMemC (C.mul_mem m1 hSPowIterMemC)
    rwa [mul_assoc _ (s' ^ _), mul_eq_one_comm.1 hPowMulPowOne, mul_one, ← mul_assoc, mul_eq_one_comm.1 hPowMulPowOne, one_mul] at this
  obtain ⟨N, hN⟩ := (eventually_norm_pow_mul_lt (l := l) ‖IsNilpotent.exp (ad D.L ℚ_[l] Z₀)‖ e₀).exists
  obtain ⟨Z, rfl⟩ : ∃ Z, Z₀ = (l : ℚ_[l]) ^ N • Z := ⟨_, (smul_inv_smul₀ (pow_ne_zero N relativeMass) _).symm⟩
  have nil : IsNilpotent (ad D.L ℚ_[l] Z) := by
    have := hSmulMem6.smul ((l : ℚ_[l]) ^ N)⁻¹
    rwa [ad_smul, inv_smul_smul₀ (pow_ne_zero N relativeMass)] at this
  have hExpPowEq : ∀ m : ℕ, IsNilpotent.exp (ad D.L ℚ_[l] Z) ^ m = IsNilpotent.exp (ad D.L ℚ_[l] ((m : ℚ_[l]) • Z)) := fun m => by
    rw [ad_smul]
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ, ih, Nat.cast_succ, add_smul, one_smul, IsNilpotent.exp_add_of_commute ((Commute.refl _).smul_left _)
        (nil.smul _) nil]
  rw [← Nat.cast_pow, ← hExpPowEq] at hN ⊢
  obtain ⟨_, d, _, ⟨α, m, rfl⟩, a, ζ, z, rfl⟩ := mem_closure_iff_nhds.1 ((hC _).1 (main Z (smul_right_injective _ (pow_ne_zero N (relativeMass (l := l)))
    ((mulVec_smul _ _ _).symm.trans ((mem_baseChange_fixed_iff_mulVec_eq mU).1 mZ))) nil)) _ (Metric.tendsto_nhds.1 ((continuous_pow (l ^ N)).tendsto _) ε₀ e₀)
  obtain ⟨-, ζ', z', i⟩ := z.inv2
  obtain ⟨β, hBetaMem, eβ⟩ := (modular_uniform_below_budget l D M).pow_mem ⟨α, m, rfl⟩ (l ^ N)
  have hBetaPowProperty := eβ ▸ a.pow (l ^ N)
  have inj : Function.Injective (ratMatrixCastHom (n := D.n) ℚ_[l]) := Matrix.map_injective Rat.cast_injective
  have b1 : β * π = π * β := inj (by rw [map_mul, map_mul, hBetaPowProperty.2.1])
  have hBetaMulPiEq : β * π' = π' := inj (by rw [map_mul, hBetaPowProperty.2.2])
  obtain ⟨-, β', -, hBetaInverse, -⟩ := (mem_congruence_iff2 p0).1 hBetaMem
  refine ⟨β, hBetaMem, fun x k => by rw [← (hProjectionCondition x).1 k, mulVec_mulVec, hBetaMulPiEq], Submodule.eq_of_le_of_finrank_eq (by
    rintro _ ⟨x, k, rfl⟩
    exact (mU _).2 (by rw [mulVecLin_apply, mulVec_mulVec, ← b1, ← mulVec_mulVec, (mU x).1 k])) (finrank_map_eq_of_injective_on fun x _ k => by
      rw [← one_mulVec x, ← mul_eq_one_comm.1 hBetaInverse, ← mulVec_mulVec, k, mulVec_zero]), (norm_lt_iff_entries e₀).1 ?_⟩
  rw [Set.mem_setOf_eq, dist_eq_norm, Commute.mul_pow (z.2.2 _ a), eβ] at d
  generalize IsNilpotent.exp (ad D.L ℚ_[l] Z) ^ l ^ N = G at d hN
  rw [show toPadicSquareMatrix β - G = (ratMatrixCastHom ℚ_[l] β * ζ ^ l ^ N - G) * ζ' ^ l ^ N + G * (ζ' ^ l ^ N - 1) by
    rw [sub_mul, mul_assoc, pow_mul_pow_eq_one _ i, mul_one, mul_sub, mul_one, sub_add_sub_cancel]; rfl]
  refine (norm_add_le_max _ _).trans_lt (max_lt ((hProd5 (pow_mem (S := unitBallSubring D.n l) z'.inv2.1 _) _).trans_lt d)
    ((norm_mul_le _ _).trans_lt (lt_of_le_of_lt ?_ hN)))
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right ((norm_pow_prime_pow_sub_one_le2 z'.2.1 N).trans (pow_le_pow_of_le_one hrZeroCond.le trace_duality_and_real_span.le N.le_succ)) (norm_nonneg _)

end PureShimura2.EffectiveLieBound.A
