/- Reading edition
Combines parallel transport uniqueness, pullback compatibility, finiteness and reduction
inputs into a single assembled statement, whose precise content depends on the named
hypotheses.
-/

import P.PureShimura.H.HeightBoundFromImportedInputs
import P.SpecialPoints.Q.QuantitativeReductionSizeBounds
import P.PureShimura.H.HeightBoundStatementInterfaces
import P.PureShimura.F.FrobeniusDataFromAnalyticInputs
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds2.QuantitativeReduction.TenVarPoly]
set_option autoImplicit false
noncomputable section
namespace PureShimura2.TangentSymplecticCorrespondence.Db
open Matrix PureShimura2.LatticeModel PureShimura2.LatticeModel.Witness PureShimura2.LatticeModel.TriBits PureShimura2.LatticeModel.K Filter Topology
open PureShimura2.LatticeModel.A hiding coe_add_le_add2
open normProduct (IsBoundedIsogeny translateWitt ratMatrixToComplex)
open MvPolynomial (eval aeval)
theorem main_reduction_assembly4 (ty : ParallelTransportUnique) (nat : TransportCompatibleWithPullback) (fb : FrobeniusStructureUnique) (idealUnit : FiniteGrowthAlgebra.automorphismDecompStatement) (output : boundedFiberWitnesses) (red : LatticeModel.IsogenyRelationAxioms) (gatherAt : AdaptedPolynomialBasis) (fd : F.FiniteCompatibleSubspacesAtLevel) (overflow_le_bucket_capacity : F.SpecialLieStructure)
    (rk : HasLocalProductExpansion.WeakSpecialTranscendenceBound) : compatibleWeightImplication := by
  intro grp rat hInitialEstimate hIntegralMatrix hMatrixInput hFlagConstruction _ hEvalBounded pos line bal hAuxInput hFinalInput D C g s
  obtain ⟨c1, c0, h1⟩ := frobeniusData_of_inputs ty nat hIntegralMatrix fb idealUnit output red D C g s
  obtain ⟨c2, -, h2⟩ := grp D C g s
  obtain ⟨finiteness_branch_of_auxiliary_results, -, h3⟩ := rat D C g s
  obtain ⟨initialThreshold, -, h4⟩ := hInitialEstimate D C g s
  obtain ⟨positivityThreshold, -, h5⟩ := pos D C g s
  obtain ⟨linearThreshold, -, hLinearEstimate⟩ := line D C g s
  obtain ⟨balanceThreshold, -, h7⟩ := bal D C g s
  refine ⟨c1 + c2 + finiteness_branch_of_auxiliary_results + initialThreshold + positivityThreshold + linearThreshold + balanceThreshold, by omega, fun p _ e q l U t Λ P b γ η j ge ad bs pp _ us => ?_⟩
  classical
  have E := h1 p e q (by omega)
  obtain ⟨-, r1, -⟩ := h3 p e q (by omega) P b γ bs
  have hInitialCondition := (h4 p e q (by omega)).1
  obtain ⟨-, hPositiveAux, hPositiveCriterion⟩ := h5 p e q (by omega)
  obtain ⟨hBaseCondition, shifted_power_root_bound⟩ := base_rel_of_expansion E bs
  have hIdentityCondition := (hPositiveCriterion P 1 hBaseCondition).1 _ _ _ _ shifted_power_root_bound
  rw [inv_one, Matrix.one_mul] at hIdentityCondition
  obtain ⟨fl, hFlagProperty, -⟩ := hFlagConstruction D e.toTaggedSlotIndex U t P.y Λ P.E ⟨ge, hIdentityCondition, ad⟩
  obtain ⟨i, G, gi, hBalanceWitness⟩ := h7 p e q (by omega) P 1 hBaseCondition
  obtain ⟨J, hJMem, rfl⟩ := E.levelProduct.1 ((r1 η j pp.1).2 pp.2.1).1
  have hPowersAndInverse : ∀ n, J ^ n * J⁻¹ ^ n = 1 ∧ isLatticeAutomorphism e.H ⊤ (J ^ n) ∧ isLatticeAutomorphism e.H ⊤ (J⁻¹ ^ n) := fun n =>
    have u := (E.isAut_unipotent_real (.id _) (pow_mem hJMem n)).1
    inv_pow' J n ▸ ⟨mul_nonsing_inv _ (bounded_det2 u), u, nonsing_inv u⟩
  have st : ∀ n, 0 < n → HasLocalProductExpansion P (η ^ n) (netParams e J ^ n) := fun n h => by
    induction n, h using Nat.le_induction with
    | base => simpa using pp.1
    | succ n _ ih => rw [pow_succ, pow_succ]; exact ((r1 _ _ ih).1 _ _ pp.1).1
  have : ∀ a b, (p : e.W) ∣ ((J - 1) ^ e.s.N) a b := fun a b => Ideal.mem_span_singleton.1 (E.hMax2 ▸ fun u => by
    have := pp.2.2 a b
    rw [← map_one (netParams e), ← map_sub, ← map_pow] at this
    exact this.not_ge ((map_one e.v.ν).ge.trans (dvd_iff_valuation_le4.1 ((u.map e.ι).dvd (a := 1)))))
  choose M₀ m0 using this
  choose M₁ m1 using wittVariables (M := of M₀) (Matrix.ext m0)
  obtain ⟨ε, ε0, hEpsilonStrictMono, M, hM⟩ : ∃ ε : ℕ → ℕ, (∀ n, 0 < ε n) ∧ StrictMono ε ∧ ∃ M : ℕ → SquareMatrix e.s.N e.w.V, ∀ n,
      1 + (p : e.w.V) ^ (n + 2) • M n = (J⁻¹ ^ ε n).map e.ι := ⟨fun n => p ^ (n + 1 + e.s.N * (n + 1 + 1)), fun _ => pow_pos fact_prime.pos _,
    fun a b h => Nat.pow_lt_pow_right fact_prime.one_lt (by nlinarith), fun n => (-(M₁ (n + 1) * J⁻¹ ^ p ^ (n + 1 + e.s.N * (n + 1 + 1)))).map e.ι,
    fun n => by
      have := (hPowersAndInverse (p ^ (n + 1 + e.s.N * (n + 1 + 1)))).1
      rw [m1, add_mul, one_mul, smul_mul_assoc] at this
      conv_rhs => rw [eq_sub_of_add_eq this]
      exact Matrix.ext fun a b => by simp [one_apply, apply_ite e.ι, sub_eq_add_neg]⟩
  have hSpanBound := (E.K ⊤).hRelation3 _ _ E.v.2 (Ideal.mem_span_singleton_self _)
  have hLocalInput := L.compatible_of_admissible ge.1
  obtain ⟨N, hNCondition⟩ := (overflow_le_bucket_capacity D U P.y hLocalInput).1
  obtain ⟨v, hvWitness⟩ := ((overflow_le_bucket_capacity D U P.y hLocalInput).2.1 N).1 hNCondition
  obtain ⟨c, PP, cp, gatherAt⟩ := gatherAt D
  have fin := PP.finite_toSet.biUnion fun P' _ => fd D P' c N cp
  have lv : Transfer4.logT p 3 := ⟨three_pos, dvd_rfl, K.finiteness_branch_of_auxiliary_results E.monic_relation_bound⟩
  have lc : ∀ {Λ} {Z : Vec2 e.s.N e.w.V}, ActiveKeysBounded e.H e.μ Λ Z → ActiveKeysBounded e.H e.μ Λ (e.w.V.subtype ∘ Z) := fun h i n => h i fun z =>
    n (congrArg Subtype.val z)
  have ln : ∀ {Λ} {Z : Vec2 e.s.N e.w.V}, ActiveKeysBounded e.H e.μ Λ Z → isLatticeAutomorphism e.H ⊤ (ex e.H Z) ∧ isLatticeAutomorphism e.H ⊤ (ex e.H (-Z)) ∧ ex e.H Z * ex e.H (-Z) = 1 ∧
      intCast_mulVec_eq e (ex e.H Z) = ex e.H (e.w.V.subtype ∘ Z) ∧ intCast_mulVec_eq e (ex e.H (-Z)) = ex e.H (-(e.w.V.subtype ∘ Z)) := fun h =>
    ⟨lattice_automorphism_top (hSpanBound.exp_isLatticeAutomorphism h), lattice_automorphism_top (hSpanBound.exp_isLatticeAutomorphism fun i n => h i (neg_ne_zero.1 n)), mul_eq_one_comm.1 (hSpanBound.ex_neg_mul_ex h), hSpanBound.map_ex _ _, hSpanBound.map_ex _ _⟩
  obtain ⟨n, n', lt, Z₀, t₀, z0, t0, H⟩ := eq_zero_of_zsmul_eq_zero hAuxInput E.v hSpanBound Λ G gi M (fun n => (hM n).symm ▸ map_ringHom2 (hPowersAndInverse _).2.2 _) fun I => by
    choose R hrZeroCond r using rel (C := C) rk i I
    refine ⟨∏ V ∈ fin.toFinset, R V, Finset.prod_ne_zero_iff.2 fun V _ => hrZeroCond V, fun n Z ev z d f => ?_⟩
    rw [hM] at f
    have s := st _ (ε0 n)
    have ga := mem_auxGenerators_of_mem_admissible s.1
    obtain ⟨d', β, cd, hk, k, shifted_power_root_bound⟩ : ∃ d β, Nat.Coprime d p ∧ IsBoundedIsogeny D D d β ∧ auxWidth p β * η ^ ε n ∈ levelCongruenceSet D p 3 ∧ ∃ P' ∈ PP, D.IntegralChangeOfBasis P' c (translateWitt β P.y) := by
      obtain ⟨-, d, α, cd, u, k⟩ := (h2 p e q (by omega)).2.2.1 _ ga
      obtain ⟨γ', g, P', m, r⟩ := gatherAt _ ((admissible_inv u).2.1.2 _ hIdentityCondition.1)
      exact ⟨1 * d, _, (one_mul d).symm ▸ cd, isogeny_trans (height_of_mem_congruence g) (admissible_inv u), by
        rw [adelic_map_mul, mul_assoc, ← padic_inv_eq_of_admissible u]; exact levelSet_mul_mem (levelSet_three_of_mem_closure E.monic_relation_bound (mem_closure_of_mem_level3 g)) k, P', m, by rw [rational_action_mul, mulVec_castInt_eq]; exact r⟩
    obtain ⟨n1, hIndexCondition, hIndexBound, -⟩ := L.lie_domain_transport_by_isomorphism2 D D β U P.y (Q.hom_of_projective_height hk) hLocalInput
    have am : D.IsAdmissibleExtension (U.map β.mulVecLin) (translateWitt β P.y) := ⟨n1.1, n1.2.1, map_real_span_mem β ge.1.2.2⟩
    have hCompatibleLift : HasCompatibleGaloisLift (P.rightMulA (η ^ ε n)) 1 := by
      obtain ⟨-, ⟨h, m, -, f, mk⟩, -⟩ := bs
      obtain ⟨c, G, x, exists_periodGraph⟩ := E.exists_periodGraph mk
      obtain ⟨⟨c', x', h', a⟩, b⟩ := E.hk P c _ _ exists_periodGraph.2.1 _ s.1
      obtain ⟨k, hkCondition, hkRelation, hkLower⟩ := b _ _ _ a
      obtain ⟨w, j, G', rfl, hFirstCond, hWitness⟩ := E.exists_chart_after_hecke_twist exists_periodGraph s.1 a
      obtain rfl := (E.eq_of_heightBound a hWitness.2.1 ResiduallyEqual.refl2).2
      obtain ⟨h, m', rfl⟩ := E.levelProduct.1 m
      rw [← map_mul] at a hkLower
      exact ⟨isUnit_one, c', _, (h * j).map e.ι, (map_ringHom2 (E.isAut_unipotent_real (.id _) (mul_mem m' hFirstCond)).1 _).1, fun u v o => Subtype.ext (weightLowerTriangular_of_mul_right (k := complexMatrixEmbedding e (netParams e (h * j))) hkRelation
        (bounded_det2 (E.isAut_unipotent_real (e.K.subtype.comp e.W.subtype) (mem_top4 hkCondition)).1).isRegular (by rw [← hkLower]; exact isWeightTriangular_map f e.K.subtype) u v o), by rwa [one_mul]⟩
    have rp' : HasLocalFactorNetwork 3 1 (P.rightMulA (η ^ ε n)) (translateWitt β P.y) (P.E * ratMatrixToComplex β⁻¹) := ⟨one_mem_levelSet, auxWidth p β * (P.a * η ^ ε n), by rwa [bs.1, one_mul], by
      rw [mul_one]; exact eq_modularAction _ cd hk⟩
    choose Y hY using d
    have y : ActiveKeysBounded e.H e.μ Λ ((p : e.w.V) • Y) := fun i n => z i (hY i ▸ mul_ne_zero (pow_ne_zero 2 projection_zero_of_neg_eigenvector) (right_ne_zero_of_mul n))
    have hDivisibleCriterion : ∀ {Z : Vec2 e.s.N e.w.V}, ActiveKeysBounded e.H e.μ Λ Z → (∀ i, (p : e.w.V) ∣ Z i) → Condition e 1 (e.w.V.subtype ∘ Z) := fun h d =>
      ⟨(pow_three _).trans ((hSpanBound.map e.w.V.subtype).degree_blockSum_ge (lc h) (lc h) (lc h)), fun i => (dvd_iff_valuation_le4.1 (d i)).trans_eq (valuation_p2.trans (pow_one _).symm)⟩
    have hYCriterion := hDivisibleCriterion y fun i => dvd_mul_right _ _
    obtain ⟨T, hTWitness⟩ := ((hPositiveCriterion _ 1 hCompatibleLift).2 _ (hDivisibleCriterion z fun i => hY i ▸ (dvd_pow_self _ two_ne_zero).mul_right _)).1
    obtain ⟨y', F', hPairWitness⟩ := (hPositiveAux 3 1 _ _ _ lv rp').2.1 T hTWitness.1.1 (let ⟨_, _, _, _, _, _, a, _⟩ := formRelated_exists_witness hTWitness.1; a.2.1)
    obtain ⟨w, lw⟩ := ((hMatrixInput D _ _ _ ((hPositiveCriterion _ 1 hCompatibleLift).1 _ _ _ _ rp')).2.2.2.2 _ hYCriterion.1).1
    obtain ⟨i₀, -, li⟩ := hLinearEstimate p e q (by omega) 3 1 _ 1 _ _ _ w lv hCompatibleLift rp' hYCriterion lw
    choose S s1 s2 using fun a => li 1 (C.θ 3 · a) ⟨(C.base 3 three_pos dvd_rfl).1.holomorphic a, fun y _ => (Q.theta_val_le_max e.v y a).trans_eq (pow_one _).symm,
      fun _ _ _ _ s h => (congrFun h a).trans (by simp)⟩
    obtain ⟨localValue, v1⟩ := Q.exists_eval_at_prime_pow hEvalBounded e.toLoc 0
    replace s2 := fun a => s2 a localValue T y' F' (by
      rwa [show (localValue .X).1 • e.w.V.subtype ∘ ((p : e.w.V) • Y) = e.w.V.subtype ∘ Z from funext fun i =>
        show (localValue .X).1 * ((p : e.w.V) * Y i).1 = (Z i).1 by rw [v1, hY, zero_add, pow_one, sq, mul_assoc]; rfl]) hPairWitness
    have ws : ∀ᶠ z in 𝓝 (0 : ℂ), w z ∈ D.subspaceSlice (U.map β.mulVecLin) 0 := lw.2.mono fun a u => (hIndexCondition.trans (schemeBound_eq_zero_of_admissible am)).subset
      ⟨translateWitt β⁻¹ (w a), fl ⟨_, fun i n => lc y i (right_ne_zero_of_mul n), productCoeff_zero_iff_frame.1 ((hMatrixInput D _ _ _ (productCoeff_zero_iff_frame.2 u)).2.2.2.1 _ _
        (ex e.H (-(a • e.w.V.subtype ∘ ((p : e.w.V) • Y))) * P.E) (admissible_inv hk) (by
        rw [inv_one, Matrix.one_mul]; exact Matrix.mul_assoc _ _ _))⟩, (rational_action_mul _ _ _).symm.trans (by rw [admissible_mul_inv hk, rational_action_one])⟩
    have t0 := (s2 i₀).1.2.1
    have hScaledEval := copyIndex_activeKeysBounded (e := e.toLoc) (Λ := ⊤) (w := fun k => p * ev (.X k)) fun _ _ => trivial
    obtain ⟨t1, t2⟩ := hBalanceWitness ev (T.survives (netParams e (J⁻¹ ^ ε n))) y' (complexMatrixEmbedding e (netParams e (J⁻¹ ^ ε n)) * F') ⟨by
      have := (hInitialCondition _ _ s.2.2).2.2.2.1 (netParams e (J⁻¹ ^ ε n))
      rw [mulLeft_mulLeft, ← map_pow, ← map_mul, mul_eq_one_comm.1 (hPowersAndInverse _).1, map_one, mulLeft_one2] at this
      exact E.trans (hInitialCondition _ _ this).1 ((hInitialCondition _ _ hTWitness.1).2.2.2.1 _), by
      have := productCoeff_zero_iff_frame.1 ((hMatrixInput D _ _ _ (productCoeff_zero_iff_frame.2 hTWitness.2)).2.1 (intCast_mulVec_eq e _) (map_ringHom2 (bounded_mul4 (bounded_mul4 (ln hScaledEval).2.1 (map_ringHom2 (hPowersAndInverse _).2.2 _)) (ln z).1) _).1 (isWeightTriangular_map f _))
      have id : intCast_mulVec_eq e (ex e.H (-copyIndex e.toLoc fun k => p * ev (.X k)) * (J⁻¹ ^ ε n).map e.ι * ex e.H Z) * ex e.H (-(e.w.V.subtype ∘ Z)) =
          ex e.H (-(e.w.V.subtype ∘ copyIndex e.toLoc fun k => p * ev (.X k))) * complexMatrixEmbedding e (netParams e (J⁻¹ ^ ε n)) := by
        rw [← (ln z).2.2.2.2, ← map_mul, mul_assoc, (ln z).2.2.1, mul_one, map_mul, (ln hScaledEval).2.2.2.2]
        rfl
      rw [inv_one, Matrix.one_mul] at this
      rw [inv_one, Matrix.one_mul, show (∑ k, ((p : ℂ) * (ev (.X k)).1) • Pi.single (e.s.low k).1 1 : Vec2 e.s.N ℂ) = _ from
        eq_of_coordinates_agree (e := e.toLoc) (lc hScaledEval) fun k => congrArg Subtype.val (copyIndex_apply_low (w := fun k => p * ev (.X k)) k).symm]
      exact ⟨this.1, (congrArg (normProduct.Frame e.s T.y) ((Matrix.mul_assoc _ _ _).symm.trans ((congrArg (· * T.E) id).trans
        (Matrix.mul_assoc _ _ _)))).mp this.2⟩⟩ ⟨one_mem_levelSet, hPairWitness.2.imp fun a u => ⟨u.1, eq_left_mul u.2 _⟩⟩
    rw [map_prod]
    refine Finset.prod_eq_zero (fin.mem_toFinset.2 (shifted_power_root_bound.elim fun P' u => Set.mem_biUnion u.1 ⟨den E.monic_relation_bound hvWitness hk cd ga k fun a m => ?_, _, u.2, n1⟩))
      ((congrArg (eval · _) (funext fun j => (t2 _).symm)).trans (r _ _ am (hIndexBound.trans (hFlagProperty.symm.trans (Nat.card_congr ?_))) _ t1 fun F m s s0 => ?_))
    · induction ε n with
      | zero => rw [pow_zero, one_mulVec]; exact Submodule.subset_span ⟨a, m, rfl⟩
      | succ k ih =>
        rw [pow_succ', ← mulVec_mulVec]
        exact Submodule.span_le (p := (Submodule.span (HasBoundedProjectiveCoords p) (alpha_coroot p '' (U : Set (Vec2 D.n ℚ)))).comap η.mulVecLin).2
          (Set.forall_mem_image.2 fun a m => us a m) ih
    · exact ((e.s.low.subtypeEquiv (q := fun a => e.H.wt a.1 ∈ Λ) fun _ => Iff.rfl).trans ((Equiv.subtypeSubtypeEquivSubtypeInter _
        (e.H.wt · ∈ Λ)).trans (Equiv.subtypeEquivRight fun _ => and_congr_left' (weight_eq_neg_one_iff (e := e.toLoc)).symm))).symm
    have := Q.rel localValue s1 (.X i₀ * aeval (fun a => .C (s * C.θ 3 y' i₀) * .X a) F) (ws.mono fun a u => by
      rw [map_mul, MvPolynomial.eval_X, eval_aeval12]
      by_cases z : C.θ 3 (w a) i₀ = 0
      · simp [z]
      · exact mul_eq_zero_of_right _ (m _ ⟨_, div_ne_zero (mul_ne_zero s0 t0) z, w a, u, fun b => by simp; ring⟩))
    simp only [← fun a => (s2 a).2] at this
    rw [map_mul, MvPolynomial.eval_X, eval_aeval12, pow_one, div_self t0, one_mul] at this
    refine (congrArg (eval · F) (funext fun a => ?_)).trans this
    simp [mul_assoc, mul_div_cancel₀ _ t0]
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_lt (hEpsilonStrictMono lt)
  have hMapPowerEq : e.C (netParams e J) ^ (m + 1) = intCast_mulVec_eq e ((J ^ (m + 1)).map e.ι) := (map_pow ((complexMatrixEmbedding e).comp (netParams e)) J _).symm
  refine ⟨m + 1, m.succ_pos, hFinalInput e.toTaggedSlotIndex Λ _ _ (hMapPowerEq ▸ (map_ringHom2 (map_ringHom2 (hPowersAndInverse _).2.1 _) _).1) (fun _ => id) fun P h => eval_eq_zero_of_vanish_near z0 t0 P fun Z z d => ?_⟩
  obtain ⟨Z', W, z', w, f, f'⟩ := H Z z d
  rw [hM] at f f'
  have u := bounded_det2 (bounded_mul4 (bounded_mul4 (ln w).2.1 (map_ringHom2 (hPowersAndInverse (ε n')).2.2 e.ι)) (ln z').1)
  refine h _ ⟨lc z, _, lc z', ?_⟩
  rw [hMapPowerEq, ← (ln z).2.2.2.1, ← (ln z').2.2.2.2, ← map_mul, ← map_mul, ← nonsing_inv_mul_cancel_left _ (_ * _) u]
  refine isWeightTriangular_map (isWeightTriangular_mul (inv10 f' u) ?_) _
  rwa [← mul_assoc, ← mul_assoc, mul_assoc _ (ex _ Z'), (ln z').2.2.1, mul_one, mul_assoc (ex _ _), ← Matrix.map_mul, hm, add_assoc, pow_add,
    mul_assoc (J⁻¹ ^ _), mul_eq_one_comm.1 (hPowersAndInverse _).1, mul_one]
end PureShimura2.TangentSymplecticCorrespondence.Db
