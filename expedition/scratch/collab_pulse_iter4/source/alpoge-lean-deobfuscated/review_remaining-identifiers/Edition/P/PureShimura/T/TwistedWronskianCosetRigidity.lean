/- Reading edition
Establishes group closure and inverse cancellation for rational domain automorphisms,
proves vector uniqueness from row-updated determinants, and deduces level-three coset
rigidity from equality of twisted Wronskians.
-/

import P.PureShimura.W.WronskianSlashAndTwistedAutomorphy
import P.PureShimura.I.InverseGaloisMatchingProperties
import P.PureShimura.C.CayleyParametrizationOfDomain
import P.PureShimura.C.CayleyChartComplexProjectors

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura2.heightSubmodule.Q
open Matrix Complex PureShimura2.EntrywiseAnalyticAt PureShimura2.EntrywiseAnalyticAt.P PureShimura2.LinearGroup.Ab PureShimura2.H PureShimura2.heightSubmodule.P
open PureShimura2.L (cayley_param_bijection lie_domain_chart_structure canonical_heights_holds3)
open PureShimura2.LinearGroup (chartJetDet IsKilledByAd)
open PureShimura2.LinearGroup.FunctionalRelations (aevalTower_aeval_scaled)
open PureShimura2.FunctionalTranscendence.WronskianJacobian (matrixBlock)
variable {D : Datum2} {α β : SquareMatrix D.n ℚ}

theorem isUnit_det_of_equivariant (h : D.EquivariantBasisChanges D α) : IsUnit α.det := Ne.isUnit fun z =>
  (hZero5 h).1.1.ne_zero (((Rat.castHom ℝ).map_det _).symm.trans (by rw [z, map_zero]))
theorem equivariant_of_isUnit_det (u : IsUnit α.det) (h : L.harm D.L α) (m : ∀ y ∈ D.X, modularAction D α y ∈ D.X) : D.EquivariantBasisChanges D α :=
  ⟨(rank_of_isUnit _ ((isUnit_iff_isUnit_det _).2 u)).trans (Fintype.card_fin _), rfl, h, m⟩
theorem inv_act_act (h : D.EquivariantBasisChanges D α) (y : Vec2 D.n ℝ) : modularAction D α⁻¹ (modularAction D α y) = y := by
  rw [← action_mul4, nonsing_inv_mul _ (isUnit_det_of_equivariant h)]
  exact (congrArg (· *ᵥ y) L.realMatrix_one).trans (one_mulVec y)
theorem equivariant_mul (h : D.EquivariantBasisChanges D α) (h' : D.EquivariantBasisChanges D β) : D.EquivariantBasisChanges D (α * β) :=
  equivariant_of_isUnit_det (by rw [det_mul]; exact (isUnit_det_of_equivariant h).mul (isUnit_det_of_equivariant h')) (L.harm.mul h.2.2.1 h'.2.2.1) fun y m => by
    rw [action_mul4]; exact action_mem_domain h (action_mem_domain h' m)
theorem equivariant_inv (h : D.EquivariantBasisChanges D α) : D.EquivariantBasisChanges D α⁻¹ :=
  equivariant_of_isUnit_det (isUnit_nonsing_inv_det _ (isUnit_det_of_equivariant h)) (L.harm.inv2 h.2.2.1 (mul_nonsing_inv _ (isUnit_det_of_equivariant h))) fun y m => by
    obtain ⟨z, a, rfl⟩ := (L.basis_change_bijective_surjective h).2 m
    exact Set.mem_of_eq_of_mem (inv_act_act h z) a
theorem congruence_mulVec_fixed (C : D.ThetaFamilyData) {δ : IntGL D.n} (d : δ ∈ D.level2 3) {a : Vec2 D.n ℚ} (h : ∀ x ∈ D.X, IsKilledByAd D x a) : castMap2 δ *ᵥ a = a := by
  obtain ⟨n, A, -, n0, e, -⟩ := LinearGroup.exists_common_denominator_vec a a
  have k : δ.1 *ᵥ A = A := funext fun i => sub_eq_zero.1 (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs
    (((C.wf _ _ _ _ ((LinearGroup.correspondenceOfDatum C).one' base_point_mem_domain d)).2.2.2.2 (((δ.1 *ᵥ A - A) i).natAbs + 1) (Nat.succ_pos _) A).2 (fun x m => by
      rw [e, show countable_algebraicClosure_rat ((n : ℚ) • a) = (n : ℝ) • countable_algebraicClosure_rat a from funext fun i => by simp [countable_algebraicClosure_rat], mulVec_smul, h x m, smul_zero]) i)
    (Nat.lt_succ_self _))
  have := LinearGroup.int_cast_mulVec_rat δ.1 A
  rw [k, e, mulVec_smul] at this
  exact ((LinearGroup.evaluation_eq_and_mem_of_height_bounds n0).1 this).symm
theorem eq_of_det_updateRow_eq {n : ℕ} {J : SquareMatrix n ℂ} (h : J.det ≠ 0) {u v : Fin n → ℂ}
    (e : ∀ p, (J.updateRow p u).det = (J.updateRow p v).det) : u = v := by
  have k := mulVec_cramer Jᵀ u
  rw [show cramer Jᵀ u = cramer Jᵀ v from funext fun p => by rw [cramer_transpose_apply, cramer_transpose_apply, e],
    mulVec_cramer, det_transpose] at k
  exact (smul_right_injective _ h k).symm

theorem twisted_wronskian_coset_rigidity (cn : ProjectiveThetaImageInvariance) (wn : LinearGroup.WronskianNonvanishing) (sp : LinearGroup.BoundedSymplecticDiagonalization) : TorsionReductionRigidity := by
  intro D C c k w q α β ⟨⟨a, _⟩, _, a'⟩ ⟨⟨b, _⟩, _, b'⟩ x m e
  have B := (C.base 3 three_pos dvd_rfl).1
  have W := wn D 3 _ _ _ three_pos dvd_rfl B c
  have ho : ∀ i, D.IsHolomorphicAtIdentity (exceptionRateNNReal C i) := fun i => (B.holomorphic i).1
  obtain ⟨I, hI⟩ := (W x m).2
  have up : ∀ p f, chartJetDet c (Function.update (exceptionRateNNReal C ∘ I) p f) x =
      ((of fun i => aevalTower_aeval_scaled c (exceptionRateNNReal C (I i)) x).updateRow p (aevalTower_aeval_scaled c f x)).det := fun p f =>
    congrArg det (funext fun i => Function.apply_update (fun _ f => aevalTower_aeval_scaled c f x) (exceptionRateNNReal C ∘ I) p f i)
  have hAlphaBetaEq : ∀ i, aevalTower_aeval_scaled c (heightSubmodule.exists_lattice_matrix_factorization α k (exceptionRateNNReal C i)) x = aevalTower_aeval_scaled c (heightSubmodule.exists_lattice_matrix_factorization β k (exceptionRateNNReal C i)) x := fun i => eq_of_det_updateRow_eq hI fun p =>
    (up p _).symm.trans ((mul_right_cancel₀ (pow_ne_zero _ hI) (e (I, p, i))).trans (up p _))
  obtain ⟨δ, d, hδ⟩ := (B.sep _ (action_mem_domain a m) _ (action_mem_domain b m)).1 ⟨D.idx5 (ratMatrixToComplex β) x ^ k / D.idx5 (ratMatrixToComplex α) x ^ k,
    div_ne_zero (pow_ne_zero _ (det_ne_zero_of_equivariant cn b m)) (pow_ne_zero _ (det_ne_zero_of_equivariant cn a m)), funext fun i =>
      ((eq_div_iff (pow_ne_zero _ (det_ne_zero_of_equivariant cn b m))).1 (congrFun (hAlphaBetaEq i) 0)).symm.trans (by
        change C.θ 3 (modularAction D α x) i / _ * _ = _ / _ * C.θ 3 (modularAction D α x) i
        ring)⟩
  have hActionEq3 : ∀ y, modularAction D (castMap2 δ) y = act2 δ y := congrFun (PrimeFiltrationFamily.realMatrix_evalPolynomial_eq_cast δ)
  obtain ⟨s, S, hs, hSFixesX⟩ : ∃ s, D.EquivariantBasisChanges D s ∧ β * s = castMap2 δ * α ∧ modularAction D s x = x :=
    ⟨_, equivariant_mul (equivariant_inv b) (equivariant_mul ((canonical_heights_holds3 D 3).2 δ (((canonical_heights_holds3 D 3).1 δ).1 d).1) a),
      mul_nonsing_inv_cancel_left _ _ (isUnit_det_of_equivariant b), by rw [action_mul4, action_mul4, hActionEq3, ← hδ, inv_act_act b]⟩
  refine ⟨δ, d, (mul_one β).symm.trans ((congrArg (β * ·) ?_).trans hs)⟩
  obtain ⟨T, -, t1, t2⟩ := exists_jet_transform_mul_comp c cayley_param_bijection lie_domain_chart_structure (hZero5 S) m
  obtain ⟨r, t2⟩ := t2 _ (holomorphic_inv_factor_pow cn S k)
  rw [show realMatrix s *ᵥ x = x from hSFixesX] at t1 t2
  have hBetaVecMulEq : ∀ i, aevalTower_aeval_scaled c (heightSubmodule.exists_lattice_matrix_factorization β k (exceptionRateNNReal C i)) x = aevalTower_aeval_scaled c (heightSubmodule.exists_lattice_matrix_factorization β k (exceptionRateNNReal C i)) x ᵥ* matrixBlock _ r _ := fun i =>
    (hAlphaBetaEq i).symm.trans ((aevalTower_congr c (fun y n => by
      have e1 := map_mul_sq cn (α := castMap2 δ) (k := k) (f := exceptionRateNNReal C i) a n
      rw [← hs, map_mul_sq cn S n, slash_of_integral_eq] at e1
      refine Eq.trans ?_ (e1.symm.trans ((div_eq_mul_one_div _ _).trans (mul_comm _ _)))
      exact congrArg (· / _) (slash_eq_of_invariant cn (automorphic_of_tuple_coord w i) d (action_mem_domain a n)).symm) m).trans (t2 _ (holomorphic_div_pow
        (growth_function_comp_automorphism c cayley_param_bijection lie_domain_chart_structure (hZero5 b) (B.holomorphic i)).1 (matrixPointMap_mem_polyGrowth cn _).1 (fun y n => det_ne_zero_of_equivariant cn b n) k)))
  obtain ⟨J, hJSpec⟩ := (W _ (action_mem_domain b m)).2
  have n0 : (of fun i => aevalTower_aeval_scaled c (heightSubmodule.exists_lattice_matrix_factorization β k (exceptionRateNNReal C (J i))) x).det ≠ 0 :=
    (wronskian_slash_eq c cayley_param_bijection lie_domain_chart_structure cn b m fun i => ho (J i)).trans_ne (div_ne_zero hJSpec (pow_ne_zero _ (det_ne_zero_of_equivariant cn b m)))
  have o := ((isUnit_iff_isUnit_det _).2 n0.isUnit).mul_left_cancel ((mul_one _).trans (funext fun i => hBetaVecMulEq (J i) :
    (of fun i => aevalTower_aeval_scaled c (heightSubmodule.exists_lattice_matrix_factorization β k (exceptionRateNNReal C (J i))) x) = (of fun i => aevalTower_aeval_scaled c (heightSubmodule.exists_lattice_matrix_factorization β k (exceptionRateNNReal C (J i))) x) * matrixBlock _ r _))
  generalize 1 / D.idx5 (ratMatrixToComplex s) x ^ k = z at o
  obtain rfl : 1 = z := (one_apply_eq _).symm.trans (congrFun₂ o 0 0)
  obtain rfl : 1 = T := Matrix.ext fun i j => by simpa [matrixBlock, one_apply] using congrFun₂ o i.succ j.succ
  obtain ⟨G, -, g2⟩ := survives c cayley_param_bijection lie_domain_chart_structure m
  have p1 : D.pm x = (realMatrix s).map ofReal * D.pm x := by
    rw [Matrix.mul_one] at t1
    exact g2.symm.trans ((congrArg (· * G) t1).trans (by rw [Matrix.mul_assoc, g2]))
  have p2 : realMatrix s * ad D.L ℝ x = ad D.L ℝ x := Matrix.ext fun i j => by
    have hMapMul : ∀ A B : SquareMatrix D.n ℝ, A.map ofReal * B.map ofReal = (A * B).map ofReal := fun A B =>
      (Matrix.map_mul (f := ofRealHom)).symm
    rw [Datum2.pm, Datum2.complexAdjoint, L.ad_complexify, pow_two, mul_smul_comm, mul_sub, mul_smul_comm, hMapMul, hMapMul, hMapMul] at p1
    have := congrArg im (congrFun₂ (smul_right_injective _ (inv_ne_zero two_ne_zero) p1) i j)
    generalize realMatrix s * (ad D.L ℝ x * ad D.L ℝ x) = A₁, ad D.L ℝ x * ad D.L ℝ x = A₂, realMatrix s * ad D.L ℝ x = A₃ at this
    simpa using this.symm
  obtain ⟨⟨U, u1, hUSpec, hUFixed⟩, -⟩ := sp D
  have le : U ⊔ D.lieCenter U ≤ LinearMap.eqLocus s.mulVecLin .id := sup_le ((hUFixed x m).1.2 _
    (fun v (h : s *ᵥ v = v) v' (h' : s *ᵥ v' = v') => show s *ᵥ _ = _ from (L.harm.monoElt S.2.2.1 v v').trans (by rw [h, h']; rfl))
    fun y ⟨_, v, h⟩ => L.mem_real_span_iff_rho_add_central.2 fun φ => (L.functional_comp_realMatrix_mulVec φ s y).symm.trans (congrArg (φ ∘ ·) (by
      rw [← h]; exact (mulVec_mulVec _ _ _).trans (congrArg (· *ᵥ v) p2)))) fun v h =>
    mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 (isUnit_det_of_equivariant b)) (show β *ᵥ s *ᵥ v = β *ᵥ v by
      rw [mulVec_mulVec, hs, ← mulVec_mulVec, a' v ((hUSpec v).1 h), b' v ((hUSpec v).1 h), congruence_mulVec_fixed C d ((hUSpec v).1 h)])
  rw [u1.sup_eq_top] at le
  exact ext_iff_mulVec.2 fun v => (one_mulVec v).trans (le Submodule.mem_top).symm

end PureShimura2.heightSubmodule.Q
