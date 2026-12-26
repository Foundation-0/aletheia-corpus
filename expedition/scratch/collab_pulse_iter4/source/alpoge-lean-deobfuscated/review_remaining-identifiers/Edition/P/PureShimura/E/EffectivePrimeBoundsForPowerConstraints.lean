/- Reading edition
Records effective prime bound statements for indexed power-of-two constraints, each
derived from a fiber counting hypothesis.
-/

import P.SpecialPoints.P.PrimeThresholdsForIntegralModels

set_option autoImplicit false
noncomputable section
namespace PureShimura2.FrobeniusChartsAndTransfer.GaloisTorusUnits
open Matrix LatticeModel LatticeModel.TriBits coordDiff
open Transfer4 (WeightedLieData)
open FiniteGrowthAlgebra.SecondAuxIndex (selectCoordinateBlock torusElement2)
open normProduct (ratMatrixToComplex translateWitt)
open LT.A (IsIntegralAutomorph)
open PureShimuraBounds2.FiniteGrowthAlgebra (powerOfTwo_bounds exists_cartan_unit_bound exists_factorial_unit_bound exists_common_denominator_bound det_inverse_integral_bound exists_separating_weight_vector exists_prime_separating_character transfer_lower_bound inverse_lower_bound projector_lower_bound)
theorem _root_.PureShimuraBounds2.FiniteGrowthAlgebra.auxiliary_bound_of_function_estimate (w : boundedFiberWitnesses) : PureShimuraBounds2.FiniteGrowthAlgebra.EffectivePrimeBound (PureShimuraBounds2.FiniteGrowthAlgebra.PowerOfTwoConstraints · 31) LocalIntegrality2 rfl := fun D C g _ R₀ hTData => by
  have hT := powerOfTwo_bounds hTData.1
  have hwProp := localization_statement_of_count_bound w
  classical
  obtain ⟨-, u, al, -⟩ := g.model_bound_of_growth_and_coordinates
  replace u := (isUnit_iff_isUnit_det _).1 u
  obtain ⟨⟨c, _, hc⟩, c₀, _, h₀⟩ := det_inverse_integral_bound w hTData.2.2.1.1 (by omega) hTData.2.2.2
  refine ⟨∑ s, c s + c₀ + 2, by beta_reduce; omega, by omega, ?_⟩
  clear hT hTData
  refine And.right (a := True) ⟨trivial, fun p _ e eg o => ?_⟩
  subst eg
  obtain ⟨P, hP⟩ : ∃ P : SquareMatrix D.n e.W, P.map (embedding6 e.toLoc) = e.P₀ := by
    choose P hP using fun i j => hc (i, j) p e.toLoc (by
      have := Finset.single_le_sum (fun s _ => Nat.zero_le (c s)) (Finset.mem_univ (i, j)); omega)
    exact ⟨of P, Matrix.ext hP⟩
  obtain ⟨d, hd⟩ := h₀ p e.toLoc (by omega)
  have v : IsUnit P.det := .of_mul_eq_one d (embedding_injective4 _ (by
    rw [map_mul, map_one, RingHom.map_det, RingHom.mapMatrix_apply, hP]
    exact (congrArg _ hd).trans (mul_inv_cancel₀ u.ne_zero)))
  have hP' := (inv_map v (embedding6 e.toLoc)).trans (congrArg _ hP)
  have f : P.map e.frobeniusOnValuationRing = P := Matrix.ext fun i j => embedding_injective4 _ ((e.hK.1 _).trans
    ((congrArg e.v.σ (congrFun₂ hP i j)).trans ((e.fix.2.2 i j).trans (congrFun₂ hP i j).symm)))
  refine ⟨⟨P, P⁻¹, hP, hP'⟩, fun J x k hKCondition hx => ?_⟩
  choose z hz using fun i => (hwProp.2 p e.toLoc (by omega)).1 _ k (map_mulVec_fixed f (fun i => (hx i).1) i)
  obtain ⟨θ, hθ⟩ := embed2 alpha_vanishes_on_grade_two (g := e.P₀ * diagonal (fun i => if i ∈ J then 1 else 0) * e.P₀⁻¹) fun σ => conj_root_vector_eq_smul u σ.toRingHom (by
    rw [diagonal_map (map_zero _)]
    exact mul_diagonal_comm_iff.2 fun i j h => by simp [hKCondition σ i j h, apply_ite σ])
  refine ⟨θ *ᵥ fun i => z i, fun i => if i ∈ J then (P⁻¹ *ᵥ fun i => z i) i else 0, ?_, fun i => ?_⟩
  · rw [show permutationTags (countable_algebraicClosure_rat (θ *ᵥ fun i => z i)) = ratMatrixToComplex θ *ᵥ fun i => z i from funext fun i => by simp [permutationTags, countable_algebraicClosure_rat, mulVec, dotProduct], hθ,
      ← mulVec_mulVec, ← mulVec_mulVec, ← hP']
    refine congrArg _ (funext fun i => ?_)
    rw [mulVec_diagonal, show (fun i => (z i : ℂ)) = embedding6 e.toLoc ∘ fun i => z i from funext fun i => (map_intCast _ _).symm, map_mulVec_comp3]
    by_cases h : i ∈ J <;> simp [h, embedding6]
  by_cases h : i ∈ J
  · simp only [if_pos h]
    refine ⟨map_mulVec_fixed ((inv_map v _).trans (congrArg _ f)) (fun _ => map_intCast _ _) i, fun b => (b h).elim, ?_⟩
    rw [← one_mulVec x, ← nonsing_inv_mul _ v, ← mulVec_mulVec, ← Pi.sub_apply, ← mulVec_sub, mulVec, dotProduct]
    exact Finset.dvd_sum fun j _ => (dvd_sub_comm.1 (hz j)).mul_left _
  · simp [h, (hx i).2 h]
theorem _root_.PureShimuraBounds2.FiniteGrowthAlgebra.norm2 (w : boundedFiberWitnesses) : PureShimuraBounds2.FiniteGrowthAlgebra.EffectivePrimeBound (PureShimuraBounds2.FiniteGrowthAlgebra.PowerOfTwoConstraints · 32) GaloisEquivThetaRatios rfl := fun D C g s R₀ hTData => by
  have hT := powerOfTwo_bounds hTData.1
  have hFinMod := term_model_exists
  have pp := rational_matrix_statement_of_galois alpha_vanishes_on_grade_two
  obtain ⟨c, _ : c ≤ PureShimuraBounds2.FiniteGrowthAlgebra.PowerOfTwoConstraints R₀ 31, c0, ap⟩ := PureShimuraBounds2.FiniteGrowthAlgebra.auxiliary_bound_of_function_estimate w D C g s R₀ hTData
  have m := hFinMod D C g
  obtain ⟨c', _, -, hcSpec⟩ := exists_factorial_unit_bound m.σ hTData.2.2.1 hT.1
  refine ⟨c + c' + 2, by beta_reduce; omega, by omega, ?_⟩
  clear hT hTData
  refine And.right (a := True) ⟨trivial, fun p _ e eg o ν z k hArg => ?_⟩
  obtain ⟨⟨P, P', hP, hP'⟩, hApprox⟩ := ap p e eg (by omega)
  subst eg
  change termModel D e.𝔱 e.H₀ e.P₀ at m
  obtain ⟨ρ, exists_shift, r⟩ := is_galois_of_algebraic_alg_closed m
  have u := (isUnit_iff_isUnit_det _).1 m.un
  have h := supportFiltration w e.toLoc
  have un : ∀ k a b, IsUnit b → (p : e.W) ^ (k + 1) ∣ a - b → IsUnit a := fun k a b x y => h.scaleParameter fun t =>
    (h.mem b).1 (by simpa using t.sub ((dvd_pow_self _ k.succ_ne_zero).trans y)) (x.map _)
  obtain ⟨y, d, hyProp, y2, -, hyAux⟩ := FiniteGrowthAlgebra.IsGoodRing.reg2 (H := e.H₀)
    (hcSpec c' le_rfl _ (factorial_isUnit_of_lt_prime h.hp (by omega) (base_scale_input (fixed_subring_regular_complete e.frobeniusOnValuationRing (w.2 p e.toLoc).2.1.1 h.torsion_bound_of_projection_inputs).1))).1
  obtain ⟨a, x, hxSpec, hx⟩ := hApprox {i | e.H₀.wt i = 0} (Subring.subtype _ ∘ y) 1
    (fun σ i j q => not_iff_not.1 ⟨(m.sj σ).weight_ne_zero_of_entry_ne_zero q, (m.sj σ).weight_ne_zero_of_entry q⟩) fun i => ⟨(y i).2, fun b => congrArg Subtype.val (y2 i b)⟩
  choose s hs using m.σ.base.1
  have hfCompMem : ∀ f : e.W →+* ℂ, f ∘ x ∈ zeroWeightSpace e.H₀ := fun f i b => (congrArg f ((hx i).2.1 b)).trans (map_zero f)
  have am : ∀ (f : e.W →+* ℂ) i, coordDiff.diagEntryForm e.H₀ i (f ∘ x) = f (ad e.H₀.L e.W x i i) := fun f i => congrFun₂ (ad_map_ringHom f x) i i
  have lin : ∀ (f : e.W →+* ℂ) i, f (Int.castRingHom _ ∘ e.H₀.wt i ⬝ᵥ fun k => ad e.H₀.L e.W x (s k) (s k)) = coordDiff.diagEntryForm e.H₀ i (f ∘ x) :=
    fun f i => by
      obtain ⟨t, ht⟩ := exists_coord_eq_weight_sum m.σ (hfCompMem f)
      rw [ht, dotProduct, map_sum]
      exact Finset.sum_congr rfl fun k _ => by rw [map_mul, ← am, ht, hs]; simp [Pi.single_apply]
  obtain ⟨v, v1, v2, v3⟩ := exists_unit_character (Set.finite_range _) ρ r e.frobeniusOnValuationRing (embedding6 e.toLoc) (fun x => ((localization_statement_of_count_bound w).2 p e.toLoc (by omega)).1 x (k + 1))
    (un k) (t := fun k => ad e.H₀.L e.W x (s k) (s k)) (fun k => (congrFun₂ (ad_map_ringHom e.frobeniusOnValuationRing x) _ _).symm.trans (by
      rw [show e.frobeniusOnValuationRing ∘ x = x from funext fun i => (hx i).1])) (fun σ => funext fun k => by
      obtain ⟨j, q⟩ := (m.sj σ).row (s k)
      have := (lin (σ.toRingHom.comp (embedding6 e.toLoc)) j).trans ((m.sj σ).partitionEntropy (hfCompMem _) q)
      rw [exists_shift σ _ _ q, hs, single_one_vecMul, ← mulVec_mulVec, show e.P₀.map σ *ᵥ (σ.toRingHom.comp (embedding6 e.toLoc) ∘ x) =
        e.P₀ *ᵥ (embedding6 e.toLoc ∘ x) from
        (map_mulVec_comp3 σ.toRingHom e.P₀ (embedding6 e.toLoc ∘ x)).trans ((congrArg (σ ∘ ·) hxSpec.symm).trans (.trans (funext fun i => by
          simp [permutationTags, countable_algebraicClosure_rat]) hxSpec)), mulVec_mulVec, nonsing_inv_mul _ u, one_mulVec, am] at this
      exact .trans (by simp [mulVec, dotProduct]) this) (by
      rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ q
      have t : ∀ i, (p : e.W) ^ (0 + 1) ∣ (Int.castRingHom _ ∘ e.H₀.wt i ⬝ᵥ fun k => ad e.H₀.L e.W x (s k) (s k)) - d i := fun i => by
        have := congrFun₂ (ad_map_ringHom (H := e.H₀) (Subring.subtype _) y) i i
        rw [hyProp, map_apply, diagonal_apply_eq] at this
        rw [embedding_injective4 _ ((lin _ i).trans (am _ i)), show (d i : e.W) = _ from this.symm, ← Matrix.sub_apply, ← L.ad_sub, ad_apply_eq_sum]
        exact Finset.dvd_sum fun c _ => (hx c).2.2.mul_right _
      exact un 0 _ _ ((hyAux i j q).map (Subring.subtype _)) (by convert (t i).sub (t j) using 1; simp; ring)) ν hArg
  have hConjMap : ∀ v, (P * torusElement2 e.H₀ v * P').map (embedding6 e.toLoc) = e.P₀ * (torusElement2 e.H₀ v).map (embedding6 e.toLoc) * e.P₀⁻¹ := fun v => by
    rw [Matrix.map_mul, Matrix.map_mul]; exact congrArg₂ (· * _ * ·) hP hP'
  have pi : ∀ x, e.P₀ *ᵥ e.P₀⁻¹ *ᵥ x = x := fun x => by rw [mulVec_mulVec, mul_nonsing_inv _ u, one_mulVec]
  obtain ⟨θ, t1, t2, hThetaSpec⟩ := pp D p e.w ((P * torusElement2 e.H₀ v * P').map (embedding6 e.toLoc)) ((P * torusElement2 e.H₀ v⁻¹ * P').map (embedding6 e.toLoc)) D.y₀
    m.hundred_le_lam.1.1 h.hp (fun x => by
      have : e.P₀⁻¹ * ad D.L ℂ x = ad e.H₀.L ℂ (e.P₀⁻¹ *ᵥ x) * e.P₀⁻¹ := by
        rw [← nonsing_inv_mul_cancel_left _ (ad e.H₀.L ℂ _) u, m.hm, pi, mul_assoc, mul_nonsing_inv_cancel_right _ _ u]
      rw [hConjMap, torusMatrix_map, mul_assoc, this, ← mul_assoc, mul_assoc e.P₀, FiniteGrowthAlgebra.SecondAuxIndex.torusElement_isHomogeneous, ← mul_assoc, m.hm]
      simp only [mul_assoc, mulVec_mulVec])
    (by rw [hConjMap, hConjMap, mul_assoc, mul_assoc e.P₀ _ e.P₀⁻¹, nonsing_inv_mul_cancel_left _ _ u, ← mul_assoc, mul_assoc e.P₀,
      ← Matrix.map_mul, FiniteGrowthAlgebra.SecondAuxIndex.torusElement_mul_inv, Matrix.map_one _ (map_zero _) (map_one _), mul_one, mul_nonsing_inv _ u])
    (fun σ => by
      rw [hConjMap]
      refine conj_root_vector_eq_smul u σ.toRingHom ?_
      rw [torusElement2, diagonal_map (map_zero _), diagonal_map (map_zero _)]
      exact mul_diagonal_comm_iff.2 fun i j q => by rw [exists_shift σ i j q]; exact v2 σ _)
    (by
      have := (m.isActiveSlot (e.P₀⁻¹ *ᵥ permutationTags D.y₀)).1 (by
        rw [pi]; exact L.mem_rationalSpan_iff_forall_functional.2 fun φ => L.mem_real_span_iff_rho_add_central.1 m.hundred_le_lam.1.2.2 (φ ∘ₗ Complex.ofRealAm.toLinearMap.restrictScalars ℚ))
      rw [hConjMap, torusMatrix_map, ← mulVec_mulVec, ← mulVec_mulVec]
      refine (congrArg _ (funext fun i => ?_)).trans (pi _)
      rw [torusElement2, mulVec_diagonal]
      by_cases b : e.H₀.wt i = 0
      · rw [b, FiniteGrowthAlgebra.SecondAuxIndex.selectCoordinateBlock_zero, Units.val_one, one_mul]
      · rw [this i b, mul_zero])
    fun i j => ⟨(e.ι _).2, (e.ι _).2⟩
  exact ⟨θ, v, t2, hThetaSpec, by rw [t1, hConjMap, nonsing_inv_mul_cancel_right _ _ u]; rfl, fun k => FiniteGrowthAlgebra.SecondAuxIndex.unitPow_single v k ▸ v1 _,
    fun x => ⟨(pow_dvd_pow _ k.le_succ).trans (v3 x).1, fun b => (v3 x).2 fun σ => b σ _ (exists_shift σ)⟩⟩
theorem _root_.PureShimuraBounds2.FiniteGrowthAlgebra.effective_prime_bound_index33 (w : boundedFiberWitnesses) : PureShimuraBounds2.FiniteGrowthAlgebra.EffectivePrimeBound (PureShimuraBounds2.FiniteGrowthAlgebra.PowerOfTwoConstraints · 33) FrameTorusTranslations rfl := fun D C g s R₀ hTData => by
  have hT := powerOfTwo_bounds hTData.1
  have hFinMod := term_model_exists
  obtain ⟨c, _ : c ≤ PureShimuraBounds2.FiniteGrowthAlgebra.PowerOfTwoConstraints R₀ 32, c0, hProd5⟩ := PureShimuraBounds2.FiniteGrowthAlgebra.norm2 w D C g s R₀ hTData
  have m := hFinMod D C g
  obtain ⟨ν₁, _, h₁⟩ := exists_separating_weight_vector hTData.budget hT.1 g.hH.1
  refine ⟨c + ∑ s : Fin g.s.N × Fin g.s.N, 2 ^ (g.H.wt s.1 ⬝ᵥ ν₁ - g.H.wt s.2 ⬝ᵥ ν₁).natAbs + 2, by beta_reduce; omega, by omega, ?_⟩
  clear hT hTData
  refine And.right (a := True) ⟨trivial, fun p _ e eg o F hF => ?_⟩
  replace hProd5 := hProd5 p e eg (by omega)
  subst eg
  change termModel D e.𝔱 e.H₀ e.P₀ at m
  have u := (isUnit_iff_isUnit_det _).1 m.un
  have h := supportFiltration w e.toLoc
  have cm : ∀ {r s t : ℕ} (a : Matrix (Fin r) (Fin s) e.W) (b : Matrix (Fin s) (Fin t) e.W), netParams e (a * b) = netParams e a * netParams e b :=
    fun a b => Matrix.map_mul (f := embedding6 e.toLoc)
  have q : IsCompatibleProjection e.H e.H₀ (netParams e F * e.P₀) := ⟨e.hH.1, m.σ, fun x => by
    rw [Matrix.mul_assoc, m.hm, ← Matrix.mul_assoc, hF.fr.1.2.1, e.hH.2.1, mulVec_mulVec, Matrix.mul_assoc], fun y => by
      obtain ⟨S, a, -⟩ := hF.sec
      exact ⟨(e.P₀⁻¹ * netParams e S) *ᵥ y, by
        rw [mulVec_mulVec, Matrix.mul_assoc, mul_nonsing_inv_cancel_left _ _ u, ← cm, a]
        exact (congrArg (· *ᵥ y) (Matrix.map_one _ (map_zero (embedding6 e.toLoc)) (map_one _))).trans (one_mulVec y)⟩, fun x b => by
      rw [← mulVec_mulVec]
      refine (Submodule.span_le (p := (zeroWeightSpace e.H).comap (netParams e F).mulVecLin)).2 ?_
        (L.mem_span_iff_functionals.2 (L.mem_rationalSpan_iff_forall_functional.1 ((m.isActiveSlot x).2 b)) : e.P₀ *ᵥ x ∈ _)
      rintro _ ⟨a, b, rfl⟩
      exact Set.mem_of_eq_of_mem (funext fun i => (Complex.ofReal_ratCast (a i)).symm : _ = permutationTags (countable_algebraicClosure_rat a)) (hF.fr.2.2 a b)⟩
  obtain ⟨V, exists_shift⟩ := q.exists_shift
  have one : ∀ k ν (z : e.Wˣ), e.frobeniusOnValuationRing z = z → ∃ θ v, (∀ k, e.frobeniusOnValuationRing (v k).1 = v k) ∧ SubmoduleModel D p θ ∧ translateWitt θ D.y₀ = D.y₀ ∧
      netParams e F * ratMatrixToComplex θ = netParams e (torusElement2 e.H v * F) ∧ ∀ i, (p : e.W) ^ k ∣ (selectCoordinateBlock v (e.H.wt i)).1 - (z ^ (e.H.wt i ⬝ᵥ ν)).1 := fun k ν z f => by
    obtain ⟨ν, rfl, -⟩ := q.lift exists_shift ν
    obtain ⟨θ, v, a1, a2, a3, hMulLeftLe, ack_iterate_bound⟩ := hProd5 ν z k f
    refine ⟨θ, fun k => selectCoordinateBlock v (V k), fun k => frobenius_fixes_monomial hMulLeftLe _, a1, a2, ?_, fun i => by rw [select_block_comp, dotProduct_mulVec]; exact (ack_iterate_bound _).1⟩
    rw [← mul_nonsing_inv_cancel_right _ (ratMatrixToComplex θ) u, a3, ← Matrix.mul_assoc, ← Matrix.mul_assoc, cm]
    rw [show netParams e (torusElement2 e.H₀ v) = _ from torusMatrix_map (embedding6 e.toLoc) v, show netParams e (torusElement2 e.H fun k => selectCoordinateBlock v (V k)) = _ from torusMatrix_map (embedding6 e.toLoc) _,
      exists_shift.torusElement2, Matrix.mul_assoc, mul_nonsing_inv_cancel_right _ _ u]
    simp only [selectCoordinateBlock, map_prod, map_zpow]
  have hMemSubgroup : ∀ v, (∀ k, e.frobeniusOnValuationRing (v k).1 = v k) → torusElement2 e.H v ∈ frobeniusFixedTorus e := fun v f => ⟨FiniteGrowthAlgebra.SecondAuxIndex.mem_torus_iff.2 ⟨v, fun _ => ⟨trivial, trivial⟩, rfl⟩,
    (torusMatrix_map _ v).trans (congrArg _ (funext fun k => Units.ext (f k)))⟩
  refine ⟨fun k t ⟨a, b⟩ => ?_, ?_⟩
  · obtain ⟨v, -, rfl⟩ := FiniteGrowthAlgebra.SecondAuxIndex.mem_torus_iff.1 a
    rw [← Finset.univ_prod_mulSingle v]
    refine Finset.prod_induction _ (fun v => ∃ θ, ∃ t' ∈ frobeniusFixedTorus e, SubmoduleModel D p θ ∧ translateWitt θ D.y₀ = D.y₀ ∧ netParams e F * ratMatrixToComplex θ = netParams e (t' * F) ∧
      tailComplementSum p k t' (torusElement2 e.H v)) (fun v v' ⟨θ, t, a1, ⟨d, a2, a3⟩, hMulLeftLe, ack_iterate_bound, hIterAckFourLe⟩ ⟨θ', t', hScaledLe, ⟨d', hTagCapacity, hFirstIndexCard⟩, hCostLeSize, hFirstSizeLe, hFirstBound⟩ =>
        ⟨θ * θ', t * t', ⟨mul_mem a1.1 hScaledLe.1, by rw [Matrix.map_mul, a1.2, hScaledLe.2]⟩, ⟨_, a2.mul_left hTagCapacity, K.isogeny_trans a3 hFirstIndexCard⟩,
          by rw [rational_action_mul, hCostLeSize, hMulLeftLe], by rw [K.rat_cast_int_matrix_mulVec, ← Matrix.mul_assoc, ack_iterate_bound, cm, Matrix.mul_assoc, hFirstSizeLe, ← cm, Matrix.mul_assoc],
          FiniteGrowthAlgebra.SecondAuxIndex.torusElement_mul v v' ▸ mul22 hIterAckFourLe hFirstBound⟩) ?_ fun r _ => ?_
    · obtain ⟨θ, v, a1, a2, a3, hMulLeftLe, ack_iterate_bound⟩ := one k 0 1 (map_one _)
      exact ⟨θ, _, hMemSubgroup v a1, a2, a3, hMulLeftLe, fun i j => by
        rw [torusElement2, torusElement2, diagonal_sub, diagonal_apply]
        exact ite_mem.2 ⟨fun _ => Ideal.mem_span_singleton.2 (by simpa [selectCoordinateBlock] using ack_iterate_bound i), fun _ => zero_mem _⟩⟩
    obtain ⟨i, hi⟩ := e.hH.1.base.1 r
    obtain ⟨θ, v', a1, a2, a3, hMulLeftLe, ack_iterate_bound⟩ := one k (Pi.single r 1) (v r) (by
      simpa [torusElement2, hi, FiniteGrowthAlgebra.SecondAuxIndex.unitPow_single] using congrFun₂ b i i)
    exact ⟨θ, _, hMemSubgroup v' a1, a2, a3, hMulLeftLe, fun i j => by
      rw [show Pi.mulSingle r (v r) = fun k => v r ^ (Pi.single r 1 : _ → ℤ) k from funext fun k => by
        by_cases g : k = r <;> simp [g], torusElement2, torusElement2, diagonal_sub, diagonal_apply, FiniteGrowthAlgebra.SecondAuxIndex.selectCoordinateBlock_zpow]
      exact ite_mem.2 ⟨fun _ => Ideal.mem_span_singleton.2 (ack_iterate_bound i), fun _ => zero_mem _⟩⟩
  obtain ⟨z, hz⟩ : IsUnit (2 : e.W) := by simpa using h.int (m := 2) fun z => by have := Int.le_of_dvd two_pos z; omega
  obtain ⟨θ, v, a1, a2, a3, hMulLeftLe, ack_iterate_bound⟩ := one 1 ν₁ z (by rw [hz, map_ofNat])
  refine ⟨θ, fun i => selectCoordinateBlock v (e.H.wt i), ⟨a2, a3, hF.fr.1, hMulLeftLe.trans (cm _ _), fun i j b => h.scaleParameter fun t => (h.mem _).1 ?_
    ((isUnit_pow_sub_of_small_exponent h hz (sub_dotProduct _ _ ν₁ ▸ h₁ ⟨(i, j), b⟩) ?_).map _), fun i b => by simp [b, FiniteGrowthAlgebra.SecondAuxIndex.selectCoordinateBlock_zero],
    fun i => ⟨i, frobenius_fixes_monomial a1 _, rfl⟩⟩, fun i => frobenius_fixes_monomial a1 _⟩
  · convert t.sub (pow_one (p : e.W) ▸ (ack_iterate_bound i).sub (ack_iterate_bound j)) using 1; ring
  · exact (Finset.single_le_sum (f := fun s : Fin e.s.N × Fin e.s.N => 2 ^ (e.H.wt s.1 ⬝ᵥ ν₁ - e.H.wt s.2 ⬝ᵥ ν₁).natAbs)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ (i, j))).trans_lt ((Nat.le_add_left _ c).trans_lt ((Nat.le_add_right _ 2).trans_lt o))
end PureShimura2.FrobeniusChartsAndTransfer.GaloisTorusUnits
