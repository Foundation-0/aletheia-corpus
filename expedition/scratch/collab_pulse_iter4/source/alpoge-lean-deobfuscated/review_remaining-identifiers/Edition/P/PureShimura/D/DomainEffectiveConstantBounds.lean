/- Reading edition
Establishes effective Ackermann-scale bounds for discriminant, height, and
stabilizer-derived constants of a Lie domain from dimension, Killing determinant, and
auxiliary size bounds.
-/

import P.SpecialPoints.A.AckermannBoundMonotonicity
import P.PureShimura.S.SemisimpleIntegralMinimalPolynomials
import P.PureShimura.R.RootDecompositionProjectorIntegrality
import P.PureShimura.S.SeparableCommutingGenerators
import P.PureShimura.I.IntegralProjectionsAndHeightEstimates

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura2.EffectiveLieBound.CentralizersAndDiscriminants
open Matrix PureShimura2.L PureShimura2.LT PureShimura2.LT.A.K PureShimura2.GeometricPointStabilizers.R PureShimura2.PadicLevelBounds Polynomial
open Algebra (adjoin)
open SubdataAndModularForms (hMem8)
open GeometricPointStabilizers.SpecialPointTorsion (PolynomiallyBounded)
theorem exists_discriminant_const_bound {sizeBound13 : ℕ} (exists_model_with_given_periods : PureShimuraBounds2.ScaleAtLeast65536 sizeBound13) (hScaledBound : CentralIdempotentDecomposition) (D : Datum2) (hn : D.n ≤ sizeBound13) (hk : (killingMatrix2 D.L ℤ).det.natAbs ≤ sizeBound13) : ∃ c ≤ PureShimuraBounds2.A 9 sizeBound13, PureShimuraBounds2.Setup6.discriminantConst D c := by
  classical
  obtain ⟨-, E, e1, e2, hDualPairing, hESpec⟩ := hScaledBound D
  have hc : ∀ T, (killingMatrix2 D.L ℤ).det.natAbs * (T ^ D.n * ((2 * T + 1) ^ D.n) ^ D.n) ≤ (T + 2) ^ ((killingMatrix2 D.L ℤ).det.natAbs + (D.n + 2 * D.n * D.n)) := fun T => by
    rw [pow_add, pow_add, pow_mul, pow_mul]
    exact Nat.mul_le_mul (Nat.lt_pow_self (by omega)).le (Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _)
      (Nat.pow_le_pow_left (Nat.pow_le_pow_left (by nlinarith) _) _))
  refine ⟨(killingMatrix2 D.L ℤ).det.natAbs + (D.n + 2 * D.n * D.n), by repeat' first | exact PureShimuraBounds2.Setup6.standardProductBasis ‹_› | exact PureShimuraBounds2.Setup6.up ‹_› | exact PureShimuraBounds2.Setup6.constantLift exists_model_with_given_periods (by decide) | with_reducible first | apply PureShimuraBounds2.Setup6.ad exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.segmentProfile exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.scale2 exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.toPoint2 exists_model_with_given_periods, fun x hx η N N' q h k cm ⟨p, u, A, _, a, _⟩ p' i => ?_⟩
  obtain ⟨dg, z⟩ := shiftOverlap hx h k u
  obtain ⟨f, f1, f2, hScale, hConstraint, hSpec⟩ := z N' i
  obtain ⟨d, d0, d1, d2⟩ := evalRight f1 f2 hConstraint hSpec
  refine ⟨(separable_minpoly_of_diag dg).1, (killingMatrix2 D.L ℤ).det.natAbs * (N ^ D.n * d), mul_pos (PureShimuraBounds2.Setup6.killing_det_natAbs_pos D)
    (mul_pos (pow_pos (Nat.pos_of_mul_pos_right p) _) d0), le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.pow_le_pow_left
      le_self_add _) (d1.trans (by have := Nat.le_add_left N' N; gcongr)))) (hc (N + N')), fun v o π m id a' b' => ?_⟩
  rw [← mul_one π, ← e2, Finset.mul_sum, Finset.smul_sum, Matrix.sum_apply]
  refine nu_sum_le _ zero_le_one fun ε r => ?_
  obtain ⟨ψ, g⟩ : ∃ ψ : ℂ → ℂ, ∀ μ w, hMem8 η *ᵥ w = μ • w → π *ᵥ ε *ᵥ w = ψ μ • ε *ᵥ w := by
    clear id
    induction m using Algebra.adjoin_induction with
    | mem X m =>
      obtain rfl | m := m
      · exact ⟨fun μ => μ, fun μ w t => by
          rw [mulVec_comm_of_commute (show Commute (hMem8 η) ε from (Submodule.span_le (p := LinearMap.eqLocus (LinearMap.mulLeft ℂ (hMem8 η))
            (LinearMap.mulRight ℂ (hMem8 η)))).2 (Set.image_subset_iff.2 fun ω k => (Matrix.map_mul (f := Rat.castHom ℂ)).symm.trans
              ((congrArg hMem8 (cm ω k)).trans (Matrix.map_mul (f := Rat.castHom ℂ)))) (hDualPairing.le (Submodule.subset_span r))), t, mulVec_smul]⟩
      · obtain ⟨s, t : _ = X * ε⟩ := Submodule.mem_span_singleton.1 ((Submodule.span_le (p := (Submodule.span ℂ {ε}).comap
          (LinearMap.mulRight ℂ ε))).2 (fun ε' r' => show ε' * ε ∈ Submodule.span ℂ {ε} by
            obtain rfl | k := eq_or_ne ε' ε
            · exact ((e1 _).1 r).1.symm ▸ Submodule.mem_span_singleton_self _
            · exact ((hESpec _ r').2 ε r k).symm ▸ zero_mem _) (hDualPairing.ge (Submodule.subset_span m)))
        exact ⟨fun _ => s, fun μ w _ => by rw [mulVec_mulVec, ← t, smul_mulVec]⟩
    | algebraMap s => exact ⟨fun _ => s, fun μ w _ => by rw [Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec]⟩
    | add X Y _ _ a b => exact a.elim fun ψ a => b.elim fun χ b => ⟨ψ + χ, fun μ w t => by
        rw [add_mulVec, a μ w t, b μ w t, Pi.add_apply, add_smul]⟩
    | mul X Y _ _ a b => exact a.elim fun ψ a => b.elim fun χ b => ⟨χ * ψ, fun μ w t => by
        rw [← mulVec_mulVec, b μ w t, mulVec_smul, a μ w t, Pi.mul_apply, mul_smul]⟩
  obtain ⟨M, -, l⟩ := exists_mem_adjoin_eigen_action ((N' : ℂ) • hMem8 η) fun μ => (if ψ (μ / N') = 1 then 1 else 0 : ℤ)
  rw [show π * ε = ε * M from dg.ext fun μ w t => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, l (N' * μ) w (by rw [smul_mulVec, t, smul_smul]), mulVec_smul]
    simp only [mul_div_cancel_left₀ μ (Nat.cast_ne_zero.2 p'.ne')]
    split_ifs with s
    · rw [g μ w t, s, Int.cast_one]
    · rw [Int.cast_zero, zero_smul]
      refine (smul_eq_zero.1 (?_ : (ψ μ - 1) • π *ᵥ ε *ᵥ w = 0)).resolve_left (sub_ne_zero.2 s)
      rw [sub_smul, one_smul, ← mulVec_smul, ← g μ w t, mulVec_mulVec _ π π, id, sub_self], Nat.cast_mul, ← smul_mul_smul_comm,
    Nat.cast_mul, Nat.cast_pow]
  refine mul16 (fun i j => ?_) (integral_projector_bound (dg.of_dist_le2 (Subalgebra.smul_mem _ (Algebra.self_mem_adjoin_singleton ℂ _) _)) f1 f2 hConstraint (by
    rw [← complexMatrix_natSmul]
    exact (aeval_algHom_apply (Rat.castHom ℂ).mapMatrix.toIntAlgHom ((N' : ℚ) • η) f).trans
      ((congrArg _ hScale).trans (map_zero _))) d2 (fun i j => ?_) l) a' b'
  · exact hStepLe3 (PureShimuraBounds2.Setup6.primitive_bounded_by_killing_det ((e1 ε).1 r) i j)
  · have e : (q : ℂ) * ((N : ℂ) • (N' : ℂ) • hMem8 η) i j = ((N' * A i j : ℤ) : ℂ) := by
      have := congrArg (Rat.cast : ℚ → ℂ) (congrFun₂ a i j)
      simp only [Transfer4.queryKey, map_apply, Matrix.smul_apply, smul_eq_mul, hMem8] at this ⊢
      push_cast at this ⊢
      linear_combination -(N' : ℂ) * this
    have := intCast_le_one4 (v := v) (N' * A i j)
    rwa [← e, map_mul, o, one_mul] at this
end PureShimura2.EffectiveLieBound.CentralizersAndDiscriminants
namespace PureShimura2.EffectiveLieBound.CentralizersAndDiscriminants
open Matrix PureShimura2.L PureShimura2.LT PureShimura2.LT.A.K PureShimura2.GeometricPointStabilizers.R PureShimura2.PadicLevelBounds
open Algebra (adjoin commute_of_mem_adjoin_self)
open GeometricPointStabilizers (centralizerSet toFamily2)
theorem exists_bound_of_containsSpecialLinear {sizeBound13 : ℕ} (exists_model_with_given_periods : PureShimuraBounds2.ScaleAtLeast65536 sizeBound13) (minLie : F.MinimalLieDomainProperties) (D : Datum2) (hn : D.n ≤ sizeBound13) (hk : (killingMatrix2 D.L ℤ).det.natAbs ≤ sizeBound13) : ∃ c ≤ PureShimuraBounds2.A 9 sizeBound13, PureShimuraBounds2.Setup6.analyticConst D c := by
  refine ⟨(D.n.factorial * (D.n * (D.n * D.n) + 1) ^ D.n).factorial * (killingMatrix2 D.L ℤ).det.natAbs, by repeat' first | exact PureShimuraBounds2.Setup6.standardProductBasis ‹_› | exact PureShimuraBounds2.Setup6.up ‹_› | exact PureShimuraBounds2.Setup6.constantLift exists_model_with_given_periods (by decide) | with_reducible first | apply PureShimuraBounds2.Setup6.ad exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.segmentProfile exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.scale2 exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.toPoint2 exists_model_with_given_periods, mul_pos (Nat.factorial_pos _)
    (Int.natAbs_pos.2 fun z => killing_det_ne_zero (R := ℚ) D.mem ((Int.cast_det (killingMatrix2 D.L ℤ)).symm.trans (by rw [z, Int.cast_zero]))),
    fun U y a v d N P invLambdaPow realSquareMatrix hRangeSubset id p => ?_⟩
  obtain ⟨hTraceBounds, hTopGram⟩ := centralizer_split_of_minimal minLie D U y a invLambdaPow realSquareMatrix hRangeSubset
  have σ := semisimple_complexSpan invLambdaPow.1 ((minLie D _ y).2 invLambdaPow).2.1.ge
  obtain ⟨e, hCompat : HasIntegralGrading D.L e _⟩ := proj (M := degreeBlock (toFamily2 D U)) fun w => σ.newNodes
  obtain ⟨T, t1, t2⟩ := exists_self_normalizing_abelian_subspace D.mem (diagonalizable_of_separable_minpoly hRangeSubset.2.1)
  obtain ⟨R⟩ := root_system_of_toral _ D.L ℂ T ⟨_, D.mem⟩ (fun s m => (t1 s m).2) t2
  have k := integral_scaled_idempotent R σ hCompat (fun b h => sup_le_sup inf_le_left degreeBlock_center_eq.le (hTopGram b fun s m => h s ⟨m.1, t2 (mem_normalizer_iff4.2 fun t q =>
    Set.mem_of_eq_of_mem (hTraceBounds t (t1 t q).1 s m) T.zero_mem)⟩)) fun t m π q => id π (Algebra.adjoin_le
      (Set.singleton_subset_iff.2 (hRangeSubset.2.2 t m.1 (t1 t m.2).1)) q)
  have q : ∀ a b, bounded_generated_field_properties D.L (hLowBound3 _ a) (hLowBound3 _ b) = (a ⬝ᵥ killingMatrix2 D.L ℚ *ᵥ b : ℚ) := fun a b => by simp [hLowBound3, killingMatrix2, mulVec, dotProduct]
  have : P.map (Int.cast : ℤ → ℂ) = (N : ℂ) • e := Matrix.ext fun i j => by
    obtain ⟨p1, p2⟩ := p.2 (Pi.single j 1)
    have := σ.newNodes (sub_mem (Submodule.smul_mem _ (N : ℂ) (hCompat.le (hLowBound3 _ (matrixCentralizer (Pi.single j 1))))) (mem_degreeBlock2 p1))
      ((span_le_of_real_mem (S := LinearMap.ker (killingForm2 D.L _))).2 fun x m => show bounded_generated_field_properties D.L _ _ = 0 by
        rw [← hCompat.mem_hom_iff_intertwines.1 (mem_degreeBlock2 p1), ← mulVec_smul, ← mulVec_sub, hCompat.2.1, hCompat.mem_hom_iff_intertwines.1 (mem_degreeBlock2 m), Nat.cast_smul_eq_nsmul, ← map_nsmul,
          ← map_sub, q, ← Nat.cast_smul_eq_nsmul ℚ, p2 x m, Rat.cast_zero])
    simpa [hLowBound3, matrixCentralizer, mulVec, dotProduct, Pi.single_apply] using congrFun (sub_eq_zero.1 this).symm i
  rw [this, smul_comm]
  exact fun i j => (map_mul v.ν _ _).trans_le (mul_le_of_le_one_right (v.ν.nonneg _) (k i j))
end PureShimura2.EffectiveLieBound.CentralizersAndDiscriminants
namespace PureShimura2.EffectiveLieBound.TransferLemmas
open Matrix Polynomial PureShimura2.L
open Transfer4 (queryKey Lower2)
open SubdataAndModularForms (hMem8)
open PadicLevelBounds (Val RationalPeriodMap)
theorem exists_height_const_bound {sizeBound13 : ℕ} (exists_model_with_given_periods : PureShimuraBounds2.ScaleAtLeast65536 sizeBound13) (D : Datum2) (sz : PureShimuraBounds2.Setup6.SizeAtMost2 D sizeBound13) (R : ∃ C ≤ sizeBound13, PureShimuraBounds2.Setup6.smallSectionVectors D C) : ∃ c ≤ PureShimuraBounds2.A 12 sizeBound13, PureShimuraBounds2.Setup6.heightConst7 D c := by
  obtain ⟨C, _, R⟩ := R
  obtain ⟨_, hK⟩ := sz
  obtain ⟨K, _, hK⟩ : ∃ K ≤ sizeBound13, ∀ i j k, (D.L.c i j k).natAbs ≤ K := ⟨_, le_rfl, hK⟩
  generalize hm : (D.n + 1) * (D.n + 1) = m
  generalize hDataZ : 2 * (D.n ^ 7 * K * C + 1) = Z
  refine ⟨(Z + 4 * m) * m, by subst hm hDataZ; exact by repeat' first | exact PureShimuraBounds2.Setup6.standardProductBasis ‹_› | exact PureShimuraBounds2.Setup6.up ‹_› | exact PureShimuraBounds2.Setup6.constantLift exists_model_with_given_periods (by decide) | with_reducible first | apply PureShimuraBounds2.Setup6.ad exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.segmentProfile exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.scale2 exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.toPoint2 exists_model_with_given_periods, fun 𝔱 x δ N o ce h hDen fx => ?_⟩
  obtain ⟨d₁, b₁, hDenProp⟩ := den o h hDen fx
  obtain ⟨γ, hγ, r⟩ := R x o.1
  have hIdealUnit := ((canonical_heights_holds3 D 3).1 γ).1 hγ |>.1
  have hTranslate := (PrimeFiltrationFamily.translateWitt canonical_heights_holds3 lie_domain_transport_by_isomorphism2 hIdealUnit (compatible_of_admissible o)).1
  obtain ⟨v, pj, bv⟩ := r _ _ hTranslate (PrimeFiltrationFamily.projection_level_map_aut hIdealUnit hDenProp)
  have hAdZero : ∀ a ∈ 𝔱, ∀ b ∈ 𝔱, ad D.L ℚ a *ᵥ b = 0 := fun a p b q => mem_centralizer_iff2.1 (ce.ge q) a p
  have gi : ∀ y, castMap2 γ⁻¹ *ᵥ castMap2 γ *ᵥ y = y := fun y => by rw [mulVec_mulVec]; exact (congrArg (· *ᵥ y) (cast_integral_matrix_inv_products γ).2).trans (one_mulVec y)
  have tm : ∀ w, matrixCentralizer (γ⁻¹.1 *ᵥ v *ᵥ w) ∈ 𝔱 := fun w => by
    obtain ⟨y, p, e⟩ := (pj.2 w).1
    rw [PrimeFiltrationFamily.int_cast_mulVec_rat, ← e]
    exact (congrArg (· ∈ 𝔱) (gi y)).mpr p
  have I : ∀ s : Finset (Fin D.n), ∃ w : Vec2 D.n ℤ, (∀ i, |((v *ᵥ w) i : ℝ)| ≤ s.card * (D.n ^ 4 * (C * d₁ ^ 2 : ℕ))) ∧ ∀ j ∈ s,
      ad D.L ℚ (matrixCentralizer (γ⁻¹.1 *ᵥ v *ᵥ Pi.single j 1)) ∈ Algebra.adjoin ℚ {ad D.L ℚ (matrixCentralizer (γ⁻¹.1 *ᵥ v *ᵥ w))} := fun s => by
    induction s using Finset.induction_on with
    | empty => exact ⟨0, by simp, by simp⟩
    | insert j s hLow5 ih =>
      obtain ⟨w, hWMem10, hWSpec13⟩ := ih
      obtain ⟨k, hkScalar, hIntegralPoly⟩ := exists_scalar_mul_integral_poly (sub_eq_zero.1 (by rw [← ad_bracket_eq_commutator, hAdZero _ (tm w) _ (tm (Pi.single j 1)), ad_zero])) (hSignSq o ce (tm w))
        (hSignSq o ce (tm (Pi.single j 1)))
      refine ⟨w + (k : ℤ) • Pi.single j 1, fun i => ?_, ?_⟩
      · rw [mulVec_add, mulVec_smul, Finset.card_insert_of_notMem hLow5, mulVec_single_one, Pi.add_apply, Int.cast_add, Nat.cast_succ,
          add_one_mul]
        refine (abs_add_le _ _).trans (add_le_add (hWMem10 i) ?_)
        rw [Pi.smul_apply, smul_eq_mul, Int.cast_mul, abs_mul, Int.cast_natCast, Nat.abs_cast]
        exact mul_le_mul (by exact_mod_cast hkScalar) (bv i j) (abs_nonneg _) (by positivity)
      · rw [show matrixCentralizer (γ⁻¹.1 *ᵥ v *ᵥ (w + (k : ℤ) • Pi.single j 1)) = matrixCentralizer (γ⁻¹.1 *ᵥ v *ᵥ w) + (k : ℚ) • matrixCentralizer (γ⁻¹.1 *ᵥ v *ᵥ Pi.single j 1) by
          rw [mulVec_add, mulVec_add, mulVec_smul, mulVec_smul]; ext i; simp only [matrixCentralizer, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; push_cast; rfl,
          ad_add, ad_smul]
        refine Finset.forall_mem_insert _ _ _ |>.2 ⟨hIntegralPoly, fun i p => Algebra.adjoin_singleton_le ?_ (hWSpec13 i p)⟩
        exact (add_mem_cancel_right (Subalgebra.smul_mem _ hIntegralPoly (k : ℚ))).1 (Algebra.self_mem_adjoin_singleton ℚ _)
  obtain ⟨w, hWMem10, hWSpec13⟩ := I Finset.univ
  have ta := tm w
  have ga : γ.1 *ᵥ γ⁻¹.1 *ᵥ v *ᵥ w = v *ᵥ w := by rw [mulVec_mulVec, Units.mul_inv, one_mulVec]
  generalize γ⁻¹.1 *ᵥ v *ᵥ w = a at ta ga hWSpec13
  have al : ∀ b ∈ 𝔱, ad D.L ℚ b ∈ Algebra.adjoin ℚ {ad D.L ℚ (matrixCentralizer a)} := fun b p => gi b ▸ LinearGroup.EffectiveHeightBounds4.le_of_basis_mem pj hTranslate
    (W := (Algebra.adjoin ℚ {ad D.L ℚ (matrixCentralizer a)}).toSubmodule.comap (adLinear D.L ℚ ∘ₗ (castMap2 γ⁻¹).mulVecLin))
    (fun j => by have := hWSpec13 j (Finset.mem_univ j); rwa [PrimeFiltrationFamily.int_cast_mulVec_rat] at this) ⟨b, p, rfl⟩
  have zc : intMatrixHom (ad D.L ℤ a) = ad D.L ℚ (matrixCentralizer a) := by
    ext i j; change ((ad D.L ℤ a i j : ℤ) : ℚ) = _; simp [ad, matrixCentralizer, Matrix.sum_apply, -zsmul_eq_mul]
  obtain ⟨g, G, e⟩ := exists_tagged_annihilating_poly (R := D.n ^ 7 * K * (C * d₁ ^ 2) + 1) (zc ▸ (Matrix.isIntegral _).map intMatrixHom) (hSignSq o ce ta) fun z u ne e => by
    rw [show hMem8 (ad D.L ℚ (matrixCentralizer a)) = ad D.L ℂ fun i => a i by ext i j; simp [hMem8, ad, matrixCentralizer, Matrix.sum_apply]] at e
    have e' : hgZero2 ℂ γ *ᵥ _ = hgZero2 ℂ γ *ᵥ _ := congrArg (hgZero2 ℂ γ *ᵥ ·) e
    rw [mulVec_mulVec, cast_matrix_intertwines_ad hIdealUnit, ← mulVec_mulVec, mulVec_smul, show hgZero2 ℂ γ *ᵥ (fun i => (a i : ℂ)) = fun i => ((v *ᵥ w) i : ℂ) by
      rw [← ga]; ext i; simp [mulVec, dotProduct]] at e'
    refine (norm_eigenvalue_le (Y := D.n * (D.n * (D.n ^ 4 * (C * d₁ ^ 2 : ℕ)) * K)) (by positivity) (fun i j => ?_) (fun z => ne ?_) e').trans ?_
    · rw [ad, Matrix.sum_apply]
      refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul Finset.univ _ (D.n * (D.n ^ 4 * (C * d₁ ^ 2 : ℕ)) * K : ℝ) fun k _ => ?_).trans_eq
        (by simp))
      rw [Matrix.smul_apply, smul_eq_mul, norm_mul, Matrix.map_apply, Complex.norm_intCast, Complex.norm_intCast]
      refine mul_le_mul (by simpa using hWMem10 k) ?_ (abs_nonneg _) (by positivity)
      rw [← Int.cast_abs, ← Int.natCast_natAbs]
      exact_mod_cast hK k i j
    · rw [← one_mulVec u, ← (cast_integral_matrix_inv_products γ).2, ← mulVec_mulVec, z, mulVec_zero]
    · push_cast; linarith
  obtain ⟨k, F, s, e'⟩ := G.exists_root_of_pow_eq 0 (by rw [Int.cast_zero, norm_zero]; positivity)
  obtain ⟨d, d0, d1, u, u', e1⟩ := F.additional_joint_input_proof (Nat.succ_pos _)
  have B : 2 * (D.n ^ 7 * K * (C * d₁ ^ 2) + 1) ≤ (N + 2) ^ (Z + 4 * m) := by
    have a1 : d₁ ^ 2 ≤ (N + 2) ^ (4 * m) := (Nat.pow_le_pow_left (b₁.trans (Nat.pow_le_pow_left
      (show 2 * N ≤ (N + 2) ^ 2 by nlinarith) _)) 2).trans_eq (by rw [hm, ← pow_mul, ← pow_mul]; congr 1; omega)
    have a2 : Z ≤ (N + 2) ^ Z := (Nat.lt_pow_self (by omega)).le
    have a3 := Nat.mul_le_mul_left (D.n ^ 7 * K) (Nat.mul_le_mul_right (d₁ ^ 2) (le_refl C))
    have hPowPos := Nat.pow_pos (n := 2) hDenProp.1
    rw [pow_add]
    refine le_trans ?_ (Nat.mul_le_mul a2 a1)
    rw [← hDataZ]; nlinarith
  refine ⟨a, _, d, fun b => ⟨⟨hAdZero _ ta b, fun z => ce.le (mem_centralizer_iff2.2 fun y p => ?_)⟩, al b⟩, ⟨F.hMonic26, F.dg, by simp, ?_, fun z p => ?_⟩,
    d0, d1.trans ?_, Ideal.mem_span_pair.2 ⟨u, u', e1⟩⟩
  · obtain ⟨q, e⟩ := (Algebra.adjoin_singleton_eq_range_aeval ℚ _).le (al y p)
    have e : aeval (ad D.L ℚ (matrixCentralizer a)) q = ad D.L ℚ y := e
    have a1 := ev ((hAdZero _ ta y p).trans (zero_smul ℚ y).symm) q
    have a2 := ev (z.trans (zero_smul ℚ b).symm) q
    rw [e] at a1 a2
    obtain h0 | rfl := smul_eq_zero.1 (a1.symm.trans (ad_mulVec_self y))
    · rw [a2, h0, zero_smul]
    · rw [ad_zero, zero_mulVec]
  · refine Matrix.map_injective (Int.cast_injective (α := ℚ)) ((aeval_algHom_apply intMatrixHom _ _).symm.trans (Eq.trans ?_ (map_zero intMatrixHom).symm))
    rw [zc, e', map_mul, e, zero_mul]
  · refine (F.mem_roots_map_of_eval_eq_zero z (aeval_eq_zero_of_mem_rootSet p)).trans (Nat.cast_le.2 ((Nat.le_mul_of_pos_left _ two_pos).trans (B.trans
      (Nat.pow_le_pow_right (by omega) (Nat.le_mul_of_pos_right _ (by rw [← hm]; positivity))))))
  · rw [hm, pow_mul]; exact Nat.pow_le_pow_left B m
end PureShimura2.EffectiveLieBound.TransferLemmas
namespace PureShimura2.EffectiveLieBound
open Matrix
open Polynomial GeometricPointStabilizers.SpecialPointTorsion PureShimura2.L
open Transfer4 (queryKey Lower2)
theorem exists_domain_stabilizer_bound {sizeBound13 : ℕ} (exists_model_with_given_periods : PureShimuraBounds2.ScaleAtLeast65536 sizeBound13) (D : Datum2) (hn : D.n ≤ sizeBound13) (hTraceDescent : ∃ c ≤ sizeBound13, PureShimuraBounds2.Setup6.stabilizerConst (1 + D.n + D.n) c) : ∃ c ≤ PureShimuraBounds2.A 12 sizeBound13, PureShimuraBounds2.Setup6.normalizerConst D c := by
  obtain ⟨c, _, hTraceDescent⟩ := hTraceDescent
  obtain ⟨e1, he1⟩ : ∃ e, e = (c + 1) + c + (c + 1) * c := ⟨_, rfl⟩
  obtain ⟨e2, hExpDef⟩ : ∃ e, e = (c + 1) + (1 + e1) + c := ⟨_, rfl⟩
  refine ⟨c + e1 + e2 * D.n, by subst hExpDef he1; exact by repeat' first | exact PureShimuraBounds2.Setup6.standardProductBasis ‹_› | exact PureShimuraBounds2.Setup6.up ‹_› | exact PureShimuraBounds2.Setup6.constantLift exists_model_with_given_periods (by decide) | with_reducible first | apply PureShimuraBounds2.Setup6.ad exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.segmentProfile exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.scale2 exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.toPoint2 exists_model_with_given_periods, fun 𝔱 x B a f d hD hT => ?_⟩
  set ι := Int.castRingHom ℂ
  set intAd := ad D.L ℤ a
  set complexAd := intAd.map ι
  have hRatAdEqCast : ad D.L ℚ (matrixCentralizer a) = queryKey intAd := (scaleFactor5.SpecialPointStructure.ad_map_ringHom (Int.castRingHom ℚ) a).symm
  have hA : (ad D.L ℚ (matrixCentralizer a)).map (Rat.cast : ℚ → ℂ) = complexAd := hRatAdEqCast ▸ Matrix.ext fun _ _ => Rat.cast_intCast _
  have hx : x ∈ D.X := hD.1
  have H : LinearGroup.IsKilledByAd D x (matrixCentralizer a) := by
    show ad D.L ℝ x *ᵥ countable_algebraicClosure_rat (matrixCentralizer a) = 0
    refine Submodule.span_induction (p := fun y _ => ad D.L ℝ y *ᵥ countable_algebraicClosure_rat (matrixCentralizer a) = 0) ?_ ?_ ?_ ?_ hD.2.2
    · rintro _ ⟨b, hb, rfl⟩
      rw [ad_mul_vec_antisymm, ad_rat_cast_real, realMatrix_mulVec_cast, show ad D.L ℚ (matrixCentralizer a) *ᵥ b = 0 from ((hT.ker b).1.1 hb)]
      funext i; simp [countable_algebraicClosure_rat]
    · rw [ad_zero, zero_mulVec]
    · intro y z _ _ hy hz; rw [ad_add, add_mulVec, hy, hz, add_zero]
    · intro r y _ hy; rw [ad_smul, smul_mulVec, hy, smul_zero]
  have hAdExistence := @ex D x hx (matrixCentralizer a) H complexAd hA
  have ex' : ∀ hSqLeCube M2 : SquareMatrix D.n ℂ, (∀ μ ∈ SubFamily complexAd, ∀ v, complexAd *ᵥ v = μ • v → hSqLeCube *ᵥ v = M2 *ᵥ v) → hSqLeCube = M2 :=
    fun hSqLeCube M2 hh => hAdExistence fun μ m _ v k => hh μ m v k
  obtain ⟨s1, s2, hSpec2⟩ := toFamily2 intAd
  have hfr : ∀ (μ : ℂ) v, v ≠ 0 → complexAd *ᵥ v = μ • v → ‖μ‖ ≤ B := fun μ v z e => by
    have t := aeval_mulVec_eigen e (f.map ι)
    rw [← map_aeval_eq_aeval_map5, hT.right_base_of_compatible_forms.2.2.2.1, Matrix.map_zero _ (map_zero ι), zero_mulVec] at t
    have t' := (smul_eq_zero.1 t.symm).resolve_right z
    refine hT.right_base_of_compatible_forms.2.2.2.2 μ (mem_rootSet.2 ⟨hT.right_base_of_compatible_forms.1.ne_zero, ?_⟩)
    rw [aeval_def, eval₂_eq_eval_map, algebraMap_int_eq]; exact t'
  have hEigenBound : ∀ μ ∈ SubFamily complexAd, ‖μ‖ ≤ B := fun μ m => by
    rcases m with rfl | ⟨v, z, e | e⟩
    · simp
    · exact hfr μ v z e
    · exact norm_neg μ ▸ hfr (-μ) v z (by rw [neg_smul, ← e, neg_mulVec, neg_neg])
  obtain ⟨P, q, m, z₀, u⟩ := hTraceDescent (SubFamily complexAd) B s1 s2 fun μ hμ => ⟨(hSpec2 μ hμ).1, hEigenBound μ hμ, (hSpec2 μ hμ).2⟩
  obtain ⟨sizeWitness, hPc, hqs, hm0, hz₀, hSizeAux, hqz⟩ := u.sz
  have hy0 : ∀ μ ∈ SubFamily complexAd, ((P.map (evalRingHom (z₀ : ℤ)) - C (q.eval (z₀ : ℤ))).map ι).eval μ = 0 ↔ μ = 0 := fun μ hμ => by
    rw [eval_specialized_sub_const, Int.cast_natCast, ← u.zero (.inl rfl), sub_eq_zero]
    exact ⟨fun t => u.inj hμ (.inl rfl) t, fun t => t ▸ rfl⟩
  obtain ⟨ρ, V, hRhoPos, hMSq, hMAux, hPowerEstimate⟩ := exists_integral_projection_scaled intAd (SubFamily complexAd) s1 ex' _ hy0
  obtain ⟨C1, hCoeffBoundDef⟩ : ∃ C1 : ℕ, C1 = (c + 1) * (B + 2) ^ c * (c + 1) ^ c := ⟨_, rfl⟩
  have hqc : ∀ i, |q.coeff i| ≤ ((B + 2) ^ c : ℕ) := hqs.2
  have hQz : |q.eval (z₀ : ℤ)| ≤ C1 := hCoeffBoundDef ▸ abs_eval_nat_le_of_coeff_bound hqs.1 hqc hz₀
  have hPz : ∀ k, |(P.coeff k).eval (z₀ : ℤ)| ≤ C1 := fun k => hCoeffBoundDef ▸ abs_eval_nat_le_of_coeff_bound (hPc k).1 (hPc k).2 hz₀
  have hSpecializedDegreeLe : (P.map (evalRingHom (z₀ : ℤ)) - C (q.eval (z₀ : ℤ))).natDegree ≤ c :=
    (natDegree_sub_le _ _).trans (max_le ((natDegree_map_le (f := evalRingHom (z₀ : ℤ)) (p := P)).trans sizeWitness) (by rw [natDegree_C]; exact Nat.zero_le _))
  have hyc : ∀ i, |(P.map (evalRingHom (z₀ : ℤ)) - C (q.eval (z₀ : ℤ))).coeff i| ≤ ((2 * C1 : ℕ) : ℤ) := fun i => by
    rw [coeff_sub, coeff_map, coeff_C, coe_evalRingHom, sub_eq_add_neg]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg]
    push_cast
    split_ifs
    · linarith [hPz i, hQz]
    · rw [abs_zero]; linarith [hPz i, abs_nonneg ((P.coeff i).eval (z₀ : ℤ))]
  obtain ⟨evalBound, hEvalBoundDef⟩ : ∃ evalBound : ℕ, evalBound = (c + 1) * (2 * C1) * (B + 1) ^ c := ⟨_, rfl⟩
  have hCoeffBoundPos : 0 < C1 := by rw [hCoeffBoundDef]; positivity
  have hEvalBoundPos : 0 < evalBound := by rw [hEvalBoundDef]; positivity
  have hRhoLe : ρ.natAbs ≤ evalBound ^ D.n := by
    have t := hPowerEstimate evalBound (by exact_mod_cast hEvalBoundPos) fun μ hμ => (norm_eval_le_of_coeff_bound4 hSpecializedDegreeLe hyc (hEigenBound μ hμ)).trans_eq (by rw [hEvalBoundDef]; push_cast; ring)
    have : (ρ.natAbs : ℝ) ≤ (evalBound : ℝ) ^ D.n := by rw [Nat.cast_natAbs]; push_cast; exact t
    exact_mod_cast this
  refine ⟨(q.eval 0 * q.eval (z₀ : ℤ) * ρ).natAbs, Int.natAbs_pos.2 (mul_ne_zero (mul_ne_zero hSizeAux hqz) hRhoPos), ?_, ?_⟩
  · rw [Int.natAbs_mul, Int.natAbs_mul]
    have hTwoLeBAddTwo : 2 ≤ B + 2 := by omega
    have h1 : (q.eval 0).natAbs ≤ (B + 2) ^ c := by
      have := hqc 0
      rw [coeff_zero_eq_eval_zero] at this
      exact Int.ofNat_le.1 (by rw [Int.natCast_natAbs]; exact_mod_cast this)
    have h2 : (q.eval (z₀ : ℤ)).natAbs ≤ C1 := Int.ofNat_le.1 (by rw [Int.natCast_natAbs]; exact hQz)
    have hCoeffBoundLePow : C1 ≤ (B + 2) ^ e1 := by
      rw [hCoeffBoundDef, he1, pow_add, pow_add, pow_mul]
      exact Nat.mul_le_mul (Nat.mul_le_mul (le_add_two_pow_self2 _ _) le_rfl) (Nat.pow_le_pow_left (le_add_two_pow_self2 _ _) _)
    have hEvalBoundLePow : evalBound ≤ (B + 2) ^ e2 := by
      calc evalBound = (c + 1) * (2 * C1) * (B + 1) ^ c := hEvalBoundDef
        _ ≤ (B + 2) ^ (c + 1) * ((B + 2) ^ 1 * (B + 2) ^ e1) * (B + 2) ^ c :=
          Nat.mul_le_mul (Nat.mul_le_mul (le_add_two_pow_self2 _ _) (Nat.mul_le_mul (by rw [pow_one]; exact hTwoLeBAddTwo) hCoeffBoundLePow)) (Nat.pow_le_pow_left (by omega) _)
        _ = (B + 2) ^ e2 := by rw [hExpDef, pow_add, pow_add, pow_add]; ring
    calc _ ≤ (B + 2) ^ c * (B + 2) ^ e1 * ((B + 2) ^ e2) ^ D.n :=
          Nat.mul_le_mul (Nat.mul_le_mul h1 (h2.trans hCoeffBoundLePow)) (hRhoLe.trans (Nat.pow_le_pow_left hEvalBoundLePow _))
      _ = _ := by rw [pow_add, pow_add, pow_mul]
  · intro l _ N hl hN hCoprime
    have hp : l.Prime := Fact.out
    have hz : ∀ z : ℤ, (z : ZMod l) = 0 ↔ (l : ℤ) ∣ z := fun z => ZMod.intCast_zmod_eq_zero_iff_dvd z l
    have hl' : ¬ (l : ℤ) ∣ q.eval 0 * q.eval (z₀ : ℤ) * ρ := fun h => hl (Int.natCast_dvd.1 h)
    have hQZeroModNeZero : ((q.eval 0 : ℤ) : ZMod l) ≠ 0 := fun h => hl' (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left ((hz _).1 h) _) _)
    have hQAtZModNeZero : ((q.eval (z₀ : ℤ) : ℤ) : ZMod l) ≠ 0 := fun h => hl' (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right ((hz _).1 h) _) _)
    have hRhoModNeZero : ((ρ : ℤ) : ZMod l) ≠ 0 := fun h => hl' (dvd_mul_of_dvd_right ((hz _).1 h) _)
    have hPrimeNotDvdN : ¬ l ∣ N := (Nat.Prime.coprime_iff_not_dvd hp).1 (Nat.coprime_comm.1 hCoprime)
    have fN : (N : ZMod l) ≠ 0 := fun h => hPrimeNotDvdN ((ZMod.natCast_eq_zero_iff N l).1 h)
    obtain ⟨w, hw⟩ : ∃ w : ℤ, ((q.eval 0 * N * w : ℤ) : ZMod l) = ((z₀ : ℤ) : ZMod l) := by
      refine ⟨((((z₀ : ℤ) : ZMod l) * (((q.eval 0 : ℤ) : ZMod l) * (N : ZMod l))⁻¹ : ZMod l).val : ℤ), ?_⟩
      simp only [Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val]
      field_simp
    set φ := Int.castRingHom (ZMod l)
    have hφt : φ (q.eval 0 * N * w) = φ (z₀ : ℤ) := hw
    have hqt : φ (q.eval (q.eval 0 * N * w)) = φ (q.eval (z₀ : ℤ)) := by rw [← eval₂_hom, hφt, eval₂_hom]
    have hMapQEvalNeZero : φ (q.eval (q.eval 0 * N * w)) ≠ 0 := hqt ▸ hQAtZModNeZero
    have hQEvalNeZero : q.eval (q.eval 0 * N * w) ≠ 0 := fun h => hMapQEvalNeZero (by rw [h, map_zero])
    obtain ⟨evalQuotient, hEvalSubEqMul⟩ := sub_dvd_eval_sub (q.eval 0 * N * w) 0 q
    have hQEvalFactor : q.eval (q.eval 0 * N * w) = q.eval 0 * (1 + N * w * evalQuotient) := by linear_combination hEvalSubEqMul
    have hu0 : (1 + N * w * evalQuotient : ℤ) ≠ 0 := fun h => hQEvalNeZero (by rw [hQEvalFactor, h, mul_zero])
    have ht' : aeval ((q.eval 0 * N * w : ℤ) : ℚ) q ≠ 0 := by rw [aeval_int_cast_eq]; exact Int.cast_ne_zero.2 hQEvalNeZero
    have n' := (Rat.cast_ne_zero (α := ℂ)).2 ht'
    have hAevalZeroEqOne : aeval (0 : ℂ) (specializeDivide P q ((q.eval 0 * N * w : ℤ) : ℚ)) = 1 := by
      rw [(hLePowOne P q _ 0).1, u.zero (.inl rfl), ← (hLePowOne P q _ 0).2, inv_mul_cancel₀ n']
    obtain ⟨Is, inv, fix⟩ := first_joint_of_inputs hx H hA hAevalZeroEqOne fun μ m ν m' hNe => by
      have := congrArg (eval ((((q.eval 0 * N * w : ℤ) : ℚ)) : ℂ)) (u.mul μ m ν m' hNe)
      rw [eval_mul, eval_mul, ← (hLePowOne P q _ 0).2] at this
      rw [(hLePowOne P q _ _).1, (hLePowOne P q _ _).1, (hLePowOne P q _ _).1, mul_mul_mul_comm, ← this]
      field_simp
    set s := aeval (ad D.L ℚ (matrixCentralizer a)) (specializeDivide P q ((q.eval 0 * N * w : ℤ) : ℚ))
    have hEigenActionAux : ∀ (A' : SquareMatrix D.n ℤ) (sg : ℂ → ℂ), (∀ μ v, complexAd *ᵥ v = μ • v → A'.map ι *ᵥ v = sg μ • v) →
        (∀ μ ∈ SubFamily complexAd, -μ ∈ SubFamily complexAd → sg μ ∈ SubFamily complexAd) → ∀ i j, (aeval (A'.map C) P i j).coeff 0 = if i = j then q.eval 0 else 0 := by
      intro A' sg hMapped5 hEigenImageMem i j
      have := Matrix.map_injective (Int.castRingHom ℂ).injective_int (hAdExistence (M := (((aeval (A'.map C) P).map (·.coeff 0))).map ι)
        (M' := (q.coeff 0 • (1 : SquareMatrix D.n ℤ)).map ι) fun μ m m' v k => (mulVec_coeff_eigen P 0 (hMapped5 μ v k)).trans (by
          rw [← RingHom.mapMatrix_apply, map_zsmul, RingHom.map_one, smul_mulVec, one_mulVec, (u.jets _ (hEigenImageMem μ m m')).1,
            Int.cast_smul_eq_zsmul]))
      have t := congrFun (congrFun this i) j
      simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at t
      rw [t, coeff_zero_eq_eval_zero]; split_ifs <;> simp
    have hAdIdentityCase := hEigenActionAux intAd id (fun μ v k => k) fun μ m _ => m
    have G2 := hEigenActionAux (-intAd) Neg.neg (fun μ v k => by rw [Matrix.map_neg _ (map_neg ι), neg_mulVec, k, neg_smul]) fun μ _ m' => m'
    obtain ⟨H1, hFirstMatrixSpec⟩ := exists_integral_correction_matrix _ _ hAdIdentityCase N w q _ hQEvalFactor hu0 hSizeAux
    obtain ⟨H2, hSecondMatrixSpec⟩ := exists_integral_correction_matrix _ _ G2 N w q _ hQEvalFactor hu0 hSizeAux
    have hs : s = ((1 + N * w * evalQuotient : ℤ) : ℚ)⁻¹ • (1 + ((N * w : ℤ) : ℚ) • queryKey H1) := by
      rw [← hFirstMatrixSpec, ← aeval_int_cast_eq, ← evalTwo, ← hRatAdEqCast]
    have hs' : aeval (-ad D.L ℚ (matrixCentralizer a)) (specializeDivide P q ((q.eval 0 * N * w : ℤ) : ℚ)) =
        ((1 + N * w * evalQuotient : ℤ) : ℚ)⁻¹ • (1 + ((N * w : ℤ) : ℚ) • queryKey H2) := by
      rw [← hSecondMatrixSpec, ← aeval_int_cast_eq, ← evalTwo, hRatAdEqCast, queryKey, queryKey, Matrix.map_neg _ Int.cast_neg]
    have hs0 : s = (aeval ((q.eval 0 * N * w : ℤ) : ℚ) q)⁻¹ • (aeval (intAd.map C) P).map (aeval ((q.eval 0 * N * w : ℤ) : ℚ)) := by
      show aeval (ad D.L ℚ (matrixCentralizer a)) _ = _
      rw [hRatAdEqCast]; exact evalTwo P q _ intAd
    generalize hu : (1 + N * w * evalQuotient : ℤ) = u at hs hs' hQEvalFactor hu0
    obtain ⟨ε, hNatAbsEqSignMul, hε2⟩ : ∃ ε : ℤ, ((u.natAbs : ℤ)) = ε * u ∧ ε * ε = 1 := by
      rcases Int.natAbs_eq u with h | h
      · exact ⟨1, by linarith, by norm_num⟩
      · exact ⟨-1, by linarith, by norm_num⟩
    have hRatNatAbsEqSignMul : ((u.natAbs : ℕ) : ℚ) = ε * u := by
      rw [show ((u.natAbs : ℕ) : ℚ) = ((u.natAbs : ℤ) : ℚ) from (Int.cast_natCast _).symm, hNatAbsEqSignMul, Int.cast_mul]
    have hRatUNeZero : (u : ℚ) ≠ 0 := Int.cast_ne_zero.2 hu0
    have hsi : s⁻¹ = aeval (-ad D.L ℚ (matrixCentralizer a)) (specializeDivide P q ((q.eval 0 * N * w : ℤ) : ℚ)) := Matrix.inv_eq_right_inv inv
    refine ⟨s, u.natAbs, (ε * w) • (H1 - evalQuotient • 1), Is.2.2, fun b hb => fix b ((hT.ker b).1.1 hb), ?_,
      ⟨Int.natAbs_pos.2 hu0, (isUnit_det_of_right_inverse inv).ne_zero, ε • (1 + (N * w) • H1), ε • (1 + (N * w) • H2), ?_, ?_⟩,
      ?_, ?_⟩
    · refine Nat.Coprime.mul_right ?_ ?_
      · refine Nat.coprime_comm.1 ((Nat.Prime.coprime_iff_not_dvd hp).2 fun h => hMapQEvalNeZero ?_)
        rw [hQEvalFactor, map_mul, show φ u = 0 from (hz u).2 (Int.natCast_dvd.2 h), mul_zero]
      · show Nat.gcd u.natAbs N = 1
        have h1 : ((Nat.gcd u.natAbs N : ℕ) : ℤ) ∣ u := Int.natCast_dvd.2 (Nat.gcd_dvd_left _ _)
        have h2 : ((Nat.gcd u.natAbs N : ℕ) : ℤ) ∣ (N : ℤ) := Int.natCast_dvd_natCast.2 (Nat.gcd_dvd_right _ _)
        have h3 : ((Nat.gcd u.natAbs N : ℕ) : ℤ) ∣ 1 := by
          have := dvd_sub h1 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h2 w) evalQuotient)
          rwa [show u - ↑N * w * evalQuotient = 1 by rw [← hu]; ring] at this
        exact Nat.dvd_one.1 (Int.natCast_dvd_natCast.1 (by simpa using h3))
    · rw [hs]
      refine Matrix.ext fun i j => ?_
      simp only [queryKey, Matrix.map_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, smul_eq_mul, hRatNatAbsEqSignMul]
      split_ifs <;> push_cast <;> field_simp
    · rw [hsi, hs']
      refine Matrix.ext fun i j => ?_
      simp only [queryKey, Matrix.map_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, smul_eq_mul, hRatNatAbsEqSignMul]
      split_ifs <;> push_cast <;> field_simp
    · rw [hs]
      refine Matrix.ext fun i j => ?_
      simp only [queryKey, Matrix.map_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply, smul_eq_mul, hRatNatAbsEqSignMul]
      have hu' : (u : ℚ) = 1 + N * w * evalQuotient := by rw [← hu]; push_cast; ring
      split_ifs <;> push_cast <;> field_simp <;> rw [hu'] <;> ring
    · intro point _
      set evalMat := aeval intAd (P.map (evalRingHom (z₀ : ℤ)) - C (q.eval (z₀ : ℤ)))
      set evalDiff := aeval intAd (P.map (evalRingHom (q.eval 0 * N * w)) - C (q.eval (q.eval 0 * N * w)))
      set correctionMatrix : SquareMatrix D.n ℚ := 1 - (ρ : ℚ)⁻¹ • queryKey (V * evalMat)
      have hRatRhoNeZero : (ρ : ℚ) ≠ 0 := Int.cast_ne_zero.2 hRhoPos
      have hCastMul : ∀ A X : SquareMatrix D.n ℤ, queryKey A * queryKey X = queryKey (A * X) := fun A X => (Matrix.map_mul (f := Int.castRingHom ℚ)).symm
      have hMulZero : queryKey intAd * correctionMatrix = 0 := by
        have e : correctionMatrix = (ρ : ℚ)⁻¹ • queryKey (ρ • 1 - V * evalMat) := Matrix.ext fun i j => by
          simp only [correctionMatrix, queryKey, Matrix.map_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply, smul_eq_mul]
          split_ifs <;> push_cast <;> field_simp
        rw [e, Matrix.mul_smul, hCastMul, hMAux]
        ext i j; simp [queryKey]
      have hcol : ∀ j, ad D.L ℚ (matrixCentralizer a) *ᵥ (fun k => correctionMatrix k j) = 0 := fun j => funext fun i => by
        have := congrFun (congrFun hMulZero i) j
        rw [hRatAdEqCast]; simpa [Matrix.mul_apply, mulVec, dotProduct] using this
      have hsP : s * correctionMatrix = correctionMatrix := Matrix.ext fun i j => by
        have := congrFun (fix _ (hcol j)) i
        simpa [Matrix.mul_apply, mulVec, dotProduct] using this
      have hmem : (E.toPadicSquareMatrix correctionMatrix : SquareMatrix D.n ℚ_[l]) *ᵥ point ∈ hsCompat l 𝔱 := by
        have e : (E.toPadicSquareMatrix correctionMatrix : SquareMatrix D.n ℚ_[l]) *ᵥ point = ∑ j, point j • GeometricPointStabilizers.indexMap2 (fun k => correctionMatrix k j) := funext fun i => by
          simp [mulVec, dotProduct, E.toPadicSquareMatrix, GeometricPointStabilizers.indexMap2, Finset.sum_apply, mul_comm]
        rw [e]
        exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, (hT.ker _).1.2 (hcol j), rfl⟩)
      have hMapEq : queryKey evalDiff = (aeval (intAd.map C) P).map (aeval ((q.eval 0 * N * w : ℤ) : ℚ)) -
          ((q.eval (q.eval 0 * N * w) : ℤ) : ℚ) • 1 := by
        have hMapped5 := map_aeval_eq_aeval_map5 (evalRingHom (q.eval 0 * N * w)) (intAd.map C) P
        rw [show (intAd.map C).map (evalRingHom (q.eval 0 * N * w)) = intAd from Matrix.ext fun i j => by simp] at hMapped5
        ext i j
        simp only [evalDiff, map_sub, aeval_C, ← hMapped5, Algebra.algebraMap_eq_smul_one, queryKey, Matrix.map_apply, Matrix.sub_apply,
          Matrix.smul_apply, Matrix.one_apply, aeval_int_cast_eq, smul_eq_mul, coe_evalRingHom]
        push_cast; split_ifs <;> simp
      have hSmulEq : ((q.eval (q.eval 0 * N * w) : ℤ) : ℚ) • (s - 1) = queryKey evalDiff := by
        rw [hMapEq, hs0, aeval_int_cast_eq, smul_sub, smul_smul, mul_inv_cancel₀ (Int.cast_ne_zero.2 hQEvalNeZero), one_smul]
      have hS := padic_cast_scaled_diff (l := l) hSmulEq
      rw [padic_cast_one] at hS
      have hRhoSmulOneSubCorrection : ((ρ : ℤ) : ℚ) • (1 - correctionMatrix) = queryKey (V * evalMat) := by
        simp only [correctionMatrix, sub_sub_cancel, smul_smul, mul_inv_cancel₀ hRatRhoNeZero, one_smul]
      have hP := padic_cast_scaled_diff (l := l) hRhoSmulOneSubCorrection
      rw [padic_cast_one] at hP
      have hK : V * evalDiff * (V * evalMat) = (ρ • 1 + V * (evalDiff - evalMat)) * (V * evalMat) := by
        calc V * evalDiff * (V * evalMat) = V * evalMat * (V * evalMat) + V * (evalDiff - evalMat) * (V * evalMat) := by noncomm_ring
          _ = _ := by rw [hMSq, add_mul, smul_mul, one_mul]
      have hEvalDiffMapEq : evalDiff.map φ = evalMat.map φ := by
        simp only [evalDiff, evalMat]
        rw [map_aeval_eq_aeval_map5, map_aeval_eq_aeval_map5, map_specialize_sub_const, map_specialize_sub_const, hφt]
      have hMapCorrectionEqScalar : φ.mapMatrix (ρ • 1 + V * (evalDiff - evalMat)) = φ ρ • (1 : SquareMatrix D.n (ZMod l)) := by
        rw [map_add, map_mul, map_sub, RingHom.mapMatrix_apply φ evalDiff, RingHom.mapMatrix_apply φ evalMat, hEvalDiffMapEq, sub_self, mul_zero, add_zero]
        ext i j
        rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.one_apply]
        split_ifs <;> simp
      have hPrimeNotDvdDet : ¬ (l : ℤ) ∣ (ρ • 1 + V * (evalDiff - evalMat)).det := fun hd => by
        have e := (hz _).2 hd
        rw [← eq_intCast φ, RingHom.map_det, hMapCorrectionEqScalar, det_smul, det_one, mul_one, Fintype.card_fin] at e
        exact pow_ne_zero _ hRhoModNeZero e
      have hSP : (E.toPadicSquareMatrix s : SquareMatrix D.n ℚ_[l]) * E.toPadicSquareMatrix correctionMatrix = E.toPadicSquareMatrix correctionMatrix :=
        (Matrix.map_mul (f := Rat.castHom ℚ_[l])).symm.trans (congrArg (·.map (Rat.castHom ℚ_[l])) hsP)
      refine ⟨E.toPadicSquareMatrix correctionMatrix *ᵥ point, ⟨Submodule.mem_top, hmem⟩, ?_⟩
      rw [pow_zero, one_mul]
      exact norm_sub_proj_le_norm_sub _ _ _ V evalDiff (V * evalMat) _ ρ hQEvalNeZero hRhoPos hS hP hK hPrimeNotDvdDet hSP point
end PureShimura2.EffectiveLieBound
