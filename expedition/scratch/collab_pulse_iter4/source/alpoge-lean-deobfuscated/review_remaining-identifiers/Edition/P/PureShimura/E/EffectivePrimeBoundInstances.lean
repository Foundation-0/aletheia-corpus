/- Reading edition
Records two effective prime bound instances, attached to power of two constraint levels 32
and 33, each derived from the boundedness hypothesis on fiber witnesses.
-/

import P.PureShimura.E.EffectivePrimeBoundsForPowerConstraints

set_option autoImplicit false
noncomputable section
namespace PureShimura2.FrobeniusChartsAndTransfer.coordDiff
open Matrix PureShimura2.L PureShimura2.FiniteGrowthAlgebra LatticeModel LatticeModel.K LatticeModel.A Complex
open PureShimura2.LT.A hiding ratVecToComplex rat_cast_single_one rat_cast_int_matrix_mulVec ratCast_matrix_injective
open Transfer4 (WeightedLieData)
open SecondAuxIndex (selectCoordinateBlock torusElement2)
open normProduct (ratMatrixToComplex translateWitt IsBoundedIsogeny PreservesIntegralityOnKernel)
open PureShimuraBounds2.FiniteGrowthAlgebra (powerOfTwo_bounds exists_cartan_unit_bound exists_factorial_unit_bound exists_common_denominator_bound det_inverse_integral_bound exists_separating_weight_vector exists_prime_separating_character transfer_lower_bound inverse_lower_bound projector_lower_bound)
theorem _root_.PureShimuraBounds2.FiniteGrowthAlgebra.intervalProjection2 (w : boundedFiberWitnesses) : PureShimuraBounds2.FiniteGrowthAlgebra.EffectivePrimeBound (PureShimuraBounds2.FiniteGrowthAlgebra.PowerOfTwoConstraints · 32) ExistenceStatement rfl := fun D C g selectionMatrix R₀ hTData => by
  have hT := powerOfTwo_bounds hTData.1
  choose b hb using g.hH.1.base.1
  have u1 : ∀ (t : Fin g.l → _) Q Q', (IsCompatibleProjection g.H g.H₀ Q ∧ ∀ j, Q (b j) (t j) = 1) → (IsCompatibleProjection g.H g.H₀ Q' ∧ ∀ j, Q' (b j) (t j) = 1) → Q = Q' :=
    fun t Q Q' a a' => a.1.model_hom_ext_of_projection a'.1 hb a.2 a'.2
  have hGaloisStable : ∀ (t : Fin g.l → _) Q (σ : IsIntegralAutomorph), (IsCompatibleProjection g.H g.H₀ Q ∧ ∀ j, Q (b j) (t j) = 1) → IsCompatibleProjection g.H g.H₀ (Q.map σ) ∧ ∀ j, Q.map σ (b j) (t j) = 1 :=
    fun t Q σ a => ⟨a.1.map σ, fun j => (congrArg σ (a.2 j)).trans (map_one σ)⟩
  obtain ⟨c₁, _, h₁⟩ := exists_common_denominator_bound w (fun (t : Fin g.l → _) Q => IsCompatibleProjection g.H g.H₀ Q ∧ ∀ j, Q (b j) (t j) = 1) fun t Q a =>
    transfer_lower_bound hTData.budget hTData.2.2.1 hT.1 a.1 hb a.2
  obtain ⟨c₂, _, h₂⟩ := exists_common_denominator_bound w (fun (t : Fin g.l → _) (S : Matrix (Fin D.n) (Fin g.s.N) ℂ) =>
      ∃ Q, (IsCompatibleProjection g.H g.H₀ Q ∧ ∀ j, Q (b j) (t j) = 1) ∧ Q * S = 1 ∧ IsCompatibleDerivation g.H₀.L (S * Q))
    fun t S ⟨Q, a, c, d⟩ => inverse_lower_bound hTData.2.2.1 hT.1 a.1 (transfer_lower_bound hTData.budget hTData.2.2.1 hT.1 a.1 hb a.2) c d
  obtain ⟨c₃, _ : c₃ ≤ PureShimuraBounds2.FiniteGrowthAlgebra.PowerOfTwoConstraints R₀ 31, -, h₃⟩ := PureShimuraBounds2.FiniteGrowthAlgebra.auxiliary_bound_of_function_estimate w D C g selectionMatrix R₀ hTData
  refine ⟨c₁ + c₂ + c₃ + 1, by beta_reduce; omega, by omega, ?_⟩
  clear hT hTData
  refine And.right (a := True) ⟨trivial, fun p _ e u l => ?_⟩
  have s : HasLocalProductExpansion e := ⟨w, term_model_exists D C e.toDominatesLogIterates, (h₃ p e u (by omega)).1⟩
  subst u
  obtain ⟨-, -, -, -, ⟨i, ci, -⟩, -⟩ := e.exists_iterated_contraction.hLiftCongr
  obtain ⟨a, ha, x, E, on⟩ := e.approxData.cover 1 D.y₀ (Nat.coprime_one_left p) ⟨i, ci⟩
  obtain ⟨g, g1, f, q, t, ht⟩ := s.d.binaryEquiv integral_semisimple_conjugacy ((frame_iff_frame_matrix (s := e.toTaggedSlotIndex)).1 (a.fr x _ E on).2.1) hb
  obtain ⟨Q, hQ⟩ := h₁ p e.toLoc (by omega) t _ ⟨q, ht⟩
  obtain ⟨S', e1, cd⟩ := q.filteredWindow
  obtain ⟨S, rfl⟩ := h₂ p e.toLoc (by omega) t S' ⟨_, ⟨q, ht⟩, e1, cd⟩
  obtain ⟨P, P', p1, p2⟩ := s.P
  have hF : netParams e (Q * P') = g * E := by rw [complexify_mul2, p2, show netParams e Q = _ from hQ, Matrix.mul_assoc, s.d.r, Matrix.mul_one]
  have sF := u1 t _ _ (hGaloisStable t _ e.v.σ ⟨q, ht⟩) ⟨q, ht⟩
  obtain ⟨g', g2, e2⟩ := SecondAuxIndex.G_le_units (exists_factorial_bound2 e.hH.1).1.toTaggedIndex g1
  have hE : E = g' * netParams e (Q * P') := by rw [hF, ← Matrix.mul_assoc, mul_eq_one_comm.1 e2, Matrix.one_mul]
  rw [← hF] at f q e1 cd sF
  refine ⟨Q * P', ?_⟩
  clear hF hQ ht h₁ h₂ h₃ u1 hGaloisStable
  generalize Q * P' = F at *
  obtain ⟨V, exists_shift⟩ := q.exists_shift
  obtain ⟨dl, ν', u', hDeg, mu⟩ := s.segmentProfile f q exists_shift
  refine ⟨⟨frame_iff_frame_matrix.2 f, matrixMap_injective ?_, fun a m => s.d.mulVec_mem_zero_weight q (M.mem_degreeBlock (cast_mem_realSpan m))⟩, ⟨P * S, matrixMap_injective ?_, fun d α hk => ?_⟩, fun L a' m x y E' o => ?_, dl,
    fun N τ ⟨h, t, hk, m, z⟩ => ?_, fun N ν rowSchedule => ?_⟩
  · rw [Matrix.map_mul, s.signMatrix.1] at sF
    rw [← Matrix.mul_one (netParams e F), ← s.d.r, ← Matrix.mul_assoc, ← sF, Matrix.mul_assoc, s.d.r, Matrix.mul_one]
    exact Matrix.ext fun i j => embed_frobenius_eq_galois _ _
  · rw [complexify_mul2, complexify_mul2, p1, ← Matrix.mul_assoc]
    exact e1.trans (Matrix.map_one _ (map_zero (toComplex2 e.toLoc)) (map_one (toComplex2 e.toLoc))).symm
  · have c := cd.powAct s.d.rational_period_map s.d.r
    rw [mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc, s.d.r, Matrix.mul_one, ← Matrix.mul_assoc] at c
    rw [complexify_mul2, complexify_mul2, p1]
    rw [Matrix.mul_assoc] at e1
    change Commute _ (e.P₀ * S.map (toComplex2 e.toLoc) * netParams e F)
    generalize e.P₀ * S.map (toComplex2 e.toLoc) = T at *
    have k : ∀ d β, IsBoundedIsogeny D D d β → T * netParams e F * ratMatrixToComplex β * (T * netParams e F) = T * netParams e F * ratMatrixToComplex β := fun d β hk => ext_iff_mulVec.2 fun x => by
      have := (f.ker _).2 (kernel_preserved_by_rational_action hk ((f.ker ((T * netParams e F) *ᵥ x - x)).1 (by
        rw [mulVec_sub, mulVec_mulVec, ← Matrix.mul_assoc, e1, Matrix.one_mul, sub_self])))
      rw [mulVec_sub, mulVec_sub, sub_eq_zero] at this
      simp only [← mulVec_mulVec] at this ⊢
      rw [this]
    have hAtOne := k _ _ (admissible_one2 one_pos)
    have hAtK := k _ _ hk
    have hAtSucc := k _ _ (admissible_inv hk)
    rw [rat_cast_single_one, mul_one] at hAtOne
    generalize T * netParams e F = π at *
    have := IsCompatibleDerivation.topPath (killing_det_ne_zero D.mem) (fun y => (c.powAct (rational_period_map_of_height hk) (ratMatrix_mul_inv_of_isogeny hk) y).sub_left (c y)) (by
      linear_combination (norm := noncomm_ring) ratMatrixToComplex α * π * ratMatrix_inv_mul_of_isogeny hk * π * ratMatrixToComplex α⁻¹ + ratMatrixToComplex α * hAtOne * ratMatrixToComplex α⁻¹ - ratMatrixToComplex α * hAtSucc - hAtK * ratMatrixToComplex α⁻¹ - π * ratMatrix_mul_inv_of_isogeny hk + hAtOne)
    change ratMatrixToComplex α * π = π * ratMatrixToComplex α
    linear_combination (norm := noncomm_ring) this * ratMatrixToComplex α - ratMatrixToComplex α * π * ratMatrix_inv_mul_of_isogeny hk
  · obtain ⟨g₂, hMem, rfl⟩ := e.approxData.inner_frame_apply_eq_matrix_sum _ _ a ha a' m _ _ _ _ _ _ on o
    exact ⟨_, mul_mem hMem g2, by rw [Matrix.mul_assoc, ← hE]⟩
  · obtain ⟨ν, u, dg⟩ := s.degree4 hk t.2.1
    have rowSchedule : ∀ i, |e.H.wt i ⬝ᵥ V *ᵥ ν| ≤ N := fun i => let ⟨j, a⟩ := q.row i; exists_shift.weight_dot_eq_of_entry_ne_zero a ν ▸ s.rowSchedule dg hk j
    obtain ⟨t', t1, t2⟩ := dg.fin exists_shift s.d.un hDeg mu rowSchedule
    exact ⟨s.agreeOff dg t (M.span_real_image_eq_complexSpan ▸ m) z, _, t', t1, rowSchedule, t2⟩
  · obtain ⟨weight17, rfl, z, y, co, z'⟩ := q.lift exists_shift ν
    have m := (s.d.isActiveSlot _).2 (neg_mem co.1)
    obtain ⟨τ, t⟩ := e.exists_iterated_contraction.upperRay _ (M.span_real_image_eq_complexSpan ▸ m) fun x l o a => by
      obtain ⟨j, r⟩ := Function.ne_iff.1 (show e.P₀⁻¹ *ᵥ x ≠ 0 from fun r => o (by rw [← s.d.mulVec_inv_mulVec x, r, mulVec_zero]))
      have := congrFun (congrArg (e.P₀⁻¹ *ᵥ ·) a) j
      simp only [← bracket_apply, s.d.rational_period_map.inv2 s.d.r _ _, s.d.affineLineGrading, bracket_cartan_apply (neg_mem co.1), mulVec_smul, Pi.smul_apply, smul_eq_mul] at this
      exact ⟨_, by rw [← mul_right_cancel₀ r this, map_neg, co.2, ← Int.cast_neg]⟩
    obtain ⟨j, hk⟩ := t.1
    obtain ⟨ν, u, dg⟩ := s.degree4 hk t.2.1
    obtain rfl : ν = weight17 := coweight_injective s.d.σ fun j => (s.val dg t m (by rw [s.d.affineLineGrading, map_neg, co.2, ← Int.cast_neg])).trans (neg_neg _)
    obtain ⟨t', t1, t2⟩ := dg.fin exists_shift s.d.un hDeg mu rowSchedule
    refine ⟨τ, t', t1, ⟨_, t, s.height_properties_of_number_field_eq dg hk fun j => ?_, M.span_real_image_eq_complexSpan ▸ m, fun x a => ?_⟩, t2⟩
    · by_cases! o : ∃ i, (netParams e F * e.P₀) i j ≠ 0
      · exact o.elim fun i a => exists_shift.weight_dot_eq_of_entry_ne_zero a ν ▸ rowSchedule i
      · rw [z j (funext fun i => by simpa using o i)]; simp
    · rw [← s.d.mulVec_inv_mulVec x, ← bracket_apply, ← s.d.rational_period_map, map_neg, LinearMap.neg_apply, z' _ (by rw [← mulVec_mulVec, s.d.mulVec_inv_mulVec, (f.ker x).2 a]), neg_zero, mulVec_zero]
end PureShimura2.FrobeniusChartsAndTransfer.coordDiff
namespace PureShimura2.FrobeniusChartsAndTransfer.coordDiff
open Matrix PureShimura2.L PureShimura2.FiniteGrowthAlgebra LatticeModel LatticeModel.K LatticeModel.A Complex IsLocalRing Filter
open PureShimura2.LT.A hiding ratVecToComplex rat_cast_single_one rat_cast_int_matrix_mulVec ratCast_matrix_injective
open Transfer4 (WeightedLieData)
open SecondAuxIndex (selectCoordinateBlock torusElement2)
open normProduct (ratMatrixToComplex translateWitt IsBoundedIsogeny PreservesIntegralityOnKernel)
open PureShimuraBounds2.FiniteGrowthAlgebra (powerOfTwo_bounds exists_cartan_unit_bound exists_factorial_unit_bound exists_common_denominator_bound det_inverse_integral_bound exists_separating_weight_vector exists_prime_separating_character transfer_lower_bound inverse_lower_bound projector_lower_bound)
theorem _root_.PureShimuraBounds2.FiniteGrowthAlgebra.effective_prime_bound_33 (w : boundedFiberWitnesses) : PureShimuraBounds2.FiniteGrowthAlgebra.EffectivePrimeBound (PureShimuraBounds2.FiniteGrowthAlgebra.PowerOfTwoConstraints · 33) heightsStatementFromUniform rfl := fun D C g selectionMatrix R₀ hTData => by
  have hT := powerOfTwo_bounds hTData.1
  have hFix := GaloisTorusUnits.localization_statement_of_count_bound w
  have hSelect := GaloisTorusUnits.rational_matrix_statement_of_galois alpha_vanishes_on_grade_two
  have hMatrix := coordDiff.selectionMatrix
  have rk := rank_statement_holds alpha_vanishes_on_grade_two
  classical
  have d := term_model_exists D C g
  choose! op m ν hc using fun o (f : g.H₀.wt o ≠ 0) => d.σ.exists_sl2_data f
  choose h hh using fun o => exists_coweight_vector d.σ (ν o)
  obtain ⟨c₁, _, h₁⟩ := exists_common_denominator_bound w (fun (J : Finset _) π => IsCompatibleDerivation g.H.L π ∧ ∀ i, g.H.wt i ≠ 0 → π *ᵥ basisVec3 i = if i ∈ J then basisVec3 i else 0)
    fun J π a => projector_lower_bound hTData.budget hT.1 g.hH.1 a.1 a.2
  obtain ⟨c₂, _ : c₂ ≤ PureShimuraBounds2.FiniteGrowthAlgebra.PowerOfTwoConstraints R₀ 31, -, h₂⟩ := PureShimuraBounds2.FiniteGrowthAlgebra.auxiliary_bound_of_function_estimate w D C g selectionMatrix R₀ hTData
  obtain ⟨c₃, _ : c₃ ≤ PureShimuraBounds2.FiniteGrowthAlgebra.PowerOfTwoConstraints R₀ 32, -, h₃⟩ := PureShimuraBounds2.FiniteGrowthAlgebra.norm2 w D C g selectionMatrix R₀ hTData
  obtain ⟨ν₁, c₄, _, h₄⟩ := exists_prime_separating_character hTData.2.2.1 hT.1 d.σ hc
  obtain ⟨hSigma, _, -, h₅, -⟩ := exists_cartan_unit_bound d.σ hTData.2.2.1 hT.1
  refine ⟨c₁ + c₂ + c₃ + c₄ + hSigma + 8, by beta_reduce; omega, by omega, ?_⟩
  clear hT hTData
  refine And.right (a := True) ⟨trivial, fun p _ e u l F intervalProjection2 i f hMem2 => ?_⟩
  obtain ⟨a1, a2⟩ := h₂ p e u (by omega)
  have nm : IntertwiningCompatibility e := h₃ p e u (by omega)
  subst u
  have t : HasLocalProductExpansion e := ⟨w, d, a1⟩
  replace d := t.d
  replace h₄ := fun a b => h₄ a b _ p e.v.hp.1 (by omega) (prime_cast_residue_eq_zero w e.toLoc)
  have fr := (frame_iff_frame_matrix (s := e.toTaggedSlotIndex)).1 intervalProjection2.fr.1
  have q := d.compatible_projection_of_frame fr intervalProjection2.fr.2.2
  obtain ⟨V, exists_shift⟩ := q.exists_shift
  obtain ⟨k, a₀⟩ := q.row i
  have f₀ := q.weight_ne_zero_of_entry_ne_zero a₀ f
  obtain ⟨s, r, hBound, hOrbit⟩ := d.relfinrank_bounds_of_orbit_card (fun o f => (hMatrix D _ _ _ _ selectionMatrix d o f).2) ⟨d.σ, hc, hh, by simp, by simp⟩ f₀
  obtain ⟨⟨σ₁, hAdmissible⟩, W, hWidthBound, hTwoMulDistLe, ternaryWeights⟩ := hMatrix D _ _ _ _ selectionMatrix d k f₀
  obtain ⟨k₁, r₁⟩ := d.exists_comparable_index σ₁ k
  have f₁ := (d.sj σ₁).weight_ne_zero_of_entry r₁ f₀
  obtain ⟨T, hTSpec, hT⟩ := rk D _ _ _ _ s op m ν h k₁ d r f₁ (fun z => hAdmissible (by rw [d.galois_image_basis_eq_smul r₁ f₀, map_smul, z, smul_zero])) fun a =>
    (hOrbit a).trans ⟨fun ⟨_, u⟩ => ⟨_, d.comparison_entry_trans u (d.comparison_entry_symm r₁ f₀) f₁⟩, fun ⟨_, u⟩ => ⟨_, d.comparison_entry_trans u r₁ f₀⟩⟩
  obtain ⟨π, cd, hPiMem, hPiApply, hPiSpec⟩ := consequence_of_common_and_shared (killingMatrix_det_ne_zero e.hH.1) (W := W.map (netParams e F).mulVecLin) (by
    rintro x _ ⟨y, u, rfl⟩
    obtain ⟨x, rfl⟩ := fr.mulVec_surjective x
    exact ⟨_, hWidthBound x y u, fr.lm x y⟩)
  obtain ⟨π, rfl⟩ := h₁ p e.toLoc (by omega) (Finset.univ.filter fun j => π *ᵥ basisVec3 j = basisVec3 j) π ⟨cd, fun j u => by
    split_ifs with a
    · exact (Finset.mem_filter.1 a).2
    have b := hPiApply _ (hPiMem (basisVec3 j))
    conv_lhs at b => rw [cd.mapVector e.hH.1 u, mulVec_smul]
    exact by_contra fun z => a (Finset.mem_filter.2 ⟨Finset.mem_univ _, by
      rw [cd.mapVector e.hH.1 u, smul_left_injective ℂ z (b.trans (one_smul _ _).symm), one_smul]⟩)⟩
  have hEntryMap : ∀ j a, toComplex2 e.toLoc ((π *ᵥ Pi.single j 1) a) = (π.map (toComplex2 e.toLoc) *ᵥ basisVec3 j) a := fun j a => by simp
  have hPi : RestIndex e.H π i := ⟨matrixMap_injective ((complexify_mul2 _ _).trans (ext_iff_mulVec.2 fun x => (mulVec_mulVec _ _ _).symm.trans (hPiApply _ (hPiMem x)))),
    fun y => matrixMap_injective (by
      rw [complexify_mul2, complexify_mul2, show netParams e (ad e.H.L e.W y) = ad e.H.L ℂ (toComplex2 e.toLoc ∘ y) from Matrix.ext fun a b =>
        show toComplex2 e.toLoc _ = _ by simp [ad, Matrix.sum_apply]]
      exact (cd _).eq), funext fun a => embedding_injective3 e.toLoc (by
        rw [hEntryMap, hPiApply _ ((Submodule.smul_mem_iff _ a₀).1 ⟨_, hTwoMulDistLe, (mulVec_mulVec _ _ _).trans (q.mapVector a₀ f)⟩)]
        by_cases b : a = i <;> simp [b])⟩
  obtain ⟨hLevel, hTraceBound, hGram⟩ := (hFix.2 p e.toLoc (by omega)).2.2
  obtain ⟨two, hTwoVal⟩ := (residue_ne_zero_iff_isUnit (2 : e.W)).1 (by
    simpa [map_ofNat] using int_cast_ne_zero_of_lt_prime e.v.hp.1 (prime_cast_residue_eq_zero w e.toLoc) two_ne_zero (by omega))
  have hTwoPow : ∀ (j : ℤ), residue e.W (two ^ j).1 = 2 ^ j ∧ e.frobeniusOnValuationRing (two ^ j).1 = (two ^ j).1 := fun j =>
    ⟨by rw [← map_ofNat (residue e.W) 2, ← hTwoVal]; exact (congrArg Units.val (map_zpow (Units.map (residue e.W : e.W →* ResidueField e.W)) two j)).trans
          (Units.val_zpow_eq_zpow_val _ _),
      congrArg Units.val ((map_zpow (Units.map (e.frobeniusOnValuationRing : e.W →* e.W)) two j).trans (congrArg (· ^ j) (Units.ext (by simp [hTwoVal, map_ofNat]))))⟩
  obtain ⟨y, hy, g, g1, ζ, ε, hOneLeY, y2, e1, e2⟩ := t.galois_permutes_roots_up_to_sign r hOrbit hBound hFix (by omega) (fun o u => (h₅ (r.coordStepRel_spec o (r.mem_roots_map_of_eval_eq_zero o u))).trans_lt (by omega))
    (fun o => if o = k then hLevel else two ^ (e.H₀.wt o ⬝ᵥ ν₁)) (fun o => if o = k then -1 else 1) (fun o u => by
      split_ifs
      · exact ⟨by simpa using hTraceBound, fun z => ((hGram 4 fun a => by have := Int.le_of_dvd four_pos a; omega).map (residue e.W)).ne_zero (by
          simp [zpow_ofNat, z])⟩
      have : weightDifference e.H₀ ν (o, op o, ∅, 1) = (4 : ℤ) • e.H₀.wt o := by rw [weightDifference, (r.coordStepRel_spec o (r.mem_roots_map_of_eval_eq_zero o u)).neg2, Finset.sum_empty]; module
      exact ⟨by simpa using (hTwoPow _).2, fun z => h₄ _ (this ▸ smul_ne_zero four_ne_zero (r.mem_roots_map_of_eval_eq_zero o u)) (by
        rw [← z, (hTwoPow _).1, ← zpow_natCast, ← _root_.zpow_mul, mul_comm]; exact congrArg _ (this ▸ smul_dotProduct _ _ _))⟩) a2
  obtain ⟨θ₁, u₁, -, hScaled, hCapacity, hIndexCard, hCostLe, hSpec2, -⟩ := t.exceptionRateNNReal r hOrbit hBound hT nm (weight17 := (2 : ℤ) • ν₁ - ∑ o ∈ s, (e.H₀.wt o ⬝ᵥ ν₁) • ν o) (fun a σ u => by
    obtain ⟨o, v, b⟩ := (hOrbit a).2 ⟨σ, u⟩
    have : e.H₀.wt o ⬝ᵥ ((2 : ℤ) • ν₁ - ∑ o ∈ s, (e.H₀.wt o ⬝ᵥ ν₁) • ν o) = 0 := by
      rw [dotProduct_sub, dotProduct_sum, Finset.sum_eq_single_of_mem o v fun o' a b => by rw [dotProduct_smul, r.weight_dot_eq_of_entry_ne_zero v a b.symm, smul_zero],
        dotProduct_smul, dotProduct_smul, (r.coordStepRel_spec o (r.mem_roots_map_of_eval_eq_zero o v)).two, smul_eq_mul, smul_eq_mul, mul_comm, sub_self]
    rcases b with rfl | rfl
    exacts [this, by rw [(r.coordStepRel_spec o (r.mem_roots_map_of_eval_eq_zero o v)).neg2, neg_dotProduct, this, neg_zero]]) (b := two) (by simp [hTwoVal, map_ofNat])
  obtain ⟨s1, s2, hSpec3⟩ := sector_and_auxiliary_inputs w e.toLoc r hBound (by omega) h₄ (ε := ε) (ζ := ζ) hCapacity (fun v => ((residue_eq_iff_dvd_sub w e.toLoc).2 (hIndexCard v)).trans (hTwoPow _).1) hCostLe hGram
    (fun o u b => by simpa [b, (hTwoPow _).1] using e1 o u) (by simpa using e1 k hBound)
  have γ := (exists_factorial_bound2 d.σ).1
  obtain ⟨g', g2, gg⟩ := SecondAuxIndex.exists_inv_mem γ.toTaggedIndex g1
  have le : U e.H₀ e.w.V.toSubring {v | ∃ a σ, UniformPowerComparison e.P₀ σ a k ∧ e.H₀.wt a = v} ≤ G e.H₀ ⊤ e.w.V.toSubring :=
    unipotentSubmonoid_le fun i a _ _ c => rootElt_mem_G a (AddSubgroup.mem_top _) c
  have lm := d.rational_period_map.mul (bracket_morphism_iff_ad.2 (γ.mem_lieAut_of_mem_G (le g1)).2)
  have pp : e.P₀ * g * (g' * e.P₀⁻¹) = 1 := SecondAuxIndex.mul_inv_pair d.r gg
  have hMulOne := mul_eq_one_comm.1 pp
  have hUnitMap := fun σ => embed2 r lm pp (fun o => Units.map (toComplex2 e.toLoc : e.W →* ℂ) (ζ o)) fun o u => by simpa using e2 σ o u
  rw [show diagonal _ = netParams e (torusElement2 e.H₀ fun j => ∏ o ∈ s, ζ o ^ ν o j) by
    rw [complexify_torusMatrix, torusElement2]; simp only [map_prod, map_zpow, select_block_prod_pow]] at hUnitMap
  have ra' : ∀ σ : IsIntegralAutomorph, (e.P₀ * g * netParams e (torusElement2 e.H₀ (u₁ * fun j => ∏ o ∈ s, ζ o ^ ν o j)) * (g' * e.P₀⁻¹)).map σ =
      e.P₀ * g * netParams e (torusElement2 e.H₀ (u₁ * fun j => ∏ o ∈ s, ζ o ^ ν o j)) * (g' * e.P₀⁻¹) := fun σ => by
    rw [← SecondAuxIndex.torusElement_mul, complexify_mul2, ← mul_assoc (_ * g), mul_assoc _ g, ← (hSpec2 g g1).eq, ← mul_assoc e.P₀, ← hScaled, mul_assoc (ratMatrixToComplex θ₁), mul_assoc (ratMatrixToComplex θ₁),
      mul_assoc (ratMatrixToComplex θ₁), Matrix.map_mul, hUnitMap, show (ratMatrixToComplex θ₁).map σ = ratMatrixToComplex θ₁ from Matrix.ext fun i j => map_ratCast σ (θ₁ i j)]
  generalize (u₁ * fun j => ∏ o ∈ s, ζ o ^ ν o j) = u at *
  have c := t.partitionEntropy (A := e.w.V.toSubring) (embed_mem_valuation_ring e.toLoc)
  have hTwoUnit : IsUnit (2 : e.w.V.toSubring) := map_ofNat e.ι 2 ▸ (hTwoVal ▸ two.isUnit).map e.ι
  have en : ∀ u i j, (e.P₀ * g * netParams e (torusElement2 e.H₀ u) * (g' * e.P₀⁻¹)) i j ∈ e.w.V.toSubring := fun u =>
    mul_apply_mem (mul_apply_mem (mul_apply_mem c.1 (G_entries_mem hTwoUnit (le g1))) fun _ _ => embed_mem_valuation_ring e.toLoc _) (mul_apply_mem (G_entries_mem hTwoUnit (le g2)) c.2)
  obtain ⟨θ', t1, t2, hTheta2⟩ := hSelect D p e.w _ _ y hy e.v.hp.1 (bracket_morphism_iff_ad.1 ((lm.mul (bracket_morphism_iff_ad.2 (complexify_torusMatrix e.H₀ u ▸ SecondAuxIndex.torusElement_isHomogeneous _))).mul (lm.inv2 pp))) (by
    rw [mul_assoc, mul_assoc, mul_assoc (_ * g), ← mul_assoc (g' * _), hMulOne, one_mul, ← mul_assoc (netParams e _), ← complexify_mul2, SecondAuxIndex.torusElement_mul_inv,
      show netParams e (1 : SquareMatrix D.n e.W) = 1 from map_one (toComplex2 e.toLoc).mapMatrix, one_mul, pp]) ra' (by
    rw [hOneLeY, mulVec_mulVec _ e.P₀, ← mulVec_mulVec _ _ (g' * _), mulVec_mulVec _ (g' * _), hMulOne, one_mulVec, ← mulVec_mulVec, complexify_torusMatrix,
      torus_fixes_cartan (d.inv_mulVec_mem_zeroWeight (M.mem_degreeBlock e.hundred_le_lam.1.2.2))]) fun i j => ⟨en u i j, en u⁻¹ i j⟩
  obtain ⟨g₀, hg0Mem, hg0Spec⟩ := q.exists_intertwined_element (unipotentSubmonoid_le (fun i a b _ _ => rootElt_mem_U a b (Subring.mem_top _)) g2)
  have hConj : g₀ * netParams e F = netParams e F * (e.P₀ * (g' * e.P₀⁻¹)) := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hg0Spec, Matrix.mul_assoc, Matrix.mul_assoc, d.r, Matrix.mul_one]
  have hIntertwine : ∀ u, netParams e F * e.P₀ * netParams e (torusElement2 e.H₀ u) = netParams e (torusElement2 e.H fun k => selectCoordinateBlock u (V k)) * (netParams e F * e.P₀) := fun u => by
    rw [complexify_torusMatrix, complexify_torusMatrix, exists_shift.torusElement2]
    exact congrArg (torusElement2 e.H · * _) (funext fun k => Units.ext (map_select_block _ _ _).symm)
  obtain ⟨i', m', ν', ci⟩ := e.hH.1.exists_sl2_data f
  clear h₁ h₂ h₃ h₄ a1 a2 e1 e2 hUnitMap ra' en c hScaled hCapacity hIndexCard hCostLe hSpec2 hTwoPow hc hh
  refine ⟨T, θ', fun j => (selectCoordinateBlock u (e.H.wt j ᵥ* V)).1, π, y, ⟨hy, mem_real_span_iff_rho_add_central.2 fun φ => ?_⟩, g₀, hg0Mem, hTSpec, hPi, ⟨t2, hTheta2, frame_iff_frame_matrix.2 (fr.powAct ((exists_factorial_bound2 e.hH.1).1.mem_lieAut_of_mem_G hg0Mem)
    (bracket_morphism_iff_ad.1 (lm.mul (d.rational_period_map.inv2 d.r))) (by rw [mul_assoc, ← mul_assoc _ e.P₀, d.ignoreExtra, one_mul, pp]) (by simp only [hOneLeY, ← mulVec_mulVec]) hConj), ?_,
      fun a b ne => ?_, fun a z => by simp [z, SecondAuxIndex.selectCoordinateBlock_zero], fun a => ?_⟩, ⟨i, hPi, by simpa only [← exists_shift i k a₀] using hSpec3⟩, fun ν₂ b hNu hB => ?_⟩
  · convert mem_rationalSpan_iff_forall_functional.1 (hT ▸ y2) (φ.comp (reLm.restrictScalars ℚ)) using 1
    exact funext fun j => by simp [permutationTags]
  · rw [hConj, t1, Matrix.mul_assoc, mul_assoc, mul_assoc (_ * g), ← mul_assoc (g' * _), hMulOne, one_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hIntertwine]
    simp only [torusElement2, select_block_comp, Matrix.mul_assoc]
  · obtain ⟨a', x1⟩ := q.row a
    obtain ⟨b', scaled_C_zero_add_beta_le_C_zero_aux⟩ := q.row b
    simpa only [← exists_shift _ _ x1, ← exists_shift _ _ scaled_C_zero_add_beta_le_C_zero_aux] using s2 a' b' fun z => ne (q.weight_eq_of_nonzero_entries x1 scaled_C_zero_add_beta_le_C_zero_aux z)
  · obtain ⟨b, x1⟩ := e.hH.1.reflection_preserves_weights ci ⟨a, rfl⟩
    refine ⟨b, ?_, Fin.ext (Int.natCast_inj.1 ?_)⟩
    · beta_reduce
      rw [s1, x1, reflection_apply2, sub_vecMul, smul_vecMul, ← exists_shift i k a₀, ← dotProduct_mulVec, q.cast_val_of_dvd exists_shift a₀ ci (r.coordStepRel_spec k f₀)]
    · rw [← e.hH.2.2, ← e.hH.2.2, x1, dot_reflection_swap, hMem2, mul_zero, sub_zero]
  obtain ⟨weight17, rfl, x1, -⟩ := q.lift exists_shift ν₂
  obtain ⟨θ, v, v1, v2, v3, hSpec, -, hValBound, v6, hTheta⟩ := t.exceptionRateNNReal r hOrbit hBound hT nm (weight17 := weight17) (fun a σ u => by
    have x0 := (exists_shift.weight_dot_eq_of_entry_ne_zero a₀ weight17).trans hNu.1
    rcases ternaryWeights σ with ⟨o, z, scaled_C_zero_add_beta_le_C_zero_aux, cubic_constant_bound_le_n⟩ | scaled_C_zero_add_beta_le_C_zero_aux
    · obtain rfl := d.comparison_target_unique u (d.poly_indep_of_linear_indep cubic_constant_bound_le_n) f₀
      exact scaled_C_zero_add_beta_le_C_zero_aux.elim (fun scaled_C_zero_add_beta_le_C_zero_aux => scaled_C_zero_add_beta_le_C_zero_aux ▸ x0) fun scaled_C_zero_add_beta_le_C_zero_aux => by rw [SecondAuxIndex.dotProduct_neg_of_add_eq_zero scaled_C_zero_add_beta_le_C_zero_aux, x0, neg_zero]
    by_cases! o : ∃ j, (netParams e F * e.P₀) j a ≠ 0
    · obtain ⟨j, o⟩ := o
      refine (exists_shift.weight_dot_eq_of_entry_ne_zero o weight17).trans (hNu.2 j (funext fun b => embedding_injective3 e.toLoc ((hEntryMap j b).trans ((congrFun (hPiSpec _ ?_) b).trans (map_zero _).symm))))
      rintro _ ⟨z, cubic_constant_bound_le_n, rfl⟩
      have := fr.lm (S σ (e.P₀ *ᵥ basisVec3 k)) z
      rw [scaled_C_zero_add_beta_le_C_zero_aux z cubic_constant_bound_le_n, mulVec_zero, d.galois_image_basis_eq_smul u f₀, mulVec_smul, mulVec_mulVec, q.mapVector o (q.weight_ne_zero_of_entry o ((d.sj σ).weight_ne_zero_of_entry u f₀)), smul_smul, map_smul,
        LinearMap.smul_apply] at this
      exact (smul_eq_zero.1 this.symm).resolve_left (mul_ne_zero u o)
    · exact x1 a (funext fun j => by simpa using o j)) hB
  refine ⟨θ, _, torusElement_mem_of_fixed (u := fun k => selectCoordinateBlock v (V k)) fun k => select_block_fixed v3 _, v1, ?_, fun a a' => ?_, ratCast_matrix_injective ?_, v6, hTheta⟩
  · rw [← Matrix.mul_one (_ * ratMatrixToComplex θ), ← d.r, ← Matrix.mul_assoc, Matrix.mul_assoc _ (ratMatrixToComplex θ), v2, ← Matrix.mul_assoc, hIntertwine, complexify_mul2, Matrix.mul_assoc,
      Matrix.mul_assoc, d.r, Matrix.mul_one]
  · rw [torusElement2, WeightedLieData.scale2, diagonal_sub, diagonal_apply, pow_one, Ideal.mem_span_singleton]
    split_ifs
    exacts [by rw [select_block_comp, dotProduct_mulVec]; exact hSpec _, dvd_zero _]
  · have scaled_C_zero_add_beta_le_C_zero_aux : ratMatrixToComplex θ = e.P₀ * netParams e (torusElement2 e.H₀ v) * e.P₀⁻¹ := by rw [← v2, mul_assoc, d.r, mul_one]
    have cubic_constant_bound_le_n : Commute (netParams e (torusElement2 e.H₀ v)) (netParams e (torusElement2 e.H₀ u)) := by
      change _ * _ = _ * _
      rw [← complexify_mul2, ← complexify_mul2, SecondAuxIndex.torusElement_mul, SecondAuxIndex.torusElement_mul, mul_comm]
    have hEq := (((hValBound g g1).mul_right cubic_constant_bound_le_n).mul_right (hValBound g' g2)).eq
    rw [rat_cast_int_matrix_mulVec, rat_cast_int_matrix_mulVec, t1, scaled_C_zero_add_beta_le_C_zero_aux]
    linear_combination (norm := noncomm_ring) e.P₀ * hEq * e.P₀⁻¹            + e.P₀ * netParams e (torusElement2 e.H₀ v) * d.ignoreExtra * g * netParams e (torusElement2 e.H₀ u) * g' * e.P₀⁻¹ -
      e.P₀ * g * netParams e (torusElement2 e.H₀ u) * g' * d.ignoreExtra * netParams e (torusElement2 e.H₀ v) * e.P₀⁻¹
end PureShimura2.FrobeniusChartsAndTransfer.coordDiff
