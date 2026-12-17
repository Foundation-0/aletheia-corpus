/- Reading edition
Proves explicit Ackermann-bounded versions of the uniform point stabilizer bound, its
schedule, and a tagged spectrum-maximizing index bound, then assembles them into an
effective statement.
-/

import P.SpecialPoints.K.KillingMatrixAndReductionCoverBounds
import P.PureShimura.M.MaximalSpectrumElementBounds

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura2.GeometricPointStabilizers.SpecialPointTorsion
open Polynomial Matrix PureShimura2.L
open Transfer4 (queryKey Lower2)
variable {n : ℕ} {D : Datum2} {y : Vec2 D.n ℝ}
theorem uniform_point_stabilizer_explicit : PureShimuraBounds2.EffectiveStabilizerBounds.uniformPointStabilizerBound := by
  intro D bound20 hLamLe4 sz ⟨c, _, E⟩
  have := sz.1
  obtain ⟨s, _, hs⟩ : ∃ s ≤ bound20, ∀ p : Fin D.n × Fin D.n × Fin D.n, (D.L.c p.1 p.2.1 p.2.2).natAbs ≤ s := ⟨bound20, le_rfl, fun p => sz.2 _ _ _⟩
  obtain ⟨c', shiftedVertexProduct, b⟩ := PureShimuraBounds2.Setup6.exists_eval_shifted_power_bound (C (c + 1) * ((C D.n * (C D.n * (X * C s)) + 2) ^ c * (C D.n * (C D.n * (X * C s)) + 1) ^ c) +
    (C (c + 1) * ((C D.n * (X + 1) + 2) ^ c * C ((c + 1) ^ c))) ^ 2)
  simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_ofNat, eval_one] at b shiftedVertexProduct
  refine ⟨c', shiftedVertexProduct.trans (by repeat' first | exact PureShimuraBounds2.Setup6.standardProductBasis ‹_› | exact PureShimuraBounds2.Setup6.up ‹_› | exact PureShimuraBounds2.Setup6.constantLift hLamLe4 (by decide) | with_reducible first | apply PureShimuraBounds2.Setup6.ad hLamLe4 | apply PureShimuraBounds2.Setup6.segmentProfile hLamLe4 | apply PureShimuraBounds2.Setup6.scale2 hLamLe4 | apply PureShimuraBounds2.Setup6.toPoint2 hLamLe4), fun x hx a B H => ?_⟩
  have cartanForm_map_one : ad D.L ℚ (matrixCentralizer a) = queryKey (ad D.L ℤ a) := (scaleFactor5.SpecialPointStructure.ad_map_ringHom (Int.castRingHom ℚ) a).symm
  have hA : (ad D.L ℚ (matrixCentralizer a)).map (Rat.cast : ℚ → ℂ) = (ad D.L ℤ a).map (Int.castRingHom ℂ) :=
    cartanForm_map_one ▸ Matrix.ext fun _ _ => Rat.cast_intCast _
  obtain ⟨s1, s2, mulVec_eq_zero_of_det_ne_zero⟩ := toFamily2 (ad D.L ℤ a)
  replace E := fun (t : ℕ) (k : ∀ (μ : ℂ) v, (ad D.L ℤ a).map (Int.castRingHom ℂ) *ᵥ v = μ • v → v ≠ 0 → ‖μ‖ ≤ t) =>
    E _ t s1 s2 fun μ m => ⟨(mulVec_eq_zero_of_det_ne_zero μ m).1, by
      obtain rfl | ⟨v, z, e | e⟩ := m
      exacts [by simp, k μ v e z, norm_neg μ ▸ k _ v (by rw [neg_smul, ← e, neg_mulVec, neg_neg]) z], (mulVec_eq_zero_of_det_ne_zero μ m).2⟩
  have I := fun {t P q m z₀} (u : BoundedEquationFamily c t (SubFamily ((ad D.L ℤ a).map (Int.castRingHom ℂ))) P q m z₀) (w : ℚ) (n : aeval w q ≠ 0) =>
    have n' := (Rat.cast_ne_zero (α := ℂ)).2 n
    have k : aeval (0 : ℂ) (specializeDivide P q w) = 1 := by rw [(hLePowOne P q w 0).1, u.zero (.inl rfl), ← (hLePowOne P q w 0).2, inv_mul_cancel₀ n']
    And.intro k (first_joint_of_inputs hx H hA k fun μ m ν m' l => by
      have := congrArg (eval (w : ℂ)) (u.mul μ m ν m' l)
      rw [eval_mul, eval_mul, ← (hLePowOne P q w 0).2] at this
      rw [(hLePowOne P q w _).1, (hLePowOne P q w _).1, (hLePowOne P q w _).1, mul_mul_mul_comm, ← this]
      field_simp)
  refine ⟨fun k => ?_, fun k => ?_⟩
  · have t : ∀ i j, |ad D.L ℤ a i j| ≤ (D.n * (B * s) : ℕ) := fun i j => by
      rw [ad, Matrix.sum_apply]
      exact LinearGroup.HeightBoundedSubspaces.rowSchedule k fun l => (Int.natCast_natAbs _).symm.trans_le (Int.ofNat_le.2 (hs (l, i, j)))
    obtain ⟨P, q, m, z₀, u⟩ := E (D.n * (D.n * (B * s))) fun μ v e z => (eigenvalue_norm_le_card_mul_bound (fun i j => (Complex.norm_intCast _).trans_le
      (by exact_mod_cast t i j)) e z).trans_eq (Nat.cast_mul _ _).symm
    obtain ⟨u1, hSizeBound, hMemCover2, u4, -, hSz, -⟩ := u.sz
    have l := le_self_add.trans (b B)
    have l1 := (Nat.le_succ c).trans ((Nat.le_mul_of_pos_right _ (by positivity)).trans l)
    have J : ∀ (l : ℕ) (M : SquareMatrix D.n ℤ), (∀ μ ∈ SubFamily ((ad D.L ℤ a).map (Int.castRingHom ℂ)), ∀ v, (ad D.L ℤ a).map (Int.castRingHom ℂ) *ᵥ v =
        μ • v → (ev P μ).coeff l • v = M.map (Int.castRingHom ℂ) *ᵥ v) → (aeval ((ad D.L ℤ a).map C) P).map (·.coeff l) = M :=
      fun l M e => map_injective (Int.castRingHom ℂ).injective_int (ex hx H hA fun μ m _ v k => (mulVec_coeff_eigen P l k).trans (e μ m v k))
    refine ⟨aeval ((ad D.L ℤ a).map C) P, q, m, ⟨u4, hSz, ?_⟩, ⟨J 0 _ fun μ m v k => ?_, J 1 _ fun μ m v k => ?_⟩, fun w n => ?_⟩
    · rintro _ (rfl | ⟨i, rfl⟩)
      · exact ⟨hMemCover2.1.trans l1, fun i => (hMemCover2.2 i).trans (Int.ofNat_le.2 (((Nat.le_mul_of_pos_right _ (by positivity)).trans
          (Nat.le_mul_of_pos_left _ c.succ_pos)).trans l))⟩
      · exact (aeval_matrix_degree_coeff_bound u1 hSizeBound t i.1 i.2).imp l1.trans' fun e i => (e i).trans (Int.ofNat_le.2 l)
    · rw [← RingHom.mapMatrix_apply, map_zsmul, RingHom.map_one, smul_mulVec, one_mulVec, (u.jets μ m).1,
        Int.cast_smul_eq_zsmul]
    · rw [← RingHom.mapMatrix_apply, map_add, map_zsmul, map_zsmul, RingHom.map_one, add_mulVec, smul_mulVec, smul_mulVec,
        one_mulVec, RingHom.mapMatrix_apply, k, (u.jets μ m).2]
      module
    · rw [← evalTwo, ← cartanForm_map_one]
      exact ⟨(I u w n).2.1, aeval_mem_adjoin_singleton ℚ _, (I u w n).2.2.2⟩
  obtain ⟨P, q, m, z₀, u⟩ := E (D.n * (B + 1)) fun μ v e z => (eigenvalue_norm_le_of_skew_adjoint (t := B) (hodgeMetric_posDef2 (mem_periods_of_mem_domain hx)) (transpose_ad_mul hx H) (by
    rw [← killing_eq_trace_ad_mul, show countable_algebraicClosure_rat (matrixCentralizer a) ⬝ᵥ killingMatrix2 D.L ℝ *ᵥ countable_algebraicClosure_rat (matrixCentralizer a) = (a ⬝ᵥ killingMatrix2 D.L ℤ *ᵥ a : ℤ) by
      simp [countable_algebraicClosure_rat, matrixCentralizer, killingMatrix2, mulVec, dotProduct]]
    exact_mod_cast k) (by
      rw [ad_rat_cast_real, ← e, ← hA]
      exact congrArg (· *ᵥ v) (Matrix.ext fun _ _ => Complex.ofReal_ratCast _)) z).trans_eq (by push_cast; rfl)
  obtain ⟨-, -, hMemCover2, -, u4, -, hSz⟩ := u.sz
  have e : ∀ p : ℤ[X], aeval (z₀ : ℚ) p = (p.eval (z₀ : ℤ) : ℤ) := fun p => aeval_algebraMap_apply_eq_algebraMap_eval (z₀ : ℤ) p
  have n : aeval (z₀ : ℚ) q ≠ 0 := e q ▸ Int.cast_ne_zero.2 hSz
  obtain ⟨i0, one_le_I_two, alpha_add_three_le_two_pow_I_two, hIndexSpec⟩ := I u _ n
  have d : ∀ M : SquareMatrix D.n ℤ, queryKey (q.eval (z₀ : ℤ) • (aeval (M.map C) P).map (eval (z₀ : ℤ))) =
      (((q.eval (z₀ : ℤ)).natAbs ^ 2 : ℕ) : ℚ) • aeval (queryKey M) (specializeDivide P q z₀) := fun M => by
    rw [evalTwo, smul_smul, Nat.cast_pow, Nat.cast_natAbs, Int.cast_abs, sq_abs, ← e, sq, mul_inv_cancel_right₀ n]
    exact Matrix.ext fun i j => by simp only [queryKey, map_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_mul, e]
  refine ⟨_, (q.eval (z₀ : ℤ)).natAbs ^ 2, (Nat.pow_le_pow_left (Int.ofNat_le.1 ?_) 2).trans (le_add_self.trans (b B)), one_le_I_two.2.2,
    ⟨pow_pos (Int.natAbs_pos.2 hSz) 2, (isUnit_det_of_right_inverse alpha_add_three_le_two_pow_I_two).ne_zero, _, _, cartanForm_map_one ▸ d _, (d (-ad D.L ℤ a)).trans (by
      rw [inv_eq_right_inv alpha_add_three_le_two_pow_I_two, cartanForm_map_one, queryKey, Matrix.map_neg _ Int.cast_neg]; rfl)⟩, aeval_mem_adjoin_singleton ℚ _,
    fun v => ⟨fun t => ?_, hIndexSpec v⟩⟩
  · rw [Int.natCast_natAbs, eval_eq_sum_range' (Nat.lt_succ_of_le hMemCover2.1), Finset.sum_range]
    exact LinearGroup.HeightBoundedSubspaces.rowSchedule (fun i => hMemCover2.2 i) fun i => by
      exact_mod_cast (Nat.pow_le_pow_left (u4.trans c.le_succ) _).trans (Nat.pow_le_pow_right c.succ_pos i.is_le)
  have := s1.to_subtype
  obtain ⟨p, hp⟩ := (exists_eval_eq_iff (fun μ : SubFamily _ => aeval μ.1 (specializeDivide P q z₀)) fun μ => μ.1).2 fun μ ν t => u.inj μ.2 ν.2 (by
    simp only [(hLePowOne P q z₀ _).1] at t
    exact mul_left_cancel₀ (inv_ne_zero (Rat.cast_ne_zero.2 n)) t)
  have w := aeval_mulVec_eigen ((scaleFactor5.SpecialPointStructure.modularAction (Rat.castHom ℂ) _ v).symm.trans ((congrArg _ t).trans (one_smul ℂ _).symm)) p
  rw [← i0, hp ⟨0, .inl rfl⟩, zero_smul, ex hx H hA (M := aeval ((aeval (ad D.L ℚ (matrixCentralizer a)) (specializeDivide P q z₀)).map
    (Rat.castHom ℂ)) p) (M' := (ad D.L ℚ (matrixCentralizer a)).map (Rat.castHom ℂ))
    fun μ m _ v k => (aeval_mulVec_eigen (LinearGroup.SpecialPointFixing.ev (hA.symm ▸ k) _) p).trans (by rw [hp ⟨μ, m⟩, ← k, ← hA]; rfl), ← scaleFactor5.SpecialPointStructure.modularAction] at w
  exact funext fun i => Rat.cast_eq_zero.1 (congrFun w i)
end PureShimura2.GeometricPointStabilizers.SpecialPointTorsion
namespace PureShimura2.GeometricPointStabilizers.SpectrumMaximizingElements
open Matrix Polynomial PureShimura2.L PureShimura2.GeometricPointStabilizers.SpecialPointTorsion
open PadicLevelBounds (RootDecomposition)
open PadicLevelBounds.CellAssignment (modularAction scaleFilter comp_injective4 valuation_pointX_nonneg_of_torsion ratVec_mem_span_iff span_le_of_real_mem mem_of_proj_vanish_or_mem matrix_eq_of_agree_torus_roots)
open Transfer4 (queryKey Lower2)
variable {D : Datum2} {U : RationalSubspace D.n} {x y : Vec2 D.n ℝ}
theorem explicit_stabilizer_schedule {bound20 : ℕ} (hLamLe4 : PureShimuraBounds2.ScaleAtLeast65536 bound20) (D : Datum2) (_ : D.n ≤ bound20) (el : ∃ c ≤ bound20, PureShimuraBounds2.Setup6.stabilizerConst (1 + D.n + D.n) c) : ∃ c ≤ PureShimuraBounds2.A 12 bound20, PureShimuraBounds2.Setup6.rowSchedule (fun h => exists_bounded_level_polynomial_hom h D) c := by
  obtain ⟨c, _, E⟩ := el
  obtain ⟨c', shiftedVertexProduct, b⟩ := PureShimuraBounds2.Setup6.exists_eval_shifted_power_bound ((C (c + 1) * ((C D.n * (X + 1) + 2) ^ c * C ((c + 1) ^ c))) ^ 2)
  simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_ofNat, eval_one] at b shiftedVertexProduct
  refine ⟨c', shiftedVertexProduct.trans (by repeat' first | exact PureShimuraBounds2.Setup6.standardProductBasis ‹_› | exact PureShimuraBounds2.Setup6.up ‹_› | exact PureShimuraBounds2.Setup6.constantLift hLamLe4 (by decide) | with_reducible first | apply PureShimuraBounds2.Setup6.ad hLamLe4 | apply PureShimuraBounds2.Setup6.segmentProfile hLamLe4 | apply PureShimuraBounds2.Setup6.scale2 hLamLe4 | apply PureShimuraBounds2.Setup6.toPoint2 hLamLe4), fun x hx a B H k => ?_⟩
  have cartanForm_map_one : ad D.L ℚ (matrixCentralizer a) = queryKey (ad D.L ℤ a) := (scaleFactor5.SpecialPointStructure.ad_map_ringHom (Int.castRingHom ℚ) a).symm
  have hA : (ad D.L ℚ (matrixCentralizer a)).map (Rat.cast : ℚ → ℂ) = (ad D.L ℤ a).map (Int.castRingHom ℂ) :=
    cartanForm_map_one ▸ Matrix.ext fun _ _ => Rat.cast_intCast _
  obtain ⟨s1, s2, mulVec_eq_zero_of_det_ne_zero⟩ := SpecialPointTorsion.toFamily2 (ad D.L ℤ a)
  replace E := fun (t : ℕ) (k : ∀ (μ : ℂ) v, (ad D.L ℤ a).map (Int.castRingHom ℂ) *ᵥ v = μ • v → v ≠ 0 → ‖μ‖ ≤ t) =>
    E _ t s1 s2 fun μ m => ⟨(mulVec_eq_zero_of_det_ne_zero μ m).1, by
      obtain rfl | ⟨v, z, e | e⟩ := m
      exacts [by simp, k μ v e z, norm_neg μ ▸ k _ v (by rw [neg_smul, ← e, neg_mulVec, neg_neg]) z], (mulVec_eq_zero_of_det_ne_zero μ m).2⟩
  obtain ⟨P, q, m, z₀, u⟩ := E (D.n * (B + 1)) fun μ v e z => (eigenvalue_norm_le_of_skew_adjoint (t := B) (hodgeMetric_posDef2 (mem_periods_of_mem_domain hx)) (transpose_ad_mul hx H) (by
    rw [← killing_eq_trace_ad_mul, show countable_algebraicClosure_rat (matrixCentralizer a) ⬝ᵥ killingMatrix2 D.L ℝ *ᵥ countable_algebraicClosure_rat (matrixCentralizer a) = (a ⬝ᵥ killingMatrix2 D.L ℤ *ᵥ a : ℤ) by
      simp [countable_algebraicClosure_rat, matrixCentralizer, killingMatrix2, mulVec, dotProduct]]
    exact_mod_cast k) (by
      rw [ad_rat_cast_real, ← e, ← hA]
      exact congrArg (· *ᵥ v) (Matrix.ext fun _ _ => Complex.ofReal_ratCast _)) z).trans_eq (by push_cast; rfl)
  obtain ⟨-, -, hMemCover2, -, u4, -, hSz⟩ := u.sz
  have e : ∀ p : ℤ[X], aeval (z₀ : ℚ) p = (p.eval (z₀ : ℤ) : ℤ) := fun p => aeval_algebraMap_apply_eq_algebraMap_eval (z₀ : ℤ) p
  have n : aeval (z₀ : ℚ) q ≠ 0 := e q ▸ Int.cast_ne_zero.2 hSz
  have n' := (Rat.cast_ne_zero (α := ℂ)).2 n
  have i0 : aeval (0 : ℂ) (specializeDivide P q z₀) = 1 := by rw [(hLePowOne P q z₀ 0).1, u.zero (.inl rfl), ← (hLePowOne P q z₀ 0).2, inv_mul_cancel₀ n']
  obtain ⟨one_le_I_two, alpha_add_three_le_two_pow_I_two, -⟩ := first_joint_of_inputs hx H hA i0 fun μ m ν m' l => by
    have := congrArg (eval ((z₀ : ℚ) : ℂ)) (u.mul μ m ν m' l)
    rw [eval_mul, eval_mul, ← (hLePowOne P q z₀ 0).2] at this
    rw [(hLePowOne P q z₀ _).1, (hLePowOne P q z₀ _).1, (hLePowOne P q z₀ _).1, mul_mul_mul_comm, ← this]
    field_simp
  have d : ∀ M : SquareMatrix D.n ℤ, queryKey (q.eval (z₀ : ℤ) • (aeval (M.map C) P).map (eval (z₀ : ℤ))) =
      (((q.eval (z₀ : ℤ)).natAbs ^ 2 : ℕ) : ℚ) • aeval (queryKey M) (specializeDivide P q z₀) := fun M => by
    rw [evalTwo, smul_smul, Nat.cast_pow, Nat.cast_natAbs, Int.cast_abs, sq_abs, ← e, sq, mul_inv_cancel_right₀ n]
    exact Matrix.ext fun i j => by simp only [queryKey, map_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_mul, e]
  refine ⟨_, (q.eval (z₀ : ℤ)).natAbs ^ 2, (Nat.pow_le_pow_left (Int.ofNat_le.1 ?_) 2).trans (b B), one_le_I_two.2.2,
    ⟨pow_pos (Int.natAbs_pos.2 hSz) 2, (isUnit_det_of_right_inverse alpha_add_three_le_two_pow_I_two).ne_zero, _, _, cartanForm_map_one ▸ d _, (d (-ad D.L ℤ a)).trans (by
      rw [inv_eq_right_inv alpha_add_three_le_two_pow_I_two, cartanForm_map_one, queryKey, Matrix.map_neg _ Int.cast_neg]; rfl)⟩, i0, hA ▸ fun μ m ν m' t => u.inj m m' (by
    simp only [(hLePowOne P q z₀ _).1] at t
    exact mul_left_cancel₀ (inv_ne_zero n') t)⟩
  rw [Int.natCast_natAbs, eval_eq_sum_range' (Nat.lt_succ_of_le hMemCover2.1), Finset.sum_range]
  exact LinearGroup.HeightBoundedSubspaces.rowSchedule (fun i => hMemCover2.2 i) fun i => by
    exact_mod_cast (Nat.pow_le_pow_left (u4.trans c.le_succ) _).trans (Nat.pow_le_pow_right c.succ_pos i.is_le)
theorem explicit_tagged_index_bound (lv : F.CanonicalHeights2) (overflow_le_bucket_capacity : F.SpecialLieStructure) (map_arithmeticAction2 : F.LieDomainTransportByIsomorphism) (binaryEncode : PureShimuraBounds2.EffectiveBounds3.adjointPolynomialDegreeBound) (D : Datum2) {bound20 : ℕ} (hDist7 : PureShimuraBounds2.EffectiveStabilizerBounds.hzPrimeBound D bound20) :
    ∃ c ≤ PureShimuraBounds2.A 20 bound20, ∀ y U (B : ℕ), D.TorsionMatrixCompatibility U y → D.PrimePowerOrbitLocalSpec U B → weights5 D U → TaggedIndex D U y ((B + 2) ^ c) := by
  have hLamLe4 := hDist7.hundred_le_lam
  have := hDist7.sz.1
  have : bound20 ≤ bound20 := le_rfl
  obtain ⟨c, PP, re, -, hReductionSpec, -⟩ := PureShimuraBounds2.EffectiveStabilizerBounds.B.reduce2 hDist7.red
  obtain ⟨c1, _, hConstantSpec⟩ := hDist7.main3
  obtain ⟨κ, _, binaryEncode⟩ : ∃ κ ≤ PureShimuraBounds2.A 3 bound20, PureShimuraBounds2.Setup6.rowSchedule (fun h => exists_generic_spectrum_polynomial h D) κ := ⟨_, by repeat' first | exact PureShimuraBounds2.Setup6.standardProductBasis ‹_› | exact PureShimuraBounds2.Setup6.up ‹_› | exact PureShimuraBounds2.Setup6.constantLift hLamLe4 (by decide) | with_reducible first | apply PureShimuraBounds2.Setup6.ad hLamLe4 | apply PureShimuraBounds2.Setup6.segmentProfile hLamLe4 | apply PureShimuraBounds2.Setup6.scale2 hLamLe4 | apply PureShimuraBounds2.Setup6.toPoint2 hLamLe4, binaryEncode D⟩
  obtain ⟨s, _, hs⟩ := PureShimuraBounds2.EffectiveStabilizerBounds.B.exists_killing_entry_bound hLamLe4 hDist7.sz
  obtain ⟨e, el, he⟩ := PureShimuraBounds2.Setup6.exists_eval_shifted_power_bound (C D.n * ((C bound20 * X ^ 2 + C (D.n + κ) + 2) ^ c1 * (C D.n * (C s *
    (C bound20 * X ^ 2 + C (D.n + κ) + 2) ^ c1))))
  simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_ofNat] at he el
  refine ⟨e, el.trans (by repeat' first | exact PureShimuraBounds2.Setup6.standardProductBasis ‹_› | exact PureShimuraBounds2.Setup6.up ‹_› | exact PureShimuraBounds2.Setup6.constantLift hLamLe4 (by decide) | with_reducible first | apply PureShimuraBounds2.Setup6.ad hLamLe4 | apply PureShimuraBounds2.Setup6.segmentProfile hLamLe4 | apply PureShimuraBounds2.Setup6.scale2 hLamLe4 | apply PureShimuraBounds2.Setup6.toPoint2 hLamLe4), fun y U B o de hMax2 => ?_⟩
  obtain ⟨γ, hγ, P, hP, hr⟩ := re y o.1
  have g := FunctionalTranscendence.HasBoundedAnnihilatingPolynomial.isAut_of_mem_congruence hγ
  refine eq_of_comp_equiv_symm_eq lv map_arithmeticAction2 g o ?_
  replace o := (PrimeFiltrationFamily.translateWitt lv map_arithmeticAction2 g o).1
  replace de := PrimeFiltrationFamily.projection_level_map_aut g de
  replace hMax2 : weights5 D (U.map (castMap2 γ).mulVecLin) := hMax2.elim fun a h => ⟨_, ⟨a, h.1, rfl⟩, fun b k => by
    have e : hgZero2 ℚ γ *ᵥ hgZero2 ℚ γ⁻¹ *ᵥ b = b := by rw [mulVec_mulVec, (cast_integral_matrix_inv_products γ).1, one_mulVec]
    refine ⟨_, h.2 _ ?_, e⟩
    rw [← one_mulVec (ad D.L ℚ a *ᵥ _), ← (cast_integral_matrix_inv_products γ).2, ← mulVec_mulVec, harm.monoElt (cast_matrix_intertwines_ad g), e]
    exact (congrArg _ k).trans (mulVec_zero _)⟩
  generalize U.map (castMap2 γ).mulVecLin = U at o de hMax2
  generalize act2 γ y = y at o hr
  obtain ⟨G, g1, g2, hGeneratorSpec⟩ := gen overflow_le_bucket_capacity o (hMax2.imp fun a h => ⟨h.1, fun b k => Submodule.mem_sup_left (h.2 b k)⟩)
  rw [sup_of_le_left (hMax2.elim fun a h b k => h.2 b (mem_centralizer_iff2.1 k a h.1))] at hGeneratorSpec
  obtain ⟨_, ⟨a, m, rfl⟩, hGreatest⟩ := BddAbove.exists_isGreatest_of_nonempty (S := (fun a => spectrumCard (ad D.L ℂ (intCast_mulVec_eq a))) '' (U : Set _))
    ⟨D.n, by rintro _ ⟨a, -, rfl⟩; exact spectrum_ncard_le _⟩ ⟨_, 0, U.zero_mem, rfl⟩
  obtain ⟨Q, cartanForm_map_one, hQSpec, hDeltaLe⟩ := binaryEncode a
  obtain ⟨t, x, m, p, n, b⟩ := hConstantSpec U y _ _ _ o (hReductionSpec P hP U y B hr o de).1
    ((MvPolynomial.totalDegree_mul G Q).trans (Nat.add_le_add g1 cartanForm_map_one)) (eq_zero_of_zsmul_eq_zero g2 ⟨a, m, hQSpec⟩)
  rw [map_mul, mul_ne_zero_iff] at n
  replace b : ∀ i, |t i| ≤ ((bound20 * B ^ 2 + (D.n + κ) + 2) ^ c1 : ℕ) := fun i => by exact_mod_cast b i
  exact ⟨t, x, m, p, (LinearGroup.HeightBoundedSubspaces.rowSchedule b fun i => LinearGroup.HeightBoundedSubspaces.rowSchedule (fun j => (Int.natCast_natAbs _).symm.trans_le (Int.ofNat_le.2 (hs (i, j)))) b).trans
    (Int.ofNat_le.2 (he B)), hGeneratorSpec _ p.1 n.1, fun a' m' => (hGreatest ⟨a', m', rfl⟩).trans (hDeltaLe _ n.2)⟩
theorem explicit_spectrum_assembly (lv : F.CanonicalHeights2) (overflow_le_bucket_capacity : F.SpecialLieStructure) (map_arithmeticAction2 : F.LieDomainTransportByIsomorphism) (hFlatRep : EffectiveLieBound.ComponentProjectionExists) : PureShimuraBounds2.EffectiveStabilizerBounds.projectionStabilizerBound := by
  intro binaryEncode D bound20 hDist7 hAuxInput
  have hLamLe4 := hDist7.hundred_le_lam
  obtain ⟨c, _, h⟩ := explicit_tagged_index_bound lv overflow_le_bucket_capacity map_arithmeticAction2 binaryEncode D hDist7
  obtain ⟨c', _, el⟩ := explicit_stabilizer_schedule hLamLe4 D hDist7.sz.1 hAuxInput
  refine ⟨(c + 2) * c', by repeat' first | exact PureShimuraBounds2.Setup6.standardProductBasis ‹_› | exact PureShimuraBounds2.Setup6.up ‹_› | exact PureShimuraBounds2.Setup6.constantLift hLamLe4 (by decide) | with_reducible first | apply PureShimuraBounds2.Setup6.ad hLamLe4 | apply PureShimuraBounds2.Setup6.segmentProfile hLamLe4 | apply PureShimuraBounds2.Setup6.scale2 hLamLe4 | apply PureShimuraBounds2.Setup6.toPoint2 hLamLe4, fun y U B am de hMax2 => ?_⟩
  obtain ⟨t, x, m, p, b, k, l⟩ := h y U B (compatible_of_admissible am) de hMax2
  obtain ⟨P, N, n1, hNSpec, hSampleDegrees, hPeriod, hPeriodAux⟩ := el x m.1 t _ (LinearGroup.EffectiveHeightBounds4.ad_mulVec_centralizer_eq_zero p) b
  rw [LinearGroup.RationalSlTwoFrame] at p
  generalize matrixCentralizer t = t at *
  obtain ⟨𝔱, e, hMemKerIff⟩ : ∃ 𝔱 : RationalSubspace D.n, 𝔱 = LinearMap.ker (ad D.L ℚ t).mulVecLin ∧ ∀ a, a ∈ 𝔱 ↔ ad D.L ℚ t *ᵥ a = 0 := ⟨_, rfl, fun _ => Iff.rfl⟩
  have A (a) : (ad D.L ℚ a).map (Rat.cast : ℚ → ℂ) = ad D.L ℂ (intCast_mulVec_eq a) := scaleFilter (Rat.castHom ℂ) a
  have tt : t ∈ 𝔱 := (hMemKerIff t).2 (ad_mulVec_self t)
  have hd (a) (q : a ∈ 𝔱) : LinearGroup.IsKilledByAd D x a := p.2 a (k a ((hMemKerIff a).1 q)) (by rw [ad_mul_vec_antisymm, (hMemKerIff a).1 q, neg_zero])
  have hMemComplexKerIff (s) : s ∈ degreeBlock 𝔱 ↔ ad D.L ℂ (intCast_mulVec_eq t) *ᵥ s = 0 := ⟨fun q => span_le_of_real_mem (V := LinearMap.ker (ad D.L ℂ (intCast_mulVec_eq t)).mulVecLin) (fun a q =>
    show ad D.L ℂ (intCast_mulVec_eq t) *ᵥ intCast_mulVec_eq a = 0 by rw [← scaleFilter, ← modularAction, (hMemKerIff a).1 q, valuation_pointX_nonneg_of_torsion]) q, fun q => mem_rationalSpan_iff_forall_functional.2 fun φ => (hMemKerIff _).2 (funext fun i => by
      simpa [← A, mulVec, dotProduct, ← Rat.smul_def] using congrArg φ (congrFun q i))⟩
  have dg (a) (q : a ∈ 𝔱) := map_filter_compl (B := ad D.L ℂ (intCast_mulVec_eq a)) fun M z => ex m.1 (hd a q) (A a) fun μ _ _ v w => (z μ v w).trans (zero_mulVec v).symm
  have cm (a) (q : a ∈ 𝔱) : ad D.L ℂ (intCast_mulVec_eq t) * ad D.L ℂ (intCast_mulVec_eq a) = ad D.L ℂ (intCast_mulVec_eq a) * ad D.L ℂ (intCast_mulVec_eq t) :=
    sub_eq_zero.1 (by rw [← ad_bracket_eq_commutator, (hMemComplexKerIff _).1 (ratVec_mem_span_iff.2 q), ad_zero])
  have on (a) (q : a ∈ 𝔱) := one2 (cm a q) fun s => by
    rw [← ad_smul, ← ad_add, show intCast_mulVec_eq t + (s : ℂ) • intCast_mulVec_eq a = intCast_mulVec_eq (t + s • a) from funext fun i => by simp]
    exact l _ (add_mem p.1 (U.smul_mem s (k a ((hMemKerIff a).1 q))))
  have hAdKillsComplexSpan (a) (q : a ∈ 𝔱) : ∀ s ∈ degreeBlock 𝔱, ad D.L ℂ (intCast_mulVec_eq a) *ᵥ s = 0 := dg a q _ (fun s w => (hMemComplexKerIff _).2 (by
      rw [mulVec_mulVec, cm a q, ← mulVec_mulVec, (hMemComplexKerIff s).1 w, mulVec_zero])) fun ν v w z r => by
    by_cases a0 : intCast_mulVec_eq a = 0
    · rw [a0, ad_zero, zero_mulVec] at r; exact (smul_eq_zero_iff_left z).1 r.symm
    · exact congrArg Prod.snd (on a q (x₁ := (0, ν)) (x₂ := (0, 0)) ⟨v, z, ((hMemComplexKerIff v).1 w).trans (zero_smul ℂ v).symm, r⟩
        ⟨_, a0, ((hMemComplexKerIff _).1 (ratVec_mem_span_iff.2 q)).trans (zero_smul ℂ _).symm, (ad_mulVec_self _).trans (zero_smul ℂ _).symm⟩ rfl)
  obtain ⟨R⟩ := hFlatRep _ D.L ℂ (degreeBlock 𝔱) ⟨_, D.mem⟩ (fun s w => span_le_of_real_mem (V := LinearMap.ker (ad D.L ℂ s).mulVecLin) fun a q =>
    show ad D.L ℂ s *ᵥ intCast_mulVec_eq a = 0 by rw [ad_mul_vec_antisymm, hAdKillsComplexSpan a q s w, neg_zero]) fun s w => (hMemComplexKerIff s).2 (dg t tt ((degreeBlock 𝔱).comap (ad D.L ℂ (intCast_mulVec_eq t)).mulVecLin)
      (fun u r => show ad D.L ℂ (intCast_mulVec_eq t) *ᵥ ad D.L ℂ (intCast_mulVec_eq t) *ᵥ u ∈ degreeBlock 𝔱 by rw [(hMemComplexKerIff (ad D.L ℂ (intCast_mulVec_eq t) *ᵥ u)).1 r]; exact zero_mem _) (fun ν v r z q => by
        have := (hMemComplexKerIff (ad D.L ℂ (intCast_mulVec_eq t) *ᵥ v)).1 r
        rw [q, mulVec_smul, q, smul_smul] at this
        exact mul_self_eq_zero.1 ((smul_eq_zero_iff_left z).1 this)) s
      ((Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 w _) (ratVec_mem_span_iff.2 tt)))
  have hAdEntry (a) (q : a ∈ 𝔱) (j) := ((R.norm_charpoly_root_le _ (ratVec_mem_span_iff.2 q)).2 j).1
  have bi : Function.Injective fun o : Option (Fin R.m) => aeval (o.elim 0 (R.α · (intCast_mulVec_eq t))) P := by
    have z (j) : R.α j (intCast_mulVec_eq t) ≠ 0 := fun z => (R.consequence_of_common_and_shared j).1 ((R.consequence_of_common_and_shared j).2.1.symm.trans ((R.consequence_of_common_and_shared j).2.2.2 _ ((hMemComplexKerIff _).2 (by
      rw [hAdEntry t tt, z, zero_smul]))))
    have s (o : Option (Fin R.m)) : o.elim 0 (R.α · (intCast_mulVec_eq t)) ∈ SubFamily ((ad D.L ℚ t).map (Rat.cast : ℚ → ℂ)) := by
      cases o with
      | none => exact .inl rfl
      | some j => exact .inr ⟨_, (R.consequence_of_common_and_shared j).1, .inl (A t ▸ hAdEntry t tt j)⟩
    rintro (_ | i) (_ | j) q <;> replace q := hPeriodAux (s _) (s _) q
    exacts [rfl, absurd q.symm (z j), absurd q (z i), congrArg some (R.inj i j (span_le_of_real_mem (V := LinearMap.eqLocus (R.α i) (R.α j)) fun a w =>
      congrArg Prod.snd (on a w (x₁ := (_, _)) (x₂ := (_, _)) ⟨_, (R.consequence_of_common_and_shared i).1, hAdEntry t tt i, hAdEntry a w i⟩ ⟨_, (R.consequence_of_common_and_shared j).1, hAdEntry t tt j, hAdEntry a w j⟩ q)))]
  have d0 (s) (w : s ∈ degreeBlock 𝔱) := LinearGroup.SpecialPointFixing.ev (A := ad D.L ℚ t) (μ := 0) (A t ▸ ((hMemComplexKerIff s).1 w).trans (zero_smul ℂ s).symm) P
  have d1 (j) := LinearGroup.SpecialPointFixing.ev (A := ad D.L ℚ t) (A t ▸ hAdEntry t tt j) P
  generalize aeval (ad D.L ℚ t) P = δ at *
  have hMinpolyEvalZero {μ : ℂ} {v} (z : v ≠ 0) (q : δ.map (Rat.cast : ℚ → ℂ) *ᵥ v = μ • v) : aeval μ (minpoly ℚ δ) = 0 := by
    have := LinearGroup.SpecialPointFixing.ev q (minpoly ℚ δ)
    rw [minpoly.aeval, Matrix.map_zero _ Rat.cast_zero, zero_mulVec] at this
    exact (smul_eq_zero_iff_left z).1 this.symm
  have us : U ≤ toFamily2 D U := fun a q => Submodule.subset_span ⟨1, fun z => Commute.one_left _, a, q, (one_mulVec a).symm⟩
  have hKerLeU : 𝔱 ≤ U := fun a q => k a ((hMemKerIff a).1 q)
  refine ⟨x, 𝔱, δ, ⟨⟨⟨m.1, e ▸ scaleFactor5.SpecialPointStructure.nsmul_eq_zero_of_mem_kernel.1, e ▸ scaleFactor5.SpecialPointStructure.nsmul_eq_zero_of_mem_kernel.2 x (hd t tt)⟩, le_antisymm (fun a q => (hMemKerIff a).2 (mem_centralizer_iff2.1 q t tt))
    fun a q => mem_centralizer_iff2.2 fun s w => comp_injective4 (Rat.castHom ℂ) (by rw [modularAction, scaleFilter, hAdKillsComplexSpan s w _ (ratVec_mem_span_iff.2 q), valuation_pointX_nonneg_of_torsion]), fun a => ⟨fun q =>
      comp_injective4 (Rat.castHom ℂ) ((modularAction _ _ _).trans ((d0 _ (ratVec_mem_span_iff.2 q)).trans (by rw [hPeriod, one_smul]))), fun q => ratVec_mem_span_iff.1 (mem_of_proj_vanish_or_mem R le_rfl fun j =>
        .inl ?_)⟩⟩, ⟨hNSpec, ⟨N, PadicLevelBounds.CellAssignment.scale2 le_rfl n1, hSampleDegrees⟩, sector_and_auxiliary_inputs fun r q => PadicLevelBounds.CellAssignment.matrix_map_injective (Rat.castHom ℂ) ?_, (growthRate R).trans (Nat.add_le_add_right ?_ _)⟩,
    ⟨m.1, realSpan_le_realSpan_iff.2 us m.2⟩, hKerLeU.trans (us.trans le_sup_left)⟩, hKerLeU⟩
  · have s : R.π j * δ.map (Rat.cast : ℚ → ℂ) = aeval (R.α j (intCast_mulVec_eq t)) P • R.π j := matrix_eq_of_agree_torus_roots R (fun s w => by
      rw [← mulVec_mulVec, d0 s w, mulVec_smul, smul_mulVec, (R.consequence_of_common_and_shared j).2.2.2 s w, smul_zero, smul_zero]) fun i => by
        rw [← mulVec_mulVec, d1, mulVec_smul, smul_mulVec]
        by_cases w : j = i
        · rw [w]
        · rw [(R.consequence_of_common_and_shared i).2.2.1 j w, smul_zero, smul_zero]
    have := congrArg (R.π j *ᵥ Rat.castHom ℂ ∘ ·) q
    simp only [modularAction, mulVec_mulVec] at this
    rw [Rat.coe_castHom, s, smul_mulVec] at this
    exact by_contra fun z => Option.some_ne_none j (bi ((smul_left_injective ℂ z (this.trans (one_smul _ _).symm)).trans hPeriod.symm))
  · have w {μ : ℂ} {v} (s : δ.map (Rat.cast : ℚ → ℂ) *ᵥ v = μ • v) : (aeval δ r).map (Rat.cast : ℚ → ℂ) *ᵥ v = (0 : SquareMatrix D.n ℂ) *ᵥ v := by
      rw [LinearGroup.SpecialPointFixing.ev s, zero_mulVec]; exact smul_eq_zero.2 (or_iff_not_imp_right.2 fun z => q _ (hMinpolyEvalZero z s))
    rw [PadicLevelBounds.CellAssignment.inverse_matching_holds]
    exact matrix_eq_of_agree_torus_roots R (fun s u => w (d0 s u)) fun j => w (d1 j)
  · refine (Nat.eq_zero_or_pos _).elim (fun z => z.trans_le (Nat.zero_le _)) fun z => Nat.le_sub_one_of_lt ?_
    simpa using indexWeight (minpoly.ne_zero_of_finite ℚ δ) bi fun o => by
      cases o with
      | none => exact hMinpolyEvalZero (fun q => by simpa [q, (R.co _).2.1] using ((R.co ⟨0, z⟩).2.2 ⟨0, z⟩).1) (d0 _ (R.co ⟨0, z⟩).1)
      | some j => exact hMinpolyEvalZero (R.consequence_of_common_and_shared j).1 (d1 j)
end PureShimura2.GeometricPointStabilizers.SpectrumMaximizingElements
