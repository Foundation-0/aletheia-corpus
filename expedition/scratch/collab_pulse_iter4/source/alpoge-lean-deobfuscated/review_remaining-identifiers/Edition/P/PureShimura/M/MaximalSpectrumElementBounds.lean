/- Reading edition
Constructs polynomials in ad-elements giving bounded-level automorphisms, chooses generic
elements maximizing spectrum size, and bounds witnesses for spectrum-maximizing integral
elements polynomially in the height.
-/

import P.PureShimura.S.SpectrumCountingAndSimultaneousEigenvalues
import P.PureShimura.D.DenominatorAndRationalSpanFacts
import P.PureShimura.P.PolynomialBoundsAndCongruenceTransport
import P.PureShimura.E.EigenvalueBoundsAndPointStabilizers
import P.PureShimura.L.LAdicRepresentationStatementLibrary

set_option autoImplicit false
noncomputable section
namespace PureShimura2.GeometricPointStabilizers.SpectrumMaximizingElements
open Matrix Polynomial PureShimura2.L PureShimura2.GeometricPointStabilizers.SpecialPointTorsion
open PadicLevelBounds (RootDecomposition)
open PadicLevelBounds.CellAssignment (modularAction scaleFilter comp_injective4 valuation_pointX_nonneg_of_torsion ratVec_mem_span_iff span_le_of_real_mem mem_of_proj_vanish_or_mem matrix_eq_of_agree_torus_roots)
open Transfer4 (queryKey Lower2)
variable {D : Datum2} {U : RationalSubspace D.n} {x y : Vec2 D.n ℝ}

abbrev intCast_mulVec_eq {n : ℕ} (a : Vec2 n ℚ) : Vec2 n ℂ := Rat.castHom ℂ ∘ a
theorem exists_bounded_level_polynomial_hom (a2 : Siegel2.F.GaloisTransitivity) (D : Datum2) : ∃ c : ℕ, ∀ x ∈ D.X, ∀ (a : Vec2 D.n ℤ) (B : ℕ), LinearGroup.IsKilledByAd D x (matrixCentralizer a) → |a ⬝ᵥ killingMatrix2 D.L ℤ *ᵥ a| ≤ B →
    ∃ (P : ℚ[X]) (N : ℕ), N ≤ (B + 2) ^ c ∧ D.Hom D (aeval (ad D.L ℚ (matrixCentralizer a)) P) ∧ Lower2 N (aeval (ad D.L ℚ (matrixCentralizer a)) P) ∧
      aeval (0 : ℂ) P = 1 ∧ Set.InjOn (aeval · P) (SubFamily ((ad D.L ℚ (matrixCentralizer a)).map (Rat.cast : ℚ → ℂ))) := by
  obtain ⟨c, E⟩ := finite_doubleCosets_of_bound a2 (1 + D.n + D.n)
  obtain ⟨c', b⟩ := LinearGroup.HeightBoundedSubspaces.exists_eval_le_pow ((C (c + 1) * ((C D.n * (X + 1) + 2) ^ c * C ((c + 1) ^ c))) ^ 2)
  simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_ofNat, eval_one] at b
  refine ⟨c', fun x hx a B H k => ?_⟩
  have cartanForm_map_one : ad D.L ℚ (matrixCentralizer a) = queryKey (ad D.L ℤ a) := (scaleFactor5.SpecialPointStructure.ad_map_ringHom (Int.castRingHom ℚ) a).symm
  have hA : (ad D.L ℚ (matrixCentralizer a)).map (Rat.cast : ℚ → ℂ) = (ad D.L ℤ a).map (Int.castRingHom ℂ) :=
    cartanForm_map_one ▸ Matrix.ext fun _ _ => Rat.cast_intCast _
  obtain ⟨s1, s2, hSpec⟩ := SpecialPointTorsion.toFamily2 (ad D.L ℤ a)
  replace E := fun (t : ℕ) (k : ∀ (μ : ℂ) v, (ad D.L ℤ a).map (Int.castRingHom ℂ) *ᵥ v = μ • v → v ≠ 0 → ‖μ‖ ≤ t) =>
    E _ t s1 s2 fun μ m => ⟨(hSpec μ m).1, by
      obtain rfl | ⟨v, z, e | e⟩ := m
      exacts [by simp, k μ v e z, norm_neg μ ▸ k _ v (by rw [neg_smul, ← e, neg_mulVec, neg_neg]) z], (hSpec μ m).2⟩
  obtain ⟨P, q, m, z₀, u⟩ := E (D.n * (B + 1)) fun μ v e z => (eigenvalue_norm_le_of_skew_adjoint (t := B) (hodgeMetric_posDef2 (mem_periods_of_mem_domain hx)) (transpose_ad_mul hx H) (by
    rw [← killing_eq_trace_ad_mul, show countable_algebraicClosure_rat (matrixCentralizer a) ⬝ᵥ killingMatrix2 D.L ℝ *ᵥ countable_algebraicClosure_rat (matrixCentralizer a) = (a ⬝ᵥ killingMatrix2 D.L ℤ *ᵥ a : ℤ) by
      simp [countable_algebraicClosure_rat, matrixCentralizer, killingMatrix2, mulVec, dotProduct]]
    exact_mod_cast k) (by
      rw [ad_rat_cast_real, ← e, ← hA]
      exact congrArg (· *ᵥ v) (Matrix.ext fun _ _ => Complex.ofReal_ratCast _)) z).trans_eq (by push_cast; rfl)
  obtain ⟨-, -, hThird, -, u4, -, hLast2⟩ := u.sz
  have e : ∀ p : ℤ[X], aeval (z₀ : ℚ) p = (p.eval (z₀ : ℤ) : ℤ) := fun p => aeval_algebraMap_apply_eq_algebraMap_eval (z₀ : ℤ) p
  have n : aeval (z₀ : ℚ) q ≠ 0 := e q ▸ Int.cast_ne_zero.2 hLast2
  have n' := (Rat.cast_ne_zero (α := ℂ)).2 n
  have i0 : aeval (0 : ℂ) (specializeDivide P q z₀) = 1 := by rw [(hLePowOne P q z₀ 0).1, u.zero (.inl rfl), ← (hLePowOne P q z₀ 0).2, inv_mul_cancel₀ n']
  obtain ⟨hFirstBound, hSecondBound, -⟩ := first_joint_of_inputs hx H hA i0 fun μ m ν m' l => by
    have := congrArg (eval ((z₀ : ℚ) : ℂ)) (u.mul μ m ν m' l)
    rw [eval_mul, eval_mul, ← (hLePowOne P q z₀ 0).2] at this
    rw [(hLePowOne P q z₀ _).1, (hLePowOne P q z₀ _).1, (hLePowOne P q z₀ _).1, mul_mul_mul_comm, ← this]
    field_simp
  have d : ∀ M : SquareMatrix D.n ℤ, queryKey (q.eval (z₀ : ℤ) • (aeval (M.map C) P).map (eval (z₀ : ℤ))) =
      (((q.eval (z₀ : ℤ)).natAbs ^ 2 : ℕ) : ℚ) • aeval (queryKey M) (specializeDivide P q z₀) := fun M => by
    rw [evalTwo, smul_smul, Nat.cast_pow, Nat.cast_natAbs, Int.cast_abs, sq_abs, ← e, sq, mul_inv_cancel_right₀ n]
    exact Matrix.ext fun i j => by simp only [queryKey, map_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_mul, e]
  refine ⟨_, (q.eval (z₀ : ℤ)).natAbs ^ 2, (Nat.pow_le_pow_left (Int.ofNat_le.1 ?_) 2).trans (b B), hFirstBound.2.2,
    ⟨pow_pos (Int.natAbs_pos.2 hLast2) 2, (isUnit_det_of_right_inverse hSecondBound).ne_zero, _, _, cartanForm_map_one ▸ d _, (d (-ad D.L ℤ a)).trans (by
      rw [inv_eq_right_inv hSecondBound, cartanForm_map_one, queryKey, Matrix.map_neg _ Int.cast_neg]; rfl)⟩, i0, hA ▸ fun μ m ν m' t => u.inj m m' (by
    simp only [(hLePowOne P q z₀ _).1] at t
    exact mul_left_cancel₀ (inv_ne_zero n') t)⟩
  rw [Int.natCast_natAbs, eval_eq_sum_range' (Nat.lt_succ_of_le hThird.1), Finset.sum_range]
  exact LinearGroup.HeightBoundedSubspaces.rowSchedule (fun i => hThird.2 i) fun i => by
    exact_mod_cast (Nat.pow_le_pow_left (u4.trans c.le_succ) _).trans (Nat.pow_le_pow_right c.succ_pos i.is_le)

theorem exists_generic_spectrum_polynomial (binaryEncode : SpectrumCardAlgebraic) (D : Datum2) : ∃ κ, ∀ a, ∃ Q : MvPolynomial (Fin D.n) ℚ, Q.totalDegree ≤ κ ∧ MvPolynomial.eval a Q ≠ 0 ∧
    ∀ t, MvPolynomial.eval t Q ≠ 0 → spectrumCard (ad D.L ℂ (intCast_mulVec_eq a)) ≤ spectrumCard (ad D.L ℂ (intCast_mulVec_eq t)) := by
  choose 𝒬 h using binaryEncode D.n
  choose s s1 s2 using fun m => exists_finite_defining_subset3 (𝒬 m)
  obtain ⟨φ, e⟩ : ∃ φ : MvPolynomial (Fin D.n × Fin D.n) ℤ → MvPolynomial (Fin D.n) ℚ, ∀ a Q, MvPolynomial.eval a (φ Q) = 0 ↔
      MvPolynomial.aeval (fun i => ad D.L ℂ (intCast_mulVec_eq a) i.1 i.2) Q = 0 := ⟨MvPolynomial.aeval fun i => ad D.L _ MvPolynomial.X i.1 i.2, fun a Q => by
    rw [← Rat.cast_eq_zero (α := ℂ), show intCast_mulVec_eq a = (Rat.castHom ℂ).comp (MvPolynomial.eval a) ∘ MvPolynomial.X from
      funext fun i => by simp, ← scaleFilter]
    exact Eq.congr_left (MvPolynomial.comp_aeval_apply _ ((Rat.castHom ℂ).comp (MvPolynomial.eval a)).toIntAlgHom Q)⟩
  refine ⟨(Finset.range D.n).sup fun m => (s m).sup fun Q => (φ Q).totalDegree, fun a => ?_⟩
  rcases k : spectrumCard (ad D.L ℂ (intCast_mulVec_eq a)) with _ | m
  · exact ⟨1, by simp, by simp, fun _ _ => Nat.zero_le _⟩
  · obtain ⟨Q, p⟩ := not_forall.1 fun p => (k.ge.trans ((h m ℂ _).2 (s2 m _ p))).not_gt m.lt_succ_self
    rw [Classical.not_imp] at p
    exact ⟨φ Q, (Finset.le_sup (f := fun Q => (φ Q).totalDegree) p.1).trans (Finset.le_sup (f := fun m => (s m).sup fun Q =>
      (φ Q).totalDegree) (Finset.mem_range.2 (k.ge.trans (spectrum_ncard_le _)))), mt (e a Q).1 p.2,
      fun t n => not_le.1 fun l => n ((e t Q).2 ((h m ℂ _).1 l Q (s1 m p.1)))⟩

def TaggedIndex (D : Datum2) (U : RationalSubspace D.n) (y : Vec2 D.n ℝ) (B : ℕ) : Prop := ∃ t, ∃ x ∈ D.subspaceSlice U y, LinearGroup.RationalSlTwoFrame D U t x ∧ |t ⬝ᵥ killingMatrix2 D.L ℤ *ᵥ t| ≤ B ∧
  (∀ b, ad D.L ℚ (matrixCentralizer t) *ᵥ b = 0 → b ∈ U) ∧ ∀ a ∈ U, spectrumCard (ad D.L ℂ (intCast_mulVec_eq a)) ≤ spectrumCard (ad D.L ℂ (intCast_mulVec_eq (matrixCentralizer t)))
theorem eq_of_comp_equiv_symm_eq (lv : F.CanonicalHeights2) (map_arithmeticAction2 : F.LieDomainTransportByIsomorphism) {γ : IntGL D.n} (g : IsAut2 D.L D.y₀ γ) (o : D.TorsionMatrixCompatibility U y) {B : ℕ}
    (h : TaggedIndex D (U.map (castMap2 γ).mulVecLin) (act2 γ y) B) : TaggedIndex D U y B := by
  obtain ⟨t, x, m, p, b, k, l⟩ := h
  rw [← (PrimeFiltrationFamily.translateWitt lv map_arithmeticAction2 g o).2.1] at m
  obtain ⟨x, m, rfl⟩ := m
  obtain ⟨t, rfl⟩ : ∃ s, hgZero2 ℤ γ *ᵥ s = t := ⟨hgZero2 ℤ γ⁻¹ *ᵥ t, by rw [mulVec_mulVec, (cast_integral_matrix_inv_products γ).1, one_mulVec]⟩
  have e : matrixCentralizer (hgZero2 ℤ γ *ᵥ t) = hgZero2 ℚ γ *ᵥ matrixCentralizer t := modularAction (Int.castRingHom ℚ) _ _
  have i {R : Type} [CommRing R] {a b : Vec2 D.n R} (h : hgZero2 R γ *ᵥ a = hgZero2 R γ *ᵥ b) : a = b := by
    rw [← one_mulVec a, ← (cast_integral_matrix_inv_products γ).2, ← mulVec_mulVec, h, mulVec_mulVec, (cast_integral_matrix_inv_products γ).2, one_mulVec]
  have u {a} (h : hgZero2 ℚ γ *ᵥ a ∈ U.map (castMap2 γ).mulVecLin) : a ∈ U := h.elim fun b q => i (R := ℚ) q.2 ▸ q.1
  have v (a) : spectrumCard (ad D.L ℂ (intCast_mulVec_eq (hgZero2 ℚ γ *ᵥ a))) = spectrumCard (ad D.L ℂ (intCast_mulVec_eq a)) := by
    rw [show intCast_mulVec_eq (hgZero2 ℚ γ *ᵥ a) = hgZero2 ℂ γ *ᵥ intCast_mulVec_eq a from (modularAction _ _ _).trans (congrArg (· *ᵥ _) (Matrix.ext fun _ _ => Rat.cast_intCast _)),
      harm.ad_mulVec_eq_conj (cast_matrix_intertwines_ad g) (cast_integral_matrix_inv_products γ).1]
    exact congrArg Set.ncard (spectrum.units_conjugate (u := ⟨_, _, (cast_integral_matrix_inv_products γ).1, (cast_integral_matrix_inv_products γ).2⟩))
  rw [LinearGroup.RationalSlTwoFrame, e] at p
  rw [e] at k l
  refine ⟨t, x, m, ⟨u p.1, fun a q z => i ?_⟩, ?_, fun b z => u (k _ (by rw [← harm.monoElt (cast_matrix_intertwines_ad g), z, mulVec_zero])),
    fun a q => by simpa only [v] using l (hgZero2 ℚ γ *ᵥ a) ⟨a, q, rfl⟩⟩
  · have := p.2 (hgZero2 ℚ γ *ᵥ a) ⟨a, q, rfl⟩ (by rw [← harm.monoElt (cast_matrix_intertwines_ad g), z, mulVec_zero])
    rw [harm.monoElt (cast_matrix_intertwines_ad g), mulVec_zero, ← this, ← realMatrix_mulVec_cast]
    exact congrArg _ (congrFun (PrimeFiltrationFamily.realMatrix_evalPolynomial_eq_cast γ) _).symm
  · rwa [← cast_matrix_preserves_killing g, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
theorem tagged_index_polynomial_bound (lv : F.CanonicalHeights2) (overflow_le_bucket_capacity : F.SpecialLieStructure) (map_arithmeticAction2 : F.LieDomainTransportByIsomorphism) (re : AdaptedPolynomialBasis) (smul_of_isIntegral : QuadraticProjectionBound) (dominanceTransferBound : reductionStabilizerBound) (binaryEncode : SpectrumCardAlgebraic) (D : Datum2) :
    ∃ c : ℕ, ∀ y U (B : ℕ), D.TorsionMatrixCompatibility U y → D.PrimePowerOrbitLocalSpec U B → weights5 D U → TaggedIndex D U y ((B + 2) ^ c) := by
  obtain ⟨c, PP, c0, re⟩ := re D
  choose K smul_of_isIntegral using fun P => LinearGroup.EffectiveHeightBounds4.exists_cell_projection_bound (D := D) smul_of_isIntegral P c0
  obtain ⟨c1, dominanceTransferBound⟩ := dominanceTransferBound D
  obtain ⟨κ, binaryEncode⟩ := exists_generic_spectrum_polynomial binaryEncode D
  obtain ⟨s, hs⟩ := Finite.exists_le fun p : Fin D.n × Fin D.n => (killingMatrix2 D.L ℤ p.1 p.2).natAbs
  obtain ⟨e, he⟩ := LinearGroup.HeightBoundedSubspaces.exists_eval_le_pow (C D.n * ((C (PP.sup K) * X ^ 2 + C (D.n + κ) + 2) ^ c1 * (C D.n * (C s *
    (C (PP.sup K) * X ^ 2 + C (D.n + κ) + 2) ^ c1))))
  simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_ofNat] at he
  refine ⟨e, fun y U B o de hMax2 => ?_⟩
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
  obtain ⟨Q, cartanForm_map_one, hFormula, hLast⟩ := binaryEncode a
  obtain ⟨t, x, m, p, n, b⟩ := dominanceTransferBound U y _ _ _ o (LinearGroup.HeightBoundedSubspaces.mono (smul_of_isIntegral P U y B hr o de).1 (Nat.mul_le_mul_right _ (Finset.le_sup hP)))
    ((MvPolynomial.totalDegree_mul G Q).trans (Nat.add_le_add g1 cartanForm_map_one)) (eq_zero_of_zsmul_eq_zero g2 ⟨a, m, hFormula⟩)
  rw [map_mul, mul_ne_zero_iff] at n
  replace b : ∀ i, |t i| ≤ ((PP.sup K * B ^ 2 + (D.n + κ) + 2) ^ c1 : ℕ) := fun i => by exact_mod_cast b i
  exact ⟨t, x, m, p, (LinearGroup.HeightBoundedSubspaces.rowSchedule b fun i => LinearGroup.HeightBoundedSubspaces.rowSchedule (fun j => (Int.natCast_natAbs _).symm.trans_le (Int.ofNat_le.2 (hs (i, j)))) b).trans
    (Int.ofNat_le.2 (he B)), hGeneratorSpec _ p.1 n.1, fun a' m' => (hGreatest ⟨a', m', rfl⟩).trans (hLast _ n.2)⟩

theorem growthRate {n : ℕ} {L : LieLattice2 n} {𝔱 : RationalSubspace n} (R : RootDecomposition L (degreeBlock 𝔱)) : n ≤ R.m + Module.finrank ℚ 𝔱 := by
  have b := Module.finBasis ℚ 𝔱
  simpa using finrank_le_of_span_eq_top (R := ℂ) (v := Sum.elim R.z fun k => intCast_mulVec_eq (b k).1) (top_unique fun y _ => mem_of_proj_vanish_or_mem R (span_le_of_real_mem fun a m => by
    rw [show Rat.castHom ℂ ∘ a = ∑ k, (b.repr ⟨a, m⟩ k : ℂ) • intCast_mulVec_eq (b k).1 from funext fun i => by
      simpa [-Module.Basis.sum_repr] using congrArg (fun z : 𝔱 => (z.1 i : ℂ)) (b.sum_repr ⟨a, m⟩).symm]
    exact sum_mem fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨.inr k, rfl⟩)) fun j => .inr (Submodule.subset_span ⟨.inl j, rfl⟩))

theorem projectionStabilizerBound_of_hypotheses (a2 : Siegel2.F.GaloisTransitivity) (lv : F.CanonicalHeights2) (overflow_le_bucket_capacity : F.SpecialLieStructure) (map_arithmeticAction2 : F.LieDomainTransportByIsomorphism) (re : AdaptedPolynomialBasis) (smul_of_isIntegral : QuadraticProjectionBound) (dominanceTransferBound : reductionStabilizerBound) (binaryEncode : SpectrumCardAlgebraic) (hFlatRep : EffectiveLieBound.ComponentProjectionExists) : projectionStabilizerBound := by
  intro D
  obtain ⟨c, h⟩ := tagged_index_polynomial_bound lv overflow_le_bucket_capacity map_arithmeticAction2 re smul_of_isIntegral dominanceTransferBound binaryEncode D
  obtain ⟨c', el⟩ := exists_bounded_level_polynomial_hom a2 D
  refine ⟨(c + 2) * c', fun y U B am de hMax2 => ?_⟩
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
