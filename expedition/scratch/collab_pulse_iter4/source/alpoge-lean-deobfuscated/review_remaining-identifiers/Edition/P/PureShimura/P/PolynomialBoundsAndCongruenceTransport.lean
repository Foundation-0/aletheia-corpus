/- Reading edition
Defines polynomially bounded functions with closure rules, transports projector
determinants across congruence subgroups and translates, and assembles these with
structural inputs into a stabilizer statement for schemes.
-/

import P.PureShimura.L.LieCentralizerSlicesAndGaloisTransport
import P.PureShimura.D.DimensionBoundsForFunctionSpaces
import P.PureShimura.S.SpecialPointsTorusStabilizers
import P.PureShimura.S.SlashActionOnGrowthFunctions

set_option autoImplicit false
set_option pp.maxSteps 400
noncomputable section
namespace PureShimura2.GeometricPointStabilizers.SpecialPointTorsion
open Matrix PureShimura2.L PureShimura2.LinearGroup PureShimura2.LinearGroup.HeightBoundedSubspaces PureShimura2.LinearGroup.EffectiveHeightBounds4
open Transfer4 (Lower2)
open W (reindexRat CoordinateRankEmbedding)
open scaleFactor5.SpecialPointStructure (basisChange_iff_entrywise)
variable {D : Datum2} {U V : RationalSubspace D.n} {x y : Vec2 D.n ℝ} {t : Vec2 D.n ℚ} {γ : IntGL D.n} {δ : SquareMatrix D.n ℚ} {M N d : ℕ} {f g : ℕ → ℕ}

def PolynomiallyBounded (f : ℕ → ℕ) : Prop := ∃ p : Polynomial ℕ, ∀ T, f T = p.eval T
theorem PolynomiallyBounded.id2 : PolynomiallyBounded fun T => T := ⟨.X, fun _ => Polynomial.eval_X.symm⟩
theorem PolynomiallyBounded.constantLift (a : ℕ) : PolynomiallyBounded fun _ => a := ⟨.C a, fun _ => Polynomial.eval_C.symm⟩
theorem PolynomiallyBounded.add (a : PolynomiallyBounded f) (b : PolynomiallyBounded g) : PolynomiallyBounded fun T => f T + g T := by
  exact a.elim fun p a => b.elim fun q b => ⟨p + q, fun T => by rw [Polynomial.eval_add, ← a, ← b]⟩
theorem PolynomiallyBounded.mul (a : PolynomiallyBounded f) (b : PolynomiallyBounded g) : PolynomiallyBounded fun T => f T * g T := by
  exact a.elim fun p a => b.elim fun q b => ⟨p * q, fun T => by rw [Polynomial.eval_mul, ← a, ← b]⟩
theorem PolynomiallyBounded.pow (a : PolynomiallyBounded f) (k : ℕ) : PolynomiallyBounded fun T => f T ^ k := by
  exact a.elim fun p a => ⟨p ^ k, fun T => by rw [Polynomial.eval_pow, ← a]⟩
theorem PolynomiallyBounded.le (a : PolynomiallyBounded f) : ∃ c : ℕ, ∀ (T : ℕ) (s : ℝ), 0 ≤ s → T ≤ s + 1 → f T ≤ (s + 2) ^ c := by
  obtain ⟨p, a⟩ := a
  obtain ⟨c, h⟩ := exists_eval_le_pow p
  refine ⟨2 * c, fun T s s0 l => (Nat.cast_le.2 (a T ▸ h T)).trans ?_⟩
  rw [pow_mul, Nat.cast_pow]
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by push_cast; nlinarith) c

theorem finrank_div_le_dim : D.hFinMod U x ≤ D.n := by
  exact (Nat.div_le_self _ _).trans ((Submodule.finrank_le _).trans_eq (Module.finrank_fin_fun ℝ))
theorem equivariantBasisChanges_of_hom_det (h : D.Hom D δ) (d : Lower2 N δ) : D.EquivariantBasisChanges D δ := by
  exact ⟨(rank_of_isUnit _ ((isUnit_iff_isUnit_det _).2 d.2.1.isUnit)).trans (Fintype.card_fin _), rfl, h⟩
theorem reindex_fixed_of_kernel_fixed (h : ∀ b, ad D.L ℚ t *ᵥ b = 0 → δ *ᵥ b = b) (k : IsKilledByAd D x t) : reindexRat δ x = x := by
  exact (realSpan_le_iff (W := LinearMap.eqLocus (realMatrix δ).mulVecLin .id)).2 (fun b m => (realMatrix_mulVec_cast δ b).trans (congrArg countable_algebraicClosure_rat (h b m)))
    (scaleFactor5.SpecialPointStructure.nsmul_eq_zero_of_mem_kernel.2 x k)
theorem complex_map_eq_real_map_ofReal (δ : SquareMatrix D.n ℚ) : SubdataAndModularForms.hMem8 δ = (realMatrix δ).map Complex.ofReal := by
  exact Matrix.ext fun _ _ => (Complex.ofReal_ratCast _).symm
theorem exists_integral_conjugate (cn : EntrywiseAnalyticAt.ProjectiveThetaImageInvariance) (lv : F.CanonicalHeights2) (h : D.EquivariantBasisChanges D δ) (d : Lower2 N δ) (g : γ ∈ D.level2 (3 * N ^ 2)) :
    ∃ γ' ∈ D.level2 3, Transfer4.queryKey γ'.1 * δ = δ * Transfer4.queryKey γ.1 := by
  obtain ⟨-, d0, A, B, a, b⟩ := d
  have u := mul_nonsing_inv δ d0.isUnit
  have u' := nonsing_inv_mul δ d0.isUnit
  have k : ∀ β ∈ D.level2 (3 * N ^ 2), ∃ T : SquareMatrix D.n ℤ, sameValueAt 3 T 1 ∧ (Int.castRingHom ℚ).mapMatrix T = δ * hgZero2 ℚ β * δ⁻¹ := fun β m => by
    choose S s using (((lv D _).1 β).1 m).2
    have e : hgZero2 ℚ β = 1 + (3 * N ^ 2 : ℚ) • (Int.castRingHom ℚ).mapMatrix (of S) := Matrix.ext fun i j => by
      simpa [sub_eq_iff_eq_add', one_apply] using congrArg (Int.cast : ℤ → ℚ) (s i j)
    refine ⟨1 + 3 • (A * of S * B), fun i j => ⟨(A * of S * B) i j, by
      rw [add_sub_cancel_left, Matrix.smul_apply, nsmul_eq_mul]⟩, ?_⟩
    rw [map_add, map_one, map_nsmul, map_mul, map_mul, show (Int.castRingHom ℚ).mapMatrix A = _ from a,
      show (Int.castRingHom ℚ).mapMatrix B = _ from b, e, mul_add, add_mul, mul_one, u]
    simp only [smul_mul_assoc, mul_smul_comm]
    module
  obtain ⟨T, c, e⟩ := k γ g
  obtain ⟨T', -, e'⟩ := k _ (inv_mem g)
  have i : T * T' = 1 := map_injective (Int.castRingHom ℚ).injective_int (show (Int.castRingHom ℚ).mapMatrix _ =
    (Int.castRingHom ℚ).mapMatrix _ by
      rw [map_mul, map_one, e, e']
      linear_combination (norm := noncomm_ring) δ * hgZero2 ℚ γ * u' * hgZero2 ℚ γ⁻¹ * δ⁻¹ + δ * (cast_integral_matrix_inv_products (R := ℚ) γ).1 * δ⁻¹ + u)
  refine ⟨⟨T, T', i, mul_eq_one_comm.1 i⟩, ((lv D 3).1 _).2 ⟨scaleFactor5.K.isAut_of cn ?_, c⟩, (congrArg (· * δ) e).trans (by
    rw [mul_assoc, u', mul_one]; rfl)⟩
  have r := basisChange_iff_entrywise.1 h
  rw [show hgZero2 ℝ _ = realMatrix ((Int.castRingHom ℚ).mapMatrix T) from Matrix.ext fun _ _ => (Rat.cast_intCast _).symm, e, ratMatrixToReal_mul, ratMatrixToReal_mul,
    ← inv_eq_right_inv (scaleFactor5.K.realMatrix_mul_realMatrix_inv h)]
  exact EntrywiseAnalyticAt.G.hasFamilySizeWithAdvice.mul (EntrywiseAnalyticAt.G.hasFamilySizeWithAdvice.mul r (basisChange_iff_entrywise.1 ((lv D 1).2 γ (FunctionalTranscendence.HasBoundedAnnihilatingPolynomial.isAut_of_mem_congruence g)))) ((cn D).2.1 _ r).1
theorem projector_det_of_translate (cn : EntrywiseAnalyticAt.ProjectiveThetaImageInvariance) (haStep : EntrywiseAnalyticAt.automorphicFormsClosure) (lv : F.CanonicalHeights2) (map_arithmeticAction2 : F.LieDomainTransportByIsomorphism) (g : γ ∈ D.level2 3) (o : D.TorsionMatrixCompatibility V y)
    (h : leftKer D (D.level2 M) (V.map (castMap2 γ).mulVecLin) (act2 γ y) d) : leftKer D (D.level2 M) V y d := by
  obtain ⟨-, a, b⟩ := PrimeFiltrationFamily.translateWitt lv map_arithmeticAction2 (FunctionalTranscendence.HasBoundedAnnihilatingPolynomial.isAut_of_mem_congruence g) o
  have g' := FunctionalTranscendence.HasBoundedAnnihilatingPolynomial.isAut_of_mem_congruence (inv_mem g)
  rw [leftKer, b, ← a] at h
  refine fun k f m => (h k _ fun i => ((haStep D).2.2 _ k _ g').2.1 M (m i)).imp fun s e => ⟨e.1, fun z q => ?_⟩
  have := e.2 _ ⟨z, q, rfl⟩
  simp only [EntrywiseAnalyticAt.certificateBoxes, ← PrimeFiltrationFamily.arithmeticAction_mul_apply, inv_mul_cancel, PrimeFiltrationFamily.arithmeticAction_one_apply, ← mul_div_assoc, ← Finset.sum_div] at this
  exact (div_eq_zero_iff.1 this).resolve_right (pow_ne_zero _ (EntrywiseAnalyticAt.P.finite_coord_valuations_below_one cn g' (PrimeFiltrationFamily.arithmetic_action_mem_domain (FunctionalTranscendence.HasBoundedAnnihilatingPolynomial.isAut_of_mem_congruence g) q.1)).1)
theorem lo {M' : ℕ} (a : M ∣ M') : D.level2 M' ≤ D.level2 M := by
  exact Subgroup.closure_mono fun _ h => ⟨h.1, sameValueAt_of_dvd a h.2⟩
theorem mono17 {M' d' : ℕ} (h : leftKer D (D.level2 M') V y d) (a : M ∣ M') (b : d ≤ d') : leftKer D (D.level2 M) V y d' := by
  exact fun k => OrbitClosuresAndStabilizers.dimBound_mono (h k) (fun f m => ⟨m.1, fun γ c => m.2 γ (lo a c)⟩) le_rfl (Nat.mul_le_mul_right _ b)
theorem copyIndex {S : Scheme2} (exceptionRateNNReal : SubdataAndModularForms.ModelProjectiveEmbeddingBounds S) (c : SubdataAndModularForms.hasBoundedRepresentationData D) : ∃ w r z Δ, CoordinateRankEmbedding D 3 w (r := r) z Δ := by
  obtain ⟨_, _, _, h⟩ := exceptionRateNNReal D c D.n
  obtain ⟨_, _, _, _, _, _, _, _, c⟩ := c
  obtain ⟨w, e, -⟩ := (h D 1 ((killingMatrix2 D.L ℤ).det.natAbs + 3) 3 c.cut.chartData2.1 le_rfl ⟨⟨1, one_pos, by omega, fun i j => by
    rw [one_apply]; split_ifs <;> rfl⟩, by simp, by simp, fun y m => Set.mem_of_eq_of_mem ((congrArg (· *ᵥ y) realMatrix_one).trans
      (one_mulVec y)) m, by simp, fun v _ => Submodule.subset_span ⟨1, v, by simp, by simp⟩⟩ three_pos dvd_rfl le_add_self).1
  exact ⟨w, _, _, _, e⟩
theorem gen (overflow_le_bucket_capacity : F.SpecialLieStructure) (o : D.TorsionMatrixCompatibility U y) (m : E.IsConjugateAtLevel D U) : ∃ P : MvPolynomial (Fin D.n) ℚ, P.totalDegree ≤ D.n ∧
    (∃ a ∈ U, MvPolynomial.eval a P ≠ 0) ∧ ∀ t ∈ U, MvPolynomial.eval t P ≠ 0 → ∀ b, ad D.L ℚ t *ᵥ b = 0 → b ∈ U ⊔ D.lieCenter U := by
  have hCapacity3 := (overflow_le_bucket_capacity D U y o).2.2.2.1
  have st : ∀ a ∈ U, ∀ b ∈ U ⊔ D.lieCenter U, ad D.L ℚ a *ᵥ b ∈ U := fun a h => (sup_le (c := U.comap (ad D.L ℚ a).mulVecLin) (o.2.1 a h)
    fun b k => show ad D.L ℚ a *ᵥ b ∈ U from (mem_centralizer_iff2.1 k a h).symm ▸ U.zero_mem :)
  obtain ⟨N, hNProperty⟩ := (overflow_le_bucket_capacity D (U ⊔ D.lieCenter U) y ⟨o.1, fun a h b k => by
    obtain ⟨a, p, a', q, rfl⟩ := Submodule.mem_sup.1 h
    obtain ⟨b, p', b', q', rfl⟩ := Submodule.mem_sup.1 k
    rw [ad_add, add_mulVec, mulVec_add (ad D.L ℚ a'), ad_mul_vec_antisymm a' b, mem_centralizer_iff2.1 q b p', neg_zero, zero_add]
    exact Submodule.add_mem_sup (st a p _ k) (hCapacity3.2.1 _ q _ q'), fun a h => by
    obtain ⟨a, p, a', q, rfl⟩ := Submodule.mem_sup.1 h
    rw [ratCast_add, mulVec_add, realSpan_sup]
    exact Submodule.add_mem_sup (o.2.2 a p) (hCapacity3.2.2 a' q)⟩).1
  obtain ⟨v, hVProperty⟩ := exists_cell_projection hNProperty
  have z := fun b p q => inf_killing_orthogonal_eq_bot hVProperty (x := b) ⟨p, q⟩
  obtain ⟨hProjection, pj⟩ := cell_projection_iff.1 hVProperty
  replace st := fun a h b k => Submodule.mem_sup_left (T := D.lieCenter U) (st a h b k)
  rw [E.IsConjugateAtLevel] at m
  generalize U ⊔ D.lieCenter U = W at *
  generalize LinearGroup.queryKey v = π at pj
  have sp : ∀ a ∈ U, ∀ b ∈ traceOrthogonal D W, ad D.L ℚ a *ᵥ b ∈ traceOrthogonal D W := fun a h b k => mem_killing_orthogonal_iff.2 fun w q =>
    (killing_ad_mulVec_left a b w).trans (neg_eq_zero.2 (mem_killing_orthogonal_iff.1 k _ (st a h w q)))
  have e : ∀ b, ((N : ℚ) • (1 : SquareMatrix D.n ℚ) - π) *ᵥ b = (N : ℚ) • b - π *ᵥ b := fun b => by rw [sub_mulVec, smul_mulVec, one_mulVec]
  simp only [e] at pj
  obtain ⟨G, g1, g2⟩ : ∃ G : SquareMatrix D.n (MvPolynomial (Fin D.n) ℚ), (∀ i j, (G i j).totalDegree ≤ 1) ∧ ∀ a b,
      G.map (MvPolynomial.eval a) *ᵥ b = ad D.L ℚ a *ᵥ ((N : ℚ) • b - π *ᵥ b) + π *ᵥ b := by
    refine ⟨of fun i j => ∑ l, ((D.L.c l).map Int.cast * ((N : ℚ) • 1 - π) : SquareMatrix D.n ℚ) i j • .X l + .C (π i j), fun i j =>
      (MvPolynomial.totalDegree_add _ _).trans (max_le (MvPolynomial.totalDegree_finsetSum_le fun l _ =>
        (MvPolynomial.totalDegree_smul_le _ _).trans (MvPolynomial.totalDegree_X l).le) (by simp)), fun a b => ?_⟩
    rw [← e, mulVec_mulVec, ← add_mulVec, ad, Finset.sum_mul]
    exact congrArg (· *ᵥ b) (Matrix.ext fun i j => by simp [Matrix.sum_apply, mul_comm])
  have k : ∀ a, MvPolynomial.eval a G.det ≠ 0 ↔ ∀ b, ad D.L ℚ a *ᵥ ((N : ℚ) • b - π *ᵥ b) + π *ᵥ b = 0 → b = 0 := fun a => by
    rw [RingHom.map_det, Ne, ← exists_mulVec_eq_zero_iff]
    simp only [RingHom.mapMatrix_apply, g2, not_exists, not_and', not_not]
  refine ⟨G.det, ?_, m.imp fun a h => ⟨h.1, (k a).2 fun b q => ?_⟩, fun t h n b q => ?_⟩
  · rw [det_apply]
    exact MvPolynomial.totalDegree_finsetSum_le fun s _ => (MvPolynomial.totalDegree_smul_le _ _).trans
      ((MvPolynomial.totalDegree_finsetProd _ _).trans ((Finset.sum_le_sum fun i _ => g1 _ i).trans (by simp)))
  · have r : π *ᵥ b = 0 := z _ (pj b).1 (eq_neg_of_add_eq_zero_right q ▸ neg_mem (sp a h.1 _ (pj b).2))
    have s := (pj b).2
    rw [r, sub_zero] at q s
    exact (smul_eq_zero.1 (z _ (h.2 _ ((add_zero _).symm.trans q)) s)).resolve_left (Nat.cast_ne_zero.2 hProjection.ne')
  · have s := (pj b).2
    have r : ad D.L ℚ t *ᵥ _ = 0 := z _ (by
      rw [mulVec_sub, mulVec_smul, q, smul_zero, zero_sub]; exact neg_mem (st t h _ (pj b).1)) (sp t h _ s)
    have r' : π *ᵥ _ = 0 := z _ (pj _).1 (sub_sub_cancel ((N : ℚ) • _) (π *ᵥ _) ▸ sub_mem (Submodule.smul_mem _ _ s) (pj _).2)
    exact (natCast_smul_mem_iff hProjection).1 (sub_eq_zero.1 ((k t).1 n _ (by rw [r', sub_zero, mulVec_smul, r, smul_zero, add_zero])) ▸ (pj b).1)
theorem leftLeaf (overflow_le_bucket_capacity : F.SpecialLieStructure) (energyBounds : F.SubvarietyBasicProperties) (o : D.TorsionMatrixCompatibility U x) {a : Vec2 D.n ℤ} (p : LinearGroup.RationalSlTwoFrame D U a x) (hTorsionV : D.TorsionMatrixCompatibility V x)
    (z : ∀ b, b ∈ V ↔ ad D.L ℚ (matrixCentralizer a) *ᵥ b = 0) (h : V ≤ U ⊔ D.lieCenter U) : D.subspaceSlice (D.lieCenter U) x = D.subspaceSlice V x ∧ D.hFinMod (D.lieCenter U) x = D.hFinMod V x := by
  have hCapacity3 := (overflow_le_bucket_capacity D U x o).2.2.2.1
  have le : D.lieCenter U ≤ V := fun b m => (z b).2 (mem_centralizer_iff2.1 m _ p.1)
  obtain ⟨s, t⟩ := (energyBounds D _ x hCapacity3).2.1 V hTorsionV fun w m => ⟨m.1, realSpan_le_realSpan_iff.2 le m.2⟩
  have k : D.hFinMod V x ≤ D.hFinMod (D.lieCenter U) x := Nat.div_le_div_right (Submodule.finrank_mono fun w m => ⟨by
    refine neg_mem_iff.1 (ad_sq_on_pp_eq_neg o.1 m.2 ▸ ad_mulVec_mem_of_generators hCapacity3.2.2 _ (ad_mulVec_mem_of_generators (fun b q => ?_) w m.1))
    obtain ⟨u, hUMemLeft, v, hVMemRight, rfl⟩ := Submodule.mem_sup.1 (h q)
    rw [ratCast_add, mulVec_add, p.2 u hUMemLeft (by
      rw [ad_mul_vec_antisymm, neg_eq_zero, ← z]; exact (add_mem_cancel_right (le hVMemRight)).1 q), zero_add]
    exact hCapacity3.2.2 v hVMemRight, m.2⟩)
  exact ⟨t k, le_antisymm s k⟩

theorem stabilizer_assembly (cn : EntrywiseAnalyticAt.ProjectiveThetaImageInvariance) (haStep : EntrywiseAnalyticAt.automorphicFormsClosure) (lv : F.CanonicalHeights2) (overflow_le_bucket_capacity : F.SpecialLieStructure) (energyBounds : F.SubvarietyBasicProperties) (map_arithmeticAction2 : F.LieDomainTransportByIsomorphism) (re : AdaptedPolynomialBasis) (smul_of_isIntegral : QuadraticProjectionBound) (S : Scheme2) :
    CoordinateStabilizerFromInputs S := by
  intro exceptionRateNNReal dominanceTransferBound el fx hGenInput D cr
  obtain ⟨w, r, z, Δ, E⟩ := copyIndex exceptionRateNNReal cr
  obtain ⟨c, PP, c0, re⟩ := re D
  choose C smul_of_isIntegral using fun P => exists_cell_projection_bound (D := D) smul_of_isIntegral P c0
  obtain ⟨c1, dominanceTransferBound⟩ := dominanceTransferBound D
  obtain ⟨c2, el⟩ := el D
  obtain ⟨fxWitness, fx⟩ := fx D.n 1
  obtain ⟨s, hs⟩ := Finite.exists_le fun p : Fin D.n × Fin D.n => (killingMatrix2 D.L ℤ p.1 p.2).natAbs
  obtain ⟨Y, hY, hYProperty⟩ : ∃ Y : ℕ → ℕ, (∀ T, Y T = (PP.sup C * T ^ 2 + D.n + 2) ^ c1) ∧ PolynomiallyBounded Y := ⟨_, fun _ => rfl, by
    repeat' first | exact .id2 | exact .constantLift _ | apply PolynomiallyBounded.add | apply PolynomiallyBounded.mul | apply PolynomiallyBounded.pow⟩
  obtain ⟨e, he⟩ := PolynomiallyBounded.le (f := fun T => (Δ + D.n) ^ (4 * D.n) * (Δ + T * (3 * ((D.n * (Y T * (D.n * (s * Y T))) + 2) ^ c2) ^ 2) + 2) ^ fxWitness)
    (by repeat' first | exact hYProperty | exact .id2 | exact .constantLift _ | apply PolynomiallyBounded.add | apply PolynomiallyBounded.mul | apply PolynomiallyBounded.pow)
  refine ⟨e, fun y U B M o de hGenCondition M0 hMCondition => ?_⟩
  obtain ⟨γ, hγ, P, hP, hr⟩ := re y o.1
  have g := FunctionalTranscendence.HasBoundedAnnihilatingPolynomial.isAut_of_mem_congruence hγ
  refine projector_det_of_translate cn haStep lv map_arithmeticAction2 hγ (overflow_le_bucket_capacity D U y o).2.2.2.1 ?_
  replace o := (PrimeFiltrationFamily.translateWitt lv map_arithmeticAction2 g o).1
  replace de := PrimeFiltrationFamily.projection_level_map_aut g de
  replace hGenCondition : PureShimura2.E.IsConjugateAtLevel D (U.map (castMap2 γ).mulVecLin) := hGenCondition.elim fun a h => ⟨_, ⟨a, h.1, rfl⟩, fun b k => by
    have e : hgZero2 ℚ γ *ᵥ hgZero2 ℚ γ⁻¹ *ᵥ b = b := by rw [mulVec_mulVec, (cast_integral_matrix_inv_products γ).1, one_mulVec]
    rw [← lie_center_map_aut g, ← Submodule.map_sup]
    refine ⟨_, h.2 _ ?_, e⟩
    rw [← one_mulVec (ad D.L ℚ a *ᵥ _), ← (cast_integral_matrix_inv_products γ).2, ← mulVec_mulVec, harm.monoElt (cast_matrix_intertwines_ad g), e]
    exact (congrArg _ k).trans (mulVec_zero _)⟩
  rw [lie_center_map_aut g]
  generalize U.map (castMap2 γ).mulVecLin = U at o de hGenCondition
  generalize act2 γ y = y at o hr
  obtain ⟨G, g1, g2, hGProperty⟩ := gen overflow_le_bucket_capacity o hGenCondition
  obtain ⟨t, x, m, p, n, b⟩ := dominanceTransferBound U y _ _ G o (HeightBoundedSubspaces.mono (smul_of_isIntegral P U y B hr o de).1 (Nat.mul_le_mul (Finset.le_sup hP)
    (Nat.pow_le_pow_left (Nat.le_add_right B M) 2))) g1 g2
  replace b : ∀ i, |t i| ≤ Y (B + M) := fun i => by rw [hY]; exact_mod_cast b i
  obtain ⟨δ, N, n1, hNCondition, hDeltaCondition, -, hDeltaRelation⟩ := (el x m.1 t _ (ad_mulVec_centralizer_eq_zero p)).2 (rowSchedule b fun i => rowSchedule (fun j =>
    (Int.natCast_natAbs _).symm.trans_le (Int.ofNat_le.2 (hs (i, j)))) b)
  obtain ⟨d, d1, d2⟩ := fx D w r z Δ N (M * (3 * N ^ 2)) 1 (fun _ => x) (fun _ _ => δ) le_rfl E (by have := hDeltaCondition.1; positivity)
    (dvd_mul_left _ _) (fun _ => ⟨m.1, fun _ => ⟨hNCondition, hDeltaCondition, reindex_fixed_of_kernel_fixed (fun b => (hDeltaRelation b).2) (ad_mulVec_centralizer_eq_zero p)⟩⟩) (Function.injective_of_subsingleton _)
  have z : ∀ b, b ∈ fixedSubspace (fun _ : Fin 1 => δ) ↔ _ := fun b => Iff.trans (by simp [fixedSubspace, sub_mulVec, sub_eq_zero]) (hDeltaRelation b)
  obtain ⟨l1, hLProperty⟩ := leftLeaf overflow_le_bucket_capacity energyBounds ((energyBounds D U y o).1 x m).1 p (compatible_of_admissible (d2 0).1) z fun b q => hGProperty _ p.1 n b ((z b).1 q)
  have k := (d2 0).2
  rw [leftKer, ← l1, ← hLProperty] at k
  rw [Fin.sum_univ_one] at d1
  refine mono17 (hGenInput D w r _ Δ M _ y x _ E M0 hMCondition (overflow_le_bucket_capacity D U y o).2.2.2.1 ⟨m.1, realSpan_le_realSpan_iff.2 (centralizer_symm le_rfl) m.2⟩
    (mono17 k (dvd_mul_right _ _) d1)) dvd_rfl (le_trans ?_ (by
      exact_mod_cast he (B + M) (B + M : ℕ) (Nat.cast_nonneg _) (le_add_of_nonneg_right zero_le_one)))
  have := Nat.le_add_left M B
  gcongr

end PureShimura2.GeometricPointStabilizers.SpecialPointTorsion
