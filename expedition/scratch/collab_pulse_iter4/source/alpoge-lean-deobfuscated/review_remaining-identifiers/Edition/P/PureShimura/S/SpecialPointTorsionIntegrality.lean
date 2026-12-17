/- Reading edition
Studies a scaled profile matrix built from an eigen-decomposition of the complex adjoint.
Proves its eigenvalues, commutation and automorphism properties. Coordinates of special
points are shown to be algebraic integers.
-/

import P.PureShimura.S.SmallPrimeLevelGaloisStructures
import P.PureShimura.E.EigenvectorsAndFixingAutomorphisms
import P.PureShimura.K.KillingProjectionsAndAnalyticLines

set_option autoImplicit false
noncomputable section
namespace PureShimura2.H.SpecialPointTorsion
open Matrix Complex PureShimura2.L PureShimura2.LinearGroup.SpecialPointFixing
variable {D : Datum2} {y : Vec2 D.n ℝ}

theorem ad_map_ringHom {n : ℕ} {L : LieLattice2 n} {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (x : Vec2 n R) :
    φ.mapMatrix (ad L R x) = ad L S (φ ∘ x) := Matrix.ext fun i j => by
  simp only [RingHom.mapMatrix_apply, ad, Matrix.sum_apply, Matrix.smul_apply, map_apply, smul_eq_mul, map_sum, map_mul,
    map_intCast, Function.comp_apply]
theorem equivariantBasisChange_of_fixed (h : y ∈ D.X) {g : SquareMatrix D.n ℚ} (hm : harm D.L (g.map (Rat.cast : ℚ → ℂ)))
    (u : IsUnit (g.map (Rat.cast : ℚ → ℂ))) (fx : realMatrix g *ᵥ y = y) : D.EquivariantBasisChanges D g := by
  replace u : IsUnit g := (isUnit_iff_isUnit_det _).2 (Ne.isUnit fun z => ((isUnit_iff_isUnit_det _).1 u).ne_zero
    (((Rat.castHom ℂ).map_det _).symm.trans (by rw [z, map_zero])))
  obtain ⟨g', hg⟩ := u.exists_right_inv
  exact ⟨(rank_of_isUnit _ u).trans (Fintype.card_fin _), rfl, isHom_intMatrixToReal (Rat.castHom ℂ) hm, fun x m =>
    (connectedComponentIn_eq h).ge ((isPreconnected_connectedComponentIn.image (realMatrix g *ᵥ ·)
      (continuous_const.matrix_mulVec continuous_id).continuousOn).subset_connectedComponentIn (F := periodPoints2 D.L) ⟨y, h, fx⟩
      (Set.image_subset_iff.2 fun z b => harm.periodPoints2 (g := realMatrix g) (isHom_intMatrixToReal ofRealHom ((congrArg (harm D.L) (Matrix.ext fun i j =>
        ofReal_ratCast (g i j))).mpr hm)) (g' := realMatrix g') (by rw [← ratMatrixToReal_mul, hg, realMatrix_one])
        (connectedComponentIn_subset _ _ b)) ⟨x, m, rfl⟩)⟩
def selectCoordinateBlock (a s : ℂ) : ℂ := a * ((s * s - s) / 2) + a⁻¹ * ((s + s * s) / 2) + (1 - s * s)
theorem scaledProfile_eigenvector (a : ℂ) {s : ℂ} {v : Vec2 D.n ℂ} (e : iSmulAd D.L (permutationTags y) *ᵥ v = s • v) : segmentProfile D y a *ᵥ v = selectCoordinateBlock a s • v := by
  simp only [segmentProfile, upperProj_eq, pm_eq_lowerProj, negProj, posProj, add_mulVec, sub_mulVec, smul_mulVec, one_mulVec, ← mulVec_mulVec, e,
    mulVec_smul, selectCoordinateBlock]
  module
theorem commute_scaledProfile (a : ℂ) {M : SquareMatrix D.n ℂ} (c : Commute M (D.complexAdjoint y)) : Commute M (segmentProfile D y a) := by
  have c1 : Commute _ (D.pm y) := ((c.smul_right I).sub_right (c.pow_right 2)).smul_right _
  have c2 : Commute _ (D.bracket2 y) := (((c.smul_right I).add_right (c.pow_right 2)).smul_right _).neg_right
  exact ((c2.smul_right a).add_right (c1.smul_right _)).add_right (((Commute.one_right M).sub_right c2).sub_right c1)
theorem matrix_eq_of_tripotent_eigen_agree {n : ℕ} {H M M' : SquareMatrix n ℂ} (h : H * H * H = H)
    (e : ∀ s : ℂ, s = 0 ∨ s = 1 ∨ s = -1 → ∀ v, H *ᵥ v = s • v → M *ᵥ v = M' *ᵥ v) : M = M' := ext_iff_mulVec.2 fun v => by
  have h' : H *ᵥ H *ᵥ H *ᵥ v = H *ᵥ v := by rw [mulVec_mulVec, mulVec_mulVec, h]
  have e0 := e 0 (.inl rfl) (v - H *ᵥ H *ᵥ v) (by rw [mulVec_sub, h', sub_self, zero_smul])
  have e1 := e 1 (.inr (.inl rfl)) (H *ᵥ H *ᵥ v + H *ᵥ v) (by rw [mulVec_add, h', one_smul, add_comm])
  have e2 := e (-1) (.inr (.inr rfl)) (H *ᵥ H *ᵥ v - H *ᵥ v) (by rw [mulVec_sub, h', neg_one_smul, neg_sub])
  simp only [mulVec_add, mulVec_sub] at e0 e1 e2
  linear_combination (norm := module) e0 + (2⁻¹ : ℂ) • e1 + (2⁻¹ : ℂ) • e2
theorem scaledProfile_isAut_inverse (h : y ∈ D.X) {a : ℂ} (a0 : a ≠ 0) : harm D.L (segmentProfile D y a) ∧ segmentProfile D y a * segmentProfile D y a⁻¹ = 1 := by
  have c : IsNilpotentCube D.L (permutationTags y) := tripotent_of_mem_period (connectedComponentIn_subset _ _ h)
  refine ⟨fun z => matrix_eq_of_tripotent_eigen_agree c fun s m x e => ?_, matrix_eq_of_tripotent_eigen_agree c fun s m x e => ?_⟩
  · rw [← mulVec_mulVec, ← mulVec_mulVec, ad_mul_vec_antisymm z, ad_mul_vec_antisymm (_ *ᵥ z), mulVec_neg, mulVec_mulVec, mulVec_mulVec z]
    refine congrArg (fun M => -(M *ᵥ z)) (matrix_eq_of_tripotent_eigen_agree c fun t m' w e' => ?_)
    have k : iSmulAd D.L (permutationTags y) *ᵥ ad D.L ℂ x *ᵥ w = (s + t) • ad D.L ℂ x *ᵥ w := by
      rw [mulVec_mulVec, ← eq_sub_iff_add_eq.1 (ad_iad_mulVec_commutator (permutationTags y) x), add_mulVec, ← mulVec_mulVec, e, e', ad_smul, smul_mulVec,
        mulVec_smul, add_smul]
    rw [← mulVec_mulVec, ← mulVec_mulVec, scaledProfile_eigenvector a e, scaledProfile_eigenvector a e', scaledProfile_eigenvector a k, ad_smul, smul_mulVec, mulVec_smul, smul_smul]
    obtain z0 | z0 := eq_or_ne (ad D.L ℂ x *ᵥ w) 0
    · rw [z0, smul_zero, smul_zero]
    have := congrArg (· *ᵥ ad D.L ℂ x *ᵥ w) c
    simp only [← mulVec_mulVec, k, mulVec_smul, smul_smul] at this
    replace this := smul_left_injective ℂ z0 this
    congr 1
    rcases m with rfl | rfl | rfl <;> rcases m' with rfl | rfl | rfl <;>
      first | (norm_num [selectCoordinateBlock, a0]; done) | (norm_num at this)
  · rw [← mulVec_mulVec, scaledProfile_eigenvector _ e, mulVec_smul, scaledProfile_eigenvector _ e, smul_smul, one_mulVec]
    rcases m with rfl | rfl | rfl <;> norm_num [selectCoordinateBlock, a0]
theorem complexAdjoint_kills_conjugates (c : D.IsSpecialPoint y) (σ : ℂ ≃+* ℂ) : D.complexAdjoint y *ᵥ (σ ∘ permutationTags y) = 0 := by
  have M := (admissible_minimal_subspace c.1).2.2
  refine (Submodule.span_le (p := LinearMap.ker (D.complexAdjoint y).mulVecLin)).2 ?_ (mem_rationalSpan_iff_forall_functional.2 fun φ => mem_real_span_iff_rho_add_central.1 M
    (φ ∘ₗ (σ.toRingHom.comp ofRealHom).toRatAlgHom.toLinearMap) : σ ∘ permutationTags y ∈ degreeBlock (D.partner y))
  rintro _ ⟨t, k, rfl⟩
  show D.complexAdjoint y *ᵥ permutationTags (countable_algebraicClosure_rat t) = 0
  rw [Datum2.complexAdjoint, ad_complexify, ← complexify_mulVec2, ad_eq_zero_of_shift_bot c.2 y M _ (cast_mem_realSpan k)]
  exact funext fun _ => rfl
theorem special_point_coords_integral (c : D.IsSpecialPoint y) (i : Fin D.n) : IsIntegral ℚ (permutationTags y i) := by
  have M := admissible_minimal_subspace c.1
  have p : y ∈ periodPoints2 D.L := connectedComponentIn_subset _ _ c.1
  obtain ⟨b, hScaledLe, hTagCapacity⟩ := exists_killing_orthogonal_projection (D.partner y) (fun w a k => funext fun j => Rat.cast_eq_zero.1
    (congrFun (killing_nondegenerate_on_real_span (compatible_of_admissible M) _ (cast_mem_realSpan a) (killing_orthogonal_extends_to_real_span k)) j)) ((killingMatrix2 D.L ℚ)⁻¹ *ᵥ Pi.single i 1)
  have e := killing_orthogonal_extends_to_real_span hTagCapacity y M.2.2
  rw [killing_symm, show countable_algebraicClosure_rat (_ - b) = countable_algebraicClosure_rat _ - countable_algebraicClosure_rat b from funext fun _ => Rat.cast_sub _ _, mulVec_sub, dotProduct_sub,
    sub_eq_zero, killing_eq_trace_ad_mul y (countable_algebraicClosure_rat b), show killingMatrix2 D.L ℝ = realMatrix (killingMatrix2 D.L ℚ) from Matrix.ext fun i j => by simp [killingMatrix2, realMatrix], realMatrix_mulVec_cast,
    mulVec_mulVec, mul_nonsing_inv _ (killing_det_ne_zero p).isUnit, one_mulVec, show countable_algebraicClosure_rat (Pi.single i 1) = Pi.single i 1 from
      funext fun j => by simp [countable_algebraicClosure_rat, Pi.single_apply, apply_ite (Rat.cast : ℚ → ℝ)], dotProduct_single_one] at e
  have hApplied := ad_bracket_eq_commutator (L := D.L) y (countable_algebraicClosure_rat b)
  rw [ad_eq_zero_of_shift_bot c.2 y M.2.2 _ (cast_mem_realSpan hScaledLe), ad_zero, ad_rat_cast_real] at hApplied
  rw [ad_rat_cast_real] at e
  generalize ad D.L ℚ b = A at e hApplied
  have r : (ad D.L ℝ y * realMatrix A) * (ad D.L ℝ y * realMatrix A) * (ad D.L ℝ y * realMatrix A) = realMatrix (-(A * A)) * (ad D.L ℝ y * realMatrix A) := by
    have k : Commute (ad D.L ℝ y) (realMatrix A) := sub_eq_zero.1 hApplied.symm
    rw [← pow_three', k.mul_pow, p.1, show realMatrix (-(A * A)) = -(realMatrix A * realMatrix A) from
      (map_neg (Rat.castHom ℝ).mapMatrix _).trans (congrArg _ (ratMatrixToReal_mul _ _)), neg_mul, neg_mul, ← mul_assoc,
      ← (k.mul_right k).eq]
    noncomm_ring
  generalize ad D.L ℝ y * realMatrix A = T at e r
  rw [show permutationTags y i = (T.map ofRealHom).trace from (congrArg ofReal e).trans (AddMonoidHom.map_trace ofRealHom T),
    trace_eq_sum_roots_charpoly]
  refine IsIntegral.multiset_sum fun μ m => ?_
  obtain ⟨v, v0, hEigen⟩ := exists_mulVec_eq_zero_iff.2 ((eval_charpoly _ μ).symm.trans (Polynomial.isRoot_of_mem_roots m))
  replace hEigen : T.map ofRealHom *ᵥ v = μ • v := by
    rw [sub_mulVec, sub_eq_zero, scalar_apply, diagonal_const_mulVec] at hEigen
    exact hEigen.symm
  obtain rfl | hMuNe8 := eq_or_ne μ 0
  · exact isIntegral_zero
  have k := congrArg (fun M : SquareMatrix D.n ℝ => M.map ofRealHom *ᵥ v) r
  simp only [Matrix.map_mul, ← mulVec_mulVec, hEigen, mulVec_smul] at k
  replace k : (-(A * A)).map (Rat.cast : ℚ → ℂ) *ᵥ v = (μ ^ 2) • v := by
    rw [pow_two, mul_smul, smul_right_injective _ hMuNe8 k]
    exact congrArg (· *ᵥ v) (Matrix.ext fun i j => (ofReal_ratCast _).symm)
  refine IsIntegral.of_pow two_pos ⟨_, (-(A * A)).charpoly_monic, (smul_eq_zero.1 ((ev k _).symm.trans ?_)).resolve_right v0⟩
  rw [aeval_self_charpoly, Matrix.map_zero _ Rat.cast_zero, zero_mulVec]

theorem tor (idealUnit : Siegel2.F.domainAutomorphismProperties) : ConditionalRationalTorsionBound := by
  intro D y c
  classical
  obtain ⟨K, _, _, hIMem, hCoordsMem⟩ : ∃ K : ComplexSubfield, FiniteDimensional ℚ K ∧ IsGalois ℚ K ∧ I ∈ K ∧ ∀ i, permutationTags y i ∈ K := by
    have it : ∀ o : Option (Fin D.n), IsIntegral ℚ (o.elim I (permutationTags y)) := fun o => by
      cases o
      · exact IsIntegral.of_pow two_pos ((congrArg _ I_sq).mpr isIntegral_one.neg)
      · exact special_point_coords_integral c _
    obtain ⟨f, hf⟩ : ∃ f : Polynomial ℚ, ∀ o : Option (Fin D.n), o.elim I (permutationTags y) ∈ f.rootSet ℂ :=
      ⟨∏ o : Option (Fin D.n), minpoly ℚ (o.elim I (permutationTags y)), fun o => (Polynomial.mem_rootSet_of_ne
        (Finset.prod_ne_zero_iff.2 fun o _ => minpoly.ne_zero (it o))).2 (by
          rw [map_prod]; exact Finset.prod_eq_zero (Finset.mem_univ o) (minpoly.aeval _ _))⟩
    have := IntermediateField.adjoin_rootSet_isSplittingField (L := ℂ) (p := f) (IsAlgClosed.splits _)
    have := Polynomial.IsSplittingField.finiteDimensional (IntermediateField.adjoin ℚ (f.rootSet ℂ)) f
    have := Normal.of_isSplittingField (E := IntermediateField.adjoin ℚ (f.rootSet ℂ)) f
    exact ⟨IntermediateField.adjoin ℚ (f.rootSet ℂ), inferInstance, {}, IntermediateField.subset_adjoin _ _ (hf none),
      fun i => IntermediateField.subset_adjoin _ _ (hf (some i))⟩
  let ι : SquareMatrix D.n K →+* SquareMatrix D.n ℂ := (algebraMap K ℂ).mapMatrix
  have inj : Function.Injective ι := map_injective (algebraMap K ℂ).injective
  have hRangeSmul : ∀ a ∈ K, ∀ M ∈ ι.range, a • M ∈ ι.range := fun a h _ ⟨M, e⟩ => e ▸ ⟨(⟨a, h⟩ : K) • M, rfl⟩
  have hAdMemRange : D.complexAdjoint y ∈ ι.range := ⟨ad D.L K fun i => ⟨_, hCoordsMem i⟩, ad_map_ringHom _ _⟩
  have hInvTwoMem : (2 : ℂ)⁻¹ ∈ K := inv_mem (ofNat_mem K 2)
  have r1 : D.bracket2 y ∈ ι.range := neg_mem (hRangeSmul _ hInvTwoMem _ (add_mem (hRangeSmul _ hIMem _ hAdMemRange) (pow_mem hAdMemRange 2)))
  have r2 : D.pm y ∈ ι.range := hRangeSmul _ hInvTwoMem _ (sub_mem (hRangeSmul _ hIMem _ hAdMemRange) (pow_mem hAdMemRange 2))
  have en : ∀ M ∈ ι.range, ∀ i j, M i j ∈ K := fun _ ⟨M, e⟩ i j => e ▸ (M i j).2
  choose s hs using fun τ : K ≃ₐ[ℚ] K => (idealUnit K.toSubfield (Finsupp.Countable.of_moduleFinite (R := ℚ) (M := K))).1
    ((algebraMap K ℂ).comp (τ : K →+* K))
  replace hs : ∀ (τ : K ≃ₐ[ℚ] K) (a : K), s τ a = τ a := hs
  have cm : ∀ (σ : ℂ ≃+* ℂ) a b, Commute ((segmentProfile D y a).map σ) (segmentProfile D y b) := fun σ a b => by
    have k : Commute (σ.symm.mapMatrix (D.complexAdjoint y)) (D.complexAdjoint y) := by
      have := ad_bracket_eq_commutator (L := D.L) (permutationTags y) (σ.symm ∘ permutationTags y)
      rw [show ad D.L ℂ (permutationTags y) *ᵥ _ = 0 from complexAdjoint_kills_conjugates c _, ad_zero] at this
      exact (congrArg (Commute · _) (ad_map_ringHom σ.symm.toRingHom (permutationTags y))).mpr (sub_eq_zero.1 this.symm).symm
    exact commute_scaledProfile b ((congrArg (Commute _) (σ.mapMatrix.apply_symm_apply _)).mp ((commute_scaledProfile a k).map σ.mapMatrix).symm)
  obtain ⟨l, l1, hAllAutMem⟩ : ∃ l : List (K ≃ₐ[ℚ] K), l.Nodup ∧ ∀ τ, τ ∈ l :=
    ⟨Finset.univ.toList, Finset.nodup_toList _, fun τ => Finset.mem_toList.2 (Finset.mem_univ τ)⟩
  refine ⟨K, l.map s, inferInstance, inferInstance, fun i j => ⟨en _ r1 i j, en _ r2 i j⟩, fun τ => ?_, cm,
    fun a hMem a0 => ?_⟩
  · obtain ⟨i, p, rfl⟩ := List.getElem_of_mem (hAllAutMem τ)
    refine ⟨⟨i, by simpa using p⟩, fun a => by simp [hs], fun j k => Fin.ext ((l1.getElem_inj_iff (hi := by
      simpa using j.2) (hj := p)).1 (AlgEquiv.ext fun a => Subtype.ext (by simpa [hs] using k a)))⟩
  obtain ⟨m, hm⟩ : segmentProfile D y a ∈ ι.range := add_mem (add_mem (hRangeSmul _ hMem _ r1) (hRangeSmul _ (inv_mem hMem) _ r2))
    (sub_mem (sub_mem (one_mem _) r1) r2)
  have e : ∀ τ : K ≃ₐ[ℚ] K, (segmentProfile D y a).map (s τ) = ι (m.map τ) := fun τ => hm ▸ Matrix.ext fun i j => hs τ _
  have mp : ∀ ρ τ : K ≃ₐ[ℚ] K, (ρ : K →+* K).mapMatrix (m.map τ) = m.map (ρ * τ) := fun _ _ => rfl
  have c2 : ∀ ρ τ : K ≃ₐ[ℚ] K, Commute (m.map ρ) (m.map τ) := fun ρ τ => by
    have := Commute.map (Commute.of_map inj (x := m.map (τ⁻¹ * ρ)) (y := m) (by
      rw [← e, hm]; exact cm _ a a)) (τ : K →+* K).mapMatrix
    rwa [mp, mul_inv_cancel_left] at this
  choose g hg using fun i j => (IsGalois.mem_range_algebraMap_iff_fixed (F := ℚ)
    ((l.map fun τ : K ≃ₐ[ℚ] K => m.map τ).prod i j)).2 fun ρ => congrFun (congrFun ((map_list_prod
      (ρ : K →+* K).mapMatrix _).trans (List.Perm.prod_eq' (by
        rw [List.map_map, show _ ∘ _ = (fun τ : K ≃ₐ[ℚ] K => m.map τ) ∘ (ρ * ·) from funext (mp ρ), ← List.map_map]
        exact ((List.perm_ext_iff_of_nodup l1 (l1.map (mul_right_injective ρ))).2 fun τ => iff_of_true (hAllAutMem τ)
          (List.mem_map.2 ⟨ρ⁻¹ * τ, hAllAutMem _, mul_inv_cancel_left _ _⟩)).map _)
        (List.pairwise_map.2 (List.pairwise_of_forall c2))).symm) i) j
  have eg : (of g).map (Rat.cast : ℚ → ℂ) = ((l.map s).map fun σ : ℂ ≃+* ℂ => (segmentProfile D y a).map σ).prod := by
    rw [List.map_map, show (fun σ : ℂ ≃+* ℂ => (segmentProfile D y a).map σ) ∘ s = ι ∘ fun τ : K ≃ₐ[ℚ] K => m.map τ from funext e,
      ← List.map_map, ← map_list_prod]
    exact Matrix.ext fun i j => (map_ratCast (algebraMap K ℂ) _).symm.trans (congrArg (algebraMap K ℂ) (hg i j))
  obtain ⟨g1, g2, hGSpec⟩ : harm D.L ((of g).map (Rat.cast : ℚ → ℂ)) ∧ IsUnit ((of g).map (Rat.cast : ℚ → ℂ)) ∧
      (of g).map (Rat.cast : ℚ → ℂ) *ᵥ permutationTags y = permutationTags y := by
    rw [eg]
    refine List.prod_induction (fun M => harm D.L M ∧ IsUnit M ∧ M *ᵥ permutationTags y = permutationTags y) (fun M M' p q => ⟨p.1.mul q.1,
      p.2.1.mul q.2.1, by rw [← mulVec_mulVec, q.2.2, p.2.2]⟩) ⟨fun x => by rw [one_mul, mul_one, one_mulVec], isUnit_one,
        one_mulVec _⟩ fun M k => ?_
    obtain ⟨σ, -, rfl⟩ := List.mem_map.1 k
    obtain ⟨h1, h2⟩ := scaledProfile_isAut_inverse c.1 a0
    have z : segmentProfile D y a *ᵥ (σ.symm ∘ permutationTags y) = σ.symm ∘ permutationTags y := by
      rw [scaledProfile_eigenvector a (s := 0) (by rw [iSmulAd, smul_mulVec, show ad D.L ℂ (permutationTags y) *ᵥ _ = 0 from complexAdjoint_kills_conjugates c _, smul_zero, zero_smul])]
      simp [selectCoordinateBlock]
    refine ⟨isHom_intMatrixToReal σ.symm.toRingHom ((congrArg _ (σ.mapMatrix.symm_apply_apply _)).mpr h1),
      (IsUnit.of_mul_eq_one _ h2).map σ.mapMatrix, funext fun i => ?_⟩
    have := σ.toRingHom.map_mulVec (segmentProfile D y a) (σ.symm ∘ permutationTags y) i
    rw [z, show σ.toRingHom ∘ σ.symm ∘ permutationTags y = permutationTags y from funext fun j => σ.apply_symm_apply _] at this
    exact this.symm.trans (σ.apply_symm_apply _)
  have fx : realMatrix (of g) *ᵥ y = y := funext fun i => ofReal_injective (congrFun ((complexify_mulVec2 _ y).trans ((congrArg (· *ᵥ permutationTags y)
    (Matrix.ext fun i j => ofReal_ratCast _)).trans hGSpec)) i)
  exact ⟨of g, equivariantBasisChange_of_fixed c.1 g1 g2 fx, fx, eg⟩

end PureShimura2.H.SpecialPointTorsion
