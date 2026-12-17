/- Reading edition
Shows that restricting a diagonalizable matrix by a commuting idempotent keeps its minimal
polynomial separable, and combines minimal Lie domain properties to give the bounded
symplectic diagonalization statement.
-/

import P.PureShimura.R.RootDecompositionProjectorIntegrality
import P.PureShimura.G.GaloisFieldCompositumLemmas

set_option autoImplicit false
set_option pp.maxSteps 400
noncomputable section
namespace PureShimura2.EffectiveLieBound.CentralizersAndDiscriminants
open Matrix PureShimura2.L PureShimura2.LT PureShimura2.LT.A.K PureShimura2.GeometricPointStabilizers.R PureShimura2.PadicLevelBounds Polynomial
open Algebra (adjoin)
open GeometricPointStabilizers (centralizerSet toFamily2)
open SubdataAndModularForms (hMem8)

theorem sector_and_auxiliary_inputs {n : ℕ} {M e : SquareMatrix n ℂ} (d : extendedDegree M) (i : e * e = e) (c : Commute M e) : (minpoly ℂ (M * e)).Separable := by
  have d' : extendedDegree (M * e) := fun W h => d W fun μ v k => sub_add_cancel v (e *ᵥ v) ▸ add_mem
    (h 0 _ (by rw [← mulVec_mulVec, mulVec_sub, mulVec_mulVec v, i, sub_self, mulVec_zero, zero_smul]))
    (h μ _ (by rw [← mulVec_mulVec, mulVec_mulVec v, i, mulVec_comm_of_commute c, k, mulVec_smul]))
  refine ((separable_prod_X_sub_C_iff' (f := id) (s := (M * e).finite_spectrum.toFinset)).2 fun _ _ _ _ h => h).of_dvd
    (minpoly.dvd ℂ _ (d'.ext fun μ v k => ?_))
  rw [aeval_actsByEval _ _ μ v k, zero_mulVec, smul_eq_zero, or_iff_not_imp_right]
  exact fun z => (eval_prod _ _ _).trans (Finset.prod_eq_zero ((Set.Finite.mem_toFinset _).2 (mem_spectrum_iff_exists_eigenvector2.2 ⟨v, z, k⟩)) (by simp))

theorem exists_iterated_contraction (minLie : F.MinimalLieDomainProperties) : EffectiveLieBound.BoundedSymplecticDiagonalization := by
  intro D U y e 𝔱 B a f d hDSpec fa ⟨ker, ⟨f1, _, _, f2, _⟩, d0, _, d1⟩ le
  have σ := semisimple_commutantSpan minLie hDSpec
  replace fa := localRelation_iff_minimalProjector.1 fa
  have N := bracket_mem_complexSpan (L := D.L) (V := 𝔱) fun t m => ad_maps_commutantSpan (W := U) fun b k => by
    obtain ⟨u, p, c, q, rfl⟩ := Submodule.mem_sup.1 (le m)
    rw [ad_add, add_mulVec, ad_mul_vec_antisymm c, mem_centralizer_iff2.1 q b k, neg_zero, add_zero]
    exact (commutantSpan_preserves_admissible hDSpec.1).2.1 u p b (le_commutantSpan k)
  have hKernelAux := mem_degreeBlock2 ((ker _).1.2 (ad_mulVec_self _))
  have hMemIffAdZero : ∀ x, x ∈ degreeBlock 𝔱 ↔ ad D.L ℂ (hLowBound3 _ (matrixCentralizer a)) *ᵥ x = 0 := fun x => ⟨conj_mem_degreeBlock (V := ⊥) (fun b m => (ratToComplex_ad_mulVec _ b).symm.trans
    ((congrArg _ ((ker b).1.1 m)).trans (map_zero _))) x, fun k => mem_rationalSpan_iff_forall_functional.2 fun φ => (ker _).1.2 (ad_mulVec_comp_eq_zero φ k)⟩
  have hAdMemAdjoin : ∀ t ∈ degreeBlock 𝔱, ad D.L ℂ t ∈ adjoin ℂ {ad D.L ℂ (hLowBound3 _ (matrixCentralizer a))} := (span_le_of_real_mem (S := (adjoin ℂ
    {ad D.L ℂ (hLowBound3 _ (matrixCentralizer a))}).toSubmodule.comap (adLinear D.L ℂ))).2 fun t m => by
      change ad D.L ℂ _ ∈ adjoin ℂ _
      rw [ad_ratToComplex, ad_ratToComplex]
      exact Algebra.adjoin_le (S := ((adjoin ℂ {(ad D.L ℚ (matrixCentralizer a)).map (algebraMap ℚ ℂ)}).restrictScalars ℚ).comap
        (Algebra.ofId ℚ ℂ).mapMatrix) (Set.singleton_subset_iff.2 (Algebra.self_mem_adjoin_singleton ℂ _)) ((ker t).2 m)
  have hAevalAdZero : aeval (ad D.L ℂ (hLowBound3 _ (matrixCentralizer a))) (f.map (algebraMap ℤ ℂ)) = 0 := by
    rw [aeval_map_algebraMap, show ad D.L ℂ (hLowBound3 _ (matrixCentralizer a)) = (Algebra.ofId ℤ ℂ).mapMatrix (ad D.L ℤ a) by
      ext i j; simp [ad, hLowBound3, matrixCentralizer, Matrix.sum_apply, -zsmul_eq_mul]; simp only [zsmul_eq_mul], aeval_algHom_apply, f2, map_zero]
  have hCentralizerAut := fun τ : ℂ ≃+* ℂ => galois_ratToComplex τ (matrixCentralizer a)
  generalize hLowBound3 _ (matrixCentralizer a) = A at hKernelAux hMemIffAdZero hAdMemAdjoin hAevalAdZero hCentralizerAut
  have dg := diagonalizable_of_separable_minpoly (Separable.of_dvd (by
    obtain ⟨u, v, k⟩ := Ideal.mem_span_pair.1 d1
    refine ⟨C (d : ℂ)⁻¹ * u.map (algebraMap ℤ ℂ), C (d : ℂ)⁻¹ * v.map (algebraMap ℤ ℂ), ?_⟩
    rw [mul_assoc, mul_assoc, ← mul_add, derivative_map, ← Polynomial.map_mul, ← Polynomial.map_mul, ← Polynomial.map_add, k,
      Polynomial.map_natCast, ← map_natCast C, ← map_mul, inv_mul_cancel₀ (Nat.cast_ne_zero.2 d0.ne'), map_one]) (minpoly.dvd ℂ _ hAevalAdZero))
  have hAdVanishes : ∀ s ∈ degreeBlock 𝔱, ∀ t ∈ degreeBlock 𝔱, ad D.L ℂ s *ᵥ t = 0 := fun s p t q => ad_eq_zero_of_mem_adjoin D.mem (hAdMemAdjoin s p) ((hMemIffAdZero t).1 q)
  obtain ⟨R⟩ := root_system_of_toral _ D.L ℂ _ ⟨_, D.mem⟩ hAdVanishes fun x m => (hMemIffAdZero x).2 (by
    obtain ⟨M, -, k⟩ := dg.inv2 0
    simp only [zero_smul, sub_zero] at k
    rw [← k x, ad_mul_vec_antisymm A x, mulVec_neg, (hMemIffAdZero _).1 (mem_normalizer_iff4.1 m A hKernelAux), neg_zero, mulVec_zero])
  have c : ∀ t ∈ degreeBlock 𝔱, ad D.L ℂ t * e = e * ad D.L ℂ t := fun t m => ext_iff_mulVec.2 fun x => by
    rw [← mulVec_mulVec, ← mulVec_mulVec]; exact (fa.mul_eq_smul_one_of_reverse σ (N t m) x).symm
  have eT : ∀ b, b ∈ intervalProjection2 e 𝔱 ↔ e *ᵥ b = b ∧ b ∈ degreeBlock 𝔱 := fun b =>
    ⟨by rintro ⟨t, m, rfl⟩; exact ⟨fa.hIdem4 t, proj_mulVec_mem_torus R c m⟩, fun k => ⟨b, k.2, k.1⟩⟩
  have z : ∀ x ∈ intervalProjection2 e 𝔱, (∀ i, e *ᵥ R.z i = R.z i → R.α i x = 0) → x = 0 := fun x m h => by
    obtain ⟨p, q⟩ := (eT x).1 m
    have : ad D.L ℂ x * e = 0 := eq_of_agree_on_torus_and_roots R (fun t o => by rw [← mulVec_mulVec, hAdVanishes x q _ (proj_mulVec_mem_torus R c o), zero_mulVec]) fun i => by
      rw [← mulVec_mulVec, zero_mulVec]
      obtain k | k := idem_rootVec_fixed_or_zero R fa.id c i
      · rw [k, ((R.norm_charpoly_root_le x q).2 i).1, h i k, zero_smul]
      · rw [k, mulVec_zero]
    exact fa.eq_zero_of_bracket_zero_on_range σ p fun b k => ad_swap_eq_zero (by rw [← k, mulVec_mulVec, this, zero_mulVec])
  refine ⟨⟨R⟩, ⟨fun b => (eT b).trans (and_congr_right fun k => ⟨fun m s p => hAdVanishes s ((eT s).1 p).2 b m, fun h => (hMemIffAdZero b).2
    ((fa.act2 σ (N A hKernelAux) k).trans (h _ ⟨A, hKernelAux, rfl⟩))⟩), fun s m => sector_and_auxiliary_inputs (dg.of_dist_le2 (hAdMemAdjoin s ((eT s).1 m).2)) fa.id (c s ((eT s).1 m).2)⟩,
    fun b m => ((eT b).1 m).2, le_antisymm (fun b m => ⟨b, complexSpan_inf.ge ⟨((eT b).1 m).2, ((eT b).1 m).1 ▸ fa.le b⟩, ((eT b).1 m).1⟩)
      (Submodule.map_mono (complexSpan_inf.trans_le inf_le_left)), ?_⟩
  intro F
  have : FiniteDimensional ℚ F := IntermediateField.finiteDimensional_adjoin fun x m =>
    IsIntegral.tower_top (R := ℤ) ⟨f, f1, aeval_eq_zero_of_mem_rootSet m⟩
  have w : ∀ τ : ℂ ≃+* ℂ, IsRelated2 F τ (.refl ℂ) → ∀ i, ∃ t : ℂ, τ ∘ R.z i = t • R.z i := fun τ h i => eq_smul_rootVec_of_eigen R i fun s m => by
    have k := ((R.norm_charpoly_root_le A hKernelAux).2 i).1
    obtain ⟨ψ, p⟩ := exists_eigenfunction_of_mem_adjoin (hAdMemAdjoin s m)
    rw [p (R.α i A) _ (by
      rw [← hCentralizerAut τ, ← galois_ad_mulVec, k, galois_smul, hCentralizerAut, h _ (IntermediateField.subset_adjoin ℚ _ (f1.mem_rootSet.2 (by
        have := aeval_actsByEval _ (f.map (algebraMap ℤ ℂ)) _ _ k
        rw [hAevalAdZero, zero_mulVec, eq_comm, smul_eq_zero] at this
        exact (eval_map_algebraMap f _).symm.trans (this.resolve_right (rootVec_ne_zero R i)))))]; rfl),
      smul_left_injective ℂ (rootVec_ne_zero R i) ((p _ _ k).symm.trans ((R.norm_charpoly_root_le s m).2 i).1)]
  have g : ∀ τ : ℂ ≃+* ℂ, IsRelated2 F τ (.refl ℂ) → e = e.map τ := fun τ h => by_contra fun q => by
    have k : ∀ i, e *ᵥ R.z i = 0 := fun i => (idem_rootVec_fixed_or_zero R fa.id c i).resolve_left fun k => map_ne_zero3 τ (rootVec_ne_zero R i) (by
      obtain ⟨t, p⟩ := w τ h i
      rw [← zero_mulVec (τ ∘ R.z i), ← fa.trace_zero_on_real_span σ (fa.map τ fun _ _ => ringEquiv_mem_complexSpan _) q, ← mulVec_mulVec, ← map_mulVec2, k, p, mulVec_smul, k])
    obtain ⟨x, x1, hXExclusion⟩ := fa.ex
    refine hXExclusion (z x ((eT x).2 ⟨x1, (mem_torus_iff_proj_zero R x).2 fun i => ?_⟩) fun i o => (rootVec_ne_zero R i (o.symm.trans (k i))).elim)
    rw [← x1, mulVec_mulVec, eq_of_agree_on_torus_and_roots R (M := R.π i * e) (N := 0) (fun t o => by
      rw [← mulVec_mulVec, proj_mulVec_torus_eq_zero R i (proj_mulVec_mem_torus R c o), zero_mulVec]) (fun j => by
        rw [← mulVec_mulVec, k, mulVec_zero, zero_mulVec]), zero_mulVec]
  refine ⟨fun i j => CayleyChart.hPartitionFixed fun τ h => (congrFun₂ (g τ h) i j).symm, fun ν ⟨m, q⟩ l => CayleyChart.hPartitionFixed fun τ h => ?_⟩
  obtain ⟨p, o⟩ := (eT ν).1 m
  refine congrFun (sub_eq_zero.1 (z (τ ∘ ν - ν) (sub_mem ((eT _).2 ⟨by rw [g τ h, ← map_mulVec2, p], ringEquiv_mem_complexSpan τ o⟩) m) fun i k => ?_)) l
  obtain ⟨r, u⟩ := q _ (mem_spectrum_iff_exists_eigenvector2.2 ⟨_, rootVec_ne_zero R i, by rw [← mulVec_mulVec, k, ((R.norm_charpoly_root_le ν o).2 i).1]⟩)
  obtain ⟨t, s⟩ := w τ h i
  rw [map_sub, sub_eq_zero]
  refine smul_left_injective ℂ (map_ne_zero3 τ (rootVec_ne_zero R i)) (show _ • _ = _ • _ from ?_)
  rw [u, ← map_ratCast τ, ← u, ← galois_smul, ← ((R.norm_charpoly_root_le ν o).2 i).1, galois_ad_mulVec, s, mulVec_smul, ((R.norm_charpoly_root_le _ (ringEquiv_mem_complexSpan τ o)).2 i).1, smul_comm]

end PureShimura2.EffectiveLieBound.CentralizersAndDiscriminants
