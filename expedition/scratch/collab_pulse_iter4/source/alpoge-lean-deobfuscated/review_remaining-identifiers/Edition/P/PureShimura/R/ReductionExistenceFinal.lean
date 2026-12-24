/- Reading edition
Proves the totally real descent statement and combines it with the domain automorphism
properties to derive existence of the reduction.
-/

import P.PureShimura.T.TotallyRealDescentReduction
import P.PureShimura.T.TotallyRealScalarRestriction

set_option autoImplicit false
noncomputable section
namespace PureShimura2.PadicLevelBounds.CellAssignment
open Matrix Module PureShimura2.L PureShimura2.Top.U NumberField PureShimura2.E.Estimates31

theorem localShift_holds : totallyRealDescentStatement := by
  intro F _ _ _ D₀ ε s c id ε0 e2
  replace c := mem_centralizer_iff3.2 c
  obtain ⟨m, P, hm, h⟩ := localShiftPoint c id
  obtain ⟨L', l⟩ := h.uniform_points_of_bounds
  obtain ⟨ω, hω⟩ := h.logDeriv2
  obtain ⟨ι, hι⟩ := h.exists_int_matrix (k := D₀.n) 1
  rw [Matrix.map_one _ (map_zero _) (map_one _), mul_one] at hι
  have pt := fun y (p : y ∈ periodPoints2 D₀.L) => h.point2 l hι p
  have gen : ∀ f x, P *ᵥ Top.U.padicVal F (ω f *ᵥ queryKey ι *ᵥ x) = ε *ᵥ (f • Top.U.padicVal F x) := fun f x => by
    rw [← ratCastMatrix_mulVec, ← ratCastMatrix_mulVec, mulVec_mulVec, hω, mulVec_mulVec, Matrix.smul_mul, hι, smul_mulVec, mulVec_smul]
  have hVectorExpansion : ∀ x w, P *ᵥ Top.U.padicVal F x = ε *ᵥ w → x = ∑ i, ω (w i) *ᵥ queryKey ι *ᵥ Pi.single i 1 := fun x w q => h.eq_of_proj_mulVec_eq (by
    rw [show Top.U.padicVal F (∑ i, ω (w i) *ᵥ queryKey ι *ᵥ Pi.single i 1) = ∑ i, Top.U.padicVal F (ω (w i) *ᵥ queryKey ι *ᵥ Pi.single i 1) from
      funext fun a => by simp only [Top.U.padicVal, Finset.sum_apply, Rat.cast_sum], mulVec_sum, q, congrArg ε.mulVec (pi_eq_sum_univ' w),
      mulVec_sum]
    simp only [gen, ratVecCast_single_one])
  have dq := fun x => hVectorExpansion x (P *ᵥ Top.U.padicVal F x) (by rw [mulVec_mulVec, h.perm_apply_eq_of_fixes_torsion])
  have hPIntertwines : ∀ x, P * hqMem3 F (ad L' ℚ (queryKey ι *ᵥ x)) = hqMem3 F (ad D₀.L ℚ x) * P := fun x => by
    rw [← ad_ratCast_eq_ratCastMatrix_ad, l, ← ratCastMatrix_mulVec, mulVec_mulVec, hι, h.ad_proj_mulVec_mul_eq, ad_ratCast_eq_ratCastMatrix_ad]
  have hAdIntertwines : ∀ x, queryKey ι * ad D₀.L ℚ x = ad L' ℚ (queryKey ι *ᵥ x) * queryKey ι := fun x => h.eq_of_proj_mul_ratCastMatrix_eq (by
    rw [castMatrix_mul6, castMatrix_mul6, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hPIntertwines, Matrix.mul_assoc _ P, hι, ← ad_ratCast_eq_ratCastMatrix_ad, mem_centralizer_iff3.1 c])
  have ker := (s.2 (LinearMap.ker (queryKey ι).mulVecLin) fun x y (e : queryKey ι *ᵥ y = 0) => show queryKey ι *ᵥ _ = 0 by
    rw [mulVec_mulVec, hAdIntertwines, ← mulVec_mulVec, e, mulVec_zero]).resolve_right fun t => ε0 (by
      rw [← hι, ext_iff_mulVec.2 fun v => (show queryKey ι *ᵥ v = 0 from t.ge (Submodule.mem_top (x := v))).trans (zero_mulVec v).symm,
        ratCastMatrix_zero, Matrix.mul_zero])
  have hCommutes3 : ∀ (f : F) (A : SquareMatrix m ℚ), P * hqMem3 F A = f • P → A ∈ adCentralizer L' ℚ := fun f A e => mem_centralizer_iff3.2 fun z => h.eq_of_proj_mul_ratCastMatrix_eq (by
    rw [castMatrix_mul6, castMatrix_mul6, ← Matrix.mul_assoc, ← Matrix.mul_assoc, e, ← ad_ratCast_eq_ratCastMatrix_ad, Matrix.smul_mul, l, Matrix.mul_assoc, e, Matrix.mul_smul])
  have hOmegaSpec := fun f => hCommutes3 f _ (hω f)
  have cn : ∀ ψ ∈ adCentralizer L' ℚ, ∃ f, ω f = ψ := fun ψ a => by
    have b : P * hqMem3 F (ψ * queryKey ι) ∈ adCentralizer D₀.L F := mem_adCentralizer_of_comm_ratCast fun x => by
      rw [Matrix.mul_assoc, ← castMatrix_mul6, Matrix.mul_assoc, hAdIntertwines, ← Matrix.mul_assoc ψ, mem_centralizer_iff3.1 a, Matrix.mul_assoc, castMatrix_mul6,
        ← Matrix.mul_assoc, hPIntertwines, Matrix.mul_assoc]
    obtain ⟨t, q⟩ := e2 _ (mem_centralizer_iff3.1 b)
    rw [← Matrix.mul_assoc, h.perm_apply_eq_of_fixes_torsion, ← hι, ← Matrix.smul_mul, ← hω, Matrix.mul_assoc, ← castMatrix_mul6] at q
    refine ⟨t, ext_iff_mulVec.2 fun x => ?_⟩
    rw [dq x, mulVec_sum, mulVec_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mulVec_mulVec, mulVec_mulVec _ ψ, adCentralizer_mul_comm (pt _ D₀.mem) (hOmegaSpec t) (hOmegaSpec _), adCentralizer_mul_comm (pt _ D₀.mem) a (hOmegaSpec _), ← mulVec_mulVec,
      ← mulVec_mulVec, mulVec_mulVec _ ψ, h.eq_of_proj_mul_ratCastMatrix_eq q, ← mulVec_mulVec]
  obtain ⟨P₀, q⟩ := h.int
  choose O hO using fun f : 𝓞 F => h.exists_int_matrix (f • P₀)
  replace hO (f : 𝓞 F) : P * hqMem3 F (queryKey (O f)) = (f : F) • P := by
    rw [hO, q, ← Matrix.mul_smul]; exact congrArg _ (Matrix.ext fun _ _ => map_mul (optionExtend F) _ _)
  have hIntMatrixCastInjective {a b : ℕ} {A B : Matrix (Fin a) (Fin b) ℤ} (e : A.map (Int.castRingHom ℚ) = B.map (Int.castRingHom ℚ)) : A = B :=
    Matrix.map_injective Int.cast_injective e
  refine ⟨⟨m, L', _, pt _ D₀.mem⟩, P, ι, D₀.n * m, fun i => O (P₀ (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2),
    fun i => single (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2 1, ⟨isIrreducibleDatum_of_centralizer_division (fun z => s.1 ?_) fun a u z => ?_, hm,
    ⟨⟨1, one_pos, le_rfl, fun i k => (Rat.den_intCast _).dvd⟩, ?_, hAdIntertwines, fun y a => map_mem_hermitianDomain pt a, (Int.abs_eq_natAbs _).le,
      fun x _ => ?_⟩, h.bound l D₀.mem, fun a u => ?_⟩, ⟨hIntMatrixCastInjective (h.eq_of_proj_mul_ratCastMatrix_eq ?_), fun i a _ => ⟨trivial, fun b _ => ?_⟩⟩, h.perm_apply_eq_of_fixes_torsion,
    (congrArg _ (ratCastMatrix_intCast2 ι).symm).trans hι, l, fun f => ⟨ω f, mem_centralizer_iff3.1 (hOmegaSpec f), hω f⟩, Matrix.ext fun i k => ?_, fun i k => ?_⟩
  · have : D₀.y₀ ∈ project2 ((⊥ : RationalSubspace m).comap (queryKey ι).mulVecLin) := mem_realSpan_comap_iff.2 ((show realMatrix (queryKey ι) *ᵥ D₀.y₀ = 0 from z) ▸ zero_mem _)
    rw [Submodule.comap_bot, ker] at this
    exact (realSpan_le_iff (W := ⊥)).2 (fun x a => by rw [(Submodule.mem_bot ℚ).1 a]; exact funext fun _ => Rat.cast_zero) this
  · obtain ⟨f, rfl⟩ := cn a u
    exact ⟨ω f⁻¹, by rw [← map_mul, mul_inv_cancel₀ fun q => z (by rw [q, map_zero]), map_one]⟩
  · exact (LinearMap.finrank_range_of_inj (LinearMap.ker_eq_bot.1 ker)).trans (finrank_fin_fun ℚ)
  · rw [dq x]
    exact sum_mem fun i _ => Submodule.subset_span ⟨_, _, mem_centralizer_iff3.1 (hOmegaSpec _), rfl⟩
  · obtain ⟨t, e⟩ := e2 _ (mem_centralizer_iff3.1 (ratCastMatrix_mem_adCentralizer (R := F) (mem_centralizer_iff3.2 u)))
    refine ⟨ω t, mem_centralizer_iff3.1 (hOmegaSpec t), h.eq_of_proj_mul_ratCastMatrix_eq (A := queryKey ι * a) (B := ω t * queryKey ι) ?_⟩
    rw [castMatrix_mul6, castMatrix_mul6, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hω, Matrix.smul_mul, hι, e]
  · have e (p : Fin D₀.n × Fin m) : P * hqMem3 F ((Int.castRingHom ℚ).mapMatrix (O (P₀ p.1 p.2) * ι * single p.1 p.2 (1 : ℤ))) =
        ε * single p.1 p.2 (P₀.map (optionExtend F) p.1 p.2) := by
      rw [RingHom.mapMatrix_apply, mul_supported, mul_supported, castMatrix_mul6, castMatrix_mul6, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
      erw [hO, Matrix.smul_mul, hι]
      rw [Matrix.smul_mul, ← Matrix.mul_smul]
      refine congrArg _ (Matrix.ext fun a b => ?_)
      simp only [Matrix.smul_apply, hqMem3, map_apply, single, of_apply]
      split_ifs <;> simp
    rw [cartan_eq_neg_one, castMatrix_one4, Matrix.mul_one, ← RingHom.mapMatrix_apply, map_sum, ratCastMatrix_sum, Matrix.mul_sum]
    refine ((finProdFinEquiv.symm.sum_comp fun p => P * hqMem3 F ((Int.castRingHom ℚ).mapMatrix
      (O (P₀ p.1 p.2) * ι * single p.1 p.2 (1 : ℤ)))).trans (Finset.sum_congr rfl fun p _ => e p)).trans ?_
    rw [← Matrix.mul_sum, Fintype.sum_prod_type]
    exact (congrArg _ (matrix_eq_sum_single _).symm).trans q.symm
  · rw [mulVec_mulVec, mulVec_mulVec]
    exact congrArg (· *ᵥ b) (hIntMatrixCastInjective (by rw [mul_supported, mul_supported, scaleFilter]; exact mem_centralizer_iff3.1 (hCommutes3 _ _ (hO _)) _))
  · have := h.ackermann_bound_add_one_le_of_lt l (Pi.single i 1) (Pi.single k 1)
    rw [ratVecCast_single_one, ratVecCast_single_one, ← vecMul_transpose P (Pi.single i 1), ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec,
      single_one_dotProduct, single_one_dotProduct, mulVec_single_one, mulVec_single_one] at this
    rw [← killingMatrix_map (algebraMap ℚ ℂ), Matrix.sum_apply]
    exact ((congrArg (algebraMap ℚ ℂ) this).trans (trace_eq_sum_embeddings ℂ)).trans
      (Fintype.sum_equiv (RingHom.equivRatAlgHom F ℂ).symm _ _ fun _ => rfl)
  · obtain ⟨b, e⟩ := discr_mul_mem_of_trace_integral (t := (killingMatrix2 D₀.L F *ᵥ P *ᵥ Top.U.padicVal F (Pi.single k 1)) i) fun b => by
      obtain ⟨u, hu⟩ := h.jet_block_map_eq_top (Pi.single i b)
      rw [show optionExtend F ∘ Pi.single i b = Pi.single i (b : F) from funext fun a => by
        by_cases q : a = i <;> simp [Pi.single_apply, q]] at hu
      exact ⟨u ⬝ᵥ (killingMatrix2 L' ℤ).col k, by rw [← h.dualValuation l hu, mulVec_single_one]; simp [dotProduct, matrixCentralizer, killingMatrix2]⟩
    rw [ratVecCast_single_one, mulVec_mulVec, mulVec_single_one] at e
    exact (show _ = (b : F) from e) ▸ b.isIntegral_coe

theorem reduction_exists_of_domain_props (hA : Siegel2.F.domainAutomorphismProperties) : reductionExistsStatement := reduction_exists_of_descent hA localShift_holds
end PureShimura2.PadicLevelBounds.CellAssignment
