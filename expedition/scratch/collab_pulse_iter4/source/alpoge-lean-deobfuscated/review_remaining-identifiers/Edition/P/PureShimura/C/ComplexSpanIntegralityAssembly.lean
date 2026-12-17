/- Reading edition
Shows the complex span of the empty rational set is zero, relates scaled integer matrices
to complexified rational ones, and assembles the final statement from typed inputs.
-/

import P.PureShimura.C.ComplexCartanRootDecomposition
import P.PureShimura.C.CayleyParametrizationOfDomain
import P.PureShimura.D.DomainCayleySurjectivity
import P.PureShimura.M.MinimalLieDomainAssembly

set_option autoImplicit false
noncomputable section
namespace PureShimura2.PadicLevelBounds.ComplexRootDecomposition
open Matrix Finset Complex PureShimura2.L PureShimura2.LT PureShimura2.GeometricPointStabilizers.R HeightsFromUniform LiftedCellExistence PureShimura2.E.Estimates31
open SubdataAndModularForms (hMem8)
open GeometricPointStabilizers (toFamily2 hScaledBound TorusDecompositionFacts uniformPointStabilizerBound)
variable {D : Datum2} {U : RationalSubspace D.n} {t : Vec2 D.n ℤ} {a : Vec2 D.n ℚ}
theorem ad_mulVec_eq_zero_of_mem_center (h : a ∈ D.lieCenter U) : ∀ b ∈ toFamily2 D U, ad D.L ℚ a *ᵥ b = 0 :=
  (toFamily_le_iff (V := LinearMap.ker (ad D.L ℚ a).mulVecLin)).2 fun ω m b u => by
    rw [LinearMap.mem_ker, mulVecLin_apply, mulVec_mulVec, ← mem_centralizer_iff3.1 m, ← mulVec_mulVec, ad_mul_vec_antisymm, mem_centralizer_iff2.1 h b u, neg_zero, mulVec_zero]
theorem eq_zero_of_mem_span_bot {n : ℕ} {x : Vec2 n ℂ} (h : x ∈ degreeBlock ⊥) : x = 0 := (span_le_of_real_mem (S := ⊥)).2 (fun a m => by rw [m]; exact map_zero _) h
theorem scaled_integer_matrix_relation {n N : ℕ} {A : SquareMatrix n ℤ} {α : SquareMatrix n ℚ} (h : Transfer4.queryKey A = (N : ℚ) • α) : IsIntegralWithDenom N (hMem8 α) := fun i j => by
  rw [show ((N : ℂ) • hMem8 α) i j = (A i j : ℂ) by simpa [hMem8, Transfer4.queryKey] using congrArg (Rat.cast : ℚ → ℂ) (congrFun₂ h i j).symm]
  exact isIntegral_intCast _

set_option maxHeartbeats 800000 in
theorem main_assembly7 (ty : TorusDecompositionFacts) (el : uniformPointStabilizerBound) (pl : BoundedSplitPrimeForPairs) : centralIdempotentDataStatement := by
  intro D
  have hOverflowBound := polynomial_perturbation_bounds_hold cayley_param_bijection lie_domain_chart_structure bounded_frobenius_prime_holds domain_automorphism_properties3
  have hStepBound := minimalLieDomain_of_inputs cayley_param_bijection lie_domain_chart_structure hOverflowBound (energy_valuation_bounds_hold cayley_param_bijection lie_domain_chart_structure bounded_frobenius_prime_holds)
  obtain ⟨c₀, el⟩ := el D
  obtain ⟨K, hK⟩ : ∃ K, K = ∑ i, ∑ j, (killingMatrix2 D.L ℤ i j).natAbs := ⟨_, rfl⟩
  refine ⟨(K + 2 + 1 + 1) * c₀ + 1, fun y U t B E q e x 𝔱 δ R F gp fa tr hAuxInput => ?_⟩
  have hGeneralPosition := gp.map9.1.1
  have s := semisimple_commutantSpan hStepBound hGeneralPosition
  have h := localRelation_iff_minimalProjector.1 fa
  obtain ⟨⟨t1, t2⟩, hTCondition, hOrthogonality⟩ := gp.fix_advice
  have tt : matrixCentralizer t ∈ hScaledBound D U t := ⟨t1, ad_mulVec_self _⟩
  have tV : ∀ a ∈ hScaledBound D U t, ∀ b ∈ toFamily2 D U ⊔ hScaledBound D U t, ad D.L ℚ a *ᵥ b = 0 := fun a m =>
    sup_le (c := LinearMap.ker (ad D.L ℚ a).mulVecLin) (ad_mulVec_eq_zero_of_mem_center m.1) fun b k => hOrthogonality a m b k.2
  have hAdSupMem : ∀ a ∈ toFamily2 D U ⊔ hScaledBound D U t, ∀ b ∈ toFamily2 D U ⊔ hScaledBound D U t, ad D.L ℚ a *ᵥ b ∈ toFamily2 D U := fun a m b k => by
    obtain ⟨a, a1, a', a2, rfl⟩ := Submodule.mem_sup.1 m
    rw [ad_add, add_mulVec, tV a' a2 b k, add_zero]
    obtain ⟨b, hBMemLeft, b', hBMemRight, rfl⟩ := Submodule.mem_sup.1 k
    rw [mulVec_add, ad_mul_vec_antisymm a b', ad_mulVec_eq_zero_of_mem_center hBMemRight.1 a a1, neg_zero, add_zero]
    exact (commutantSpan_preserves_admissible hGeneralPosition.1).2.1 a a1 b hBMemLeft
  have hSubmoduleLeT : hScaledBound D U t ≤ 𝔱 := fun a m => tr.tor.2.1 ▸ mem_centralizer_iff2.2 fun b k => by rw [ad_mul_vec_antisymm, tV a m b (tr.sub.2 k), neg_zero]
  have hAdYCentralizerZero : ad D.L ℝ y *ᵥ countable_algebraicClosure_rat (matrixCentralizer t) = 0 := t2 _ t1 (ad_mulVec_self _)
  have hSupBounds := fun e fa => (ty D U y gp.map9.1).2 e (toFamily2 D U ⊔ hScaledBound D U t) x 𝔱 fa ⟨hGeneralPosition.1.1, fun a m b k => Submodule.mem_sup_left (hAdSupMem a m b k), by
    obtain ⟨a, a1, a2⟩ := (hOverflowBound D U y hGeneralPosition.1).2.2.1
    rw [realSpan_sup, ← add_sub_cancel a y]
    refine Submodule.add_mem_sup (realSpan_le_realSpan_iff.2 le_commutantSpan a1) (realSpan_inf.ge ⟨a2, mem_real_span_iff_rho_add_central.2 fun φ => ?_⟩)
    rw [LinearMap.mem_ker, mulVecLin_apply, ad_mul_vec_antisymm, ← functional_comp_ad_mulVec, ad_sub, sub_mulVec, hAdYCentralizerZero, mem_realSpan_centralizer_iff.1 (cast_mem_realSpan t1) a a1, sub_zero,
      neg_eq_zero]
    exact funext fun _ => map_zero φ⟩ (fun a m b k => hAdSupMem a m b (Submodule.mem_sup_left k))
    ⟨tr.sub.1.1, realSpan_le_realSpan_iff.2 le_sup_left tr.sub.1.2⟩ tr.tor.1 tr.tor.2.1 tr.sub.2
  obtain ⟨evalBound, ε, σ, μ, ν, hAvgFirst, hEpsSmall, hEpsAux, hSigmaAux, hμ, sl, hLowerBound, hRLe, hNuSq, hComplexDimension, kind⟩ := hSupBounds e fa
  have hAdBlockMem : ∀ a ∈ degreeBlock 𝔱, ∀ b ∈ degreeBlock (toFamily2 D U), monoElt D.L a b ∈ degreeBlock (toFamily2 D U) :=
    bracket_mem_complexSpan fun a m b k => hAdSupMem a (tr.sub.2 m) b (Submodule.mem_sup_left k)
  have hAdBlockZero : ∀ a ∈ degreeBlock (hScaledBound D U t), ∀ b ∈ degreeBlock (toFamily2 D U), monoElt D.L a b = 0 := fun a m b k =>
    eq_zero_of_mem_span_bot (bracket_mem_complexSpan (V := hScaledBound D U t) (W' := ⊥) (fun a m => ad_mulVec_eq_zero_of_mem_center m.1) a m b k)
  have hEpsMemOfContainsMatrices : ∀ P : Submodule ℂ (SquareMatrix D.n ℂ), (∀ ω ∈ W.boundedIntegralGeneratorData D, hMem8 ω ∈ P) → ε ∈ P := fun P k =>
    Submodule.span_le.2 (by rintro _ ⟨ω, m, rfl⟩; exact k ω m) hEpsAux
  have hEpsMemCentralizer : ε ∈ lieCenter D.L ℂ := fun a => hEpsMemOfContainsMatrices (LinearMap.eqLocus (LinearMap.mulRight ℂ _) (LinearMap.mulLeft ℂ _)) fun ω m =>
    (span_le_of_real_mem (W := ⊤) (S := LinearMap.eqLocus (LinearMap.mulLeft ℂ (hMem8 ω) ∘ₗ adLinear D.L ℂ) (LinearMap.mulRight ℂ (hMem8 ω) ∘ₗ adLinear D.L ℂ))).2
      (fun b _ => by
        change hMem8 ω * ad D.L ℂ (hLowBound3 _ b) = ad D.L ℂ (hLowBound3 _ b) * hMem8 ω
        rw [ad_ratToComplex]; exact (complexMatrix_mul _ _).symm.trans ((congrArg hMem8 (m b)).trans (complexMatrix_mul _ _))) (mem_rationalSpan_iff_forall_functional.2 fun _ => trivial)
  have hAdCommutesEps : ∀ a b, monoElt D.L a (ε *ᵥ b) = ε *ᵥ monoElt D.L a b := fun a b => by rw [monoElt, monoElt, mulVec_mulVec, mulVec_mulVec, hEpsMemCentralizer]
  have hEpsPreservesBlock : ∀ V : RationalSubspace D.n, (∀ ω ∈ W.boundedIntegralGeneratorData D, ∀ a ∈ V, ω *ᵥ a ∈ V) → ∀ a ∈ degreeBlock V, ε *ᵥ a ∈ degreeBlock V := fun V k a m =>
    hEpsMemOfContainsMatrices ((degreeBlock V).comap ((mulVecBilin ℂ ℂ).flip a)) fun ω o => conj_mem_degreeBlock (fun b u => complexMatrix_mulVec_ratToComplex ω b ▸ mem_degreeBlock2 (k ω o b u)) a m
  have hEpsPreservesTBlock : ∀ a ∈ degreeBlock 𝔱, ε *ᵥ a ∈ degreeBlock 𝔱 := fun a m => hMemT3 R fun b k => by rw [hAdCommutesEps, monoElt, (R.norm_charpoly_root_le b k).1 a m, mulVec_zero]
  have hOmegaBound := hEpsPreservesBlock _ fun ω o => commutant_preserves_span (U := U) (mem_centralizer_iff3.2 o)
  have hImageBound := gradedProjector R h.id fun a m => h.mul_eq_smul_one_of_reverse s (hAdBlockMem a m)
  obtain ⟨i, hi⟩ : ∃ i, e *ᵥ R.z i = R.z i := by_contra fun d => by
    have k : ∀ b, e *ᵥ b ∈ degreeBlock 𝔱 := fun b => by
      rw [← sub_add_cancel b (∑ j, R.π j *ᵥ b), mulVec_add, mulVec_sum]
      refine add_mem (hMemT3 R fun a m => by rw [← h.mul_eq_smul_one_of_reverse s (hAdBlockMem a m), monoElt, (R.norm_charpoly_root_le a m).1 _ (R.dec b).1, mulVec_zero])
        (sum_mem fun j _ => ?_)
      obtain ⟨r, k⟩ := exists_smul_eq_proj R j b
      rw [← k, mulVec_smul, (hImageBound j).resolve_left fun k => d ⟨j, k⟩, smul_zero]
      exact zero_mem _
    obtain ⟨a, a1, a0⟩ := h.ex
    exact a0 (h.eq_zero_of_bracket_zero_on_range s a1 fun b m => (R.norm_charpoly_root_le _ (m ▸ k b)).1 _ (a1 ▸ k a))
  have hMapEqOfFixesZ : ∀ τ : ℂ ≃+* ℂ, e *ᵥ τ ∘ R.z i = τ ∘ R.z i → e.map τ = e := fun τ k => by_contra fun d => (R.consequence_of_common_and_shared i).1 (by
    rw [← hi, map_mulVec2, mulVec_mulVec, h.trace_zero_on_real_span s (h.map τ fun τ _ => ringEquiv_mem_complexSpan τ) (Ne.symm d), zero_mulVec, ← map_mulVec2, hi] at k
    exact funext fun j => (map_eq_zero τ).1 (congrFun k j).symm)
  have hMuMemTBlock : μ ∈ degreeBlock 𝔱 := hμ ▸ hEpsPreservesTBlock _ (ringEquiv_mem_complexSpan σ (Submodule.smul_mem _ _ (complexify_mem_iff_mem_real tr.tor.1.2.2)))
  have hEpsFixesMu : ε *ᵥ μ = μ := by rw [hμ, mulVec_mulVec, hAvgFirst]
  refine ⟨⟨fun a m => ext_of_mulVec_single2 fun j => by rw [← mulVec_mulVec, ← mulVec_mulVec]; exact (h.mul_eq_smul_one_of_reverse s (hAdBlockMem a m) _).symm,
    fun i j hi d d' => ?_, le_trans (by omega) evalBound⟩, fun a b => have := hAuxInput.pt.2.2.1; CayleyChart.hPartitionFixed fun τ hTauFixes => congrFun₂ (hMapEqOfFixesZ τ (by
      rwa [show τ ∘ R.z i = R.z i from funext fun j => hTauFixes _ ((hAuxInput.pr i).2.2.2.1 j)])) a b, hMapEqOfFixesZ starRingAut ?_, ε, μ, ?_⟩
  · by_cases m : monoElt D.L (R.z i) (R.z j) ∈ degreeBlock 𝔱
    · refine by_contra fun z => d' (R.inj _ _ fun a k => ?_)
      have := (R.norm_charpoly_root_le a k).1 _ m
      rw [monoElt, base_scale_input, ((R.norm_charpoly_root_le a k).2 i).1, ((R.norm_charpoly_root_le a k).2 j).1, ad_smul, smul_mulVec, mulVec_smul, ← add_smul, smul_eq_zero] at this
      rw [((R.norm_charpoly_root_le a k).2 i).2, eq_neg_iff_add_eq_zero, add_comm]
      exact this.resolve_right fun o => z (by rw [o, mulVec_zero])
    · exact sl _ _ _ (by rw [← hi, mulVec_mulVec, hEpsSmall]) (fun a k => ⟨⟨_, Module.End.mem_eigenspace_iff.2 ((R.norm_charpoly_root_le a k).2 i).1⟩, _,
        Module.End.mem_eigenspace_iff.2 ((R.norm_charpoly_root_le a k).2 j).1⟩) (hu4 R i) rfl m
  · obtain ⟨r, k⟩ := exists_smul_eq_proj R (R.conjIndex2 i) (starRingAut ∘ R.z i)
    rw [← (hAuxInput.pr i).2.2.2.2.1, show (R.π i).map star *ᵥ _ = _ from (map_mulVec2 starRingAut _ _).symm, (R.consequence_of_common_and_shared i).2.1] at k
    rw [← k, mulVec_smul, (hImageBound _).resolve_right fun o => (R.consequence_of_common_and_shared i).1 ?_]
    have := h.act2 s (hAdBlockMem _ (R.co i).1) hi
    rw [show e *ᵥ ad D.L ℂ _ *ᵥ _ = _ from h.mul_eq_smul_one_of_reverse s (s.sub _ (hi ▸ h.le _)) _, o, monoElt, monoElt, monoElt, mulVec_zero, ad_zero, zero_mulVec,
      ((R.norm_charpoly_root_le _ (R.co i).1).2 i).1, alpha_vanishes_on_grade_two] at this
    exact (smul_eq_zero.1 this).resolve_left two_ne_zero
  suffices ∃ (w : GL (Fin D.n) ℂ) (q' : ℕ), q' ≤ _ ∧ μ - e *ᵥ μ ∈ degreeBlock (hScaledBound D U t) ∧ w ∈ G D.L ℂ ∧ (∀ b, e *ᵥ b = b → w.1 *ᵥ b = b) ∧
      (∀ a ∈ degreeBlock 𝔱, w.1 *ᵥ a = a) ∧ 0 < q' ∧ IsIntegralWithDenom q' w.1 ∧ IsIntegralWithDenom q' w⁻¹.1 ∧ (∀ σ : ℂ ≃+* ℂ, e.map σ = e → w.1.map σ = w.1) ∧
      (∀ k ∈ G D.L ℂ, k ∈ genericFiberMap {e} → (∀ a ∈ degreeBlock (hScaledBound D U t), k ∈ vecStabilizer a) → w.1 * k.1 = k.1 * w.1) ∧
      ∀ v, w.1 *ᵥ v = v → ε *ᵥ v = v → ∀ b, e *ᵥ b = b → e *ᵥ monoElt D.L v b = monoElt D.L v b by
    obtain ⟨w, q', a1, a2, a3, hIterTwoPowAckFourLe, hIterTwoPowLeAckFiveSucc, hIterAckFourLeAckSix, a7, hAckSixIterLeAckEight, hNineAckIterLeGround, hIterLe, hFinalBound⟩ := this
    refine ⟨w, q', a1, ⟨hAvgFirst, hEpsSmall, hEpsMemCentralizer, fun ω m => ?_⟩, ⟨hMuMemTBlock, hEpsFixesMu, weight_bound_one_of_ad_cube ?_, fun z => ?_, a2, hSubmoduleLeT⟩, a3,
      ext_of_mulVec_single2 fun j => (mulVec_mulVec _ _ _).symm.trans (hIterTwoPowAckFourLe _ (h.hIdem4 _)), fun a m => ⟨hIterTwoPowLeAckFiveSucc a m, ?_⟩, hIterAckFourLeAckSix, a7, hAckSixIterLeAckEight, hNineAckIterLeGround, fun k g =>
        ⟨fun p p' => mem_centralizer_iff8.2 fun _ m => m ▸ hIterLe k g p p', fun a a0 hScalar p => mem_centralizer_iff8.2 fun _ m => m ▸ ext_of_mulVec_single2 fun j => s.ext fun b => ?_⟩⟩
    · exact (Submodule.mem_span_singleton.1 ((Submodule.span_le (p := (Submodule.span ℂ {ε}).comap (LinearMap.mulLeft ℂ ε))).2 (by
        rintro _ ⟨ω, m, rfl⟩; exact Submodule.mem_span_singleton.2 ((hSigmaAux ω m).imp fun _ => Eq.symm)) (center_mem_complex_span m))).imp fun _ => Eq.symm
    · have : ad D.L ℂ (σ ∘ (-I • permutationTags x)) = σ.mapMatrix (-I • ad D.L ℂ (permutationTags x)) := by
        rw [← ad_smul]; exact ext fun i j => by simp [ad, Matrix.sum_apply]
      rw [hμ, ad_center_mulVec4 hEpsMemCentralizer, Commute.mul_pow (hEpsMemCentralizer _), this, ← map_pow, smul_pow, ad_complex_cube (mem_periods_of_mem_domain tr.tor.1.1), pow_three ε, hAvgFirst, hAvgFirst,
        neg_pow, I_pow_three]
      norm_num
    · obtain ⟨v, ⟨⟨v, rfl⟩, v2⟩, v0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
        (mt Submodule.finrank_eq_zero.2 ((Nat.zero_le _).trans_lt hComplexDimension).ne')
      have := (h.act2 s (hAdBlockMem μ hMuMemTBlock) (h.hIdem4 v)).symm.trans (Module.End.mem_eigenspace_iff.1 v2)
      rw [z, monoElt, ad_zero, zero_mulVec, one_smul] at this
      exact v0 this.symm
    · change w⁻¹.1 *ᵥ a = a
      nth_rw 1 [← hIterTwoPowLeAckFiveSucc a m]
      rw [mulVec_mulVec, w.inv_mul, one_mulVec]
    have hEFixesKE : ∀ k ∈ G D.L ℂ, k ∈ genericFiberMap {w.1} ⊓ vecStabilizer a → ∀ b, e *ᵥ k.1 *ᵥ e *ᵥ b = k.1 *ᵥ e *ᵥ b := fun k g p =>
      restrictedStabilizer h s g a0 hScalar p.2.1 fun x => hFinalBound _ (by rw [mulVec_mulVec, mem_centralizer_iff8.1 p.1 _ rfl, ← mulVec_mulVec, hIterTwoPowAckFourLe _ (h.hIdem4 _)]) (by
        rw [mulVec_mulVec, mem_centralizer_iff8.1 g.2 _ hEpsMemCentralizer, ← mulVec_mulVec, mulVec_mulVec x, hEpsSmall])
    rw [← mulVec_mulVec, ← mulVec_mulVec, ← hEFixesKE k g p, h.haStep, h.haStep, first_joint_of_inputs g, first_joint_of_inputs g, h.haStep, hEFixesKE _ (inv_mem g) (inv_mem p)]
  rcases kind with ⟨⟨μ, rfl⟩, ev⟩ | ⟨ev, hNotWeight⟩
  · obtain ⟨c', hWitnessBound⟩ := congruence_invariant_ideal_of_inputs R hLowerBound hNuSq
    obtain ⟨g, hg⟩ := tor pl hAuxInput dvd_rfl hAuxInput.pt.2.1 hLowerBound hWitnessBound
    obtain ⟨co, f1, ⟨w, g1, e1, hWAction⟩, ⟨⟨k, hk⟩, -⟩, -⟩ := hg (-1) (by norm_num)
    rw [inv_neg_one, ← e1] at hWAction
    rw [← e1] at co f1 hk
    have ww : ∀ a, w.1 *ᵥ w.1 *ᵥ a = a := fun a => by
      nth_rw 1 [← hWAction]
      rw [mulVec_mulVec, w.inv_mul, one_mulVec]
    have hWFixedIff : ∀ b, w.1 *ᵥ b = b ↔ ∃ u v, u + v = b ∧ e *ᵥ u = u ∧ ∀ a, monoElt D.L (e *ᵥ a) v = 0 := fun b => by
      refine Iff.trans ?_ ((SetLike.ext_iff.1 ev b).trans (Submodule.mem_sup.trans ⟨fun ⟨_, ⟨u, rfl⟩, v, m, k⟩ =>
        ⟨_, v, k, h.hIdem4 u, fun a => (Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 m _) ⟨a, rfl⟩⟩, fun ⟨u, v, k, p, m⟩ =>
        ⟨u, ⟨u, p⟩, v, (Submodule.mem_iInf _).2 fun _ => (Submodule.mem_iInf _).2 fun ⟨a, o⟩ => o ▸ m a, k⟩⟩))
      refine ⟨fun p => ?_, fun m => iSup_le (a := LinearMap.eqLocus w.1.mulVecLin LinearMap.id) (fun i v m => (co (2 * i) v
        (mem_wt_iff2.2 (by push_cast; exact Module.End.mem_eigenspace_iff.1 m))).trans (by
          rw [(even_two_mul i).neg_one_zpow]; exact one_smul _ _)) m⟩
      rw [← Submodule.smul_mem_iff _ (two_ne_zero' ℂ), two_smul]
      nth_rw 2 [← p]
      refine (Submodule.mem_comap (f := LinearMap.id + w.1.mulVecLin) (x := b)).1 (hNuSq.ge.trans (iSup_le fun i v m => ?_) (Submodule.mem_top (x := b)))
      rw [Submodule.mem_comap, LinearMap.add_apply, LinearMap.id_apply, mulVecLin_apply, co i v m]
      rcases i.even_or_odd' with ⟨j, rfl | rfl⟩
      · exact Submodule.mem_iSup_of_mem j (by push_cast at m; exact add_mem m (Submodule.smul_mem _ _ m))
      · rw [(odd_two_mul_add_one j).neg_one_zpow, neg_one_smul, add_neg_cancel]; exact zero_mem _
    have hSurjectiveCommute : ∀ f : Vec2 D.n ℂ →+ Vec2 D.n ℂ, Function.Surjective f → (∀ a, f (e *ᵥ a) = e *ᵥ f a) →
        (∀ a b, f (monoElt D.L a b) = monoElt D.L (f a) (f b)) → ∀ b, w.1 *ᵥ b = b → w.1 *ᵥ f b = f b := fun f o p r b m => by
      obtain ⟨u, v, rfl, k, k'⟩ := (hWFixedIff b).1 m
      exact (hWFixedIff _).2 ⟨_, _, (map_add f u v).symm, by rw [← p, k], o.forall.2 fun a => by rw [← p, ← r, k', map_zero]⟩
    have haStep : ∀ a b, bounded_generated_field_properties D.L (w.1 *ᵥ a) b = bounded_generated_field_properties D.L a (w.1 *ᵥ b) := fun a b => hWAction ▸ first_joint_of_inputs g1 a b
    have hSigmaPreservesWFixed : ∀ σ : ℂ ≃+* ℂ, e.map σ = e → ∀ b, w.1 *ᵥ b = b → w.1 *ᵥ σ ∘ b = σ ∘ b := fun σ m =>
      hSurjectiveCommute (σ.toAddMonoidHom.compLeft _) (forall_of_forall_conj σ fun a => ⟨a, rfl⟩) (fun a => (map_mulVec2 σ e a).trans (by rw [m]; rfl)) fun a b =>
        (map_mulVec2 σ _ b).trans (congrArg (· *ᵥ _) (ext fun i j => by simp [ad, Matrix.sum_apply]))
    have hKPreservesWFixed : ∀ k ∈ G D.L ℂ, k ∈ genericFiberMap {e} → ∀ b, w.1 *ᵥ b = b → w.1 *ᵥ k.1 *ᵥ b = k.1 *ᵥ b := fun k g p =>
      hSurjectiveCommute k.1.mulVecLin.toAddMonoidHom (fun a => ⟨k⁻¹.1 *ᵥ a, (mulVec_mulVec a k.1 k⁻¹.1).trans (by rw [k.mul_inv, one_mulVec])⟩)
        (fun a => (mulVec_mulVec a k.1 e).trans (by rw [← mem_centralizer_iff8.1 p e rfl, ← mulVec_mulVec]; rfl)) (harm.monoElt (show harm D.L k.1 from g.1.1))
    have hWEntries : IsIntegralWithDenom q w.1 := fun a b => by
      rw [hk, smul_add, smul_sum, Matrix.add_apply, Matrix.sum_apply]
      refine IsIntegral.add (by
        rw [Matrix.smul_apply, one_apply]; split_ifs <;> simp [isIntegral_natCast, isIntegral_zero]) (IsIntegral.sum _ fun j _ => ?_)
      rw [smul_comm]
      refine (IsIntegral.sub ?_ isIntegral_one).mul ((hAuxInput.pr j).2.1 a b)
      rcases (k j).even_or_odd with o | o <;> rw [o.neg_one_zpow]
      exacts [isIntegral_one, isIntegral_one.neg]
    refine ⟨w, q, (by omega : q ≤ B + q + 2).trans (Nat.le_self_pow (by omega) _), (sub_eq_zero.2 (h.hIdem4 μ).symm).symm ▸ zero_mem _,
      g1, fun b m => (hWFixedIff b).2 ⟨b, 0, add_zero b, m, fun _ => mulVec_zero _⟩, f1, hAuxInput.pt.2.1, hWEntries, hWAction.symm ▸ hWEntries, fun σ m =>
        ext_of_mulVec_single2 fun j => forall_of_forall_conj σ (P := fun a => w.1.map σ *ᵥ a = w.1 *ᵥ a) (fun a => (map_mulVec2 σ _ a).symm.trans (involution_commutes_of_adjoint s ww haStep
          (f := σ.toAddMonoidHom.compLeft _) (f' := (σ.symm ∘ ·)) (fun a b k => ?_) (hSigmaPreservesWFixed σ m) (hSigmaPreservesWFixed σ.symm ?_) a).symm) _,
      fun k g p _ => ext_of_mulVec_single2 fun j => by
        rw [← mulVec_mulVec, ← mulVec_mulVec]
        exact involution_commutes_of_adjoint s ww haStep (f := k.1.mulVecLin.toAddMonoidHom) (fun a b => (first_joint_of_inputs g a b).trans) (hKPreservesWFixed k g p)
          (hKPreservesWFixed _ (inv_mem g) (inv_mem p)) _, fun v m _ b k => ?_⟩
    · have := killing_map_ringEquiv (L := D.L) σ a (σ.symm ∘ b)
      rwa [k, map_zero, show σ ∘ σ.symm ∘ b = b from funext fun _ => σ.apply_symm_apply _] at this
    · exact ext fun a b => σ.symm_apply_eq.2 (congrFun₂ m a b).symm
    · obtain ⟨u, v, rfl, p, p'⟩ := (hWFixedIff v).1 m
      rw [monoElt, ad_add, add_mulVec, ad_mul_vec_antisymm v, show ad D.L ℂ b *ᵥ v = 0 from k ▸ p' b, neg_zero, add_zero]
      exact h.defectIdeal u (p ▸ h.le u) b k
  have one : ∀ a ∈ degreeBlock (toFamily2 D U), e *ᵥ ε *ᵥ a = ε *ᵥ a := fun a m => by
    obtain ⟨T, -, T1, hSumEq⟩ := s.exists_scaled_trace_projection
    refine (sum_eq_single e (fun e' m' d => by_contra fun z => ?_) fun d => (d ((T1 e).2 h)).elim).symm.trans (hSumEq _ (hOmegaBound a m))
    have h' := (T1 e').1 m'
    obtain ⟨r, r1, r2⟩ := h'.lieCenter s (mem_centralizer_iff3.2 hEpsMemCentralizer) hOmegaBound
    have hEpsMulEPrime : ε * e' = e' := by
      have := congrArg (· * ε) r2
      simp only [mul_assoc, hAvgFirst, smul_mul_assoc] at this
      rw [r1, ← smul_left_injective ℂ (fun o => z (by rw [mulVec_mulVec, o, zero_mulVec])) ((one_smul _ _).trans this), one_smul]
    have k := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range e.mulVecLin ⊓ degreeBlock 𝔱) (LinearMap.range e'.mulVecLin ⊓ degreeBlock 𝔱)
    have le : ∀ e, ε * e = e → LinearMap.range (mulVecLin e) ⊓ degreeBlock 𝔱 ≤ (degreeBlock 𝔱).map ε.mulVecLin := fun e p _ ⟨⟨v, o⟩, m⟩ =>
      ⟨_, m, o ▸ (mulVec_mulVec v ε e).trans (by rw [p]; rfl)⟩
    rw [(Submodule.eq_bot_iff (LinearMap.range e.mulVecLin ⊓ degreeBlock 𝔱 ⊓ (LinearMap.range e'.mulVecLin ⊓ degreeBlock 𝔱))).2
      fun _ ⟨⟨⟨v, o⟩, _⟩, ⟨v', o'⟩, _⟩ => by
      rw [← o', mulVecLin_apply, ← h'.hIdem4, show e' *ᵥ v' = e *ᵥ v from o'.trans o.symm, mulVec_mulVec, h'.trace_zero_on_real_span s h d, zero_mulVec],
      finrank_bot] at k
    have := Submodule.finrank_mono (sup_le (le e hEpsSmall) (le e' hEpsMulEPrime))
    have := (hSupBounds e' (localRelation_iff_minimalProjector.2 h')).1
    omega
  have hMemBlockOfAdZero : ∀ a ∈ degreeBlock 𝔱, ε *ᵥ a = a → (∀ b, e *ᵥ b = b → monoElt D.L a b = 0) → a ∈ degreeBlock (hScaledBound D U t) := fun a m p k => by
    obtain ⟨u, u1, v, v1, rfl⟩ := Submodule.mem_sup.1 ((span_le_of_real_mem (S := degreeBlock (toFamily2 D U) ⊔ degreeBlock (hScaledBound D U t))).2 (fun a m => by
      obtain ⟨u, u1, v, v1, rfl⟩ := Submodule.mem_sup.1 (tr.sub.2 m)
      exact map_add (hLowBound3 _) u v ▸ Submodule.add_mem_sup (mem_degreeBlock2 u1) (mem_degreeBlock2 v1)) m)
    have v2 := hEpsPreservesBlock (hScaledBound D U t) (fun ω o a m => ⟨mem_centralizer_iff2.2 fun b k => by
      rw [mulVec_mulVec, ← o, ← mulVec_mulVec, mem_centralizer_iff2.1 m.1 b k, mulVec_zero], (mulVec_mulVec a (ad D.L ℚ (matrixCentralizer t)) ω).trans (by
      rw [← o, ← mulVec_mulVec, show ad D.L ℚ (matrixCentralizer t) *ᵥ a = 0 from m.2, mulVec_zero])⟩) v v1
    rw [← p, mulVec_add] at k ⊢
    rwa [h.eq_zero_of_bracket_zero_on_range s (one u u1) fun b o => by
      have := k b o
      rw [monoElt, ad_add, add_mulVec, show _ *ᵥ b = 0 from hAdBlockZero _ v2 b (o ▸ h.le b), add_zero] at this
      rw [monoElt, ad_mul_vec_antisymm, this, neg_zero], zero_add]
  obtain ⟨α, N, hN, hm, ⟨hAlphaCondition, d0, A, A', hA, hA'⟩, hAlphaBound, hAlphaAux⟩ := (el y hGeneralPosition.1.1 t (K * B ^ 2) hAdYCentralizerZero).2 (by
    simp only [dotProduct, mulVec, mul_sum, hK, Nat.cast_mul, Nat.cast_sum, sum_mul, Nat.cast_pow, Int.natCast_natAbs]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_))
    rw [mul_left_comm, abs_mul, abs_mul, sq]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (hTCondition i) (hTCondition j) (abs_nonneg _) (by positivity)) (abs_nonneg _))
  have hComplexAlphaMulInv : hMem8 α * hMem8 α⁻¹ = 1 := by rw [← complexMatrix_mul, mul_nonsing_inv _ d0.isUnit, complexMatrix_one]
  have hh : harm D.L (hMem8 α) := fun a => (span_le_of_real_mem (W := ⊤) (S := LinearMap.eqLocus (LinearMap.mulLeft ℂ (hMem8 α) ∘ₗ adLinear D.L ℂ)
    (LinearMap.mulRight ℂ (hMem8 α) ∘ₗ adLinear D.L ℂ ∘ₗ (hMem8 α).mulVecLin))).2 (fun b _ => by
      change hMem8 α * ad D.L ℂ (hLowBound3 _ b) = ad D.L ℂ (hMem8 α *ᵥ hLowBound3 _ b) * hMem8 α
      rw [complexMatrix_mulVec_ratToComplex, ad_ratToComplex, ad_ratToComplex]; exact (complexMatrix_mul _ _).symm.trans ((congrArg hMem8 (hm.1 b)).trans (complexMatrix_mul _ _))) (mem_rationalSpan_iff_forall_functional.2 fun _ => trivial)
  have cα : ∀ k, k * ad D.L ℂ (hLowBound3 _ (matrixCentralizer t)) = ad D.L ℂ (hLowBound3 _ (matrixCentralizer t)) * k → k * hMem8 α = hMem8 α * k := fun k p =>
    Algebra.adjoin_le (S := (Subalgebra.centralizer ℚ {k}).comap (Algebra.ofId ℚ ℂ).mapMatrix) (by
      rintro _ rfl _ rfl; rwa [ad_ratToComplex] at p) hAlphaBound k rfl
  have m1 : hMem8 (α - 1) = hMem8 α - 1 := complexMatrix_one ▸ Matrix.map_sub _ Rat.cast_sub _ _
  have f1 : ∀ b, monoElt D.L (hLowBound3 _ (matrixCentralizer t)) b = 0 → hMem8 α *ᵥ b = b := fun b p => by
    have := complexMatrix_mulVec_eq_zero_of_ker_le (B := α - 1) (fun b o => by rw [sub_mulVec, (hAlphaAux b).2 o, one_mulVec, sub_self])
      ((congrArg (· *ᵥ b) (ad_ratToComplex (matrixCentralizer t))).symm.trans p)
    rwa [m1, sub_mulVec, one_mulVec, sub_eq_zero] at this
  refine ⟨⟨_, _, hComplexAlphaMulInv, mul_eq_one_comm.1 hComplexAlphaMulInv⟩, N, hN.trans ((LevelBoundAlgebraic.pow_le_pow_mul3 (LevelBoundAlgebraic.add_le_pow_succ3 (a := K + 2) (b := 1) (by omega) (pow_add (B + q + 2) K 2 ▸
    Nat.mul_le_mul (LevelBoundAlgebraic.abs_le_bound (by omega) K) (Nat.pow_le_pow_left (by omega) 2)) (by rw [pow_one]; omega)) _).trans
      (Nat.pow_le_pow_right (by omega) (Nat.le_succ _))), hMemBlockOfAdZero _ (sub_mem hMuMemTBlock (hMemT3 R fun a m => by
        rw [← h.mul_eq_smul_one_of_reverse s (hAdBlockMem a m), monoElt, (R.norm_charpoly_root_le a m).1 μ hMuMemTBlock, mulVec_zero])) (by rw [mulVec_sub, hEpsFixesMu, mulVec_mulVec, hEpsSmall]) fun b p => by
      rw [monoElt, ad_sub, sub_mulVec]; exact sub_eq_zero.2 (h.act2 s (hAdBlockMem μ hMuMemTBlock) p), ⟨⟨hh, hh.inv2 hComplexAlphaMulInv⟩, mem_centralizer_iff8.2 fun k p => cα k (p _)⟩,
    fun b p => f1 b (hAdBlockZero _ (mem_degreeBlock2 tt) b (p ▸ h.le b)), fun a m => f1 a ((R.norm_charpoly_root_le _ (mem_degreeBlock2 (hSubmoduleLeT tt))).1 a m), hAlphaCondition, scaled_integer_matrix_relation hA, scaled_integer_matrix_relation hA',
    fun σ _ => complexMatrix_map_ringEquiv σ α, fun k g _ p => (cα _ (by
      have : k.1 *ᵥ _ = _ := (p _ (mem_degreeBlock2 tt)).1
      rw [show harm D.L k.1 from g.1.1, this])).symm, fun v p p' b k => ?_⟩
  have hNuBound := hMemBlockOfAdZero ν hLowerBound hRLe fun b o => by
    obtain ⟨v, m, r⟩ := ev.ge (Submodule.mem_sup_left ⟨b, o⟩)
    rw [← show ε *ᵥ v = b from r, hAdCommutesEps, show monoElt D.L ν v = _ from Module.End.mem_eigenspace_iff.1 m, zero_smul, mulVec_zero]
  obtain ⟨_, ⟨u, rfl⟩, _, ⟨a, m, rfl⟩, r⟩ := Submodule.mem_sup.1 (ev.le ⟨v, Module.End.mem_eigenspace_iff.2
    ((forall_mem_degreeBlock (S := ⊥) (fun a m => (congrArg (· *ᵥ v) (ad_ratToComplex a)).trans (complexMatrix_mulVec_eq_zero_of_ker_le (A := α - 1) (fun b o => hOrthogonality a m b ((hAlphaAux b).1 (by
      rwa [sub_mulVec, one_mulVec, sub_eq_zero] at o))) (by rw [m1, sub_mulVec, one_mulVec]; exact sub_eq_zero.2 p))) ν hNuBound).trans
        (zero_smul _ _).symm), p'⟩)
  exact h.left_combined_of_linear_input s (fun z o => by rw [← r, monoElt, ad_add, add_mulVec]; exact add_mem (s.sub _ (h.le u) z o) (hAdBlockMem _ (hEpsPreservesTBlock a m) z o)) k

end PureShimura2.PadicLevelBounds.ComplexRootDecomposition
