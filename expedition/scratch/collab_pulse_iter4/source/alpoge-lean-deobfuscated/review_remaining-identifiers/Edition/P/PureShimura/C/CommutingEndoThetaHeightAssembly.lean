/- Reading edition
Combines theta base existence, adapted bases, normalized Galois existence and uniform
heights to derive the commuting endomorphism theta height bound.
-/

import P.PureShimura.T.ThetaHeightAssemblyStatement
import P.SpecialPoints.B.BoundedWitnessBlocksForData
import P.SpecialPoints.E.ExplicitTowerBoundTransfer
import P.PureShimura.E.EndomorphismEntryAndSpanBounds
import P.PureShimura.T.ThetaHeightAndGradedFamilyStatements
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PureShimuraBounds2.WeightedTensor.Sc]
set_option autoImplicit false
noncomputable section
namespace PureShimura2.SubdataAndModularForms.T.H
open Matrix Complex Siegel2 Siegel2.ThetaAndLieBounds Siegel2.ThetaAndLieBounds.T IntermediateField
theorem commuting_endo_theta_height_assembly (base : PureShimuraBounds2.WeightedTensor.ThetaBaseExistence) (gatherAt : PureShimuraBounds2.WeightedTensor.AdaptedPolynomialBasis) (g1 : NormalizedThetaGaloisExistence) (ht : PureShimuraBounds2.WeightedTensor.uniformHeightOrSubspace) : FurtherProperties.commutingEndoThetaHeightBound := fun g => by
  obtain ⟨c, hc, gatherAt⟩ := gatherAt g
  obtain ⟨M₀, m0, bs⟩ := base g c hc
  obtain ⟨M₁, m1, ht⟩ := ht g
  obtain ⟨M₂, hM2, g1⟩ := g1 g
  obtain ⟨C, en⟩ := endomorphism_entries_bounded g hc
  obtain ⟨κ, cs⟩ := commuting_endo_span_height_bound base g hc
  refine ⟨M₀ * M₁, by positivity, fun M hM hd => ?_⟩
  obtain ⟨-, 𝒯, b⟩ := bs M hM (dvd_of_mul_right_dvd hd)
  obtain ⟨c₁, ht⟩ := ht M hM (dvd_of_mul_left_dvd hd)
  obtain ⟨C', zilber_pink_of_orthogonal_to_both⟩ := PureShimuraBounds2.WeightedTensor.ExplicitTowerTransfer.zilber_pink_of_orthogonal_to_both gram_bounds (theta_standard_rational complex_structure_properties base (dist2 complex_structure_properties)) (ThetaMatrixArithmetic.paired_row_product_of_base_input ThetaMatrixArithmetic.exists_galois_enclosure_with_lifts) g M c 𝒯 b hM
  have hIntegral : IsIntegral ℚ _ := ((isPrimitiveRoot_level hM).isIntegral (by positivity)).tower_top
  have hBoundAux := PureShimuraBounds2.WeightedTensor.FieldInequalityAt.logDetDefect (PureShimuraBounds2.WeightedTensor.ExplicitTowerTransfer.finrank_adjoin_primitive_root_le (isPrimitiveRoot_level hM) (by positivity))
  have := adjoin.finiteDimensional hIntegral
  refine ⟨(Module.finrank ℚ ℚ⟮ex (1 / (8 * M ^ 2))⟯ * C' * 3 + ((2 * C + 1 + 1) * (g + g) ^ 4 + κ) + 2) * c₁ +
    (Module.finrank ℚ ℚ⟮ex (1 / (8 * M ^ 2))⟯ * C' * 3 + ((2 * C + 1 + 1) * (g + g) ^ 4 + κ)),
    fun τ hτ N U hU hs => ?_⟩
  obtain ⟨f, f1, f2, -⟩ := Submodule.exists_fun_fin_finrank_span_eq ℝ ((fun A : MatrixFamily g ℤ => A.map (Int.cast : ℤ → ℝ)) '' U)
  choose V v1 v2 using f1
  have hm := (Submodule.span ℝ ((fun A : MatrixFamily g ℤ => A.map (Int.cast : ℤ → ℝ)) '' U)).finrank_le
  rw [← f2, ← funext v2] at hs
  clear v2 f2 f
  generalize Module.finrank ℝ (Submodule.span ℝ ((fun A : MatrixFamily g ℤ => A.map (Int.cast : ℤ → ℝ)) '' U)) = m at hm V v1 hs
  have p : EndomorphismLevelData N τ V := ⟨hτ, fun k => ⟨show _ = _ from toR_intCast2 (V k) ▸ (hU _ (v1 k)).2.1, (hU _ (v1 k)).2.2⟩, fun A hA =>
    (Commute.span_left (by
      rintro _ ⟨k, rfl⟩
      rw [toR_intCast2]
      exact (intMatrixToReal_mul3 _ _).symm.trans ((congrArg intMatrixToReal2 (hA k).symm).trans (intMatrixToReal_mul3 _ _))) _ hs).eq⟩
  have hVComm : ∀ k l, V k * V l = V l * V k := fun k l => (hU _ (v1 k)).1 _ (v1 l)
  obtain ⟨S, s1, s2⟩ := T.count2 (ι := Fin m × SymplecticIndex g × SymplecticIndex g) (C * (N + 1))
    (fun d (σ : CoordinateFamily g) => EndomorphismLevelData N σ fun k => Matrix.of fun i j => d (k, i, j)) fun d p q hp hq => hq.huSpec3 hp
  obtain ⟨k₁, hkOneSpec, hkAddTwo⟩ := zilber_pink_of_orthogonal_to_both τ _ S this (mem_adjoin_simple_self _ _) fun σ _ => by
    obtain ⟨τ', u, mk, -⟩ := g1 M₂ hM2 dvd_rfl σ τ hτ
    obtain ⟨γ, r⟩ := gatherAt τ' mk.tgt
    obtain ⟨u', -, huSpec⟩ := (GaloisActionOnDomainPoints.galois_inverse_and_commutant complex_structure_properties g σ τ τ' u mk).1
    obtain ⟨V', p'⟩ := p.translateWitt mk.tgt huSpec (fun n hn => (mk.mul n hn).imp fun _ h => h.2) fun φ => T.contract2 (GaloisActionOnDomainPoints.galois_inverse_and_commutant complex_structure_properties) mk
    obtain ⟨V'', p''⟩ := p'.translateWitt r.1 (fun n _ => (symplectic_near γ n).1) (fun n _ => ⟨1, (symplectic_near γ n).2.1⟩) fun φ h =>
      ⟨_, powAct γ mk.tgt h, fun n _ => (symplectic_near γ n).2.2 φ⟩
    exact ⟨τ', u, γ, mk, s2 (fun q => V'' q.1 q.2.1 q.2.2) _ (fun q => en _ _ N r (p''.en _).1 (p''.en _).2 _ _) p''⟩
  obtain ⟨γ, r⟩ := gatherAt τ hτ
  obtain ⟨N', n1, hConjBound⟩ := cs _ m (fun k => γ.1 * V k * γ⁻¹.1) N r (fun k => ⟨powAct γ hτ (p.en k).1, le_of_eq_of_le (by
      rw [trace_form_eq_neg_trace, trace_form_eq_neg_trace, int_eq_of_forall_zmod_eq fun n _ => symplectic_trace_congr (symplectic_near γ n).2.1 (symplectic_near γ n).1 ((symplectic_near γ n).2.2 _) ((symplectic_near γ n).2.2 _)]) (p.en k).2⟩)
    (fun k l => by
      linear_combination (norm := noncomm_ring) γ.1 * (V k * T.inv_mul2 γ * V l - V l * T.inv_mul2 γ * V k + hVComm k l) * γ⁻¹.1) (by
      rw [T.periodComplexStructure_action gram_bounds γ hτ]
      refine Submodule.mem_comap (f := LinearMap.mulRight ℝ (intMatrixToReal2 γ⁻¹.1) ∘ₗ LinearMap.mulLeft ℝ (intMatrixToReal2 γ.1)).1
        (Submodule.span_le.2 ?_ hs)
      rintro _ ⟨k, rfl⟩
      exact Submodule.subset_span ⟨k, (intMatrixToReal_mul3 _ _).trans (congrArg (· * _) (intMatrixToReal_mul3 _ _))⟩)
  replace n1 := (hComp11 gram_bounds lie_domain_transport g γ⁻¹ _).1 _ n1
  obtain ⟨l1, hRoutingLower, hTauEq, hRoutingCost⟩ := gram_bounds g
  rw [l1, l1, ← ((hRoutingCost _ (hRoutingLower γ).1).2 τ hτ).2.2 _ (hRoutingLower γ⁻¹).1, ← T.rat_matrix_mul, T.inv_mul2, rat_matrix_one, (hTauEq τ).1] at n1
  obtain ⟨-, s, s0, hs⟩ | ⟨𝔫, X, x0, x1, scaled_C_zero_add_beta_le_C_zero_aux, -⟩ := ht τ k₁ N' hkOneSpec n1
  · refine ⟨Function.ne_iff.2 (exists_theta_ne_zero3 b hτ), s, s0, fun i => ?_⟩
    have hNNonneg : (0 : ℝ) ≤ N := N.cast_nonneg
    have scaled_C_zero_add_beta_le_C_zero_aux : (2 : ℝ) ≤ N + 2 := by linarith
    have hLogNonneg : 0 ≤ Real.log (3 * N') := by exact_mod_cast Real.log_natCast_nonneg (3 * N')
    have y2 : Real.log (3 * N') ≤ 3 * (N + 2) ^ κ := (Real.log_le_self (by positivity)).trans (by linarith)
    have x1 := one_le_two.trans scaled_C_zero_add_beta_le_C_zero_aux
    suffices h : (Module.finrank ℚ k₁ : ℝ) * (3 * (N + 2) ^ κ) ≤ (N + 2) ^ (Module.finrank ℚ ℚ⟮ex (1 / (8 * M ^ 2))⟯ * C' * 3 + ((2 * C + 1 + 1) * (g + g) ^ 4 + κ)) from
      FurtherProperties.P.indexWeight (i := hkOneSpec.2.1) (W.CramerKernelSpan.mono (hs i).2 ((T.up scaled_C_zero_add_beta_le_C_zero_aux (by positivity) ((mul_le_mul_of_nonneg_left y2 (Nat.cast_nonneg _)).trans h) _).trans
        (pow_le_pow_right₀ x1 le_self_add))) (hs i).1 (((le_mul_of_one_le_right (Nat.cast_nonneg _) (by
          linarith [one_le_pow₀ (n := κ) x1])).trans h).trans ((pow_le_pow_right₀ x1 le_add_self).trans
            ((FurtherProperties.le_exp_sub_one _).trans (sub_le_self _ zero_le_one))))
    refine le_trans ?_ (doubleCoverPoly _ _ scaled_C_zero_add_beta_le_C_zero_aux)
    have hCardLe : (S.card : ℝ) ≤ (N + 2) ^ ((2 * C + 1 + 1) * (g + g) ^ 4) := by
      have : S.card ≤ ((2 * C + 1) * (N + 2) ^ 1) ^ (g + g) ^ 4 := s1.trans ((Nat.pow_le_pow_left (by nlinarith) _).trans
        (Nat.pow_le_pow_right (by positivity) (by
          simp only [Module.finrank_matrix, Module.finrank_self, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin] at hm ⊢
          nlinarith [Nat.mul_le_mul_right ((g + g) * (g + g)) hm])))
      rw [pow_mul]
      exact le_trans (by exact_mod_cast this) (pow_le_pow_left₀ (by positivity) (doubleCoverPoly (2 * C + 1) 1 scaled_C_zero_add_beta_le_C_zero_aux) _)
    refine (mul_le_mul (Nat.cast_le.2 hkAddTwo) le_rfl (by positivity) (by positivity)).trans ?_
    rw [pow_add]
    push_cast
    refine le_of_le_of_eq (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hCardLe C'.cast_nonneg)
      (Nat.cast_nonneg _)) (by positivity)) (by ring)
  · obtain ⟨𝔞, -, a2, a3⟩ := abel hVComm hs
    have le := scaled_C_zero_add_beta_le_C_zero_aux.trans (((local_uniformization g).2.2.2.2 τ hτ).2 𝔞 a2)
    refine absurd (eq_bot_iff.2 fun A hA => Submodule.span_le (p := ⊥).2 ?_ (x1 hA)) x0
    rintro _ ⟨x, hx, y, hy, rfl⟩
    exact a3 x (le hx) y (le hy)
end PureShimura2.SubdataAndModularForms.T.H
