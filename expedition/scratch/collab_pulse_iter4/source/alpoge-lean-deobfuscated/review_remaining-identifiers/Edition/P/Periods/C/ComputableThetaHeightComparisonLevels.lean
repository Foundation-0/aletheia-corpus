/- Reading edition
Combines reduction domains, theta transformation laws and analytic estimates to obtain
computable levels and logarithmic height comparison constants for their nonzero multiples.
-/

import P.Periods.T.ThetaWronskianStageSlots
import P.Periods.S.SymmetricPeriodDomainGeometry
import P.Periods.T.ThetaJetBlockHeightReduction
import P.Periods.T.TransformedThetaFourierBounds
import P.AdditionalResults.D.DominatedCoordinateHeightComparison
import P.Periods.F.ForwardThetaTransformationsAndJets
import P.Periods.E.ExplicitThetaReductionParameters
import P.Periods.W.WeightedThetaFourierExpansions

namespace PeriodLatticeRealization

open Transcendence.K Matrix

open HeightConstants Filter Topology

variable {g N M R : ℕ} {F : Set (Matrix (Fin g) (Fin g) ℂ)}

theorem ThetaReductionDomain.height_comparison_of_reduction_domain (hP : ThetaJetTranslationLaws) (hA : ThetaTransformationAlongForwardSteps) (hC : ThetaNonvanishingModuloHalfLattice) (hB : JetValueBound)
    (hE : JetFourierExpansionBound) (h : ThetaReductionDomain N R F) (hR : R ≠ 0) (hM : M ≠ 0) (h₄ : 4 ∣ N) (hN : N ∣ M) :
    TangentHeightComparison g N M (logHeightComparisonConstant (combinedCoordinateBound g M R)) := by
  have h₂ : Even M := even_iff_two_dvd.2 ((show 2 ∣ 4 by norm_num).trans (h₄.trans hN))
  refine tangentHeightComparison_of_bound hP hC hM (h₄.trans hN) fun L _ _ i Ω l χ u w α β hPos22 hχ hα hu hw => ?_
  have ha : CongruentModLattice M (scaledShiftPoint M l) 0 := reduces_to_zero_iff.2 ⟨l, rfl⟩
  obtain ⟨S, _, δ, card, mod, all⟩ := exists_finite_transformation_representatives hP hM h₂ hN ha χ
  have red : ∀ Ω, CellAssignment Ω → ∃ s ξ, periodMatrixOfCoords M ξ ∈ F ∧ ∃ c : ℂ, c ≠ 0 ∧
      thetaExpressionValue2 N M (scaledShiftPoint M l) χ (jets Ω) = c • thetaExpressionValue2 N M (scaledShiftPoint M l) χ ((δ s).transformedJets (periodMatrixOfCoords M ξ)) := fun Ω hPos22 => by
    obtain ⟨Ω', hF, st⟩ := h.reduce Ω hPos22
    obtain ⟨γ, h₁, h₃⟩ := hA g Ω Ω' hPos22 st
    obtain ⟨s, hs⟩ := all γ h₁
    obtain ⟨ξ, rfl⟩ := exists_period_coords_of_is_symm hM (h.siegelProof _ hF).1
    exact ⟨s, ξ, hF, hs _ (h.siegelProof _ hF) ▸ h₃.exists_ne_zero_stageSlot_eq_smul hP hPos22 (h.siegelProof _ hF)⟩
  have back : ∀ s Ω', CellAssignment Ω' → ∃ Ω, CellAssignment Ω ∧ ∃ c : ℂ, c ≠ 0 ∧
      thetaExpressionValue2 N M (scaledShiftPoint M l) χ ((δ s).transformedJets Ω') = c • thetaExpressionValue2 N M (scaledShiftPoint M l) χ (jets Ω) := fun s Ω' h' => by
    obtain ⟨Ω, h₁, h₃⟩ := (mod s).2 Ω' h'
    obtain ⟨c, hc, e⟩ := h₃.exists_ne_zero_stageSlot_eq_smul (N := N) (a := scaledShiftPoint M l) (χ := χ) hP h₁ h'
    exact ⟨Ω, h₁, c⁻¹, inv_ne_zero hc, by rw [e, inv_smul_smul₀ hc]⟩
  let X : System (Sym2 (Fin g)) (ThetaCoordinateIndex g N M) S (combinedCoordinateBound g M R) :=
    { domain := {ξ | CellAssignment (periodMatrixOfCoords M ξ)}
      reduced := {ξ | periodMatrixOfCoords M ξ ∈ F}
      value := fun s ξ => thetaExpressionValue2 N M (scaledShiftPoint M l) χ ((δ s).transformedJets (periodMatrixOfCoords M ξ))
      pos := by unfold combinedCoordinateBound; positivity
      hCard19 := by
        rw [Sym2.card, Fintype.card_fin]
        exact (Nat.choose_le_pow _ _).trans (Nat.le_add_left _ _)
      cardBound3 := card.trans (by unfold combinedCoordinateBound; omega)
      isOpen := isOpen_siegel_coords2
      isPreconnected := isPreconnected_siegel_coords
      hSiegel4 := fun ξ hξ => h.siegelProof _ hξ
      hPeriodShift := fun ξ hξ t ht => siegel_add_const hξ ht
      exists_bound_comp_null_form := fun s i => (hasBoundedFourierExpansion_stageSlot hP hE hM h₂ hN ha i).mono (by unfold combinedCoordinateBound; omega)
      conjugate := fun s s' ξ hξ => by
        obtain ⟨Ω, h₁, c, hc, e⟩ := back s _ hξ
        obtain ⟨Ω', h₃, h₅⟩ := (mod s').1 Ω h₁
        obtain ⟨d, hd, e'⟩ := h₅.exists_ne_zero_stageSlot_eq_smul (N := N) (a := scaledShiftPoint M l) (χ := χ) hP h₁ h₃
        obtain ⟨compositeMap, rfl⟩ := exists_period_coords_of_is_symm hM h₃.1
        exact ⟨compositeMap, h₃, c * d, mul_ne_zero hc hd, by rw [e, e', smul_smul]⟩
      reduce := fun s ξ hξ => by
        obtain ⟨Ω, h₁, c, hc, e⟩ := back s _ hξ
        obtain ⟨s', compositeMap, h₃, d, hd, e'⟩ := red Ω h₁
        exact ⟨s', compositeMap, h₃, c * d, mul_ne_zero hc hd, by rw [e, e', smul_smul]⟩
      lower := fun ξ hξ t ht => by
        have k := (h.hReduced17 _ hξ).shift hR (B := combinedCoordinateBound g M R) (by unfold combinedCoordinateBound; omega) ht
        refine ⟨k.isSiegel_of_lowerBound (by positivity), fun s => (norm_transformed_stageSlot_le hB hM hR k).trans ?_⟩
        refine (le_mul_of_one_le_right (Nat.cast_nonneg _)
          (h.one_le_scaled_stageSlot_norm (a := scaledShiftPoint M l) (χ := χ) (γ := δ s) hP hM h₂ hN hξ)).trans ?_
        rw [← mul_assoc, mul_comm (thetaValueBound g M R : ℝ)]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        exact_mod_cast show 2 ^ coordinateHeightExponent g * thetaValueBound g M R ≤ combinedCoordinateBound g M R by unfold combinedCoordinateBound; omega }
  have hNM := Nat.le_of_dvd (Nat.pos_of_ne_zero hM) hN
  have hb : M ^ (2 * g * (g + 2)) ≤ combinedCoordinateBound g M R := by unfold combinedCoordinateBound; omega
  obtain ⟨s, ξ, hξ, e⟩ := red Ω hPos22
  refine coordinate_log_height_comparison _ _ _ _ _ _ X (.inr ∘ .inr) (.inr ∘ .inl) (le_trans ?_ hb) (le_trans ?_ hb)
    (fun s ξ hξ c v hd => ?_) (fun b s ε hε => ?_) L i u w _ ⟨s, ξ, h.siegelProof _ hξ, e⟩ α β hα hu hw
  · simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_option]
    calc (N ^ g * N ^ g) ^ (g + 1) * (M ^ g * M ^ g) ≤ (M ^ g * M ^ g) ^ (g + 1) * (M ^ g * M ^ g) := by gcongr
      _ = _ := by ring
  · simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ← pow_add]
    exact Nat.pow_le_pow_right (Nat.pos_of_ne_zero hM) (by nlinarith)
  · have line : DifferentiableAt ℂ (fun t : ℂ => ξ + t • v) 0 := by fun_prop
    have hEventuallyAlongLine : ∀ᶠ t : ℂ in 𝓝 0, CellAssignment (periodMatrixOfCoords M (ξ + t • v)) :=
      line.continuousAt.eventually (isOpen_siegel_coords2.mem_nhds (by simpa using h.siegelProof _ hξ))
    refine eq_zero_of_period_matrix_eq_zero hM (h.eq_zero_of_product_deriv_proportional (a := scaledShiftPoint M l) (χ := χ) (γ := δ s) (c := c)
      hP hM h₂ hN hξ (period_matrix_is_symm v)
      (by simpa only [period_matrix_add_smul] using hEventuallyAlongLine) (fun b => ?_)
      (h.stageSlot_wronskian_ne_zero hP hA hC hM h₂ hN (h.siegelProof _ hξ)) fun j => by simp only [← period_matrix_add_smul]; exact hd j)
    have hAtBasePoint := (hE g M b none).choose_spec.1.analytic_on_nhd isOpen_siegel_coords2 _ hEventuallyAlongLine.self_of_nhds
    refine (hAtBasePoint.differentiableAt.comp 0 line).congr_of_eventuallyEq (hEventuallyAlongLine.mono fun t ht => ?_)
    simp only [← period_matrix_add_smul, Function.comp_apply, Option.elim, one_mul, (hP g _ ht _).1]
  · obtain ⟨r, hr⟩ := h.exists_im_trace_bound_of_ratio (a := scaledShiftPoint M l) (γ := δ s) hP hB hR hM h₂ hN hχ hε
    obtain ⟨K, k₁, k₂, k₃⟩ := h.compact r
    exact ⟨_, is_compact_period_preimage hM k₁, fun ξ hξ => k₂ _ hξ,
      fun ξ hξ => h.stageSlot_wronskian_ne_zero hP hA hC hM h₂ hN (k₂ _ hξ), fun ξ hξ k => k₃ _ hξ (hr _ hξ b k)⟩

theorem exists_computable_height_comparison : ComputableTangentComparison := by
  obtain ⟨N, R, h₁, h₂, h⟩ := exists_computable_reduction_domain
  refine ⟨N, fun g M => logHeightComparisonConstant (combinedCoordinateBound g M (R g)), h₁, computable_log_height_comparison.comp
    (computable_combinedCoordinateBound Computable.fst Computable.snd (h₂.comp Computable.fst)), fun g => ?_⟩
  obtain ⟨h₃, h₄, h₅, F, hF⟩ := h g
  exact ⟨h₃, h₄, hF.theta_nonvanishing_of_reduction theta_first_jet_translation_law exists_change_of_forward_steps h₃, fun M hM hN =>
    hF.height_comparison_of_reduction_domain theta_first_jet_translation_law exists_change_of_forward_steps exists_nonzero_theta_level_two jet_norm_le_of_reduced bounded_theta_coordinate_expansion h₅ hM
      ((show 4 ∣ 8 by norm_num).trans h₄) hN⟩

end PeriodLatticeRealization
