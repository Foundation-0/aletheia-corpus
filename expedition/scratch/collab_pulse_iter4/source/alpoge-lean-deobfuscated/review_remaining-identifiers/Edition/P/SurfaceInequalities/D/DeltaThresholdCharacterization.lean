/- Reading edition
States that the delta-threshold characterization follows from trace pairing with
derivations, box estimates, point bounds and the leading-space description.
-/

import P.SurfaceInequalities.P.ParameterSetWeightsAndVolume
import P.SurfaceInequalities.R.ResidueValueAtPlace

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.CyclicGraphData.IsAdmissible9

open Module ValuedFunctionFields IntermediateField HasDefinableGraph HasBoundedFibers Filter Coordinates4 Val
open scoped Classical NNReal

theorem delta_threshold_characterization_holds (hTracePairing : TracePairingAndDerivation) (hInterp9 : HasDefinableGraph.BoxEstimates) (hPointBounds4 : PointBounds2) (co : LeadingSpaceDescription) : DeltaThresholdCharacterization := by
  intro S k K _ _ _ _ D hD v hvSpec h1 ν n
  obtain ⟨c1, c2, hCo⟩ := co S k K D hD v hvSpec ν n
  choose ξ hξ using (hTracePairing k K D.X S.s D.b hD.branch).1
  obtain ⟨m1, hRhoInvMul, hHeightExists, hMul, hStep⟩ := mem_three_point_weights S.n₀ S.n₁
  have bas := (hD.cell ν).2.2
  let d (w : ℕ) : ℝ := distortionFactor v (evaluationMatrix3 D.Q (D.G ν w)) (wt v D.b D.toAuxiliaryCoordinates.ξ w)
  have key (w) (hw : w ∈ auxiliaryWeights S.n₀ S.n₁) : 1 ≤ d w ∧ (∀ δ, d w ≤ Real.exp δ → LocalCondition2 v D.X D.b w (D.G ν w) δ) ∧
      (LocalCondition2 v D.X D.b w (D.G ν w) 0 → d w = 1) := by
    obtain ⟨hLowLeft, hLowRight⟩ := mem_weights_bounds hD.low.2.1 hD.low.2.2.1 hw
    obtain ⟨p1, -, p2⟩ := hPointBounds4 k K D.X S.s D.b hD.branch S.L w S.M D.Q _ (D.G ν w) (by omega) (hD.vanishing_weights.1.mono hLowRight)
      hD.progressionPlaces.1 (IsSectionBasis.mem_of_inputs (bas w hw))
    obtain ⟨p2, hp⟩ := p2 v
    replace hp := hp hvSpec h1
    have pos (j) : 0 < wt v D.b D.toAuxiliaryCoordinates.ξ w j := (p2 j).elim fun c h => (v.pos h.1).trans_eq h.2.symm
    obtain ⟨-, -, r1, -, r2⟩ := (hInterp9.augmentedJacobian4 k _ _ (evaluationMatrix3 D.Q (D.G ν w))).2 v _ fun j => (pos j).le
    obtain ⟨d1, d2⟩ := hInterp9.coeff_bounds k _ _ v (evaluationMatrix3 D.Q (D.G ν w)) (wt v D.b D.toAuxiliaryCoordinates.ξ w) hvSpec fun j => (p2 j).imp fun _ h => h.2
    refine ⟨r1, fun δ h => ⟨(bas w hw).2, fun a => ?_⟩, fun h => (d2 fun a => ?_).2⟩
    · obtain ⟨a1, a2⟩ := d1 (r2 (p1 (bas w hw).1) pos) a
      rw [hp]
      exact ⟨a1.trans (mul_le_mul_of_nonneg_right h (Real.iSup_nonneg fun j => mul_nonneg (v.nonneg _) (pos j).le)),
        a2.trans (mul_le_mul_of_nonneg_right h (Real.iSup_nonneg fun j => v.nonneg _))⟩
    · have := h.2 a
      rw [hp, Real.exp_zero, one_mul, one_mul] at this
      exact le_antisymm this.2 this.1
  have e : (D.branchCoordinates ν).delta v (wt v D.b D.toAuxiliaryCoordinates.ξ) =
    Real.log (d 2 * d S.n₀ * d S.n₁ * d (2 * S.n₀ + S.n₁ - 1) * d (2 * S.n₀ + S.n₁ + 1)) := rfl
  have op (t : ℝ) (ht : 0 ≤ t) : (∀ η ∈ quadraticMultiplierSet v D.X S.n₀ S.n₁ (D.G ν) (D.q ν) n, ∀ a, v (pair2 D.X D.b (D.u a) η) ≤ t) ↔
      ∀ a, weightedCramerRatio v ((D.branchCoordinates ν).augmentedMinorMatrix2 n) ((D.branchCoordinates ν).diagramColumnWeight v n) ((D.branchCoordinates ν).p a) ≤ t := by
    have lin (a) (c : Fin (dim S.g 2) → k) : pair2 D.X D.b (D.u a) (∑ i, c i • D.G ν 2 i) = ∑ i, c i * (D.branchCoordinates ν).p a i := by
      rw [← hξ _ _ (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (IsSectionBasis.mem_of_inputs (bas 2 m1) i)), map_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [map_smul, hξ _ _ (IsSectionBasis.mem_of_inputs (bas 2 m1) i)]; rfl
    have o := (hInterp9.approximation4 k _ _ v _ _ hvSpec c1).2 c2
    refine ⟨fun h a => (o _ t ht).mp fun c hc => lin a c ▸ h _ ((hCo _).mpr ⟨c, hc, rfl⟩) a, fun h η hη a => ?_⟩
    obtain ⟨c, hc, rfl⟩ := (hCo η).mp hη
    exact lin a c ▸ (o _ t ht).mpr (h a) c hc
  have hKeyBase := (key _ m1).1
  have hKeyRhoInv := (key _ hRhoInvMul).1
  have hKeyHeight := (key _ hHeightExists).1
  have hKeyMul := (key _ hMul).1
  have hKeyStep := (key _ hStep).1
  have hProdFive {a₁ a₂ a₃ a₄ a₅ : ℝ} (h₁ : 1 ≤ a₁) (h₂ : 1 ≤ a₂) (h₃ : 1 ≤ a₃) (h₄ : 1 ≤ a₄) (h₅ : 1 ≤ a₅) :
      a₁ ≤ a₁ * (a₂ * a₃ * (a₄ * a₅)) := le_mul_of_one_le_right (by linarith)
    (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h₂ h₃) (one_le_mul_of_one_le_of_one_le h₄ h₅))
  have t0 : (0 : ℝ) < max 1 (⨆ a, weightedCramerRatio v ((D.branchCoordinates ν).augmentedMinorMatrix2 n) ((D.branchCoordinates ν).diagramColumnWeight v n) ((D.branchCoordinates ν).p a)) :=
    lt_max_of_lt_left one_pos
  refine ⟨e ▸ Real.log_nonneg (by linarith [hProdFive hKeyBase hKeyRhoInv hKeyHeight hKeyMul hKeyStep]), Real.log_nonneg (le_max_left _ _),
    fun δ hδ => ⟨(hD.cell ν).1, fun w hw => (key w hw).2.1 _ (le_trans ?_ (Real.exp_le_exp.mpr hδ)),
    (op _ (Real.exp_pos _).le).mpr fun a => ?_⟩, fun θ hθ h => ⟨?_, ?_⟩⟩
  · rw [e, Real.exp_log (by positivity)]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl
    exacts [by linarith [hProdFive hKeyBase hKeyRhoInv hKeyHeight hKeyMul hKeyStep], by linarith [hProdFive hKeyRhoInv hKeyBase hKeyHeight hKeyMul hKeyStep], by linarith [hProdFive hKeyHeight hKeyRhoInv hKeyBase hKeyMul hKeyStep],
      by linarith [hProdFive hKeyMul hKeyRhoInv hKeyHeight hKeyBase hKeyStep], by linarith [hProdFive hKeyStep hKeyRhoInv hKeyHeight hKeyMul hKeyBase]]
  · rw [LaurentFiltrations.logMaxPairingNorm, Real.exp_log t0]
    exact le_max_of_le_right (le_ciSup_of_le (Finite.bddAbove_range _) a le_rfl)
  · rw [e, (key _ m1).2.2 (h.controlled_approx_of_same_point _ m1), (key _ hRhoInvMul).2.2 (h.controlled_approx_of_same_point _ hRhoInvMul), (key _ hHeightExists).2.2 (h.controlled_approx_of_same_point _ hHeightExists),
      (key _ hMul).2.2 (h.controlled_approx_of_same_point _ hMul), (key _ hStep).2.2 (h.controlled_approx_of_same_point _ hStep)]
    simp
  · rw [LaurentFiltrations.logMaxPairingNorm, Real.log_le_iff_le_exp t0]
    exact max_le (Real.one_le_exp hθ) (Real.iSup_le ((op _ (Real.exp_pos _).le).mp h.op) (Real.exp_pos _).le)

end ArithmeticCore.BogomolovMiyaokaYauTheory.CyclicGraphData.IsAdmissible9
