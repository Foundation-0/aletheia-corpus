/- Reading edition
Combines cell assignment covers, eigenstructure bounds and the effective tail flow to
prove exponential tail decay of weighted modular form norms away from small points.
-/

import P.PureShimura.S.ScaledTraceProjectionAssembly
import P.SpecialPoints.B.BoundedWitnessBlocksForData
import P.PureShimura.E.EffectiveTailFlowProof
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PureShimuraBounds2.WeightedTensor.Sc]
set_option autoImplicit false
noncomputable section
namespace PureShimura2.SubdataAndModularForms.H
open Matrix Complex Filter Topology
open W (norm2 realSquareMatrix reindexRat hasBoundedDenominator IsReduced2 IsTrivialOn)
open EntrywiseAnalyticAt (blockMinGram tensor2 domainActionMatrix ProjectiveThetaImageInvariance hasFamilySizeWithAdvice Control BoundedEquationFamily)
open N (isAutomorphismMatrix movesTo)
open N.ComplexStructureProjections (BoundedEntries HasPolynomialCoordinates analyticAtSubalgebra vector_mem_analyticAt_iff)
open EntrywiseAnalyticAt.Y (chosenPoint movesTo_movedPoint sigma_equivariant chosenPoint_eq rational_action_mul isAutomorphism_e2_shift blockMinGram_mul_norm_sq_eq e2_zero3 matrixPointMap_mem_subalgebra eq_mulVec_of_movesTo_real analyticAt_comp_holomorphic indicatorWeight)
open EntrywiseAnalyticAt.P (finite_coord_valuations_below_one integral_automorph_props base_point_mem_domain)
open U
open scoped N.NilpotentOrbitDegeneration
theorem tail_decay_of_cells (u : CellAssignmentCover) (hAux54 : CellEigenstructureBounds) (qx : periodicDecayBound) : ModularFormTailDecay := fun n => by
  obtain ⟨c₂, -, hAux54⟩ := hAux54 n
  obtain ⟨c₃, -, ry⟩ := effective_tail_flow_holds n
  obtain ⟨c₀, u⟩ := u n
  obtain ⟨c, u⟩ := u (c₂ + (c₃ + 4)) n
  refine ⟨c, fun D X l s d Γ Y t B k κ f v a tt ⟨q, q0, hqBound, hqProp⟩ hInput hf b y m hmAux => ?_⟩
  obtain ⟨𝒯, -, u⟩ := u D (X + Y + B + k + κ) l s (d.trans (by exact_mod_cast (by omega : X ≤ X + Y + B + k + κ))) l
  obtain ⟨T, -, t1, t2, x, h, S⟩ := u y m.1
  have r := rational_aut_has_family_property a
  have htWitness : hasBoundedDenominator T t := ⟨q, q0, by omega, hqProp⟩
  have e := mulVec_fix_of_cell_assignment (by omega) S r.1 htWitness m.2
  obtain ⟨P, b', ψ, -, K, hPsiProp⟩ := exists_reduction_data2 S
  have ex : realSquareMatrix t *ᵥ x = x := by
    have := automorphism_fixes_flow_point (h := -h) r.1 (by rw [mulVec_neg, e]) m.2
    rwa [hPsiProp, eq_of_comp_equiv_symm_eq] at this
  obtain ⟨s', τ, κ', F, -⟩ := L.analytic_frame_coordinates_exist _ D.L x (L.mem_periods_of_mem_domain K.1) h ((L.lie_domain_chart_structure D x K.1).2.1.ge S.pt.2.2.1)
  have s0 : 0 < s' := Nat.pos_of_ne_zero fun z => hmAux (by
    subst z
    rw [S.pt.2.2.2, F.sum.trans (Fin.sum_univ_zero _), L.ad_zero, NormedSpace.exp_zero, one_mulVec]
    exact K.squareThickening (by exact_mod_cast t2))
  obtain ⟨a', j, n1, hjProp⟩ := (hAux54 D l T _ y x h s' τ κ' (by omega) S F).2.2.2 t s0 r tt htWitness ex e
  have hKAux := K.2.1
  have hTSqPos : (0 : ℝ) < T ^ 2 := by positivity
  obtain ⟨β, p, p1, p2, -, hBetaAux⟩ := ry D l a' j (T ^ 2) y m.1 hTSqPos (by
    rw [pow_add, mul_assoc, mul_le_iff_le_one_right (by positivity), pow_add] at hjProp
    rw [← pow_mul]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (natCast_le_pow2 le_rfl hKAux) (by positivity))
      (domainPairMatrix_eq_quadForm y _ ▸ (height_bound_of_offdiag m.1).nonneg8 _)).trans hjProp)
  replace hBetaAux : ∀ z : ℂ, -2 * T ^ 2 < z.im → movesTo D (G a' (Pi.single j 1) z) y (β z) ∧
      blockMinGram D (β z) * ‖D.idx5 (G a' (Pi.single j 1) z) y‖ ^ 2 = p z.im * blockMinGram D y := fun z h => by rw [flow_single_eq]; exact hBetaAux z h
  clear hAux54 ry u
  obtain ⟨γ, g1, hGammaProp⟩ := exists_congruence_power_eq a' j
  obtain ⟨w, hPowPos, hPowLeIndex, hPowMemLeft, hPowMemRight⟩ := Subgroup.exists_pow_mem_of_relIndex_ne_zero v.2.1.ne' g1
  have cm : ∀ z, Commute ((realSquareMatrix t).map ofReal) (G a' (Pi.single j 1) z) := fun z => by
    have k : Commute ((realSquareMatrix t).map ofReal) (D.complexAdjoint (frameZeroSet (a'.N j))) := by
      rw [Commute, SemiconjBy, N.ComplexStructureProjections.ad_ofReal_eq_map, ← map_ofReal_mul4, ← map_ofReal_mul4, r.1.2, show realSquareMatrix t *ᵥ _ = _ from n1]
    rw [eq_quadratic_exp, frameVariable_single]
    exact ((Commute.one_right _).add_right (k.smul_right _)).add_right (((k.pow_right 2).smul_right _).smul_right _)
  have fx : ∀ z : ℂ, -2 * T ^ 2 < z.im → β z ∈ IsTrivialOn D (realSquareMatrix t) := fun z hz => ⟨(hBetaAux z hz).1.1, by
    have k := ((dist_sq_le_of_segment D).2.1 _ r).2
    have A := (rational_action_mul idealUnit m.1 (isAut_flow _ _ z) (hBetaAux z hz).1 (isAut_map_ofReal r.1)).1 (k _ (hBetaAux z hz).1.1)
    have B := k y m.1
    rw [m.2] at B
    rw [cm, ← rational_action_mul idealUnit m.1 (isAut_map_ofReal r.1) B (isAut_flow _ _ z)] at A
    exact (chosenPoint_eq idealUnit m.1 (isAut_flow _ _ z) A).symm.trans (chosenPoint_eq idealUnit m.1 (isAut_flow _ _ z) (hBetaAux z hz).1)⟩
  have hGammaPowComm : queryKey (γ ^ w) * t = t * queryKey (γ ^ w) := Matrix.ext fun i i' => by
    have := congrFun₂ (hGammaProp w ▸ cm _ : Commute ((realSquareMatrix t).map ofReal) (domainActionMatrix D (γ ^ w))).eq i i'
    simp only [mul_apply, map_apply, realSquareMatrix, domainActionMatrix, queryKey, ofReal_ratCast] at this ⊢
    refine Rat.cast_injective (α := ℂ) ?_
    simpa only [Rat.cast_sum, Rat.cast_mul, Rat.cast_intCast] using this.symm
  have hPowNonneg := pow_nonneg (blockMinGram_pos m.1).le k
  have key : ∀ z : ℂ, -2 * T ^ 2 < z.im → ‖slashAction2 a' (Pi.single j 1) k f y z * √(blockMinGram D y ^ k)‖ ^ 2 * p z.im ^ k ≤ 1 := fun z hz => by
    rw [norm_mul, norm_real, mul_pow, Real.norm_eq_abs, sq_abs, Real.sq_sqrt hPowNonneg, mul_assoc, ← mul_pow, mul_comm (blockMinGram D y),
      ← (hBetaAux z hz).2, finiteness_branch_of_auxiliary_results m.1 (hBetaAux z hz).1, norm_slash_sq_eq m.1 (hBetaAux z hz).1]
    exact pow_le_one₀ weightedNorm_nonneg2 (b _ (fx z hz))
  have w' : (0 : ℝ) < 6 * w := by positivity
  have Q := qx (fun z => slashAction2 a' (Pi.single j 1) k f y z * √(blockMinGram D y ^ k)) (T ^ 2) (6 * w) (Real.exp k) hTSqPos w'
    (fun z hz => ((analyticAt_slash m.1 (hBetaAux z hz).1 hf.1.1).differentiableAt.mul_const _).differentiableWithinAt)
    (fun z hz => congrArg (· * _) (slash_periodic m.1 (hBetaAux z hz).1 (isAut_of_mem_congruence hPowMemRight) (hGammaProp w) (hf.2 _ hPowMemLeft hGammaPowComm _ (fx z hz))))
    (fun z hz => by
      have k1_2 := key z (by linarith)
      rw [hz] at k1_2
      have k2 := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) p2 k) (sq_nonneg _)).trans k1_2
      rw [one_div, inv_pow, mul_inv_le_iff₀ (by positivity), one_mul] at k2
      refine (abs_le_of_sq_le_sq' (k2.trans ?_) (Real.exp_pos _).le).2
      rw [← Real.exp_one_pow, pow_right_comm]
      exact pow_le_pow_left₀ zero_le_two (by nlinarith [Real.add_one_le_exp 1]) k)
    (by
      have l1 : Tendsto (fun z : ℂ => p z.im ^ k) (comap im atTop) atTop := (tendsto_pow_atTop hInput.ne').comp (p1.comp tendsto_comap)
      refine squeeze_zero_norm' (a := fun z : ℂ => √((p z.im ^ k)⁻¹)) ?_ (by
        simpa only [Real.sqrt_zero, Pi.inv_apply] using l1.inv_tendsto_atTop.sqrt)
      filter_upwards [l1.eventually_gt_atTop 0, (tendsto_comap (f := im)).eventually_gt_atTop (-2 * T ^ 2)] with z hOneLeZ2 dvd_of_hat_eq_zero
      exact Real.le_sqrt_of_sq_le (by rw [inv_eq_one_div, le_div_iff₀ hOneLeZ2]; exact key z dvd_of_hat_eq_zero))
  rw [slash_zero_eq _ _ m.1, norm_mul, norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), ← Real.exp_add] at Q
  refine Q.trans (Real.exp_le_exp.2 ?_)
  have k1_2 : (k : ℝ) + κ ≤ T := by exact_mod_cast (by omega : k + κ ≤ T)
  have k2 : (w : ℝ) ≤ T := by exact_mod_cast (by have := hPowLeIndex.trans v.2.2; omega : w ≤ T)
  have : (k : ℝ) + κ ≤ 2 * Real.pi * T ^ 2 / (6 * w) := (le_div_iff₀ w').2 (by
    nlinarith [mul_le_mul k1_2 k2 w.cast_nonneg T.cast_nonneg, mul_le_mul_of_nonneg_right Real.pi_gt_three.le hTSqPos.le])
  linarith
theorem tail_decay_reduction_holds : TailDecayReduction := fun _ u _ r q _ => tail_decay_of_cells u r q
end PureShimura2.SubdataAndModularForms.H
