/- Reading edition
Extracts compatibility witnesses from auxiliary chart bounds and combines effective
numerical, local-chart, and auxiliary-chart witnesses to derive an explicitly bounded
spanning witness.
-/

import P.SpecialPoints.C.ChosenConstantsFromStatements
import P.PureShimura.S.SeparatedAutomorphicFormBounds

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura2.AlgebraicIdempotentExists.Q
open Matrix Complex Filter Topology PureShimura2.SubdataAndModularForms
open PureShimura2.EntrywiseAnalyticAt (domainActionMatrix tensor2 blockMinGram ProjectiveThetaImageInvariance)
open PureShimura2.EntrywiseAnalyticAt.P (arithmeticAction_mul_apply arithmeticAction_mem_of_terms finite_coord_valuations_below_one action_mul6 matrixPointMap_mem_polyGrowth base_point_mem_domain one_le_one_add_norm3)
open Z.Lower (isAut_unipotent_real)
theorem compat_bound_of_auxiliary_chart {n c : ℕ} (a : PureShimuraBounds2.EffectiveStabilizerBounds.C.uniformAuxiliaryChartBound n c) : PureShimuraBounds2.Setup6.rowSchedule (fun h : forAllBoundedDimensions SeparationBoundData => h n) c := ⟨a.1, fun D l ι q δ R k s x hx d0 d1 hStepCond hFinalCond sep hSep8 => by
  classical
  rw [← Finset.sum_image (f := fun y => √(rho2 D x y ^ k)) fun i _ j _ e => by_contra fun n =>
    d0.not_ge (((sep i).2 j n).trans_eq (by rw [e, domainDist_self]))]
  refine a.2 D l δ R k _ x hx d0 d1 hStepCond hFinalCond fun y m => ?_
  obtain ⟨i, hiMem, rfl⟩ := Finset.mem_image.1 m
  exact ⟨(sep i).1, hSep8 i hiMem, fun y' m' n => let ⟨j, _, e⟩ := Finset.mem_image.1 m'
    e ▸ (sep i).2 j fun z => n (z ▸ e)⟩⟩
end PureShimura2.AlgebraicIdempotentExists.Q
namespace PureShimura2.AlgebraicIdempotentExists.Q
open Matrix Complex Filter Topology Asymptotics Metric PureShimura2.SubdataAndModularForms
open Transfer4 (IsAdaptedPoint)
open W (domainComplexDimension)
open PureShimura2.EntrywiseAnalyticAt (domainActionMatrix tensor2 blockMinGram ProjectiveThetaImageInvariance)
open PureShimura2.EntrywiseAnalyticAt.P (relMatrix arithmeticAction_mul_apply arithmeticAction_one_apply arithmeticAction_mem_of_terms matrixPointMap_mem_polyGrowth base_point_mem_domain continuousOn_of_holomorphic2)
open Z.Lower (isAut_unipotent_real)
attribute [local irreducible] rho2 domainSeparation EntrywiseAnalyticAt.blockMinGram Datum2.idx5
theorem effective_spanning_bound_of_charts {rank7 : ℕ} (specLinear : PureShimuraBounds2.ScaleAtLeast65536 rank7) (cn : ProjectiveThetaImageInvariance) (modelDim2 : ModelDimensionFormula) (height_bound_of_offdiag : FunctionalTranscendence.PeriodCoordinateTopology) {n c₀ c₁ c₂ : ℕ} (_ : c₀ ≤ rank7) (_ : c₁ ≤ rank7) (_ : c₂ ≤ rank7)
    (nu : PureShimuraBounds2.EffectiveStabilizerBounds.C.numericalBound n c₀) (localCharts_of_scaled_bounds : PureShimuraBounds2.EffectiveStabilizerBounds.C.scaledLocalChartBound n c₁) (ta : PureShimuraBounds2.EffectiveStabilizerBounds.C.uniformAuxiliaryChartBound n c₂) : ∃ c ≤ PureShimuraBounds2.A 12 rank7, PureShimuraBounds2.EffectiveStabilizerBounds.C.eventuallyPeriodicConst n c := by
  classical
  obtain ⟨p0, nu⟩ := nu
  obtain ⟨p1, localCharts_of_scaled_bounds⟩ := localCharts_of_scaled_bounds
  obtain ⟨p2, ta⟩ := compat_bound_of_auxiliary_chart ta
  obtain ⟨H, hH⟩ : ∃ H : ℕ, H = 2 ^ c₀ * (c₂ * 2 ^ c₂) := ⟨_, rfl⟩
  refine ⟨4 * (256 * H ^ 3 * c₂ * c₁) + c₀ * c₂ * 2 + 2, by subst hH; exact by repeat' first | exact PureShimuraBounds2.Setup6.standardProductBasis ‹_› | exact PureShimuraBounds2.Setup6.up ‹_› | exact PureShimuraBounds2.Setup6.constantLift specLinear (by decide) | with_reducible first | apply PureShimuraBounds2.Setup6.ad specLinear | apply PureShimuraBounds2.Setup6.segmentProfile specLinear | apply PureShimuraBounds2.Setup6.scale2 specLinear | apply PureShimuraBounds2.Setup6.toPoint2 specLinear, fun D Γ M Z Ξ l lv hSep8 j k hk => ?_⟩
  have N : IsPlaneNorm c₀ D := fun x a y b => let ⟨u1, hLeMul3, hMemCover2, u4, _⟩ := nu D l x a y b
    ⟨u1, hLeMul3, hMemCover2, ((modelDim2 D y b).2.2.1 x a).2.2.1, u4⟩
  have hXiPoint := fun y : Ξ => (hSep8 y y.2).1
  have : ∀ y : Ξ, ∃ β χ, SubdataAndModularForms.LocalAlgebraicChart c₁ D 1 y.1 (d := domainComplexDimension D) β χ := fun y => by
    obtain ⟨d, -, e, h⟩ := localCharts_of_scaled_bounds D l 1 y ⟨⟨⟨by simp, by simp⟩, fun y q => by rwa [one_mulVec]⟩, mul_one _, one_mulVec _, hXiPoint y⟩
    obtain rfl := e rfl
    exact h
  choose β χ ch using this
  obtain ⟨m, g, m0, m1, hg⟩ := exists_bounded_coeffs_det_ne_zero j
  have hCombinedBoundLeK : (4 * (256 * H ^ 3 * c₂ * c₁) + c₀ * c₂ * 2) * ((Z + 2) ^ 2 * (j + 1)) ≤ k := by
    rw [pow_add, mul_assoc] at hk
    exact (Nat.mul_le_mul_right _ (Nat.lt_pow_self (by omega)).le).trans hk
  have hDoubleProdLeK : c₀ * c₂ * 2 ≤ k := (le_add_self.trans (Nat.le_mul_of_pos_right _ (by positivity))).trans hCombinedBoundLeK
  have hScaledProdLeQuarterK : 256 * H ^ 3 * c₂ * c₁ * ((Z + 2) ^ 2 * (j + 1)) ≤ k / 4 := (Nat.le_div_iff_mul_le four_pos).2
    (le_trans (le_of_eq_of_le (by ring) (Nat.mul_le_mul_right _ le_self_add)) hCombinedBoundLeK)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one.2 (lt_of_lt_of_le (by positivity) hDoubleProdLeK)
  have c1 : (1 : ℝ) ≤ c₁ := Nat.one_le_cast.2 p1
  have hOneLeM : (1 : ℝ) ≤ m := Nat.one_le_cast.2 m0
  have A1 := one_le_pow₀ (n := c₀) (one_le_two (α := ℝ))
  have hOneLePMulPow := one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.2 p2) (one_le_pow₀ (n := c₂) (one_le_two (α := ℝ)))
  replace hH : (H : ℝ) = 2 ^ c₀ * (c₂ * 2 ^ c₂) := by exact_mod_cast hH
  have hZNonneg : (0 : ℝ) ≤ Z := Z.cast_nonneg
  obtain ⟨ε, ε0, hEpsNormalization⟩ : ∃ ε : ℝ, 0 < ε ∧ 4 * H * (Z + 2) * ε = 1 := ⟨_, by rw [hH]; positivity, mul_inv_cancel₀ (by rw [hH]; positivity)⟩
  have h1 : H * ε * (Z + 2) = 1 / 4 := by linarith
  have h2 : 2 ^ c₀ * ε ≤ H * ε := mul_le_mul_of_nonneg_right (hH ▸ le_mul_of_one_le_right (by positivity) hOneLePMulPow) ε0.le
  have h3 := le_mul_of_one_le_left ε0.le A1
  have h4 : H * ε ≤ 1 / 8 := by nlinarith
  let a : (Fin (domainComplexDimension D) → Fin j) → Fin (domainComplexDimension D) → ℂ := fun I l => (ε / (2 * m) : ℝ) • g (I l)
  have a1 : ∀ I, ‖a I‖ ≤ ε := fun I => (pi_norm_le_iff_of_nonneg ε0.le).2 fun l => (norm_smul _ _).trans_le (by
    rw [Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left (hg _).1 ε0.le)
  have a2 := fun I => mem_ball_zero_iff.2 ((a1 I).trans_lt (show ε < 1 by linarith))
  have hChiPoint := fun y I => ((ch y).pt _ (a2 I)).1.1
  have dl : ∀ y I, domainSeparation D y.1 (χ y (a I)) ≤ ε ^ 2 := fun y I => le_trans (by simpa only [(ch y).jet_block_map_eq_top.1, zero_sub, norm_neg] using
    (((ch y).pt 0 (mem_ball_self one_pos)).2.2 _ (a2 I)).2) (pow_le_pow_left₀ (norm_nonneg _) (a1 I) 2)
  have d1 : (ε / (2 * m)) ^ 2 / c₁ ≤ ε ^ 2 := (div_le_self (by positivity) c1).trans
    (pow_le_pow_left₀ (by positivity) (div_le_self ε0.le (by linarith)) 2)
  have e1 : ε ^ 2 ≤ 1 := pow_le_one₀ ε0.le (by linarith)
  let e := (Fintype.equivFinOfCardEq (α := Ξ × (Fin (domainComplexDimension D) → Fin j)) (n := Ξ.card * j ^ complexDimension2 D.L D.y₀) (by simp)).symm
  obtain ⟨f, hFProp, hf⟩ := exists_coeff_bound_of_separated cn modelDim2 height_bound_of_offdiag N p0 (ta D l) p2 lv.2.2.2 (P := fun i => χ (e i).1 (a (e i).2)) (fun _ => hChiPoint _ _)
    (by positivity) (d1.trans e1) (fun i i' γ q l => by
      rw [← e.injective.eq_iff]
      generalize e i = u at l ⊢
      generalize e i' = u' at l ⊢
      obtain ⟨⟨y, I⟩, y', I'⟩ := u, u'
      have hLevelAux := isAut_unipotent_real (lv.2.2.2 q)
      have t1 := N.dist_quasi_triangle_of_near (z := act2 γ y') (hXiPoint y) (hChiPoint y I) ((dl y I).trans e1)
      have t2 := N.dist_quasi_triangle_of_near (z := act2 γ y') (hChiPoint y I) (arithmeticAction_mem_of_terms hLevelAux (hChiPoint y' I')) (l.le.trans (d1.trans e1))
      rw [dist_action_eq_of_isAut cn hLevelAux, (N _ (hXiPoint y') _ (hChiPoint y' I')).2.2.2.1] at t2
      obtain ⟨rfl, z⟩ := (hSep8 y y.2).2 y' y'.2 γ q (lt_of_le_of_lt (mul_le_mul_of_nonneg_left (domainDist_eq_quadratic.symm.trans_le <| show _ ≤ 10 * (H * ε) ^ 2 from
        calc _ ≤ 2 * (1 * 1 * ε ^ 2) + 2 * (2 ^ c₀ * (2 * (1 * ε ^ 2) + 2 * (2 ^ c₀ * ε ^ 2))) := t1.trans (by
              simp only [one_mul]
              gcongr
              exacts [dl y I, t2.trans (by gcongr; exacts [l.le.trans d1, dl y' I'])])
          _ ≤ 2 * (2 ^ c₀ * 2 ^ c₀ * ε ^ 2) + 2 * (2 ^ c₀ * (2 * (2 ^ c₀ * ε ^ 2) + 2 * (2 ^ c₀ * ε ^ 2))) := by gcongr
          _ = 10 * (2 ^ c₀ * ε) ^ 2 := by ring
          _ ≤ _ := by gcongr) hZNonneg) (by nlinarith [mul_le_mul h4 (show H * ε * Z ≤ 1 / 4 by linarith) (by positivity) (by norm_num)]))
      obtain rfl := Subtype.ext z
      refine ⟨Prod.ext rfl (funext fun r => by_contra fun n => l.not_ge ?_), rfl⟩
      rw [arithmeticAction_one_apply, div_le_iff₀' (by positivity)]
      refine le_trans (pow_le_pow_left₀ (by positivity) (le_trans ?_ (norm_le_pi_norm _ r)) 2) (((ch y').pt _ (a2 I)).2.2 _ (a2 I')).1
      rw [Pi.sub_apply, ← smul_sub, norm_smul, Real.norm_of_nonneg (by positivity)]
      exact le_mul_of_one_le_right (by positivity) ((hg _).2 _ n)) hDoubleProdLeK (by
      have u1 : (m : ℝ) ^ 2 ≤ 2 * (j + 1) := by exact_mod_cast m1
      have hLeMul3 : c₂ * 2 ^ c₂ ≤ (H : ℝ) := hH ▸ le_mul_of_one_le_left (by positivity) A1
      rw [div_pow, div_div, ← mul_div_assoc, le_div_iff₀ (by positivity)]
      calc _ = 8 * (c₂ * 2 ^ c₂) * c₂ * c₁ * m ^ 2 * (1 : ℝ) ^ 2 := by ring
        _ ≤ 8 * H * c₂ * c₁ * (2 * (j + 1)) * (4 * H * (Z + 2) * ε) ^ 2 := by rw [hEpsNormalization]; gcongr
        _ = (256 * H ^ 3 * c₂ * c₁ * ((Z + 2) ^ 2 * (j + 1)) : ℕ) * ε ^ 2 := by push_cast; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.2 hScaledProdLeQuarterK) (by positivity))
  refine ⟨f, hFProp, fun b o => norm_le_zero_iff.1 ?_⟩
  have := (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ ‖b‖ * (1 / 8) + ‖b‖ / 2)).2 fun i => ((hf b).2 i).trans (add_le_add
    ((norm_le_of_vanishingOrder_in_chart cn modelDim2 height_bound_of_offdiag N (hXiPoint _) (ch _) (EntrywiseAnalyticAt.P.adjustedPlaceLogSum _ fun i => (relMatrix D).smul_mem (hFProp i).1 (b i)) (hf b).1 (o _ (e i).1.2)
      (mem_ball_zero_iff.1 (a2 _))).trans ((mul_assoc _ _ _).trans_le (mul_le_mul_of_nonneg_left (le_trans ?_ h4)
        (norm_nonneg _)))) le_rfl)
  · linarith [norm_nonneg b]
  have u := mul_le_mul_of_nonneg_left (a1 (e i).2) (zero_le_one.trans A1)
  exact (mul_le_mul_of_nonneg_left ((pow_le_of_le_one (by positivity) (by linarith) k.succ_ne_zero).trans u)
    (by positivity)).trans_eq (by rw [hH]; ring)
end PureShimura2.AlgebraicIdempotentExists.Q
