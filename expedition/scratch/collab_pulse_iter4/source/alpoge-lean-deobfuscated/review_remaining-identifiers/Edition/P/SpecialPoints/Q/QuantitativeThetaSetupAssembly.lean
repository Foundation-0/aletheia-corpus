/- Reading edition
Bounds the complexity of scaled theta pairs and their concatenation, then combines
geometric and arithmetic estimates to construct bounded theta setup data.
-/

import P.SpecialPoints.E.EffectiveChartMatrixWitnesses
import P.SpecialPoints.T.ThetaSetupBoundCalculus
import P.PureShimura.A.AutomorphicFormsAndChartDerivations

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace PureShimuraBounds2.ThetaChartSetup.FrameCountingBounds
open Matrix PureShimura2 PureShimura2.Datum2 MvPolynomial PureShimuraBounds2.K
variable {D : Datum2} {R a b k r r' M M' : ℕ} {F : ℕ → ℕ}

theorem chart_bound_mono {c : scaleFactor5.LocalAlgebraicChart D} (h : HeightSizeComparisons.hgLe2 D c a) (l : a ≤ b) : HeightSizeComparisons.hgLe2 D c b :=
  have l' : (a : ℝ) ≤ b := Nat.cast_le.2 l
  ⟨⟨h.sz.1.trans l', fun i p => (h.sz.2 i p).imp (·.trans l') (·.trans l')⟩, fun y u => ⟨(h.shiftedVertexProduct y u).1.trans l', fun v w => (h.shiftedVertexProduct y u).2 v
    (Metric.closedBall_subset_closedBall (inv_anti₀ (ValuationMatrixBounds.growth_pos (b := a) (y := y)) (ValuationMatrixBounds.growth_mono l)) w)⟩,
    let ⟨e, Ψ, p, q, s, t, u⟩ := h.mid; ⟨e, Ψ, p, q, s, t, fun i j => (u i j).imp (·.trans l') (·.trans l')⟩⟩
theorem wt {η : Vec2 D.n ℝ → Fin r → ℂ} (h : scaleFactor5.ExpansionTermIndex M k η) : HasLocalProductExpansion.LaurentPoly D M η k := ⟨h.2.1, fun j f => ⟨h.2.2.2.2 j f, fun ⟨_, p, q⟩ =>
  ModelValuationsAndHeights.K.homogeneous_congr (ModelValuationsAndHeights.K.homogeneous_eval_weighted (wt := 1) (fun o => (mul_one k).symm ▸ h.2.2.1 o) p) q⟩⟩
theorem frameRelation_refl (D : Datum2) : SymplecticGrowth D D 1 0 := ⟨fun x => by simp, ⟨by ext i j; simp [ad, Matrix.mul_apply],
  le_bot_iff.1 (Submodule.span_le.2 (by
    rintro _ ⟨x, -, y, h, rfl⟩
    rw [(Submodule.mem_bot ℚ).1 ((show D.partner 0 ≤ ⊥ from sInf_le ⟨fun x _ z u => by
      rw [(Submodule.mem_bot ℚ).1 u, Matrix.mulVec_zero]; exact zero_mem _, zero_mem _⟩) h), Matrix.mulVec_zero]
    exact zero_mem _))⟩, fun y u => by rwa [realMatrix, Matrix.map_one _ Rat.cast_zero Rat.cast_one, Matrix.one_mulVec, add_zero]⟩
theorem scaled_theta_pairs_complexity {S : Scheme2} (nm : ExplicitInequalities2 F S) (h : isBoundedDatum D R) (l : logT M R) (l' : logT M' R) : coeffBound2 (F R) (scaledThetaPairs D.X ((S.C D).θ M) ((S.C D).θ M')) := by
  have hOneLeR : 1 ≤ R := l.1.trans_le l.2.2
  have d := nm.inducedMap D D 1 0 M M' R h h l l' (fun i j => by
    rw [Matrix.one_apply]
    split_ifs
    exacts [by simpa using AlgebraicHeight.of_int_cast_abs_le (K := ℚ) (c := 1) (by simpa using hOneLeR) hOneLeR, AlgebraicHeight.bounded_zero3 hOneLeR]) (fun _ => AlgebraicHeight.bounded_zero3 hOneLeR) (frameRelation_refl D)
  simpa only [realMatrix, Matrix.map_one _ Rat.cast_zero Rat.cast_one, Matrix.one_mulVec, add_zero] using d
theorem append_pair_complexity_bound (B : ScaleAtLeast65536 R) {T : (Fin r → ℂ) × (Fin r' → ℂ) → Prop} (h : coeffBound2 a T) (l : a ≤ R) (u : r ≤ R) (u' : r' ≤ R) :
    coeffBound2 (A 9 R) (· ∈ {p : Fin (r + r') → ℂ | ∃ x x', T (x, x') ∧ p = Fin.append x x'}) := by
  have : levelPowerOperator (hcLe3 B) a 0 := ⟨l⟩
  have : levelPowerOperator (hcLe3 B) r 0 := ⟨u⟩
  have : levelPowerOperator (hcLe3 B) r' 0 := ⟨u'⟩
  have d := (IsBoundedDefinable.of_dist_le2 (s := hcLe3 B) h).comp (Fin (r + r') → ℂ) (fun p => (p ∘ Fin.castAdd r', p ∘ Fin.natAdd r)) _
  refine ((d.up (j := 9)).isFormula_congr fun _ p => ⟨?_, fun t => ⟨_, _, t, Fin.append_castAdd_natAdd.symm⟩⟩).h
  rintro ⟨x, x', t, rfl⟩
  exact (congrArg T (Prod.ext (_root_.funext (Fin.append_left x x')) (_root_.funext (Fin.append_right x x')))).mpr t

theorem bounded_theta_setup_of_estimates (F : ℕ → ℕ) (S : Scheme2) : ThetaSetupFromQuantitativeBounds F S := fun zp hCoeffLimit g nm wr ge hGather nu hShiftMixed hLogJacobian lo D M R h hMProps => by
  obtain ⟨-, c, hB, hGe⟩ := ge D R _ h le_rfl
  have hLogTThree : ∀ x, ScaleAtLeast65536 x → logT 3 x := fun x u => ⟨by decide, dvd_rfl, le_trans (by decide) u⟩
  have hNmThree := nm.nm D 3 R h (hLogTThree R h.1)
  have hNmM := nm.nm D M R h hMProps
  obtain ⟨k, hKBound, bs⟩ := hNmThree.bs
  have r1 := J.le_ground_apply g R
  have r2 := J.le_ground_apply g (F R)
  have h1 := ValuationMatrixBounds.bounded_datum_mono2 h r1
  have B := (ValuationMatrixBounds.bounded_datum_mono2 h1 r2).1
  obtain ⟨t, Q, -, hQ⟩ := wr D 3 _ h1 (hLogTThree _ h1.1) c.toThetaCoordinateChange k hKBound bs
  have hQDegree : ∀ J, ∀ x, F (F R) ≤ x → productCoeff x (Q J) := fun J x u => ⟨((hQ J).1.totalDegree_le.trans ((Setup6.ad h1.1 (Setup6.segmentProfile h1.1 (Setup6.standardProductBasis hKBound) (Setup6.ad h1.1
    (Setup6.standardProductBasis ((hNLe7 c.toThetaCoordinateChange).trans h1.2.1.1)) (Setup6.constantLift h1.1 (by decide)))) (Setup6.constantLift h1.1 (by decide))).trans (g.le _))).trans u,
    fun m => AlgebraicHeight.alg_bound_mono ((hQ J).2.1 m) u⟩
  have t1 := hCoeffLimit D _ c.toThetaCoordinateChange _ _ k t Q h1.1 r2 (hNmThree.r.trans r2) (hKBound.trans r2) hGe.sz.1 hB hNmThree.sc (hLogJacobian D _ _ h1 le_rfl) (lo D _ _ h1 le_rfl)
    fun J => ⟨hQDegree J _ le_rfl, (hQ J).2.2 _ EntrywiseAnalyticAt.P.base_point_mem_domain⟩
  obtain ⟨ζ, N, z, hNPos, hHeightPar, hZProp, pt⟩ := zp _ (Setup6.hundred_le_lam (j := 9) B)
  have pa := pt _ _ (append_pair_complexity_bound B (scaled_theta_pairs_complexity nm h (hLogTThree R h.1) hMProps) r2 (hNmThree.r.trans r2) (hNmM.r.trans r2))
  rw [Setup6.A_comp_eq_add] at z hHeightPar hZProp pa
  have L : A 12 (F (F R)) ≤ hxPolar F R := ValuationMatrixBounds.A_iterate_le_iterate g R (i := 2) (k := 99)
  have hFRLeA : F R ≤ A 12 (F (F R)) := Setup6.standardProductBasis r2
  have hTheta := ValuationMatrixBounds.bounded_datum_mono2 h1 hFRLeA
  have n0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hNPos.ne'
  refine ⟨c, ζ, AlgebraicHeight.alg_bound_mono z ((Setup6.ack_iterate_mono_index (by decide)).trans L), _, L, ⟨hTheta.1, hTheta.2.1, ⟨hMProps.1, hMProps.2.1, hMProps.2.2.trans (r1.trans hFRLeA)⟩, hNmThree.r.trans hFRLeA,
    hNmM.r.trans hFRLeA, chart_bound_mono hGe hFRLeA⟩, ⟨k, hKBound.trans hFRLeA, wt bs, t / N, fun J => (N : ℂ) • Q J, t1.trans ?_, fun J =>
      ⟨(homogeneousSubmodule _ ℂ _).smul_mem _ (hQ J).1, parameter_poly_bound_mono (hZProp _ _ (hQDegree J _ (Setup6.standardProductBasis le_rfl))) (Setup6.ack_iterate_mono_index (by decide)), fun y u => ?_⟩⟩,
    ⟨nu D R _ h hFRLeA, hShiftMixed D R _ h hFRLeA⟩, fun γ u => ?_, pa⟩
  · refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Setup6.segmentProfile B (Setup6.ack_iterate_mono_index (j := 6) (by decide)) hHeightPar)) (norm_nonneg _))
    rw [norm_div, Complex.norm_natCast, Nat.cast_mul, mul_assoc, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hNPos.ne')]
  · rw [(hQ J).2.2 y u, smul_eval, ← mul_assoc, div_mul_cancel₀ _ n0]
  · obtain ⟨x, p, -, q⟩ := ((hGather D R h).2.2 M hMProps.1 hMProps.2.2).2 γ ((show D.level2 3 ≤ D.level2 1 from
      Subgroup.closure_mono fun _ v => And.intro v.1 fun _ _ => one_dvd _) u)
    exact ⟨x, ValuationMatrixBounds.integral_matrix_bound_mono p hFRLeA, q⟩

end PureShimuraBounds2.ThetaChartSetup.FrameCountingBounds
