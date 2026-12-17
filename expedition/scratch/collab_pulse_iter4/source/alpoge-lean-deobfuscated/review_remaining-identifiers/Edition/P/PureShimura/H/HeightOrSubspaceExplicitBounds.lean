/- Reading edition
Derives an explicit Ackermann-level bound for the height-or-subspace alternative from size
and structure bounds, with monotonicity in the constant, and deduces the uniform height
statement.
-/

import P.SpecialPoints.A.AckermannTowerComparisons
import P.PureShimura.P.PrimeCoverApproxClosure
import P.PureShimura.I.IntegralSizeMonotonicity
import P.AdditionalResults.P.PolynomialGrowthPredicate

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura2.H.U
open Matrix Complex Siegel2.FrobeniusProjectiveFiltration Siegel2.uniformHeightOrSubspace.AnalyticRigidity
open MvPolynomial (aeval eval monomial)
open Siegel2.F (embed2)
open Siegel2.uniformHeightOrSubspace (IsValuationCompatible IsInertiaOnAlgebraic bracket2)
open scoped IntermediateField
attribute [local irreducible] PureShimuraBounds2.A
theorem combine_classification_and_both_cases : PureShimuraBounds2.H.MainStepReduction2 := by
  intro hCapacity hGroundRelation cls s1 s2 S D ζ level11 m₀ matrixCentralizer isActiveSlot prodB scaleChain
  have exists_model_with_given_periods := matrixCentralizer.hDist7.hundred_le_lam
  choose m c mul_le_shifted_ack_pow qc sp using fun t => (show PureShimuraBounds2.EffectiveResidueSeparation.ResidueSubspaceFamily t by cases t; exacts [s2, s1]) D _ ζ matrixCentralizer.seq2 m₀ level11 matrixCentralizer.matrixCentralizer prodB isActiveSlot
  choose e expMap he using fun t => PureShimuraBounds2.Setup6.flipFirstBlock (i := 329) (cls D _ ζ _ m₀ (m t) (c t) (matrixCentralizer.up (PureShimuraBounds2.Setup6.standardProductBasis le_rfl)) (PureShimuraBounds2.Setup6.standardProductBasis prodB) (mul_le_shifted_ack_pow t) (qc t) (PureShimuraBounds2.Setup6.relativeMass scaleChain))
  choose d hDegLe26 hd using fun t => GrowthBounds.PolyBoundedBy.ex <| ((GrowthBounds.PolyBoundedBy.id2.pow (c t)).add (GrowthBounds.PolyBoundedBy.const 1)).add
    ((GrowthBounds.PolyBoundedBy.id2.pow (c t)).mul ((((GrowthBounds.PolyBoundedBy.id2.pow (c t)).mul (GrowthBounds.PolyBoundedBy.id2.pow (c t))).mul GrowthBounds.PolyBoundedBy.id2).pow (e t)))
  replace hDegLe26 : ∀ t, d t ≤ PureShimuraBounds2.A 340 level11 := fun t => by
    rw [hDegLe26]
    have := qc t
    have := expMap t
    exact by repeat' first | exact PureShimuraBounds2.Setup6.standardProductBasis ‹_› | exact PureShimuraBounds2.Setup6.up ‹_› | exact PureShimuraBounds2.Setup6.constantLift exists_model_with_given_periods (by decide) | with_reducible first | apply PureShimuraBounds2.Setup6.ad exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.segmentProfile exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.scale2 exists_model_with_given_periods | apply max_le
  refine ⟨4 * (d false + d true) + 1, by
    have := hDegLe26 true
    have := hDegLe26 false
    exact by repeat' first | exact PureShimuraBounds2.Setup6.standardProductBasis ‹_› | exact PureShimuraBounds2.Setup6.up ‹_› | exact PureShimuraBounds2.Setup6.constantLift exists_model_with_given_periods (by decide) | with_reducible first | apply PureShimuraBounds2.Setup6.ad exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.segmentProfile exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.scale2 exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.toPoint2 exists_model_with_given_periods,
    fun y k _ N η A g ⟨U, a1, a2, den⟩ hs hA => or_iff_not_imp_right.2 fun hNotRight s hs' => ?_⟩
  obtain ⟨v, pr⟩ := ((hCapacity D U y (PureShimura2.L.compatible_of_admissible a1)).2.1 N).1 den
  have hOneLeN : (1 : ℝ) ≤ N := Nat.one_le_cast.2 den.1
  have relativeMass := Real.log_nonneg (show (1 : ℝ) ≤ 3 * N by linarith)
  have d0 := Nat.cast_nonneg (α := ℝ) (Module.finrank ℚ k)
  have hScaleLower := hs.1
  obtain ⟨P, p1, p2⟩ : ∃ P : ℕ, 4 * A ≤ P ∧ (P : ℝ) ≤ A ^ 4 := ⟨⌈4 * A⌉₊, Nat.le_ceil _, by
    have := Nat.ceil_lt_add_one (show 0 ≤ 4 * A by linarith)
    have := pow_le_pow_left₀ zero_le_two (show 2 ≤ A by linarith) 3
    nlinarith⟩
  have hTwoLeP : 2 ≤ P := by exact_mod_cast (show (2 : ℝ) ≤ P by linarith)
  have P0 : (0 : ℝ) < P := by linarith
  have hk : Module.finrank ℚ k ≤ P := by exact_mod_cast (show (Module.finrank ℚ k : ℝ) ≤ P by linarith)
  have hN : N ≤ 2 ^ P := by
    have := Real.log_le_log (by linarith) (show (N : ℝ) ≤ 3 * N by linarith)
    have := Real.log_two_gt_d9
    exact_mod_cast (Real.log_le_log_iff (x := N) (y := 2 ^ P) (by linarith) (by positivity)).1 (by rw [Real.log_pow]; nlinarith)
  have top : ∀ t, (P : ℝ) ^ d t ≤ A ^ (4 * (d false + d true)) := fun t => (pow_le_pow_left₀ P0.le p2 _).trans (by
    rw [← pow_mul]; exact pow_le_pow_right₀ (by linarith) (by cases t <;> omega))
  have t0 := pow_nonneg (show 0 ≤ A by linarith) (4 * (d false + d true))
  have key := log_sum_le_sum_bounds (fun (t : Bool) p => p.Prime ∧ ∃ O : ValuationSubring ℂ, O.valuation (p : ℂ) < 1 ∧ (errorSubspace (S.C D) y O ↔ ¬ t) ∧
      (t → ∃ σ, IsInertiaOnAlgebraic O σ ∧ ∃ a ∈ k, σ a ≠ a ∧ GeneralPosition2 (S.C D) k y)) (fun _ => 2 * (η / P) + A ^ (4 * (d false + d true))) s (fun p hp => by
    obtain ⟨pp, h⟩ := hs' p hp
    by_cases b : ∃ O : ValuationSubring ℂ, O.valuation (p : ℂ) < 1 ∧ errorSubspace (S.C D) y O
    · obtain ⟨O, o, b⟩ := b
      exact ⟨false, pp, O, o, by simpa using b, by simp⟩
    · obtain ⟨O, σ, o, i, a, hSigmaSpec, n⟩ := hGroundRelation k p pp (h.resolve_right b)
      exact ⟨true, pp, O, o, by simpa using fun c => b ⟨O, o, c⟩, fun _ => ⟨σ, i, a, hSigmaSpec, n, g⟩⟩) fun t q hq => by
    have o := sp t y k η U N P v q g.1 hs ⟨a1, a2⟩ pr hTwoLeP hk hq
    have hd := hd t P hTwoLeP
    have hOneLePow : 1 ≤ P ^ c t := Nat.one_le_pow _ _ (by omega)
    rw [← Nat.cast_pow] at o
    beta_reduce at hd
    generalize P ^ c t = Q at o hd hOneLePow
    have hOneLeQMulQ := Nat.mul_le_mul hOneLePow hOneLePow
    have u1 : P ≤ Q * Q * P := Nat.le_mul_of_pos_left P hOneLeQMulQ
    have hLeMul3 : Q ≤ Q * Q * P := by rw [mul_assoc]; exact Nat.le_mul_of_pos_right Q (Nat.mul_pos hOneLePow (by omega))
    have hd' : (Q : ℝ) + 1 + Q * ((Q * Q * P : ℕ) : ℝ) ^ e t ≤ P ^ d t := by exact_mod_cast hd
    have hOneLeQ : (1 : ℝ) ≤ Q := Nat.one_le_cast.2 hOneLePow
    have hProductPowNonneg : (0 : ℝ) ≤ ((Q * Q * P : ℕ) : ℝ) ^ e t := by positivity
    have := SegmentOutputs.sum_log_le3 (W := approxClosure (S.C D) ζ m₀ (m t) (c t) Q η y v) o (B := Q * (η + 1) / (Q * Q * P : ℕ) + ((Q * Q * P : ℕ) : ℝ) ^ e t)
      (by positivity) (by
        rintro r ⟨I, x, k', _, y', w, rfl, b1, b2, first_index_card_le_two_pow_T, hNormPowBound2, hContainsA⟩
        refine ((he t I x k' y' U N _ v r w b1 (hContainsA _ hLeMul3).1 b2 ⟨a1, a2⟩ pr (hTwoLeP.trans u1) (first_index_card_le_two_pow_T.trans hLeMul3)
          (hN.trans (Nat.pow_le_pow_right two_pos u1)) (hContainsA _ hLeMul3).2).resolve_left fun h => hNotRight (small_mono31 h ?_)).trans (by gcongr)
        rw [pow_succ]; nlinarith [top t])
    have e1 : (Q : ℝ) * (Q * (η + 1) / (Q * Q * P : ℕ)) = η / P + 1 / P := by push_cast; field_simp
    have e2 : (1 : ℝ) / P ≤ 1 := (div_le_one P0).2 (by linarith)
    rw [mul_add, e1] at this
    linarith [top t]
  have hFourEtaDivLe : 4 * (η / P) ≤ η / A := by
    rw [← mul_div_assoc, div_le_div_iff₀ P0 (by linarith)]; nlinarith
  rw [Fintype.sum_bool] at key
  rw [pow_succ]; nlinarith
end PureShimura2.H.U
namespace PureShimura2.FinitenessEstimates.encodedChartWitness
open Matrix Complex PureShimura2.Datum2 PureShimura2.H Filter Topology Metric
open MvPolynomial (eval)
open Siegel2.uniformHeightOrSubspace (Control RelChain IsWellSeparated hPrimeCase valuation_condition_algebraic_iff IsMaximalFiber IsHeightBounded3 complexify2 upperRay IsShortProduct IsSpanQuotient IsAffineModFour placeDividesInt)
open Siegel2.AnalyticUniformization (upperHalf)
open PureShimura2.FunctionalTranscendence (ActionDatum ParameterFiberPair StepFiber IsEquivariantSheetCover actFiber act5 SubFamily Point3)
attribute [local irreducible] PureShimuraBounds2.A
theorem exists_bound_combined {level11 : ℕ} (exists_model_with_given_periods : PureShimuraBounds2.ScaleAtLeast65536 level11) (S : Scheme2) (D : Datum2) (sz : ∃ c ≤ level11, PureShimuraBounds2.H.subringCountConst S D c) (radius2 : ∃ c ≤ level11, PureShimuraBounds2.H.NonsplitPlaceCountStatement S D c) :
    ∃ c ≤ PureShimuraBounds2.A 9 level11, PureShimuraBounds2.heightOrSubspaceAlt (S.C D) c := by
  obtain ⟨c, q, sz⟩ := sz
  obtain ⟨c', q', radius2⟩ := radius2
  refine ⟨(c + 2) * (c' + 3), by repeat' first | exact PureShimuraBounds2.Setup6.standardProductBasis ‹_› | exact PureShimuraBounds2.Setup6.up ‹_› | exact PureShimuraBounds2.Setup6.constantLift exists_model_with_given_periods (by decide) | with_reducible first | apply PureShimuraBounds2.Setup6.ad exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.segmentProfile exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.scale2 exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.toPoint2 exists_model_with_given_periods,
    fun y k N hk hN => or_iff_not_imp_right.2 fun no => ?_⟩
  obtain ⟨k₀, g⟩ := exists_generalPosition_of_supportedOn hk
  haveI := hk.2.1
  haveI := g.1.2.1
  haveI : NumberField k₀ := {}
  have d0 : (Module.finrank ℚ k₀ : ℝ) ≤ Module.finrank ℚ k := Nat.cast_le.2 (IntermediateField.finrank_le_of_le_right (g.2 k hk))
  have d1 : (1 : ℝ) ≤ Module.finrank ℚ k := Nat.one_le_cast.2 Module.finrank_pos
  have l1 : 1 ≤ Real.log (3 * N) := by
    obtain ⟨_, -, -, n, -⟩ := hN
    have : (1 : ℝ) ≤ N := Nat.one_le_cast.2 n
    exact (Real.le_log_iff_exp_le (by linarith)).2 (by linarith [Real.exp_one_lt_three])
  have hLeftLeProduct := le_mul_of_one_le_right (zero_le_one.trans d1) l1
  have hRightLeProduct := le_mul_of_one_le_left (zero_le_one.trans l1) d1
  rw [pow_mul] at no ⊢
  obtain ⟨a1, a2⟩ : Module.finrank ℚ k₀ + Real.log (3 * N) + 2 ≤ (Module.finrank ℚ k * Real.log (3 * N) + 2) ^ (c + 2) ∧
      2 * ((Module.finrank ℚ k₀ : ℝ) + 2) ^ c ≤ (Module.finrank ℚ k * Real.log (3 * N) + 2) ^ (c + 2) := by
    have u := pow_le_pow_left₀ (by positivity) (add_le_add (d0.trans hLeftLeProduct) (le_refl 2)) c
    generalize Module.finrank ℚ k * Real.log (3 * N) = W at hLeftLeProduct hRightLeProduct u ⊢
    have u1 : 1 ≤ (W + 2) ^ c := one_le_pow₀ (by linarith)
    have hLeMul3 : 2 * W + 2 ≤ (W + 2) ^ 2 := by nlinarith
    rw [pow_add]
    exact ⟨by nlinarith, by nlinarith⟩
  generalize (Module.finrank ℚ k * Real.log (3 * N) + 2) ^ (c + 2) = A at no a1 a2 ⊢
  have A2 : 2 ≤ A := by linarith [(Module.finrank ℚ k₀).cast_nonneg (α := ℝ)]
  have A1 : 1 ≤ A ^ c' := one_le_pow₀ (by linarith)
  obtain ⟨η, h⟩ := exists_integralSize_of_supported2 g.1
  have st : ∀ n : ℕ, (S.C D).HasIntegralHeightBound k₀ y (η * (1 / 2) ^ n + A * (A ^ c' + 1)) := fun n => by
    induction n with
    | zero => exact integral_size_mono h le_rfl (by rw [pow_zero, mul_one]; exact le_add_of_nonneg_right (by positivity))
    | succ n ih =>
      refine integral_size_mono (sz y k₀ _ g.1 ((radius2 y k₀ N _ A g hN ih a1).resolve_right fun ⟨U, X, b1, b2, first_index_card_le_two_pow_T, hNormPowBound2, hContainsA⟩ =>
        no ⟨U, X, b1, b2, first_index_card_le_two_pow_T, hNormPowBound2, hContainsA.trans (pow_le_pow_right₀ (by linarith) (by omega))⟩)) le_rfl ?_
      have := ih.1
      refine (mul_le_mul_of_nonneg_right ((le_div_iff₀' two_pos).2 a2) (by positivity)).trans_eq ?_
      field_simp
      ring
  obtain ⟨n, hn⟩ := (((tendsto_pow_atTop_nhds_zero_of_lt_one one_half_pos.le one_half_lt_one).const_mul η).eventually_lt_const
    (by rw [mul_zero]; exact one_pos)).exists
  refine integral_size_mono (st n) (g.2 k hk) ?_
  have : 4 * A ≤ A ^ 3 := by nlinarith [mul_nonneg (sub_nonneg.2 A2) (sq_nonneg (A + 1))]
  rw [pow_add]
  nlinarith
theorem heightOrSubspace_mono {D : Datum2} {C : D.ThetaFamilyData} {c c' : ℕ} (h : PureShimuraBounds2.heightOrSubspaceAlt C c) (l : c ≤ c') : PureShimuraBounds2.heightOrSubspaceAlt C c' := fun y k N a b => by
  have : 0 ≤ Real.log (3 * N) := by exact_mod_cast Real.log_natCast_nonneg (3 * N)
  have e := pow_le_pow_right₀ (show 1 ≤ Module.finrank ℚ k * Real.log (3 * N) + 2 from
    one_le_two.trans (le_add_of_nonneg_left (by positivity))) l
  exact (h y k N a b).imp (integral_size_mono · le_rfl e) fun ⟨U, X, p, q, r, s, t⟩ => ⟨U, X, p, q, r, s, t.trans e⟩
theorem mem_one_of_forall_height_one_localization : PureShimuraBounds2.H.HeightOrSubspaceStatement := fun S D _ exists_model_with_given_periods sz radius2 => let ⟨_, q, h⟩ := exists_bound_combined exists_model_with_given_periods S D sz radius2; heightOrSubspace_mono h q
theorem height_bound4 : PureShimuraBounds2.H.FinalTheoremReduction := fun isActiveSlot hInput radius2 ht S D R i => by
  have exists_model_with_given_periods := i.hDist7.hundred_le_lam
  have u : R ≤ PureShimuraBounds2.A 20 R := PureShimuraBounds2.Setup6.standardProductBasis le_rfl
  obtain ⟨ζ, a, z, e, m, b, scaleChain⟩ := hInput D _ R exists_model_with_given_periods i.r i.cl i.scaleChain
  exact heightOrSubspace_mono (ht S D (PureShimuraBounds2.A 380 R) (PureShimuraBounds2.Setup6.hundred_le_lam exists_model_with_given_periods) (PureShimuraBounds2.Setup6.relativeMass i.sz) (PureShimuraBounds2.Setup6.flipFirstBlock (radius2 S D ζ _ m ⟨i.hDist7.up u, z, ⟨PureShimuraBounds2.Setup6.hundred_le_lam exists_model_with_given_periods, i.r.trans u, a, PureShimuraBounds2.H.boundedThetaChartEquations_mono i.cl u⟩,
    PureShimuraBounds2.Setup6.relativeMass i.zero_add_shift_eq_mixed_add_zero, PureShimuraBounds2.Setup6.relativeMass i.exists_scheme_bound_of_orthogonality, e⟩ (isActiveSlot S D) (b.trans u) (PureShimuraBounds2.Setup6.relativeMass scaleChain)))) (PureShimuraBounds2.Setup6.A_comp_eq_add.le.trans (PureShimuraBounds2.Setup6.ack_iterate_mono_index (by decide)))
end PureShimura2.FinitenessEstimates.encodedChartWitness
