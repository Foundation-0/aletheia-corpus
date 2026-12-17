/- Reading edition
Controls iterated shifted growth by Ackermann bounds and combines theta chart data with
auxiliary hypotheses to derive admissible setups and the eventual filtration criterion.
-/

import P.SpecialPoints.T.ThetaSetupBoundCalculus

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.ThetaChartSetup
open Matrix PureShimura2 PureShimura2.Datum2 HeightSizeComparisons Filter

theorem iterate_shifted_ack_le {c t : ℕ} (B : ScaleAtLeast65536 t) (l : c ≤ t) (k : ℕ) : (fun t => A 10 (t + c))^[k] t ≤ A (11 * k) t := by
  induction k with
  | zero => exact le_rfl
  | succ k h =>
    rw [Function.iterate_succ_apply']
    exact (ack_iterate_mono_right 10 (Setup6.ad B h (Setup6.standardProductBasis l))).trans_eq (Setup6.A_comp_eq_add.trans (congrArg (A · t) (by ring)))
theorem shifted_growth_le_double_ack {c t : ℕ} (B : ScaleAtLeast65536 t) (l : c ≤ t) : integerLogHeight (hxPolar fun t => A 10 (t + c)) t ≤ ack 7 (ack 7 (A 1 t)) := by
  have h : hxPolar _ t ≤ _ := iterate_shifted_ack_le B l 99
  unfold integerLogHeight
  generalize hxPolar (fun t => A 10 (t + c)) t = y at h ⊢
  rw [hxPolar, ← Function.iterate_mul]
  refine (iterate_shifted_ack_le B l _).trans ((J.ack_iterate_le_next_level 6 _ _).trans (J.ack_monotone_arg 7 ?_))
  rw [← mul_assoc]
  exact (Setup6.ad B (Setup6.standardProductBasis le_rfl) (Setup6.segmentProfile B (Setup6.constantLift B (by decide)) h)).trans ((J.ack_iterate_le_next_level 6 _ _).trans
    (J.ack_monotone_arg 7 (Setup6.ad (j := 0) B le_rfl (Setup6.constantLift B (by decide)))))

theorem admissible_setup_of_theta_bounds (lv : PureShimura2.F.CanonicalHeights2) (overflow_le_bucket_capacity : PureShimura2.F.SpecialLieStructure) (F S) : AdmissibleSetupFromThetaData F S := fun hBranchWitness li ac g hG ge hLocal re D C M R sd c l => by
  obtain rfl : C = S.C D := c.2.trans (hG D).2.symm
  obtain ⟨K, ζ, z, b₀, hB0, i⟩ := hLocal D M R sd l
  have r := J.le_ground_apply g.toMonotoneWithAckermannLowerBound
  have B : ScaleAtLeast65536 (F R) := sd.1.trans (r R)
  have n1 : D.n ≤ F R := sd.2.1.1.trans (r R)
  have fa : ∀ {j} x, j ≤ 9 → A j x ≤ F x := fun x h => (Setup6.ack_iterate_mono_index h).trans (g.le x)
  have hAckLe : ∀ x, ack 7 x ≤ F x := fun x => le_trans (ack_le_ack (by decide) le_rfl) (g.hAtZero3 x)
  obtain ⟨b, hb⟩ : ∃ b, b = A 3 (F R) := ⟨_, rfl⟩
  have b1 : F R ≤ b := hb ▸ Setup6.standardProductBasis le_rfl
  have b2 : b ≤ F (F R) := hb ▸ fa _ (by decide)
  have first_index_card_le_two_pow_T : F b ≤ hxPolar F R := (g.mono b2).trans (J.ground_iterate_mono_count g.toMonotoneWithAckermannLowerBound (a := 3) (by decide) R)
  have B' : ScaleAtLeast65536 b := B.trans b1
  have p0 : (0 : ℝ) < F R := Nat.cast_pos.2 (J.scaled_adjoint_product_nonneg g.toMonotoneWithAckermannLowerBound R)
  have hBounded : isBoundedDatum D b := have e := (r R).trans b1
    ⟨B', ⟨n1.trans b1, fun i j k => (sd.2.1.2 i j k).trans (Nat.cast_le.2 e)⟩, fun j =>
      let ⟨P, u, v, w, x⟩ := sd.2.2 j; ⟨P, u, v.trans e, fun i => (w i).trans (Nat.cast_le.2 e), x⟩⟩
  obtain ⟨PP, p1, p2⟩ := exists_finset_bounded_matrices D.n b
  refine ⟨J.scaled_adjoint_product_nonneg (J.ground_iterate99 g.toMonotoneWithAckermannLowerBound) R, PP, 1 / b, p1.trans (((Setup6.scale2 B' (Setup6.ad B' (Setup6.segmentProfile (j := 0) B' (Setup6.constantLift B' (by decide)) le_rfl)
    (Setup6.constantLift B' (by decide))) (Setup6.segmentProfile B' (Setup6.standardProductBasis (n1.trans b1)) (Setup6.standardProductBasis (n1.trans b1)))).trans (fa _ (by decide))).trans first_index_card_le_two_pow_T),
    fun y m => ?_, fun P m => ⟨fun U y N u v w => ?_, counting_bound_mono (hBranchWitness D M _ _ _ l.1 l.2.1 ((S.C D).base M l.1 l.2.1).1 1 ![ζ] _ b
      (li 1 _ _ B (le_trans (by decide) B) fun i => by rwa [Subsingleton.elim i 0]) (ge D R b sd b1).1
      (ac D _ K M 1 _ _ b i (hb ▸ ack_iterate_mono_right 3 hB0)) P ((p2 P).1 m)) (counting_scale_mono ?_)⟩⟩
  · obtain ⟨γ, a, P, u, v⟩ := (re D R sd).1 y m
    obtain ⟨t, t1, t2, hT3⟩ := ((re D R sd).2.2 M l.1 l.2.2).2 γ (LinearGroup.roundedWeight_le_scaled (one_dvd _) a)
    exact ⟨_, hT3, _, (p2 _).2 (matrix_inverse_bound_mono (cellAssignment_mul (cellAssignment_inv t1) u) (hb ▸ Setup6.segmentProfile B (Setup6.standardProductBasis n1) (Setup6.segmentProfile B (Setup6.standardProductBasis le_rfl) (Setup6.standardProductBasis le_rfl)))),
      PrimeFiltrationFamily.arithmeticAction_mul_apply t⁻¹ γ y ▸ change_of_basis_bound_antitone (PureShimuraBounds2.F.LevelReduction.integralChangeOfBasis_smul (((lv D 1).1 _).1 (inv_mem t2)).1 v) (one_div_le_one_div_of_le p0 (Nat.cast_le.2 b1))⟩
  · obtain ⟨q, k⟩ := ((overflow_le_bucket_capacity D U y v).2.1 N).1 w
    exact ⟨q, fun i j => le_trans (by exact_mod_cast (re D b hBounded).2.1 U y N q ⟨P, (p2 P).1 m, u⟩ v k i j)
      (mul_le_mul_of_nonneg_right (Nat.cast_le.2 first_index_card_le_two_pow_T) (sq_nonneg _)), k.2⟩
  · exact (shifted_growth_le_double_ack B' b1).trans ((hAckLe _).trans ((g.mono ((hAckLe _).trans (g.mono ((fa _ (by decide)).trans (g.mono b2))))).trans
      (J.ground_iterate_mono_count g.toMonotoneWithAckermannLowerBound (a := 5) (by decide) R)))

theorem counting_consequence_of_index_bound : FinitenessFromComparisonInputs := fun hBranchWitness li ac ge i0 re hRe D C M M0 hM0 => by
  obtain ⟨K, s, ζ, b₀, i⟩ := i0 D C M M0 hM0
  obtain ⟨F, f⟩ := li s ζ
  obtain ⟨c, PP, c0, r⟩ := re D M M0
  obtain ⟨K', g⟩ := ge D
  have z : ∀ x : ℤ, ∀ᶠ b : ℕ in atTop, x ≤ b := fun x => tendsto_natCast_atTop_atTop.eventually_ge_atTop x
  have y : ∀ x : ℝ, ∀ᶠ b : ℕ in atTop, x ≤ b := fun x => tendsto_natCast_atTop_atTop.eventually_ge_atTop x
  obtain ⟨b, ⟨b1, -⟩, b2, first_index_card_le_two_pow_T, hEventual⟩ := (g.and ((eventually_ge_atTop (A 3 b₀)).and ((y (1 / c)).and
    (PP.eventually_all.2 fun P _ => show ∀ᶠ b in atTop, CellAssignment b P from
      eventually_all.2 fun i => eventually_all.2 fun j => (z _).and (z _))))).exists
  have p : (0 : ℝ) < b := (one_div_pos.2 c0).trans_le first_index_card_le_two_pow_T
  choose E e using fun P => hRe D P _ (one_div_pos.2 p)
  refine eventually_atTop.1 (((eventually_gt_atTop 0).and ((eventually_ge_atTop PP.card).and ((eventually_ge_atTop (integerLogHeight (hxPolar F) b)).and
    (PP.eventually_all.2 fun P _ => y (E P))))).mono fun a ⟨a1, a2, a3, hAllParamBounds⟩ => ⟨a1, PP, 1 / b, a2, fun x m => ?_, fun P m =>
      ⟨fun U x N u v w => (e P U x N u v w).imp fun q k => ⟨fun i j => (k.1 i j).trans
        (mul_le_mul_of_nonneg_right (hAllParamBounds P m) (sq_nonneg _)), k.2⟩,
      counting_bound_mono (hBranchWitness D M _ _ _ M0 hM0 (C.base M M0 hM0).1 s ζ F b f b1 (ac D C K M s ζ _ b i b2) P (hEventual P m)) (counting_scale_mono a3)⟩⟩)
  obtain ⟨γ, u, P, v, w⟩ := r x m
  exact ⟨γ, u, P, v, change_of_basis_bound_antitone w ((one_div_le p c0).2 first_index_card_le_two_pow_T)⟩

end PureShimuraBounds2.ThetaChartSetup
