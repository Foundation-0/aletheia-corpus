/- Reading edition
Combines weighted height and fibre estimates with growth function iteration to bound
rational integral point counts and the heights of rescaled coefficients over number
fields.
-/

module
public import P.Consequences.Q.QuantitativeIntegralAndThueStatements
public import P.Consequences.S.SmallMassCoefficientRescaling
public import P.Consequences.F.FixedFieldIntegralPointCount
public import P.Consequences.R.RationalCurvesIntegralPointReduction
public import P.Vojta.G.GrowthIterationAndJumpClosure

@[expose] public section

noncomputable section
namespace ArithmeticResults.Integral
open NumberField Height Module Polynomial StatementData ArithmeticCore.V.Vojta ArithmeticResults.RelativeHeightBounds ArithmeticResults.Curves2

private lemma log_abs_discriminant_nonneg2 (F : Type) [Field F] [NumberField F] : 0 ≤ Real.log |(discr F : ℝ)| :=
  Real.log_nonneg (by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero F))

theorem scaled_height_le_of_many_points (hMassHeight : WeightedMassHeightProperties) (hExplicitMass2 : ExplicitWeightedMassHeightBounds)
    (sum : FibreImpliesExplicitSmallMass) {G : ℕ → ℕ} (fibre : UnrestrictedDenseHeightBound G) {F : Type} [Field F] [NumberField F] {a b c : F}
    (hc : c ≠ 0) (hdisc : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0)
    (hN : ((2 * G (2 * 10 ^ 6) + 25 : ℕ) : ℕ∞) < (integralPointsAwayFrom a b c).encard) :
    ∃ u : F, u ≠ 0 ∧ ht (u ^ 4 * a) + ht (u ^ 6 * b) ≤
      ht c + 2400 + 400 * (G (2 * 10 ^ 6 + finrank ℚ F) : ℝ) * (1 + Real.log |(discr F : ℝ)|) := by
  obtain ⟨hHeightFacts, -, hH⟩ := hMassHeight
  set N₀ := 2 * G (2 * 10 ^ 6) + 20 with hN₀
  set S := {p ∈ integralPointsAwayFrom a b c | p.1 ≠ 0 ∧ p.2 ≠ 0}
  have hS : (N₀ : ℕ∞) < S.encard := by
    by_contra hle
    replace hle := not_lt.mp hle
    have hsub : integralPointsAwayFrom a b c ⊆ S ∪
        {p : F × F | p.2 ^ 2 = p.1 ^ 3 + a * p.1 + b ∧ (p.1 = 0 ∨ p.2 = 0)} := by
      intro p hp
      by_cases h : p.1 ≠ 0 ∧ p.2 ≠ 0
      · exact Or.inl ⟨hp, h⟩
      · exact Or.inr ⟨hp.1, by tauto⟩
    have : (integralPointsAwayFrom a b c).encard ≤ ((2 * G (2 * 10 ^ 6) + 25 : ℕ) : ℕ∞) := by
      calc _ ≤ _ := Set.encard_le_encard hsub
        _ ≤ _ := Set.encard_union_le _ _
        _ ≤ (N₀ : ℕ∞) + 5 := add_le_add hle (zero_coordinate_points_encard_le a b)
        _ = _ := by rw [hN₀]; push_cast; ring
    exact absurd hN (not_lt.mpr this)
  have hSNonempty : S.Nonempty := Set.encard_pos.mp (zero_le.trans_lt hS)
  have hOnCurve : ∀ p ∈ S, p.2 ^ 2 = p.1 ^ 3 + a * p.1 + b := fun p hp => hp.1.1
  set W := (fun p : F × F => weightedPointHeight2 a b p.1) '' S
  have hBddBelow : BddBelow W := ⟨0, by
    rintro _ ⟨p, hp, rfl⟩
    exact (hH F a b p.1 p.2 (hOnCurve p hp) hdisc).1⟩
  obtain ⟨_, ⟨P₀, hP₀, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt (hSNonempty.image _) (lt_add_one (sInf W))
  have hinf : ∀ p ∈ S, sInf W ≤ weightedPointHeight2 a b p.1 := fun p hp => csInf_le hBddBelow ⟨p, hp, rfl⟩
  set u := P₀.1 / P₀.2
  have hu : u ≠ 0 := div_ne_zero hP₀.2.1 hP₀.2.2
  have hHtPt := (hExplicitMass2 F a b P₀.1 P₀.2 (hOnCurve P₀ hP₀) hdisc).2
  have hDiscrScale : 4 * (u ^ 4 * a) ^ 3 + 27 * (u ^ 6 * b) ^ 2 = u ^ 12 * (4 * a ^ 3 + 27 * b ^ 2) := by ring
  have hinj : Set.InjOn (fun p : F × F => (u ^ 2 * p.1, u ^ 3 * p.2)) S := by
    rintro ⟨x, y⟩ - ⟨x', y'⟩ - h
    simp only [Prod.mk.injEq] at h ⊢
    exact ⟨mul_left_cancel₀ (pow_ne_zero _ hu) h.1, mul_left_cancel₀ (pow_ne_zero _ hu) h.2⟩
  have hT : ∀ p ∈ (fun p : F × F => (u ^ 2 * p.1, u ^ 3 * p.2)) '' S,
      p.2 ^ 2 = p.1 ^ 3 + u ^ 4 * a * p.1 + u ^ 6 * b ∧ ∀ w : FinitePlace F, w 6 = 1 → w c = 1 →
        w (u ^ 4 * a) ≤ 1 → w (u ^ 6 * b) ≤ 1 → w (4 * (u ^ 4 * a) ^ 3 + 27 * (u ^ 6 * b) ^ 2) = 1 →
          w p.1 ≤ 1 := by
    rintro _ ⟨p, hp, rfl⟩
    refine ⟨?_, fun w hw hw' ha hb hD => hp.1.2 w u hw hw' ha hb (by rw [← hDiscrScale]; exact hD)⟩
    dsimp only
    linear_combination u ^ 6 * hOnCurve p hp
  have hk : 10 ^ 4 * (199 + 1) = 2 * 10 ^ 6 := by norm_num
  obtain ⟨_, ⟨p, hp, rfl⟩, hSumBound⟩ := sum G (fun _ _ => True) (fun g d L => G (g + d) * (1 + L)) fibre 199 F
    (u ^ 4 * a) (u ^ 6 * b) c _ trivial hc (by rw [hDiscrScale]; exact mul_ne_zero (pow_ne_zero _ hu) hdisc) hT
    (by rw [hinj.encard_image, hk]; exact hS)
  have hinv := (hH F a b p.1 p.2 (hOnCurve p hp) hdisc).2.2.1 u hu
  rw [hinv, hk] at hSumBound
  refine ⟨u, hu, ?_⟩
  set L := Real.log |(discr F : ℝ)|
  set E : ℝ := (G (2 * 10 ^ 6 + finrank ℚ F) : ℝ) * (1 + L) with hE
  have hENonneg : 0 ≤ E := mul_nonneg (Nat.cast_nonneg _) (by linarith [log_abs_discriminant_nonneg2 F])
  rw [max_eq_right hENonneg] at hSumBound
  have h1 := hinf p hp
  have hEEq : 400 * (G (2 * 10 ^ 6 + finrank ℚ F) : ℝ) * (1 + L) = 400 * E := by rw [hE]; ring
  rw [hEEq]
  push_cast at hSumBound
  linarith

private lemma le_growth_iterate_of_le {G : ℕ → ℕ} (hG : Good G) {x i : ℕ} (b j : ℕ) (hx : x ≤ G^[i] b) (hij : i ≤ j) :
    x ≤ G^[j] b :=
  hx.trans ((growth_closure_properties_hold G hG).2.2.2.1 i j b b hij le_rfl)

private lemma scaling_constant_le_iterate {G : ℕ → ℕ} (hG : Good G) (d : ℕ) :
    2400 + 400 * G (2 * 10 ^ 6 + d) ≤ G^[99] d := by
  obtain ⟨-, -, -, hmono, hIterBound15, hGrowth, -⟩ := growth_closure_properties_hold G hG
  have hc : ∀ n ≤ 10 ^ 9, n ≤ G^[3] d := fun n hn => hn.trans (hGrowth d)
  have hd : d ≤ G^[3] d := hmono 0 3 d d (by norm_num) le_rfl
  have h4 := (hIterBound15 3 d _ _ (hc (2 * 10 ^ 6) (by norm_num)) hd).1
  have h5 := (hIterBound15 4 d _ _ h4 h4).2.2.2.2.2
  have hSixUnit2 := (hIterBound15 5 d _ _ (le_growth_iterate_of_le hG d 5 (hc 400 (by norm_num)) (by norm_num)) h5).2.1
  have h7 := (hIterBound15 6 d _ _ (le_growth_iterate_of_le hG d 6 (hc 2400 (by norm_num)) (by norm_num)) hSixUnit2).1
  exact le_growth_iterate_of_le hG d 99 h7 (by norm_num)

private lemma rational_count_bound_le_iterate {G : ℕ → ℕ} (hG : Good G) :
    max (2 * G (2 * 10 ^ 6) + 25) (2 * G (2 * 10 ^ 6) + 20 +
      (G (1 + 100 * (1 + (2400 + 400 * G (2 * 10 ^ 6 + 1)) + (2400 + 400 * G (2 * 10 ^ 6 + 1) +
        2 * G (2 * 10 ^ 6 + 1) + 10))) + G (1 + 100 * (1 + (2400 + 400 * G (2 * 10 ^ 6 + 1)) +
          (2400 + 400 * G (2 * 10 ^ 6 + 1) + 2 * G (2 * 10 ^ 6 + 1) + 10))))) ≤ G^[99] 0 := by
  obtain ⟨-, -, -, -, hIterBound15, hGrowth, -⟩ := growth_closure_properties_hold G hG
  have up := fun {x i : ℕ} (j : ℕ) (hx : x ≤ G^[i] 0) (hij : i ≤ j) => le_growth_iterate_of_le hG 0 j hx hij
  have hc : ∀ n ≤ 10 ^ 9, n ≤ G^[3] 0 := fun n hn => hn.trans (hGrowth 0)
  have hBoundG2e6 := (hIterBound15 3 0 _ _ (hc (2 * 10 ^ 6) (by norm_num)) (hc 0 (by norm_num))).2.2.2.2.2
  have hBoundG2e6Succ := (hIterBound15 3 0 _ _ (hc (2 * 10 ^ 6 + 1) (by norm_num)) (hc 0 (by norm_num))).2.2.2.2.2
  have hBoundG2400 := (hIterBound15 5 0 _ _ (up 5 (hc 2400 (by norm_num)) (by norm_num))
    (hIterBound15 4 0 _ _ (up 4 (hc 400 (by norm_num)) (by norm_num)) hBoundG2e6Succ).2.1).1
  have hBoundG2 := (hIterBound15 4 0 _ _ (up 4 (hc 2 (by norm_num)) (by norm_num)) hBoundG2e6Succ).2.1
  have hBoundG10 := (hIterBound15 7 0 _ _ (hIterBound15 6 0 _ _ hBoundG2400 (up 6 hBoundG2 (by norm_num))).1 (up 7 (hc 10 (by norm_num)) (by norm_num))).1
  have s1 := (hIterBound15 7 0 _ _ (up 7 (hc 1 (by norm_num)) (by norm_num)) (up 7 hBoundG2400 (by norm_num))).1
  have s2 := (hIterBound15 8 0 _ _ s1 hBoundG10).1
  have hH := (hIterBound15 9 0 _ _ (up 9 (hc 100 (by norm_num)) (by norm_num)) s2).2.1
  have g1 := (hIterBound15 10 0 _ _ (up 10 (hc 1 (by norm_num)) (by norm_num)) hH).1
  have hSelfBound := (hIterBound15 11 0 _ _ g1 g1).2.2.2.2.2
  have gg := (hIterBound15 12 0 _ _ hSelfBound hSelfBound).1
  have hBoundG2Alt := (hIterBound15 4 0 _ _ (up 4 (hc 2 (by norm_num)) (by norm_num)) hBoundG2e6).2.1
  have hBoundG20 := (hIterBound15 5 0 _ _ hBoundG2Alt (up 5 (hc 20 (by norm_num)) (by norm_num))).1
  have hBoundG25 := (hIterBound15 5 0 _ _ hBoundG2Alt (up 5 (hc 25 (by norm_num)) (by norm_num))).1
  have tot := (hIterBound15 13 0 _ _ (up 13 hBoundG20 (by norm_num)) gg).1
  exact max_le (up 99 hBoundG25 (by norm_num)) (up 99 tot (by norm_num))

private lemma rational_integral_points_explicit_le (hMassHeight : WeightedMassHeightProperties) (hExplicitMass2 : ExplicitWeightedMassHeightBounds)
    (sum : FibreImpliesExplicitSmallMass) {G : ℕ → ℕ} (facts : DiscriminantAndHeightCountBound G) (fibre : UnrestrictedDenseHeightBound G) {a b : ℚ}
    (hΔ : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) :
    (integralPointsAwayFrom a b 1).encard ≤ (max (2 * G (2 * 10 ^ 6) + 25) (2 * G (2 * 10 ^ 6) + 20 +
      (G (1 + 100 * (1 + (2400 + 400 * G (2 * 10 ^ 6 + 1)) + (2400 + 400 * G (2 * 10 ^ 6 + 1) +
        2 * G (2 * 10 ^ 6 + 1) + 10))) + G (1 + 100 * (1 + (2400 + 400 * G (2 * 10 ^ 6 + 1)) +
          (2400 + 400 * G (2 * 10 ^ 6 + 1) + 2 * G (2 * 10 ^ 6 + 1) + 10))))) : ℕ) := by
  set X := G (2 * 10 ^ 6 + 1)
  set B₀ := 2400 + 400 * X
  set B₁ := B₀ + 2 * X + 10
  set constB := 100 * (1 + B₀ + B₁)
  by_cases hNotLe10 : (integralPointsAwayFrom a b 1).encard ≤ (2 * G (2 * 10 ^ 6) + 25 : ℕ)
  · exact hNotLe10.trans (by exact_mod_cast le_max_left _ _)
  have hd : finrank ℚ ℚ = 1 := finrank_self ℚ
  have hL : Real.log |(discr ℚ : ℝ)| = 0 := by rw [discr_rat]; simp
  have h1 : ht (1 : ℚ) = 0 := by simp [ht, logHeight₁_one]
  obtain ⟨u, hu, hab⟩ := scaled_height_le_of_many_points hMassHeight hExplicitMass2 sum fibre one_ne_zero hΔ (not_le.1 hNotLe10)
  rw [hd, hL, h1] at hab
  have hab' : ht (u ^ 4 * a) + ht (u ^ 6 * b) ≤ (B₀ : ℝ) := by
    have e : ((B₀ : ℕ) : ℝ) = 2400 + 400 * (G (2 * 10 ^ 6 + 1) : ℝ) := by simp only [B₀, X]; norm_cast
    rw [e]; linarith
  obtain ⟨hHeightFacts, -, hh⟩ := hMassHeight
  have hDiscrScale2 : 4 * (u ^ 4 * a) ^ 3 + 27 * (u ^ 6 * b) ^ 2 = u ^ 12 * (4 * a ^ 3 + 27 * b ^ 2) := by ring
  have hDiscScaled : 4 * (u ^ 4 * a) ^ 3 + 27 * (u ^ 6 * b) ^ 2 ≠ 0 := by
    rw [hDiscrScale2]; exact mul_ne_zero (pow_ne_zero _ hu) hΔ
  have hScaledCurve : ∀ p ∈ integralPointsAwayFrom a b 1, (u ^ 3 * p.2) ^ 2 = (u ^ 2 * p.1) ^ 3 + u ^ 4 * a * (u ^ 2 * p.1) +
      u ^ 6 * b ∧ weightedPointHeight2 (u ^ 4 * a) (u ^ 6 * b) (u ^ 2 * p.1) = weightedPointHeight2 a b p.1 := by
    intro p hp
    have hOnCurve : (u ^ 3 * p.2) ^ 2 = (u ^ 2 * p.1) ^ 3 + u ^ 4 * a * (u ^ 2 * p.1) + u ^ 6 * b := by
      linear_combination u ^ 6 * hp.1
    exact ⟨hOnCurve, (hh ℚ a b p.1 p.2 hp.1 hΔ).2.2.1 u hu⟩
  have hsplit : integralPointsAwayFrom a b 1 ⊆ {p ∈ integralPointsAwayFrom a b 1 | (B₁ : ℝ) < weightedPointHeight2 a b p.1} ∪
      {p ∈ integralPointsAwayFrom a b 1 | weightedPointHeight2 a b p.1 ≤ B₁} := fun p hp =>
    (lt_or_ge (B₁ : ℝ) (weightedPointHeight2 a b p.1)).elim (fun h => Or.inl ⟨hp, h⟩) fun h => Or.inr ⟨hp, h⟩
  have hhi : {p ∈ integralPointsAwayFrom a b 1 | (B₁ : ℝ) < weightedPointHeight2 a b p.1}.encard ≤
      (2 * G (2 * 10 ^ 6) + 20 : ℕ) := by
    by_contra hlt
    have hinj : Set.InjOn (fun p : ℚ × ℚ => (u ^ 2 * p.1, u ^ 3 * p.2))
        {p ∈ integralPointsAwayFrom a b 1 | (B₁ : ℝ) < weightedPointHeight2 a b p.1} := by
      rintro ⟨x₁, y₁⟩ - ⟨x₂, y₂⟩ - h
      simp only [Prod.mk.injEq] at h
      rw [mul_left_cancel₀ (pow_ne_zero 2 hu) h.1, mul_left_cancel₀ (pow_ne_zero 3 hu) h.2]
    have hk : 10 ^ 4 * (199 + 1) = 2 * 10 ^ 6 := by norm_num
    obtain ⟨p, hpT, hp⟩ := sum G (fun _ _ => True) (fun g d L => G (g + d) * (1 + L)) fibre 199 ℚ
      (u ^ 4 * a) (u ^ 6 * b) 1 ((fun p : ℚ × ℚ => (u ^ 2 * p.1, u ^ 3 * p.2)) ''
        {p ∈ integralPointsAwayFrom a b 1 | (B₁ : ℝ) < weightedPointHeight2 a b p.1}) trivial one_ne_zero hDiscScaled (by
        rintro _ ⟨q, hq, rfl⟩
        refine ⟨(hScaledCurve q hq.1).1, fun w hSixUnit2 hc' ha hb hw => hq.1.2 w u hSixUnit2 hc' ha hb ?_⟩
        rwa [← hDiscrScale2])
      (by rw [hinj.encard_image, hk]; exact not_le.1 hlt)
    obtain ⟨q, hq, rfl⟩ := hpT
    rw [hk, hd, hL, h1] at hp
    dsimp only at hp
    rw [(hScaledCurve q hq.1).2] at hp
    have hXNonneg : (0 : ℝ) ≤ X := Nat.cast_nonneg _
    rw [max_eq_right (by positivity)] at hp
    have := hq.2
    simp only [B₁, B₀, X] at this hab'
    push_cast at this hab' hp
    linarith
  have hlo : {p ∈ integralPointsAwayFrom a b 1 | weightedPointHeight2 a b p.1 ≤ B₁}.encard ≤ G (1 + constB) + G (1 + constB) := by
    have hN := (facts ℚ).2 constB
    rw [hd] at hN
    refine (encard_le_twice_scaled_x_encard _ (fun x => x ^ 3 + a * x + b) {x : ℚ | ht x ≤ constB}
      (pow_ne_zero 2 hu) fun p hp => ⟨hp.1.1, ?_⟩).trans (add_le_add hN hN)
    obtain ⟨hOnCurve, hw⟩ := hScaledCurve p hp.1
    have h2 := (hExplicitMass2 ℚ _ _ _ _ hOnCurve hDiscScaled).1
    rw [hw] at h2
    have h3 := hp.2
    have h4 : 0 ≤ ht (u ^ 3 * p.2) := div_nonneg (zero_le_logHeight₁ _) (Nat.cast_nonneg _)
    show ht (u ^ 2 * p.1) ≤ (constB : ℝ)
    simp only [constB]
    push_cast
    linarith
  calc (integralPointsAwayFrom a b 1).encard
      ≤ {p ∈ integralPointsAwayFrom a b 1 | (B₁ : ℝ) < weightedPointHeight2 a b p.1}.encard +
        {p ∈ integralPointsAwayFrom a b 1 | weightedPointHeight2 a b p.1 ≤ B₁}.encard :=
        (Set.encard_le_encard hsplit).trans (Set.encard_union_le _ _)
    _ ≤ ((2 * G (2 * 10 ^ 6) + 20 : ℕ) : ℕ∞) + (G (1 + constB) + G (1 + constB) : ℕ) := by
        gcongr
        exact_mod_cast hlo
    _ ≤ _ := by exact_mod_cast le_max_right _ _

theorem lifted_rational_and_scaling_bounds : LiftedRationalAndScalingBounds := by
  intro hMassHeight hExplicitMass2 sum G G' hlift facts fibre
  have hG := hlift.1
  have hGLift : 2 * G (2 * 10 ^ 6) + 25 ≤ G' 0 := by
    have := (scaling_constant_le_iterate hG 0).trans (hlift.2 0)
    simp only [add_zero] at this
    omega
  refine ⟨fun a b hΔ hHyp => ?_, fun F _ _ a b c hc hΔ hN => ?_⟩
  · have hDiscQ : 4 * (a : ℚ) ^ 3 + 27 * (b : ℚ) ^ 2 ≠ 0 := by exact_mod_cast hΔ
    refine (Set.encard_le_encard (minimal_model_points_subset                        hHyp)).trans
      ((rational_integral_points_explicit_le hMassHeight hExplicitMass2 sum                              facts fibre hDiscQ).trans ?_)
    exact_mod_cast (rational_count_bound_le_iterate hG).trans (hlift.2 0)
  · obtain ⟨u, hu, h⟩ := scaled_height_le_of_many_points hMassHeight hExplicitMass2 sum fibre hc hΔ
      (lt_of_le_of_lt (by exact_mod_cast hGLift) hN)
    refine ⟨u, hu, h.trans ?_⟩
    have hL := log_abs_discriminant_nonneg2 F
    have hK : (2400 : ℝ) + 400 * (G (2 * 10 ^ 6 + finrank ℚ F) : ℝ) ≤ G' (finrank ℚ F) := by
      exact_mod_cast (scaling_constant_le_iterate hG _).trans (hlift.2 _)
    have hX : (0 : ℝ) ≤ G (2 * 10 ^ 6 + finrank ℚ F) := Nat.cast_nonneg _
    nlinarith [mul_le_mul_of_nonneg_right hK (by linarith : (0 : ℝ) ≤ 1 + Real.log |(discr F : ℝ)|)]

end ArithmeticResults.Integral
