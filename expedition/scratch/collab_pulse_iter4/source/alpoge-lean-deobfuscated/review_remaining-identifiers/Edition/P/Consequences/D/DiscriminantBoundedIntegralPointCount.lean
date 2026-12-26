/- Reading edition
Combines fibre and height estimates with growth function iteration to bound integral point
counts when the auxiliary height and logarithmic field discriminant are bounded.
-/

module
public import P.Consequences.Q.QuantitativeIntegralAndThueStatements
public import P.Consequences.L.LiftedRationalPointAndScalingBounds
public import P.Vojta.G.GrowthIterationAndJumpClosure

@[expose] public section

noncomputable section
namespace ArithmeticResults.Integral
open NumberField Height Module Polynomial StatementData ArithmeticCore.V.Vojta ArithmeticResults.RelativeHeightBounds ArithmeticResults.Curves2

def discrBoundedIntegralPointCount (G : ℕ → ℕ) : Prop := ∀ (F : Type) [Field F] [NumberField F] (a b c : F) (H : ℕ), c ≠ 0 →
  ht c ≤ H → Real.log |(discr F : ℝ)| ≤ H → 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 →
    (integralPointsAwayFrom a b c).encard ≤ G (finrank ℚ F + H)

private lemma log_abs_discriminant_nonneg3 (F : Type) [Field F] [NumberField F] : 0 ≤ Real.log |(discr F : ℝ)| :=
  Real.log_nonneg (by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero F))

private lemma le_growth_iterate_of_le3 {G : ℕ → ℕ} (hG : Good G) {x i : ℕ} (b j : ℕ) (hx : x ≤ G^[i] b) (hij : i ≤ j) :
    x ≤ G^[j] b :=
  hx.trans ((growth_closure_properties_hold G hG).2.2.2.1 i j b b hij le_rfl)

private lemma discr_count_bound_le_iterate {G : ℕ → ℕ} (hG : Good G) (d H X B₀ B₁ bigConst3 : ℕ) (hX : X = G (2 * 10 ^ 6 + d))
    (hB₀ : B₀ = H + 2400 + 400 * X * (1 + H)) (hB₁ : B₁ = B₀ + H + 2 * X * (1 + H) + 10)
    (hBigDef : bigConst3 = 100 * (1 + B₀ + B₁)) :
    max (2 * G (2 * 10 ^ 6) + 25) (2 * G (2 * 10 ^ 6) + 20 + (G (d + bigConst3) + G (d + bigConst3))) ≤ G^[99] (d + H) := by
  subst hX hB₀ hB₁ hBigDef
  obtain ⟨-, -, -, hmono, hBounded, hGrowthStep, -⟩ := growth_closure_properties_hold G hG
  set b := d + H
  have up : ∀ {x i : ℕ} (j : ℕ), x ≤ G^[i] b → i ≤ j → x ≤ G^[j] b := fun j hx hij =>
    le_growth_iterate_of_le3 hG b j hx hij
  have hc : ∀ n ≤ 10 ^ 9, n ≤ G^[3] b := fun n hn => hn.trans (hGrowthStep b)
  have hd : d ≤ G^[3] b := hmono 0 3 d b (by norm_num) (by omega)
  have hH : H ≤ G^[3] b := hmono 0 3 H b (by norm_num) (by omega)
  have s1 := (hBounded 3 b _ _ (hc (2 * 10 ^ 6) (by norm_num)) hd).1
  have hTailBound := (hBounded 4 b _ _ s1 s1).2.2.2.2.2
  have hHeadBound := (hBounded 3 b _ _ (hc 1 (by norm_num)) hH).1
  have hMulConstX := (hBounded 5 b _ _ (up 5 (hc 400 (by norm_num)) (by norm_num)) hTailBound).2.1
  have hMulConstXHeight := (hBounded 6 b _ _ hMulConstX (up 6 hHeadBound (by norm_num))).2.1
  have a1 := (hBounded 3 b _ _ hH (hc 2400 (by norm_num))).1
  have hBoundSeven := (hBounded 7 b _ _ (up 7 a1 (by norm_num)) hMulConstXHeight).1
  have p2 := (hBounded 5 b _ _ (up 5 (hc 2 (by norm_num)) (by norm_num)) hTailBound).2.1
  have hMulHeight2 := (hBounded 6 b _ _ p2 (up 6 hHeadBound (by norm_num))).2.1
  have c1 := (hBounded 8 b _ _ hBoundSeven (up 8 hH (by norm_num))).1
  have c2 := (hBounded 9 b _ _ c1 (up 9 hMulHeight2 (by norm_num))).1
  have hBoundTen := (hBounded 10 b _ _ c2 (up 10 (hc 10 (by norm_num)) (by norm_num))).1
  have e1 := (hBounded 8 b _ _ (up 8 (hc 1 (by norm_num)) (by norm_num)) hBoundSeven).1
  have e2 := (hBounded 11 b _ _ (up 11 e1 (by norm_num)) hBoundTen).1
  have hb := (hBounded 12 b _ _ (up 12 (hc 100 (by norm_num)) (by norm_num)) e2).2.1
  have hBoundThirteen := (hBounded 13 b _ _ (up 13 hd (by norm_num)) hb).1
  have gg := (hBounded 14 b _ _ hBoundThirteen hBoundThirteen).2.2.2.2.2
  have hBoundFifteen := (hBounded 15 b _ _ gg gg).1
  have hProfile := (hBounded 3 b _ _ (hc (2 * 10 ^ 6) (by norm_num)) (hc (2 * 10 ^ 6) (by norm_num))).2.2.2.2.2
  have hProfileStep := (hBounded 4 b _ _ (up 4 (hc 2 (by norm_num)) (by norm_num)) hProfile).2.1
  have hBoundFive := (hBounded 5 b _ _ hProfileStep (up 5 (hc 20 (by norm_num)) (by norm_num))).1
  have hBoundFiveAlt := (hBounded 5 b _ _ hProfileStep (up 5 (hc 25 (by norm_num)) (by norm_num))).1
  have tot := (hBounded 16 b _ _ (up 16 hBoundFive (by norm_num)) hBoundFifteen).1
  exact max_le (up 99 hBoundFiveAlt (by norm_num)) (up 99 tot (by norm_num))

private lemma discr_bounded_point_count_explicit (hMassHeight : WeightedMassHeightProperties) (hExplicitMass2 : ExplicitWeightedMassHeightBounds)
    (sum : FibreImpliesExplicitSmallMass) {G : ℕ → ℕ} (facts : DiscriminantAndHeightCountBound G) (fibre : UnrestrictedDenseHeightBound G) {F : Type} [Field F]
    [NumberField F] {a b c : F} {H : ℕ} (hc : c ≠ 0) (hcHeight4 : ht c ≤ H) (hDiscLe5 : Real.log |(discr F : ℝ)| ≤ H)
    (hΔ : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) {X B₀ B₁ bigConst3 : ℕ} (hX : X = G (2 * 10 ^ 6 + finrank ℚ F))
    (hB₀ : B₀ = H + 2400 + 400 * X * (1 + H)) (hB₁ : B₁ = B₀ + H + 2 * X * (1 + H) + 10)
    (hBigDef : bigConst3 = 100 * (1 + B₀ + B₁)) :
    (integralPointsAwayFrom a b c).encard ≤ (max (2 * G (2 * 10 ^ 6) + 25) (2 * G (2 * 10 ^ 6) + 20 +
      (G (finrank ℚ F + bigConst3) + G (finrank ℚ F + bigConst3))) : ℕ) := by
  by_cases hNotLe10 : (integralPointsAwayFrom a b c).encard ≤ (2 * G (2 * 10 ^ 6) + 25 : ℕ)
  · exact hNotLe10.trans (by exact_mod_cast le_max_left _ _)
  obtain ⟨u, hu, hab⟩ := scaled_height_le_of_many_points hMassHeight hExplicitMass2 sum fibre hc hΔ (not_le.1 hNotLe10)
  rw [← hX] at hab
  set L := Real.log |(discr F : ℝ)|
  have hLNonneg : 0 ≤ L := log_abs_discriminant_nonneg3 F
  have hXNonneg : (0 : ℝ) ≤ X := Nat.cast_nonneg _
  have hHNonneg : (0 : ℝ) ≤ H := Nat.cast_nonneg _
  have hXLMulLe : (X : ℝ) * (1 + L) ≤ X * (1 + H) := mul_le_mul_of_nonneg_left (by linarith) hXNonneg
  have hB0Eq : (B₀ : ℝ) = H + 2400 + 400 * (X * (1 + H)) := by rw [hB₀]; push_cast; ring
  have hBOneCast : (B₁ : ℝ) = B₀ + H + 2 * (X * (1 + H)) + 10 := by rw [hB₁]; push_cast; ring
  have hErrorCast : (bigConst3 : ℝ) = 100 * (1 + B₀ + B₁) := by rw [hBigDef]; push_cast; ring
  have hab' : ht (u ^ 4 * a) + ht (u ^ 6 * b) ≤ (B₀ : ℝ) := by
    have e : 400 * (X : ℝ) * (1 + L) = 400 * (X * (1 + L)) := by ring
    rw [e] at hab
    linarith
  obtain ⟨hScale, -, hh⟩ := hMassHeight
  have hDiscrScale : 4 * (u ^ 4 * a) ^ 3 + 27 * (u ^ 6 * b) ^ 2 = u ^ 12 * (4 * a ^ 3 + 27 * b ^ 2) := by ring
  have hDiscScaled : 4 * (u ^ 4 * a) ^ 3 + 27 * (u ^ 6 * b) ^ 2 ≠ 0 := by
    rw [hDiscrScale]; exact mul_ne_zero (pow_ne_zero _ hu) hΔ
  have hScaledPoint : ∀ p ∈ integralPointsAwayFrom a b c, (u ^ 3 * p.2) ^ 2 = (u ^ 2 * p.1) ^ 3 + u ^ 4 * a * (u ^ 2 * p.1) +
      u ^ 6 * b ∧ weightedPointHeight2 (u ^ 4 * a) (u ^ 6 * b) (u ^ 2 * p.1) = weightedPointHeight2 a b p.1 := by
    intro p hp
    have hOnCurve : (u ^ 3 * p.2) ^ 2 = (u ^ 2 * p.1) ^ 3 + u ^ 4 * a * (u ^ 2 * p.1) + u ^ 6 * b := by
      linear_combination u ^ 6 * hp.1
    exact ⟨hOnCurve, (hh F a b p.1 p.2 hp.1 hΔ).2.2.1 u hu⟩
  have hsplit : integralPointsAwayFrom a b c ⊆ {p ∈ integralPointsAwayFrom a b c | (B₁ : ℝ) < weightedPointHeight2 a b p.1} ∪
      {p ∈ integralPointsAwayFrom a b c | weightedPointHeight2 a b p.1 ≤ B₁} := fun p hp =>
    (lt_or_ge (B₁ : ℝ) (weightedPointHeight2 a b p.1)).elim (fun h => Or.inl ⟨hp, h⟩) fun h => Or.inr ⟨hp, h⟩
  have hhi : {p ∈ integralPointsAwayFrom a b c | (B₁ : ℝ) < weightedPointHeight2 a b p.1}.encard ≤
      (2 * G (2 * 10 ^ 6) + 20 : ℕ) := by
    by_contra hlt
    have hinj : Set.InjOn (fun p : F × F => (u ^ 2 * p.1, u ^ 3 * p.2))
        {p ∈ integralPointsAwayFrom a b c | (B₁ : ℝ) < weightedPointHeight2 a b p.1} := by
      rintro ⟨x₁, y₁⟩ - ⟨x₂, y₂⟩ - h
      simp only [Prod.mk.injEq] at h
      rw [mul_left_cancel₀ (pow_ne_zero 2 hu) h.1, mul_left_cancel₀ (pow_ne_zero 3 hu) h.2]
    have hk : 10 ^ 4 * (199 + 1) = 2 * 10 ^ 6 := by norm_num
    obtain ⟨p, hpT, hp⟩ := sum G (fun _ _ => True) (fun g d L => G (g + d) * (1 + L)) fibre 199 F
      (u ^ 4 * a) (u ^ 6 * b) c ((fun p : F × F => (u ^ 2 * p.1, u ^ 3 * p.2)) ''
        {p ∈ integralPointsAwayFrom a b c | (B₁ : ℝ) < weightedPointHeight2 a b p.1}) trivial hc hDiscScaled (by
        rintro _ ⟨q, hq, rfl⟩
        refine ⟨(hScaledPoint q hq.1).1, fun w hUnitU hc' ha hb hw => hq.1.2 w u hUnitU hc' ha hb ?_⟩
        rwa [← hDiscrScale])
      (by rw [hinj.encard_image, hk]; exact not_le.1 hlt)
    obtain ⟨q, hq, rfl⟩ := hpT
    rw [hk] at hp
    dsimp only at hp
    rw [(hScaledPoint q hq.1).2, ← hX, max_eq_right (by positivity)] at hp
    have := hq.2
    push_cast at hp
    have hB0Nonneg : (0 : ℝ) ≤ B₀ := Nat.cast_nonneg _
    linarith
  have hlo : {p ∈ integralPointsAwayFrom a b c | weightedPointHeight2 a b p.1 ≤ B₁}.encard ≤
      G (finrank ℚ F + bigConst3) + G (finrank ℚ F + bigConst3) := by
    have hN := (facts F).2 bigConst3
    refine (encard_le_twice_scaled_x_encard _ (fun x => x ^ 3 + a * x + b) {x : F | ht x ≤ bigConst3}
      (pow_ne_zero 2 hu) fun p hp => ⟨hp.1.1, ?_⟩).trans (add_le_add hN hN)
    obtain ⟨hOnCurve, hw⟩ := hScaledPoint p hp.1
    have h2 := (hExplicitMass2 F _ _ _ _ hOnCurve hDiscScaled).1
    rw [hw] at h2
    have h3 := hp.2
    have h4 : 0 ≤ ht (u ^ 3 * p.2) := div_nonneg (zero_le_logHeight₁ _) (Nat.cast_nonneg _)
    show ht (u ^ 2 * p.1) ≤ (bigConst3 : ℝ)
    linarith
  calc (integralPointsAwayFrom a b c).encard
      ≤ {p ∈ integralPointsAwayFrom a b c | (B₁ : ℝ) < weightedPointHeight2 a b p.1}.encard +
        {p ∈ integralPointsAwayFrom a b c | weightedPointHeight2 a b p.1 ≤ B₁}.encard :=
        (Set.encard_le_encard hsplit).trans (Set.encard_union_le _ _)
    _ ≤ ((2 * G (2 * 10 ^ 6) + 20 : ℕ) : ℕ∞) + (G (finrank ℚ F + bigConst3) + G (finrank ℚ F + bigConst3) : ℕ) := by
        gcongr
        exact_mod_cast hlo
    _ ≤ _ := by exact_mod_cast le_max_right _ _

theorem discr_bounded_point_count_of_lift (hMassHeight : WeightedMassHeightProperties) (hExplicitMass2 : ExplicitWeightedMassHeightBounds) (sum : FibreImpliesExplicitSmallMass)
    (G G' : ℕ → ℕ) (hL : Lift G G') (facts : DiscriminantAndHeightCountBound G) (fibre : UnrestrictedDenseHeightBound G) : discrBoundedIntegralPointCount G' := by
  intro F _ _ a b c H hc hcHeight4 hDiscLe5 hΔ
  obtain ⟨X, hX⟩ : ∃ X, X = G (2 * 10 ^ 6 + finrank ℚ F) := ⟨_, rfl⟩
  obtain ⟨B₀, hB₀⟩ : ∃ B₀, B₀ = H + 2400 + 400 * X * (1 + H) := ⟨_, rfl⟩
  obtain ⟨B₁, hB₁⟩ : ∃ B₁, B₁ = B₀ + H + 2 * X * (1 + H) + 10 := ⟨_, rfl⟩
  obtain ⟨bigConst3, hBigDef⟩ : ∃ bigConst3, bigConst3 = 100 * (1 + B₀ + B₁) := ⟨_, rfl⟩
  refine (discr_bounded_point_count_explicit hMassHeight hExplicitMass2 sum facts fibre hc hcHeight4 hDiscLe5 hΔ hX hB₀ hB₁ hBigDef).trans ?_
  exact_mod_cast (discr_count_bound_le_iterate hL.1 _ H X B₀ B₁ bigConst3 hX hB₀ hB₁ hBigDef).trans (hL.2 _)

end ArithmeticResults.Integral
