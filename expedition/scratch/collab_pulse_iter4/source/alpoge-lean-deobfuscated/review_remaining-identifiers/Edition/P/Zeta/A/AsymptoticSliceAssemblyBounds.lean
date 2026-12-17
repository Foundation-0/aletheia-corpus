/- Reading edition
Combines polynomial growth estimates with admissibility and average mass assumptions to
control good and bad slice counts, shifted profiles, and assembly budgets.
-/

module

public import P.Zeta.F.FinitePlaceScalesAndUniformBound
public import P.ZeroEstimates.L.LocalToGlobalApproximationDistance
public import P.Zeta.G.GoodBadSliceCountsAndAverageMass
public import P.Zeta.G.GridWeightsAndCombinedProfileLowerBound
public import P.Zeta.L.LargeLevelBranchTotalEstimate
public import P.Zeta.P.PolynomialBranchBudgetBound
public import P.Zeta.A.AsymptoticGridErrorBudget

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace ZetaTheory.GridApproximation.SliceAssemblyEstimates

open ZetaTheory ZetaTheory.GridApproximation

theorem scaleEta_pos_le_one {A x η : ℝ} (hA : 0 ≤ A) (hx : (2 : ℝ) ^ 11 ≤ x) (hη : η ≤ x ^ (-(2 * A + 8))) :
    η ≤ 1 / (2 : ℝ) ^ binaryPrecision A x := by
  have hx0 : 0 < x := lt_of_lt_of_le (by norm_num) hx
  have hx1 : 1 ≤ x := le_trans (by norm_num) hx
  have hg := degree_add_sum_filtration_defect_le.pow_dyadicDepth_upper hA hx1
  have h1 : (2 : ℝ) ^ binaryPrecision A x ≤ x ^ (2 * A + 8) := by
    have e : x ^ (2 * A + 8) = x * x ^ (2 * A + 7) := by
      rw [show (2 * A + 8 : ℝ) = 1 + (2 * A + 7) by ring, Real.rpow_add hx0, Real.rpow_one]
    rw [e]
    exact le_trans hg (mul_le_mul_of_nonneg_right hx (Real.rpow_nonneg hx0.le _))
  rw [Real.rpow_neg hx0.le] at hη
  rw [one_div]
  exact le_trans hη (inv_anti₀ (by positivity) h1)

theorem product_le_power {x A aQ c₀ P m G : ℝ} (hx : 2 ≤ x) (hc₀ : 0 ≤ c₀)
    (hP : P ≤ x ^ aQ) (hm0 : 0 ≤ m) (hm : m ≤ 51 * x) (hGNonneg : 0 ≤ G) (hG : G ≤ 2 ^ 11 * x ^ (2 * A + 7)) :
    P * m * G ≤ x ^ (3 * c₀ + |aQ| + 2 * A + 25) := by
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have h1 : x ^ aQ ≤ x ^ |aQ| := Real.rpow_le_rpow_of_exponent_le hx1 (le_abs_self _)
  have h2 : (2 : ℝ) ^ 17 ≤ x ^ (17 : ℝ) := by
    rw [show (17 : ℝ) = ((17 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact pow_le_pow_left₀ (by norm_num) hx 17
  have h3 : 1 ≤ x ^ (3 * c₀) := Real.one_le_rpow hx1 (by linarith)
  have e : x ^ (3 * c₀ + |aQ| + 2 * A + 25) =
      x ^ (3 * c₀) * x ^ (17 : ℝ) * (x ^ |aQ| * x ^ (1 : ℝ) * x ^ (2 * A + 7)) := by
    rw [← Real.rpow_add hx0, ← Real.rpow_add hx0, ← Real.rpow_add hx0, ← Real.rpow_add hx0]
    congr 1; ring
  rw [e, Real.rpow_one]
  have hu : 0 ≤ x ^ |aQ| * x * x ^ (2 * A + 7) :=
    mul_nonneg (mul_nonneg (Real.rpow_nonneg hx0.le _) hx0.le) (Real.rpow_nonneg hx0.le _)
  have hPowLower : (51 * 2 ^ 11 : ℝ) ≤ x ^ (3 * c₀) * x ^ (17 : ℝ) := by
    have := mul_le_mul h3 h2 (by norm_num) (Real.rpow_nonneg hx0.le _)
    linarith
  calc P * m * G ≤ x ^ |aQ| * (51 * x) * (2 ^ 11 * x ^ (2 * A + 7)) :=
        mul_le_mul (mul_le_mul (le_trans hP h1) hm hm0 (Real.rpow_nonneg hx0.le _)) hG hGNonneg
          (mul_nonneg (Real.rpow_nonneg hx0.le _) (by linarith))
    _ = (51 * 2 ^ 11) * (x ^ |aQ| * x * x ^ (2 * A + 7)) := by ring
    _ ≤ (x ^ (3 * c₀) * x ^ (17 : ℝ)) * (x ^ |aQ| * x * x ^ (2 * A + 7)) :=
        mul_le_mul_of_nonneg_right hPowLower hu

theorem cube_div_width_denominator_le {x c₀ aQ A : ℝ} (hx : 1 ≤ x) (hA : 0 ≤ A) {N n M : ℕ} (hN : 1 ≤ N)
    (hn : 1 ≤ n) (hM : 1 ≤ M) (hP : ((N * n * M : ℕ) : ℝ) ≤ x ^ aQ) :
    (x ^ c₀) ^ 3 / (invSqrtGridCard N n M : ℝ) ≤ x ^ (3 * c₀ + |aQ| + 2 * A + 25) := by
  have hx0 : 0 < x := by linarith
  have hP1 : (1 : ℝ) ≤ ((N * n * M : ℕ) : ℝ) := Nat.one_le_cast.mpr (Nat.mul_pos (Nat.mul_pos hN hn) hM)
  have hP0 : (0 : ℝ) < ((N * n * M : ℕ) : ℝ) := by linarith
  have ha : (invSqrtGridCard N n M : ℝ) = ((N * n * M : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) := by
    unfold invSqrtGridCard; exact Real.coe_toNNReal _ (Real.rpow_nonneg hP0.le _)
  have ha' : ((N * n * M : ℕ) : ℝ)⁻¹ ≤ (invSqrtGridCard N n M : ℝ) := by
    rw [ha, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hP1 (by norm_num)
  have hPos : 0 < (invSqrtGridCard N n M : ℝ) := lt_of_lt_of_le (inv_pos.2 hP0) ha'
  have hPa : 1 ≤ ((N * n * M : ℕ) : ℝ) * (invSqrtGridCard N n M : ℝ) := by
    calc (1 : ℝ) = ((N * n * M : ℕ) : ℝ) * ((N * n * M : ℕ) : ℝ)⁻¹ := (mul_inv_cancel₀ hP0.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_left ha' hP0.le
  have hS : 0 ≤ (x ^ c₀) ^ 3 := pow_nonneg (Real.rpow_nonneg hx0.le _) 3
  have hE : 0 ≤ x ^ |aQ| := Real.rpow_nonneg hx0.le _
  have h1 : x ^ aQ ≤ x ^ |aQ| := Real.rpow_le_rpow_of_exponent_le hx (le_abs_self _)
  have h2 : 1 ≤ x ^ (2 * A + 25) := Real.one_le_rpow hx (by linarith)
  have e : x ^ (3 * c₀ + |aQ| + 2 * A + 25) =
      x ^ c₀ * x ^ c₀ * x ^ c₀ * x ^ |aQ| * x ^ (2 * A + 25) := by
    rw [← Real.rpow_add hx0, ← Real.rpow_add hx0, ← Real.rpow_add hx0, ← Real.rpow_add hx0]
    congr 1; ring
  have hQ : ((N * n * M : ℕ) : ℝ) * (invSqrtGridCard N n M : ℝ) ≤ x ^ |aQ| * x ^ (2 * A + 25) * (invSqrtGridCard N n M : ℝ) := by
    refine mul_le_mul_of_nonneg_right ?_ hPos.le
    calc ((N * n * M : ℕ) : ℝ) ≤ x ^ |aQ| := le_trans hP h1
      _ = x ^ |aQ| * 1 := (mul_one _).symm
      _ ≤ x ^ |aQ| * x ^ (2 * A + 25) := mul_le_mul_of_nonneg_left h2 hE
  rw [e, div_le_iff₀ hPos]
  calc (x ^ c₀) ^ 3 = (x ^ c₀) ^ 3 * 1 := (mul_one _).symm
    _ ≤ (x ^ c₀) ^ 3 * (((N * n * M : ℕ) : ℝ) * (invSqrtGridCard N n M : ℝ)) := mul_le_mul_of_nonneg_left hPa hS
    _ ≤ (x ^ c₀) ^ 3 * (x ^ |aQ| * x ^ (2 * A + 25) * (invSqrtGridCard N n M : ℝ)) := mul_le_mul_of_nonneg_left hQ hS
    _ = _ := by ring

end ZetaTheory.GridApproximation.SliceAssemblyEstimates

namespace ZetaTheory.GridApproximation

open ZeroEstimates ZeroEstimates.Field ZeroEstimates.Field.Quantitative2 AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem conjugateBoxSumApprox.mono {w : Setup2 L} {σ : Type} [Fintype σ] [DecidableEq σ] {sc : InfiniteDepthScaling} {q : σ → ℕ}
    [∀ α, NeZero (q α)] {a : σ → (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {J : ∀ α, w.VanishingWeightsFamily sc (q α) (a α)}
    {R R' D D' ε ε' : ℝ} (h : conjugateBoxSumApprox w J R D ε) (hR : R ≤ R') (hD : D ≤ D') (hε : ε ≤ ε') :
    conjugateBoxSumApprox w J R' D' ε' := fun X hX =>
  ZeroEstimates.Field.Quantitative2.Setup2.PathApproximation.mono w (h X hX) hR hD (mul_le_mul_of_nonneg_right hε (Real.sqrt_nonneg _))

def weightedLogBound {N n M : ℕ} (f : Fin N → ℤ → ℕ) (h η β₀ : ℝ) (q₃ : ℕ) (C deltaRat x : ℝ) : ℝ :=
  h * (∑ α : Fin N × Fin n × Fin M, WeightSystem.wt (WeightSystem.indicatorBelow fun k => f α.1 k - α.2.1) η n 0 (levelCount2 β₀ η)) *
      Real.log q₃ + (N * n * M : ℕ) * h * n ^ 2 * (C * Real.log n + deltaRat * Real.log x)

def combinedSliceWeight {N n M : ℕ} (f : Fin N → ℤ → ℕ) (g : ℕ) (η x β₀ : ℝ) (τ : L ≃ₐ[ℚ] L) : ℝ :=
  ∑ ν : Fin (goodSliceCard N n M g) ⊕ Fin (badSliceCard N n M g), ∑ τ' : L ≃ₐ[ℚ] L,
    WeightSystem.wt (WeightSystem.indicatorBelow (ZetaTheory.combineProfiles L (goodShiftedProfiles f g) (badSliceProfiles f g η x) τ ν τ')) η n 0 (levelCount2 β₀ η)

def sliceAssemblyHeightBudget (w₀ : Setup2 L) (ϖ : 𝓞 L) {N n M : ℕ} (f : Fin N → ℤ → ℕ) (h η β₀ : ℝ) (q₃ : ℕ) (C deltaRat x S ν errTerm : ℝ) : ℝ :=
  heightBudget5 (Fintype.card (L ≃ₐ[ℚ] L)) n (invSqrtGridCard N n M) (weightedLogBound (n := n) (M := M) f h η β₀ q₃ C deltaRat x) S h ν (assemblyConstant w₀ ϖ)
    (errorBudget3 (Fintype.card (L ≃ₐ[ℚ] L)) n errTerm S)

theorem exists_slice_assembly_bounds (w₀ : Setup2 L) (ϖ : 𝓞 L) {β₀ c₁ : ℝ} (hβ₀ : 0 < β₀) (hFrickeTransform : β₀ ≤ 1 / 100) (hc₁ : 0 < c₁)
    (C : ℝ) :
    ∃ c₁' C' : ℝ, 0 < c₁' ∧ ∀ ϑ : ℝ, 0 < ϑ → ∀ δ : ℝ, 0 < δ → ∃ deltaRat : ℝ, 0 < deltaRat ∧ ∀ A a aQ : ℝ, 0 ≤ A → ∃ baseBound3 : ℝ, ∀ c₀ : ℝ,
    baseBound3 ≤ c₀ → ∃ a' x₂ : ℝ, ∀ x : ℝ, x₂ ≤ x →
    ∀ η : ℝ, x ^ (-a) ≤ η → η ≤ x ^ (-(2 * A + 8)) → ∀ n : ℕ, 1 ≤ n → x ^ ϑ ≤ n → (n : ℝ) ≤ x ^ (0.9 : ℝ) →
    ∀ (N M : ℕ) (f : Fin N → ℤ → ℕ), 1 ≤ N → 1 ≤ M → ((N * n * M : ℕ) : ℝ) ≤ x ^ aQ →
    (∀ t, isAdmissibleProfile β₀ η n (f t)) → c₁ * n ≤ averageProfileMass β₀ η f →
    (1 ≤ goodSliceCard N n M (binaryPrecision A x) ∧ (badSliceCard N n M (binaryPrecision A x) : ℝ) ≤ C' * goodSliceCard N n M (binaryPrecision A x) ∧
      ((goodSliceCard N n M (binaryPrecision A x) + badSliceCard N n M (binaryPrecision A x) : ℕ) : ℝ) ≤ x ^ a' ∧
      (∀ t, isAdmissibleProfile β₀ η n (goodShiftedProfiles (n := n) (M := M) f (binaryPrecision A x) t)) ∧ (∀ t b, isAdmissibleProfile β₀ η n (badSliceProfiles (n := n) (M := M) f (binaryPrecision A x) η x t b)) ∧
      c₁' * n ≤ averageProfileMass β₀ η (goodShiftedProfiles (n := n) (M := M) f (binaryPrecision A x))) ∧
    ∀ h : ℝ, 1 ≤ h → (x ^ c₀) ^ 50 ≤ h → ∀ q q₃ : ℕ, x ^ 2 ≤ Real.log q → Real.log q ≤ 2 * x ^ 2 → x ^ 2 ≤ Real.log q₃ →
    Real.log q₃ ≤ Real.log q + logHeightBound w₀ ϖ * n + Real.log x ^ 3 → ∀ ν : ℝ, 0 ≤ ν →
    ν ^ 2 ≤ 2000 * Fintype.card (L ≃ₐ[ℚ] L) * (n : ℝ) ^ 4 → ∀ τ : L ≃ₐ[ℚ] L,
      (x ^ (-(3 * A + 12)) ≤ 1 ∧ 0 ≤ weightedLogBound (n := n) (M := M) f h η β₀ q₃ C deltaRat x ∧
        weightedLogBound (n := n) (M := M) f h η β₀ q₃ C deltaRat x ≤ h ^ 2 * x ^ (100 * c₀) ∧
        (2 : ℝ) ^ binaryPrecision A x * (errorBudget3 (Fintype.card (L ≃ₐ[ℚ] L)) n (x ^ (-(3 * A + 12))) (x ^ c₀) +
          3 * binaryPrecision A x / x ^ c₀) ≤ 1 ∧
        sliceAssemblyHeightBudget w₀ ϖ (n := n) (M := M) f h η β₀ q₃ C deltaRat x (x ^ c₀) ν (x ^ (-(3 * A + 12))) + binaryPrecision A x * (x ^ c₀) ^ 46 ≤
          h ^ 2 * x ^ (100 * c₀) ∧
        (2 : ℝ) ^ binaryPrecision A x / (64 * n) * (sliceAssemblyHeightBudget w₀ ϖ (n := n) (M := M) f h η β₀ q₃ C deltaRat x (x ^ c₀) ν (x ^ (-(3 * A + 12))) +
          binaryPrecision A x * (x ^ c₀) ^ 46) ≤ h ^ 2 * x ^ (100 * c₀)) ∧
      (x ^ c₀) ^ 3 / invSqrtGridCard N n M ≤ x ^ a' ∧
      heightConst (binaryPrecision A x) (64 * n) (invSqrtGridCard N n M) (sliceAssemblyHeightBudget w₀ ϖ (n := n) (M := M) f h η β₀ q₃ C deltaRat x (x ^ c₀) ν (x ^ (-(3 * A + 12))))
          (x ^ c₀) ≤
        h * combinedSliceWeight (n := n) (M := M) f (binaryPrecision A x) η x β₀ τ * Real.log q + goodSliceCard N n M (binaryPrecision A x) * h * n ^ 2 *
          (C' * Real.log n + δ * Real.log x) ∧
      scaledErrorBound (binaryPrecision A x) (64 * n) (invSqrtGridCard N n M) (errorBudget3 (Fintype.card (L ≃ₐ[ℚ] L)) n (x ^ (-(3 * A + 12))) (x ^ c₀))
          (x ^ c₀) (Real.sqrt (N * n * M * (fiftyTimes n + 1) * Fintype.card (L ≃ₐ[ℚ] L) * 4 * n)) /
        Real.sqrt (goodSliceCard N n M (binaryPrecision A x) + badSliceCard N n M (binaryPrecision A x)) ≤ x ^ (-A) := by
  have hd : 1 ≤ Fintype.card (L ≃ₐ[ℚ] L) := Fintype.card_pos
  have hdR : (1 : ℝ) ≤ Fintype.card (L ≃ₐ[ℚ] L) := by exact_mod_cast hd
  have hGenericFiberNonneg : 0 ≤ logHeightBound w₀ ϖ := by
    unfold logHeightBound
    have := Real.log_nonneg (show (1 : ℝ) ≤ max (baseAssemblyConstant w₀ ϖ) 4 from le_trans (by norm_num) (le_max_right _ _))
    linarith
  have hs : 1 ≤ |C| + logHeightBound w₀ ϖ + |assemblyConstant w₀ ϖ| + 1 := by
    have := abs_nonneg C; have := abs_nonneg (assemblyConstant w₀ ϖ); linarith
  have hC' : (60 : ℝ) ≤ 1000 * Fintype.card (L ≃ₐ[ℚ] L) * (|C| + logHeightBound w₀ ϖ + |assemblyConstant w₀ ϖ| + 1) := by
    have := mul_le_mul hdR hs zero_le_one (by linarith)
    nlinarith
  refine ⟨c₁ ^ 2 / (4 * β₀), 1000 * Fintype.card (L ≃ₐ[ℚ] L) * (|C| + logHeightBound w₀ ϖ + |assemblyConstant w₀ ϖ| + 1),
    div_pos (pow_pos hc₁ 2) (by linarith), ?_⟩
  intro ϑ hTheta δ hδ
  refine ⟨δ / (1000 * Fintype.card (L ≃ₐ[ℚ] L)), div_pos hδ (by linarith), ?_⟩
  intro A a aQ hA
  refine ⟨2 * A + |aQ| + 20, ?_⟩
  intro c₀ hc₀
  have hC0Nonneg : 0 ≤ c₀ := by have := abs_nonneg aQ; linarith
  obtain ⟨x₁, hx₁⟩ := degree_add_sum_filtration_defect_le.symmetricTowerExcess w₀ ϖ hβ₀ hFrickeTransform C hTheta hδ hA hc₀
  obtain ⟨x₃, hx₃⟩ := degree_add_sum_filtration_defect_le.exists_polynomial_branch_threshold w₀ ϖ hβ₀ hFrickeTransform hc₁ C hδ hA hc₀
  obtain ⟨x₄, hx4⟩ := degree_add_sum_filtration_defect_le.eventually_normalized_error_le_rpow_neg hA hc₀ (Fintype.card (L ≃ₐ[ℚ] L)) hd
  refine ⟨3 * c₀ + |aQ| + 2 * A + 25, max (max x₁ x₃) (max x₄ ((2 : ℝ) ^ 11)), ?_⟩
  intro x hx η hEtaBound hEtaAux n hn hnLower3 hnx N M f hN hM hOneLeNnM hJoin hMass
  have hm1 := le_max_left x₁ x₃
  have hx3LeMax := le_max_right x₁ x₃
  have hx4LeMax := le_max_left x₄ ((2 : ℝ) ^ 11)
  have hTwoPowLeMax := le_max_right x₄ ((2 : ℝ) ^ 11)
  have hLeftLeMax := le_max_left (max x₁ x₃) (max x₄ ((2 : ℝ) ^ 11))
  have hRightLeMax := le_max_right (max x₁ x₃) (max x₄ ((2 : ℝ) ^ 11))
  have hx1Le : x₁ ≤ x := by linarith
  have hxThreeLe : x₃ ≤ x := by linarith
  have hx4Le : x₄ ≤ x := by linarith
  have hx2 : (2 : ℝ) ^ 11 ≤ x := by linarith
  have hx0 : 0 < x := lt_of_lt_of_le (by norm_num) hx2
  have hx1 : 1 ≤ x := le_trans (by norm_num) hx2
  have hxt : (2 : ℝ) ≤ x := le_trans (by norm_num) hx2
  have hg : 10 ≤ binaryPrecision A x := degree_add_sum_filtration_defect_le.ten_le_dyadicDepth A x
  have hEtaPos : 0 < η := lt_of_lt_of_le (Real.rpow_pos_of_pos hx0 _) hEtaBound
  have hEtaLe : η ≤ 1 / (2 : ℝ) ^ binaryPrecision A x := SliceAssemblyEstimates.scaleEta_pos_le_one hA hx2 hEtaAux
  have hEtaSmall : η ≤ 1 / 100 := by
    have hPowTenLe : (2 : ℝ) ^ 10 ≤ 2 ^ binaryPrecision A x := pow_le_pow_right₀ (by norm_num) hg
    have hInvLe := one_div_le_one_div_of_le (by norm_num) hPowTenLe
    have h12 : (1 : ℝ) / 2 ^ 10 ≤ 1 / 100 := by norm_num
    linarith
  have hnLeX : (n : ℝ) ≤ x := by
    have h := Real.rpow_le_rpow_of_exponent_le hx1 (show (0.9 : ℝ) ≤ 1 by norm_num)
    rw [Real.rpow_one] at h
    linarith
  have hCount2 := degree_add_sum_filtration_defect_le.goodSliceCard_add_badSliceCard N n M (binaryPrecision A x)
  have hB := degree_add_sum_filtration_defect_le.badSliceCard_le_sixty_mul_good N n M hn hg
  have hK := degree_add_sum_filtration_defect_le.one_le_goodSliceCard hN hn hM hg
  have hBranchLe : (badSliceCard N n M (binaryPrecision A x) : ℝ) ≤ 60 * goodSliceCard N n M (binaryPrecision A x) := by exact_mod_cast hB
  have hMainLe : ((N * n * M : ℕ) : ℝ) * (c₁ ^ 2 * n / (4 * β₀)) ≤
      ∑ α : Fin N × Fin n × Fin M, WeightSystem.wt (WeightSystem.indicatorBelow fun k => f α.1 k - α.2.1) η n 0 (levelCount2 β₀ η) := by
    refine le_trans (degree_add_sum_filtration_defect_le.card_mul_mass_le_shifted_sum f hJoin hβ₀ hEtaPos hN hn hM hc₁.le hMass) ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun α _ =>
      degree_add_sum_filtration_defect_le.scaled_sum_le_indicator_grid_weight hEtaPos fun k => le_trans (Nat.sub_le _ _) ((hJoin α.1).1 k)
  have hWeightSum3 : (∑ α : Fin N × Fin n × Fin M, WeightSystem.wt (WeightSystem.indicatorBelow fun k => f α.1 k - α.2.1) η n 0
      (levelCount2 β₀ η)) ≤ ((N * n * M : ℕ) : ℝ) * n := by
    calc _ ≤ ∑ _α : Fin N × Fin n × Fin M, (n : ℝ) :=
          Finset.sum_le_sum fun α _ => degree_add_sum_filtration_defect_le.indicator_grid_weight_le_cutoff _ hβ₀ hFrickeTransform hEtaPos hEtaSmall n
      _ = _ := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          simp only [Fintype.card_prod, Fintype.card_fin]
          push_cast
          ring
  have hSumNonneg : 0 ≤ ∑ α : Fin N × Fin n × Fin M,
      WeightSystem.wt (WeightSystem.indicatorBelow fun k => f α.1 k - α.2.1) η n 0 (levelCount2 β₀ η) :=
    le_trans (mul_nonneg (Nat.cast_nonneg _)
      (div_nonneg (mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _)) (by linarith))) hMainLe
  have hTotalLe : ((goodSliceCard N n M (binaryPrecision A x) + badSliceCard N n M (binaryPrecision A x) : ℕ) : ℝ) ≤
      x ^ (3 * c₀ + |aQ| + 2 * A + 25) := by
    rw [hCount2]
    have hCastEq : ((fiftyTimes n : ℕ) : ℝ) = 50 * n := by unfold fiftyTimes; push_cast; ring
    have e : ((N * n * M * ((fiftyTimes n + 1) * 2 ^ binaryPrecision A x) : ℕ) : ℝ) =
        ((N * n * M : ℕ) : ℝ) * ((fiftyTimes n : ℝ) + 1) * (2 : ℝ) ^ binaryPrecision A x := by push_cast; ring
    rw [e]
    exact SliceAssemblyEstimates.product_le_power hxt hC0Nonneg hOneLeNnM (by positivity) (by rw [hCastEq]; linarith)
      (by positivity) (degree_add_sum_filtration_defect_le.pow_dyadicDepth_upper hA hx1)
  refine ⟨⟨hK, le_trans hBranchLe (mul_le_mul_of_nonneg_right hC' (Nat.cast_nonneg _)), hTotalLe,
    fun t => degree_add_sum_filtration_defect_le.goodShiftedProfiles_admissible f _ hJoin t,
    fun t b => degree_add_sum_filtration_defect_le.badSliceProfiles_admissible f _ hJoin hFrickeTransform hEtaPos hEtaLe hn hnLeX t b, ?_⟩, ?_⟩
  · have := degree_add_sum_filtration_defect_le.averageProfileMass_goodShifted_ge (M := M) f hJoin hβ₀ hEtaPos hN hn hM hg hc₁.le hMass
    calc c₁ ^ 2 / (4 * β₀) * n = c₁ ^ 2 * n / (4 * β₀) := by ring
      _ ≤ _ := this
  intro h hLower hUpper18 q q₃ hqLower hTwoLe hqComparison hqThreeBound ν hSignBound hν τ
  have hLogQThreeLe : Real.log q₃ ≤ 2 * x ^ 2 + logHeightBound w₀ ϖ * n + Real.log x ^ 3 := by linarith
  obtain ⟨hBase, hWitnessValid, hWitnessBound⟩ := hx4 x hx4Le n hn hnx N M hN hM hOneLeNnM
  have hS : 0 < x ^ c₀ := Real.rpow_pos_of_pos hx0 _
  have hErrLe : errorBudget3 (Fintype.card (L ≃ₐ[ℚ] L)) n (x ^ (-(3 * A + 12))) (x ^ c₀) ≤ 1 := by
    have h2g : (1 : ℝ) ≤ 2 ^ binaryPrecision A x := one_le_pow₀ (by norm_num)
    have h3 : 0 ≤ 3 * (binaryPrecision A x : ℝ) / x ^ c₀ := div_nonneg (by positivity) hS.le
    exact le_trans (le_add_of_nonneg_right h3)
      (le_trans (le_mul_of_one_le_left (add_nonneg hBase h3) h2g) hWitnessValid)
  obtain ⟨reductionWitness, hReductionBound, hReductionSpec, hReductionLe⟩ := hx₃ x hxThreeLe n hn hnx N M hN hM hOneLeNnM _ hMainLe hWeightSum3 h hLower hUpper18
    (Real.log q₃) hqComparison hLogQThreeLe ν hSignBound hν _ hBase hErrLe
  have hRowCountLe : ((N * n * M * ((fiftyTimes n + 1) * 2 ^ binaryPrecision A x) : ℕ) : ℝ) ≤ 61 * (goodSliceCard N n M (binaryPrecision A x) : ℝ) := by
    rw [← hCount2]; push_cast; linarith
  have hBranch := degree_add_sum_filtration_defect_le.combined_profile_weight_sum_lower (M := M) f (binaryPrecision A x) hJoin hβ₀ hFrickeTransform hEtaPos hEtaLe hn hnLeX τ
  have hex := hx₁ x hx1Le n hn hnLower3 hnx N M hN hM hOneLeNnM _ _ _ hSumNonneg hWeightSum3 hRowCountLe hBranch h hLower hUpper18
    (Real.log q) (Real.log q₃) hqLower hTwoLe hqComparison hqThreeBound ν hSignBound hν _ hBase hErrLe
  have hRpowLeOne : x ^ (-(3 * A + 12)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hx1 (by linarith)
  refine ⟨⟨hRpowLeOne, reductionWitness, hReductionBound, hWitnessValid, hReductionSpec, hReductionLe⟩, SliceAssemblyEstimates.cube_div_width_denominator_le hx1 hA hN hn hM hOneLeNnM, hex, ?_⟩
  rw [← Nat.cast_add, hCount2]
  exact hWitnessBound

end ZetaTheory.GridApproximation
