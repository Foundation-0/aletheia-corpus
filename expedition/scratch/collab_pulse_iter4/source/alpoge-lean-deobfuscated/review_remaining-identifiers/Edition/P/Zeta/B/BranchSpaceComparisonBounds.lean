/- Reading edition
Assembles hypotheses to show the entropy-type term 3·(100/ϖ) is small compared with
Θ^(−A)√card, supporting later cut estimates on branch spaces.
-/

module
public import P.Zeta.B.BandProfileApproximationStructures
public import P.Zeta.S.ScaleParameterHypotheses
public import P.Zeta.P.ProfileFamilyScaleConditions
public import P.Zeta.B.BandApproximantAssembly
public import P.Zeta.S.ShiftedProfileStageDefinitions
public import P.Zeta.M.MainApproximationStatement


@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.DefectVanishesOn.BranchSpaceBounds

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.WeightedStepFiberCompatibility ZetaTheory.MatrixExpBound ZetaTheory.Filter ZetaTheory.ProjectiveLineShells

open Classical

theorem inverse_height_le_scaled_sqrt_card (hH : BandApproximantExists) (hT : ZetaTheory.BlockIndex3.MainApproximation) : ∃ threshold3 : ℕ, ∀ ce : ℕ, threshold3 ≤ ce → ∃ C₀ : ℝ,
    ∀ C : ℝ, C₀ ≤ C → ∀ A : ℝ, ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (Θ B x : ℝ) (w : Setup2) (sc : InfiniteDepthScaling) (h η : ℝ) (m r : ℕ) (σ₀ : Type) [Fintype σ₀] [DecidableEq σ₀]
      (g : σ₀ → ℤ → ℕ) (q q' : ℕ) [NeZero q] [NeZero q'] (modulus5 : ℕ) (D R o ε U δ : ℝ),
    ProfileFamilyConstruction.ProfileScaleHypotheses ce c B x sc h → BandScaleBounds c Θ sc h η (Fintype.card (σ₀ × Fin (r + 1))) → 1 ≤ r → r ≤ m →
    (m : ℝ) ≤ sc.n → HasBandSupport η m g → 0 < η → η ≤ 1 / 10000 → (q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 ≤ q → Real.log q ≤ Θ →
    sc.Y ^ (3 * sc.n) * (h * sc.T) ^ c ≤ q' →
    C * r ^ 2 * (R + Real.sqrt (Fintype.card (σ₀ × Fin (r + 1)) * Real.log q) * Real.log sc.T) * (2 / 5 * h) ≤ modulus5 →
    (modulus5 : ℝ) ≤ 2 / 5 * h * Θ ^ C →
    0 ≤ ε → ε ≤ 1 → 0 ≤ D → D ≤ h * sc.T → 1 ≤ R → Nonempty σ₀ → 0 ≤ o → o ≤ sc.T ^ (-(6 / 10 : ℝ)) → 0 ≤ δ → sc.T ^ (1 / 1000 : ℝ) / 10 ≤ U → U ≤ sc.T ^ (1 / 1000 : ℝ) / 2 →
    PrimePowerApproximation.isAdmissible2 sc →
    ∀ S : BandExpansionData w sc h η σ₀ g q D R o ε (3 * sc.n * Real.log sc.Y) U δ,
    ∀ (Q₀ Q₁ : ℕ) [NeZero Q₀] [NeZero Q₁], (q' : ℝ) * sc.T ^ 10 ≤ Q₀ → (q : ℝ) * sc.T ^ 10 ≤ Q₁ →
      (Q₀ : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 ≤ Q₁ → 3 * sc.n * Real.log sc.Y ≤ Real.log Q₁ → Real.log Q₁ ≤ U →
      Real.log Q₁ + Real.log Q₀ ≤ sc.T ^ (1 / 1000 : ℝ) →
    ∀ J : ∀ a : σ₀, w.VanishingWeights sc Q₁ ((WeightSystem.indicatorBelow (g a)).toBoundedStep h η),
    ∀ R' : ℕ, 2 / 5 * h * sc.G ^ 2 ≤ R' → (R' : ℝ) ≤ sc.G ^ 4 →
      3 * (100 / ((Real.toNNReal (2 / 5 * h)) : ℝ)) ≤ 2 / 5 * (Θ ^ (-A) * Real.sqrt (Fintype.card (σ₀ × Fin (r + 1)))) := by
  refine ⟨0, fun ce _ => ⟨0, fun C _ A => ⟨max 1 (⌈A⌉₊ + 2), ?_⟩⟩⟩
  intro c hc Θ B x w sc h η m r σ₀ _ _ g q q' _ _ modulus5 D R o ε U δ hE hS
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hPremise
  intros
  haveI := hPremise
  have hΘ : (100 : ℝ) ≤ Θ := hS.ge
  have hOneLeTheta : (1 : ℝ) ≤ Θ := by linarith
  have hThetaPos : 0 < Θ := by linarith
  have hc1 : 1 ≤ c := le_trans (le_max_left _ _) hc
  have hCeilAAddTwoLeC : ⌈A⌉₊ + 2 ≤ c := le_trans (le_max_right _ _) hc
  have hThetaPowCLeT : Θ ^ c ≤ sc.T := hS.pow_le
  have hOneLeT : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ hOneLeTheta) hThetaPowCLeT
  have hTLeTPow : sc.T ≤ sc.T ^ c := le_self_pow₀ hOneLeT (by omega)
  have hh : Θ ^ c ≤ h := hThetaPowCLeT.trans (hTLeTPow.trans hE.hPowLeH)
  have hAAddTwoLeC : A + 2 ≤ (c : ℝ) := by
    have h1 : A ≤ (⌈A⌉₊ : ℝ) := Nat.le_ceil A
    have h2 : ((⌈A⌉₊ + 2 : ℕ) : ℝ) ≤ c := by exact_mod_cast hCeilAAddTwoLeC
    push_cast at h2
    linarith
  have hThetaPowAAddTwoLeH : Θ ^ (A + 2) ≤ h := by
    calc Θ ^ (A + 2) ≤ Θ ^ (c : ℝ) := Real.rpow_le_rpow_of_exponent_le hOneLeTheta hAAddTwoLeC
      _ = Θ ^ c := Real.rpow_natCast Θ c
      _ ≤ h := hh
  have ha0 : 0 < Θ ^ A := Real.rpow_pos_of_pos hThetaPos A
  have hTenThousandLeThetaSq : (10000 : ℝ) ≤ Θ ^ 2 := by
    calc (10000 : ℝ) = 100 ^ 2 := by norm_num
      _ ≤ Θ ^ 2 := by gcongr
  have hh' : Θ ^ A * 10000 ≤ h := by
    rw [Real.rpow_add hThetaPos, Real.rpow_two] at hThetaPowAAddTwoLeH
    exact (mul_le_mul_of_nonneg_left hTenThousandLeThetaSq ha0.le).trans hThetaPowAAddTwoLeH
  have hHPos : 0 < h := lt_of_lt_of_le (by positivity) hh'
  have hs : (1 : ℝ) ≤ Real.sqrt (Fintype.card (σ₀ × Fin (r + 1))) := by
    rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
    exact Real.sqrt_le_sqrt (by exact_mod_cast Fintype.card_pos)
  rw [Real.coe_toNNReal _ (by linarith), Real.rpow_neg hThetaPos.le]
  have hinv : 10000 ≤ (Θ ^ A)⁻¹ * h := by
    rw [le_inv_mul_iff₀ ha0]
    exact hh'
  have hInvThetaPowPos : 0 < (Θ ^ A)⁻¹ := inv_pos.2 ha0
  have key : 3 * (100 / (2 / 5 * h)) ≤ 2 / 5 * (Θ ^ A)⁻¹ := by
    rw [show 3 * (100 / (2 / 5 * h)) = 750 / h by field_simp; ring, div_le_iff₀ hHPos]
    calc (750 : ℝ) ≤ 2 / 5 * 10000 := by norm_num
      _ ≤ 2 / 5 * ((Θ ^ A)⁻¹ * h) := by gcongr
      _ = 2 / 5 * (Θ ^ A)⁻¹ * h := by ring
  calc 3 * (100 / (2 / 5 * h)) ≤ 2 / 5 * (Θ ^ A)⁻¹ := key
    _ = 2 / 5 * ((Θ ^ A)⁻¹ * 1) := by ring
    _ ≤ 2 / 5 * ((Θ ^ A)⁻¹ * Real.sqrt (Fintype.card (σ₀ × Fin (r + 1)))) := by gcongr

end ZetaTheory.DefectVanishesOn.BranchSpaceBounds
