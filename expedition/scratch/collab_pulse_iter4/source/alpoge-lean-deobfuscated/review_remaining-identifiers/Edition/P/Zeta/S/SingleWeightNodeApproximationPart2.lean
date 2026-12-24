/- Reading edition
Assuming band approximants exist and the main approximation hypothesis, shows a
single-weight node family is controlled by a scaled stack of band families with error
Θ^(−A) under explicit modulus and parameter constraints.
-/

module

public import P.Zeta.B.BandProfileApproximationStructures
public import P.Zeta.S.ScaleParameterHypotheses
public import P.Zeta.P.ProfileFamilyScaleConditions
public import P.Zeta.B.BandApproximantAssembly
public import P.Zeta.M.MainApproximationStatement
public import P.Zeta.T.TransferCertificateApproximationAssembly
public import P.Zeta.E.ExponentialAndPowerScaleBounds
public import P.Zeta.S.ShiftedGridProfileCorrespondence
public import P.Zeta.B.BaseGridBandAndWeightIdentities
public import P.Zeta.S.ScaleParameterMonotonicity
public import P.ZeroEstimates.W.WideScalePowerAndErrorEstimates

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.DefectVanishesOn.SingleWeightNodeApproximation

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate

set_option maxHeartbeats 800000 in
theorem single_weight_node_family_approx (hH : BandApproximantExists) (hT : ZetaTheory.BlockIndex3.MainApproximation) : ∃ threshold3 : ℕ, ∀ ce : ℕ, threshold3 ≤ ce → ∀ A : ℝ,
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (Θ B x : ℝ) (w : Setup2) (sc : InfiniteDepthScaling) (h η : ℝ) (m r M : ℕ) (g : ℤ → ℕ),
    ProfileFamilyConstruction.ProfileScaleHypotheses ce c B x sc h → BandScaleBounds c Θ sc h η M → r + 1 ≤ M → 1 ≤ r → r ≤ m →
    (m : ℝ) ≤ sc.n → HasBandSupport η m (fun _ : Unit => g) → PrimePowerApproximation.isAdmissible2 sc →
    ∀ (Q₁ Q₀ : ℕ) [NeZero Q₁] [NeZero Q₀], (Q₀ : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 ≤ Q₁ →
      Real.log Q₁ + Real.log Q₀ ≤ sc.T ^ (1 / 1000 : ℝ) → sc.Y ^ (3 * sc.n) * (h * sc.T) ^ c ≤ Q₀ →
    ∀ (J : w.VanishingWeights sc Q₁ ((WeightSystem.indicatorBelow g).toBoundedStep h η))
      (J₀ : ∀ l : Fin (r + 1), w.VanishingWeights sc Q₀ ((weightedBandProfile r g l).toBoundedStep h η)),
    ∀ R : ℕ, 2 / 5 * h * sc.G ^ 2 ≤ R → (R : ℝ) ≤ sc.G ^ 4 →
      ControlledApprox (Full2.singleWeightNodeFamily r 0 J Q₀ (Real.toNNReal (2 / 5 * h)) R)
        (StructuralData.smul (10 * r : ℝ≥0) (StructuralData.stack fun β : Unit × Fin (r + 1) => (J₀ β.2).toRationalApproximantFamily.toStructuralData))
        (Θ ^ (-A)) := by
  obtain ⟨ceMin2, hCeSpec⟩ := Full2.full2 hT hH
  refine ⟨ceMin2, fun ce hce A => ?_⟩
  obtain ⟨C, cF, hF⟩ := hCeSpec ce hce ⌈A⌉₊
  obtain ⟨c', hD⟩ := DefectVanishesOn.exists_const_for_balance_and_scale ceMin2 (max cF C)
  refine ⟨c' + cF + C + 1, fun c hc => ?_⟩
  intro Θ B x w sc h η m r M g hProdCompat hSt hrM hr1 hrm hmn hDepthPos hScaleOk Q₁ Q₀ _ _ hQ hLogQ hScaledYBound J J₀ R hR1 hSqBound
  have hOneLeT : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hScaleOk.1
  have hTPos : (0 : ℝ) < sc.T := by linarith
  have hHundredLeTheta : (100 : ℝ) ≤ Θ := hSt.ge
  have hOneLeTheta : (1 : ℝ) ≤ Θ := le_trans (by norm_num) hHundredLeTheta
  have hThetaPowCLeT : Θ ^ c ≤ sc.T := hSt.pow_le
  have hThetaPowPrimeLeT : Θ ^ c' ≤ sc.T := (pow_le_pow_right₀ hOneLeTheta (by omega)).trans hThetaPowCLeT
  have hThetaPowCFLeT : Θ ^ cF ≤ sc.T := (pow_le_pow_right₀ hOneLeTheta (by omega)).trans hThetaPowCLeT
  have hOneLeH : (1 : ℝ) ≤ h := (one_le_pow₀ hOneLeT).trans hProdCompat.hPowLeH
  have hh : 0 < h := by linarith
  have hη : 0 < η := hSt.hEtaPos7
  have hEtaLeOneDivFifty : η ≤ 1 / 50 := hSt.scaleEta_pos_le_one.trans (by norm_num)
  have hx : 1 ≤ x := by
    have h2 : 1 < ⌈x⌉₊ := lt_of_lt_of_le (by norm_num) (le_trans hSt.hNBound5 hProdCompat.scaled_linear_term_le_fourth_pow)
    have := (Nat.lt_ceil.mp h2).le
    exact_mod_cast this
  have hProdCompatLower := SieveParams.IndexSize.scaleParameters_mono hx (show c' ≤ c by omega) hProdCompat
  have hLogThetaNonneg : 0 ≤ Real.log Θ := Real.log_nonneg hOneLeTheta
  have hi₀ : ((⌈(C : ℝ) * Real.log Θ / η⌉₊ : ℕ) : ℝ) * η ≤ ((max cF C : ℕ) : ℝ) * Real.log Θ + 1 := by
    have h1 : ((⌈(C : ℝ) * Real.log Θ / η⌉₊ : ℕ) : ℝ) < (C : ℝ) * Real.log Θ / η + 1 :=
      Nat.ceil_lt_add_one (div_nonneg (mul_nonneg (Nat.cast_nonneg _) hLogThetaNonneg) hη.le)
    have h2 : ((⌈(C : ℝ) * Real.log Θ / η⌉₊ : ℕ) : ℝ) * η ≤ (C : ℝ) * Real.log Θ + η := by
      have := mul_le_mul_of_nonneg_right h1.le hη.le
      rw [add_mul, div_mul_cancel₀ _ hη.ne', one_mul] at this
      exact this
    have h3 : (C : ℝ) ≤ ((max cF C : ℕ) : ℝ) := by exact_mod_cast le_max_right cF C
    have h4 := mul_le_mul_of_nonneg_right h3 hLogThetaNonneg
    have h5 : η ≤ 1 := by linarith [hSt.scaleEta_pos_le_one]
    linarith
  obtain ⟨hBaseAux, hValid, hBetaTPowLeG⟩ := hD ce B x sc h η Θ hh hη hEtaLeOneDivFifty ⌈(C : ℝ) * Real.log Θ / η⌉₊ ⌈Real.log 2 / η⌉₊ hProdCompatLower hce hScaleOk hHundredLeTheta hThetaPowPrimeLeT
    hSt.eta hi₀ rfl
  have hOneLeBeta : (1 : ℝ) ≤ (Base.baseGrid2 h η hh hη hEtaLeOneDivFifty ⌈(C : ℝ) * Real.log Θ / η⌉₊ ⌈Real.log 2 / η⌉₊).β := (one_le_pow₀ hOneLeT).trans hValid.2.2.1
  have hBetaLeH : (Base.baseGrid2 h η hh hη hEtaLeOneDivFifty ⌈(C : ℝ) * Real.log Θ / η⌉₊ ⌈Real.log 2 / η⌉₊).β ≤ h := by
    show h * Real.exp (-(((⌈(C : ℝ) * Real.log Θ / η⌉₊ : ℕ) : ℝ) * η)) ≤ h
    exact mul_le_of_le_one_right hh.le (Real.exp_le_one_iff.mpr (by
      have : 0 ≤ ((⌈(C : ℝ) * Real.log Θ / η⌉₊ : ℕ) : ℝ) * η := mul_nonneg (Nat.cast_nonneg _) hη.le
      linarith))
  have hOneLeBetaT : (1 : ℝ) ≤ (Base.baseGrid2 h η hh hη hEtaLeOneDivFifty ⌈(C : ℝ) * Real.log Θ / η⌉₊ ⌈Real.log 2 / η⌉₊).β * sc.T := by nlinarith
  have hBetaTPowCFLeG : ((Base.baseGrid2 h η hh hη hEtaLeOneDivFifty ⌈(C : ℝ) * Real.log Θ / η⌉₊ ⌈Real.log 2 / η⌉₊).β * sc.T) ^ cF ≤ sc.G := (pow_le_pow_right₀ hOneLeBetaT (le_max_left cF C)).trans hBetaTPowLeG
  have hOneLeHT : (1 : ℝ) ≤ h * sc.T := by nlinarith
  have hOneLeG : (1 : ℝ) ≤ sc.G := (one_le_pow₀ hOneLeHT).trans hProdCompat.scaleCondition
  have hGPowCFLeLambda : sc.G ^ cF ≤ sc.ω.Λ := (pow_le_pow_right₀ hOneLeG (by omega)).trans hProdCompat.lambdaLower
  have hrn : r ≤ sc.n := hrm.trans (by exact_mod_cast hmn)
  have hRLeTheta : (r : ℝ) ≤ Θ := by
    have h1 : ((r + 1 : ℕ) : ℝ) ≤ M := by exact_mod_cast hrM
    push_cast at h1
    linarith [hSt.names]
  have hLogBetaTLeTheta : Real.log ((Base.baseGrid2 h η hh hη hEtaLeOneDivFifty ⌈(C : ℝ) * Real.log Θ / η⌉₊ ⌈Real.log 2 / η⌉₊).β * sc.T) ≤ Θ :=
    (Real.log_le_log (by linarith) (mul_le_mul_of_nonneg_right hBetaLeH hTPos.le)).trans hSt.hT
  have hϖ : (((Real.toNNReal (2 / 5 * h)) : ℝ≥0) : ℝ) = 2 / 5 * ((Base.baseGrid2 h η hh hη hEtaLeOneDivFifty ⌈(C : ℝ) * Real.log Θ / η⌉₊ ⌈Real.log 2 / η⌉₊).β * Real.exp ((⌈(C : ℝ) * Real.log Θ / η⌉₊ : ℕ) * (Base.baseGrid2 h η hh hη hEtaLeOneDivFifty ⌈(C : ℝ) * Real.log Θ / η⌉₊ ⌈Real.log 2 / η⌉₊).η)) := by
    rw [Real.coe_toNNReal _ (by linarith)]
    show 2 / 5 * h = 2 / 5 * (h * Real.exp (-(((⌈(C : ℝ) * Real.log Θ / η⌉₊ : ℕ) : ℝ) * η)) * Real.exp (((⌈(C : ℝ) * Real.log Θ / η⌉₊ : ℕ) : ℝ) * η))
    rw [mul_assoc h, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  have hShiftedGLeN : ∀ i, (fun i : ℕ => g ((i : ℤ) - ⌈(C : ℝ) * Real.log Θ / η⌉₊)) i ≤ sc.n := fun i => (hDepthPos.1 () _).trans (by exact_mod_cast hmn)
  have hShiftedGSupport : ∀ i, (fun i : ℕ => g ((i : ℤ) - ⌈(C : ℝ) * Real.log Θ / η⌉₊)) i ≠ 0 → i < (Base.baseGrid2 h η hh hη hEtaLeOneDivFifty ⌈(C : ℝ) * Real.log Θ / η⌉₊ ⌈Real.log 2 / η⌉₊).K ∧
      (Base.baseGrid2 h η hh hη hEtaLeOneDivFifty ⌈(C : ℝ) * Real.log Θ / η⌉₊ ⌈Real.log 2 / η⌉₊).schemeTensor i ⊆ Set.Icc (3 * (((Real.toNNReal (2 / 5 * h)) : ℝ≥0) : ℝ)) (4 * (((Real.toNNReal (2 / 5 * h)) : ℝ≥0) : ℝ)) := by
    intro i hi
    rw [Real.coe_toNNReal _ (by linarith)]
    exact ShiftedGridComparison.occupied_cell_index_and_subset hh hη hEtaLeOneDivFifty ⌈(C : ℝ) * Real.log Θ / η⌉₊ (hDepthPos.2 ()) i hi
  have hScaledHGSqLeR : (((Real.toNNReal (2 / 5 * h)) : ℝ≥0) : ℝ) * sc.G ^ 2 ≤ R := by
    rw [Real.coe_toNNReal _ (by linarith)]
    exact hR1
  have hCLeY : (C : ℝ) ≤ sc.Y := by
    have hb := one_add_mul_le_pow (show (-2 : ℝ) ≤ 1 by norm_num) C
    have h2C : (1 + 1 : ℝ) ^ C ≤ Θ ^ C := pow_le_pow_left₀ (by norm_num) (by linarith) C
    have h3 : Θ ^ C ≤ Θ ^ c := pow_le_pow_right₀ hOneLeTheta (by omega)
    have h4 : sc.T ≤ h * sc.T := le_mul_of_one_le_left hTPos.le hOneLeH
    have h5 : h * sc.T ≤ (h * sc.T) ^ c := le_self_pow₀ hOneLeHT (by omega)
    have hHTPowLeY : (h * sc.T) ^ c ≤ sc.Y := hProdCompat.lamLower.trans sc.lo_le_Y
    linarith
  have hOneLeY : (1 : ℝ) ≤ sc.Y := ((one_le_pow₀ hOneLeHT).trans hProdCompat.lamLower).trans sc.lo_le_Y
  have hYNonneg : (0 : ℝ) ≤ sc.Y := by linarith
  have hCPowRLeYPowN : (C : ℝ) ^ r ≤ sc.Y ^ sc.n :=
    (pow_le_pow_left₀ (Nat.cast_nonneg _) hCLeY r).trans (pow_le_pow_right₀ hOneLeY hrn)
  have hBetaTPowLeHTPow : ((Base.baseGrid2 h η hh hη hEtaLeOneDivFifty ⌈(C : ℝ) * Real.log Θ / η⌉₊ ⌈Real.log 2 / η⌉₊).β * sc.T) ^ cF ≤ (h * sc.T) ^ c :=
    (pow_le_pow_left₀ (by linarith) (mul_le_mul_of_nonneg_right hBetaLeH hTPos.le) cF).trans
      (pow_le_pow_right₀ hOneLeHT (by omega))
  have hYPowProdLeTriplePow : sc.Y ^ sc.n * sc.Y ^ sc.n ≤ sc.Y ^ (3 * sc.n) := by
    rw [← pow_add]
    exact pow_le_pow_right₀ hOneLeY (by omega)
  have hScaledProdLeQZero : (C : ℝ) ^ r * sc.Y ^ sc.n * ((Base.baseGrid2 h η hh hη hEtaLeOneDivFifty ⌈(C : ℝ) * Real.log Θ / η⌉₊ ⌈Real.log 2 / η⌉₊).β * sc.T) ^ cF ≤ Q₀ := by
    calc (C : ℝ) ^ r * sc.Y ^ sc.n * ((Base.baseGrid2 h η hh hη hEtaLeOneDivFifty ⌈(C : ℝ) * Real.log Θ / η⌉₊ ⌈Real.log 2 / η⌉₊).β * sc.T) ^ cF
        ≤ sc.Y ^ sc.n * sc.Y ^ sc.n * (h * sc.T) ^ c :=
          mul_le_mul (mul_le_mul_of_nonneg_right hCPowRLeYPowN (pow_nonneg hYNonneg _)) hBetaTPowLeHTPow (pow_nonneg (by linarith) _)
            (mul_nonneg (pow_nonneg hYNonneg _) (pow_nonneg hYNonneg _))
      _ ≤ sc.Y ^ (3 * sc.n) * (h * sc.T) ^ c := mul_le_mul_of_nonneg_right hYPowProdLeTriplePow (pow_nonneg (by linarith) _)
      _ ≤ Q₀ := hScaledYBound
  have key : ∀ (a : ℕ → ℝ → ℝ≥0), a = Full2.bandIndicatorProfile2 (Base.baseGrid2 h η hh hη hEtaLeOneDivFifty ⌈(C : ℝ) * Real.log Θ / η⌉₊ ⌈Real.log 2 / η⌉₊) (fun i : ℕ => g ((i : ℤ) - ⌈(C : ℝ) * Real.log Θ / η⌉₊)) →
      ∀ (a' : Fin (r + 1) → ℕ → ℝ → ℝ≥0), (∀ l, a' l = Full2.shiftedRampProfile (Base.baseGrid2 h η hh hη hEtaLeOneDivFifty ⌈(C : ℝ) * Real.log Θ / η⌉₊ ⌈Real.log 2 / η⌉₊) (fun i : ℕ => g ((i : ℤ) - ⌈(C : ℝ) * Real.log Θ / η⌉₊)) r l) →
      ∀ (J : w.VanishingWeights sc Q₁ a) (J₀ : ∀ l, w.VanishingWeights sc Q₀ (a' l)),
      ControlledApprox (Full2.singleWeightNodeFamily r 0 J Q₀ (Real.toNNReal (2 / 5 * h)) R)
        (StructuralData.smul (10 * r : ℝ≥0) (StructuralData.stack fun β : Unit × Fin (r + 1) => (J₀ β.2).toRationalApproximantFamily.toStructuralData))
        (Θ ^ (-((⌈A⌉₊ : ℕ) : ℝ))) := by
    intro a ha a' ha' J J₀
    obtain rfl : a' = fun l : Fin (r + 1) => Full2.shiftedRampProfile (Base.baseGrid2 h η hh hη hEtaLeOneDivFifty ⌈(C : ℝ) * Real.log Θ / η⌉₊ ⌈Real.log 2 / η⌉₊) (fun i : ℕ => g ((i : ℤ) - ⌈(C : ℝ) * Real.log Θ / η⌉₊)) r l := funext ha'
    subst ha
    exact hF w sc (Base.baseGrid2 h η hh hη hEtaLeOneDivFifty ⌈(C : ℝ) * Real.log Θ / η⌉₊ ⌈Real.log 2 / η⌉₊) hBaseAux (ZeroEstimates.WideScale.wide_scale_parameters_antitone hValid (le_max_left cF C)) hBetaTPowCFLeG hScaleOk hGPowCFLeLambda hProdCompat.eEq
      Θ r hr1 hrn hRLeTheta hHundredLeTheta hThetaPowCFLeT hSt.hSymm hLogBetaTLeTheta (show η ≤ 1 / 10 by linarith [hSt.scaleEta_pos_le_one]) _ ⌈(C : ℝ) * Real.log Θ / η⌉₊ le_rfl le_rfl
      hϖ (fun i : ℕ => g ((i : ℤ) - ⌈(C : ℝ) * Real.log Θ / η⌉₊)) hShiftedGLeN hShiftedGSupport R hScaledHGSqLeR hSqBound Q₁ Q₀ hQ hLogQ hScaledProdLeQZero J J₀
  have hKeyEstimate := key _ (by rw [Base.step_profile_eq_toBoundedStep, ShiftedGridComparison.depthProfile_eq_shifted_grid hη ⌈(C : ℝ) * Real.log Θ / η⌉₊ (hDepthPos.2 ())]) _
    (fun l => (ShiftedGridComparison.shifted_grid_eq_graded_boundedStep hh hη hEtaLeOneDivFifty ⌈(C : ℝ) * Real.log Θ / η⌉₊ (hDepthPos.2 ()) r l).symm) J J₀
  intro X hX
  refine (hKeyEstimate X hX).trans ?_
  exact Real.rpow_le_rpow_of_exponent_le hOneLeTheta (neg_le_neg (Nat.le_ceil A))

end ZetaTheory.DefectVanishesOn.SingleWeightNodeApproximation
