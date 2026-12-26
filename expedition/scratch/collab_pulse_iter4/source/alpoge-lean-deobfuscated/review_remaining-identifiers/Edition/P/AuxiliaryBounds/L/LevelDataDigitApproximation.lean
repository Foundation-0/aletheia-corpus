/- Reading edition
Shows box sums of zeros vanish and, from a perturbation bound, derives that level data
with rational approximants yields a small digit-level distance bound.
-/

module
public import P.AuxiliaryBounds.L.LevelDataTransferEstimates
public import P.AuxiliaryBounds.R.RepeatedSamplingPairingBound
public import P.AuxiliaryBounds.L.LevelDataSymmetricStability
public import P.ZeroEstimates.D.DigitShiftsAndQuotientApproximation
public import P.AuxiliaryBounds.I.InfiniteDepthScaleMonotonicity
public import P.AuxiliaryBounds.L.LevelDataSpecialization
public import P.ZeroEstimates.A.AlphaBoundFromMainScaleInequality
public import P.AuxiliaryBounds.B.BinaryEntropySqrtBounds
public import P.AuxiliaryBounds.B.BalancedMapsAndIndependence
import P.Auxiliary.C.CenteredFiltrationDistanceSplitting
import P.Auxiliary.B.BoundedStepProfilesAndIntegrals
import P.PrimeCoordinates.U.UniformLocalVariablesAndIndependence
import P.PrimeCoordinates.L.LocalConfigurationsAndEventProbabilities

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open scoped NNReal BigOperators
namespace ZeroEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

theorem boxSum_zero2 {X : Type} [MetricSpace X] [MetricCone X] [CompleteCATZeroSpace X] {σ : Type} (s : Finset σ) :
    coneSum s (fun _ => (0 : X)) = 0 := by
  unfold coneSum
  induction s.toList with
  | nil => rfl
  | cons a l ih => rw [List.map_cons, List.foldr_cons, ih, MetricCone.box_zero]

namespace LevelData

theorem exists_level_data_digit_bound (hR : PerturbationDistanceBound) : ∃ c : ℕ, ∀ (w : Setup2) (sc sc' : InfiniteDepthScaling) (g : ExtendedGridPoint) (Lp : ℕ)
    (t : TowerConstants2 g Lp) (L : LevelData) (G₀ e₀ ε₀ : ℝ), L.AdmissibleScale c sc' g t G₀ e₀ ε₀ →
    sc'.T = sc.T ^ 20 → sc.T ^ 8 ≤ (L.N : ℝ) → (L.N : ℝ) ≤ 2 * sc.T ^ 8 → sc.T ^ 20 ≤ g.β → sc'.e ≤ (sc'.T ^ 2)⁻¹ → 0 < L.n →
    Real.log (((L.q₀ : ℕ) : ℝ) ^ (2 * L.b * L.n + L.b₀)) ≤ sc.T →
    ∀ (shiftedFamily4 : ∀ r k, w.RationalApproximantFamily sc'.ω (L.stepModulus k) sc'.n (t.trunc r).toBoundedStep G₀ G₀ e₀ sc'.τ ε₀)
      (stepFamily2 : ∀ r k, w.RationalApproximantFamily sc'.ω (L.M k) sc'.n (t.trunc r).toBoundedStep G₀ G₀ e₀ sc'.τ ε₀),
    (∀ r k (X : SampleDomain → ZMod (L.stepModulus k)), Uniform2 X → norm2 ((shiftedFamily4 r k).Y X) ≤ 2 * √sc.T) →
    ∀ (n' : ℕ), L.n ≤ n' → n' ≤ 2 * L.b * L.n + L.b₀ → ∀ κ : ℝ, 0 ≤ κ → 16 * (L.n : ℝ) * κ * sc.T ≤ 1 →
    (∀ k, 0 < k → k < L.n → -κ ≤ pairing2 (partitionValue w.A.toEquivariantModel fun ω =>
          (((project2 (L.M 0) (L.largeRecursionAtLevel 0) ω).val / (L.q₀ : ℕ) ^ n' : ℕ) : ZMod ((L.q₀ : ℕ) ^ (2 * L.b * L.n + L.b₀ - n'))))
      ((stepFamily2 (L.n - k) k).Y (project2 (L.M k) (L.largeRecursionAtLevel k)))) →
    pairing2 (partitionValue w.A.toEquivariantModel fun ω =>
          (((project2 (L.M 0) (L.largeRecursionAtLevel 0) ω).val / (L.q₀ : ℕ) ^ n' : ℕ) : ZMod ((L.q₀ : ℕ) ^ (2 * L.b * L.n + L.b₀ - n')))) ((stepFamily2 L.n 0).Y (project2 (L.M 0) (L.largeRecursionAtLevel 0))) ≤ 1 / (2 * sc.T) := by
  obtain ⟨c₁, hFirstConstant⟩ := dist_chain_affine_le_of_perturbation hR
  obtain ⟨c₂, hBoundC2⟩ := dist_rename_affine_le_of_perturbation hR
  refine ⟨max (max c₁ c₂) 3, ?_⟩
  intro w sc sc' g Lp t L G₀ e₀ ε₀ hF hT' hN1 hN2 hβ heBound hEnergyNonneg hT shiftedFamily4 stepFamily2 hBound n' hn hk κ hκ hKappaAux hpos
  have hF₁ : L.AdmissibleScale c₁ sc' g t G₀ e₀ ε₀ := hF.mono (by omega)
  have hF₂ : L.AdmissibleScale c₂ sc' g t G₀ e₀ ε₀ := hF.mono (by omega)
  have hFMono : L.AdmissibleScale 3 sc' g t G₀ e₀ ε₀ := hF.mono (by omega)
  have hHundredLeT : (100 : ℝ) ≤ sc.T := sc.hundred_le_T
  have hOneLeT : (1 : ℝ) ≤ sc.T := by linarith
  have hHundredLeT2 : (100 : ℝ) ≤ sc'.T := sc'.hundred_le_T
  have hTT' : sc.T ≤ sc'.T := by rw [hT']; exact le_self_pow₀ hOneLeT (by norm_num)
  have hBetaNonneg : 0 ≤ g.β := le_trans (by positivity) hβ
  have hOneLeQZero : (1 : ℝ) ≤ ((L.q₀ : ℕ) : ℝ) := by exact_mod_cast L.q₀.2.one_lt.le
  obtain ⟨gc, yLow, hSign, hNondegB, hYProperty⟩ := L.exists_disjoint_support_swaps
  have hB := hFirstConstant w sc' g Lp t L G₀ e₀ ε₀ hF₁ shiftedFamily4 stepFamily2
  have hS : ∀ j < L.N, dist ((w.A.pl L.q₀).nu2 (g.β.toNNReal • (gc j • L.exists_renaming_shift_digit w (fun r => (t.trunc r).toBoundedStep) shiftedFamily4)))
      ((w.A.pl L.q₀).nu2 (g.β.toNNReal • L.exists_renaming_shift_digit w (fun r => (t.trunc r).toBoundedStep) shiftedFamily4)) ≤
      2 * L.n * g.β / sc'.T + 20 * L.n * sc'.e * g.β := fun j hj =>
    hBoundC2 w sc' g Lp t (L.specializeEncoded j hj) G₀ e₀ ε₀ (hF₂.specializeEncoded j hj) shiftedFamily4 (gc j) (fun k hk => (hSign j hj).1 k hk)
  have hu3 : sc'.T ^ 3 ≤ (L.u : ℝ) := hFMono.hPowerLower5
  have hUPos : (0 : ℝ) < L.u := lt_of_lt_of_le (by positivity) hu3
  have hx0 : 0 ≤ ((L.n : ℝ) + 2) / L.u := by positivity
  have hRatioLe : ((L.n : ℝ) + 2) / L.u ≤ (sc'.T ^ 2)⁻¹ := by
    rw [div_le_iff₀ hUPos]
    have h3 : (sc'.T ^ 2)⁻¹ * sc'.T ^ 3 = sc'.T := by field_simp
    calc ((L.n : ℝ) + 2) ≤ sc'.T := hF.card_le
      _ = (sc'.T ^ 2)⁻¹ * sc'.T ^ 3 := h3.symm
      _ ≤ (sc'.T ^ 2)⁻¹ * L.u := mul_le_mul_of_nonneg_left hu3 (by positivity)
  have hu : ((L.n : ℝ) + 2) / L.u ≤ 1 / 2 := by
    refine le_trans hRatioLe ?_
    rw [one_div]
    exact inv_anti₀ (by norm_num) (by nlinarith)
  have hTwentyFourNLe : 24 * (L.n : ℝ) ≤ sc.T := by
    have hFourLeLogHundred : (4 : ℝ) ≤ Real.log 100 := by
      rw [Real.le_log_iff_exp_le (by norm_num)]
      have h := Real.exp_one_lt_d9
      have h0 := (Real.exp_pos 1).le
      calc Real.exp 4 = Real.exp 1 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
        _ ≤ 2.7182818286 ^ 4 := by gcongr
        _ ≤ 100 := by norm_num
    have hFourLeLog : (4 : ℝ) ≤ L.b * Real.log ((L.q₀ : ℕ) : ℝ) := by
      have h1 : (100 : ℝ) ≤ (L.u : ℝ) := le_trans (by nlinarith) hu3
      have h2 : Real.log (L.u : ℝ) = L.b * Real.log ((L.q₀ : ℕ) : ℝ) := by
        simp [LevelData.u, Real.log_pow]
      rw [← h2]
      exact le_trans hFourLeLogHundred (Real.log_le_log (by norm_num) h1)
    have hExpLe : 6 * L.b * L.n ≤ 2 * L.b * L.n + L.b₀ := by nlinarith [L.hb0Large, L.hb1Large]
    have hlq : 0 ≤ Real.log ((L.q₀ : ℕ) : ℝ) := Real.log_nonneg hOneLeQZero
    have h1 : Real.log (((L.q₀ : ℕ) : ℝ) ^ (2 * L.b * L.n + L.b₀)) =
        ((2 * L.b * L.n + L.b₀ : ℕ) : ℝ) * Real.log ((L.q₀ : ℕ) : ℝ) := Real.log_pow _ _
    have h2 : ((6 * L.b * L.n : ℕ) : ℝ) * Real.log ((L.q₀ : ℕ) : ℝ) ≤
        ((2 * L.b * L.n + L.b₀ : ℕ) : ℝ) * Real.log ((L.q₀ : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hExpLe) hlq
    have h3 : 24 * (L.n : ℝ) ≤ ((6 * L.b * L.n : ℕ) : ℝ) * Real.log ((L.q₀ : ℕ) : ℝ) := by
      push_cast
      have := mul_le_mul_of_nonneg_left hFourLeLog (by positivity : (0 : ℝ) ≤ 6 * L.n)
      nlinarith
    linarith
  have hLogPowLe : Real.log (((L.q₀ : ℕ) : ℝ) ^ (2 * L.b * L.n + L.b₀)) ≤ sc'.T := le_trans hT hTT'
  have hcop := affine_transfer_estimate w sc' g t L shiftedFamily4 stepFamily2 hn hk hEnergyNonneg gc yLow hYProperty
    (fun j hj => hNondegB.1.comp fun x => x ⟨j, hj⟩) hκ hB hS hpos hLogPowLe hu
  have hq : (L.q₀ : ℕ) ^ (2 * L.b * L.n + L.b₀ - L.n) =
      (L.q₀ : ℕ) ^ (n' - L.n) * (L.q₀ : ℕ) ^ (2 * L.b * L.n + L.b₀ - n') := by
    rw [← pow_add]; congr 1; omega
  have hY' : Uniform2 fun ω (j : Fin L.N) => ((((yLow j ω).val / (L.q₀ : ℕ) ^ (n' - L.n) : ℕ)) :
      ZMod ((L.q₀ : ℕ) ^ (2 * L.b * L.n + L.b₀ - n'))) :=
    hNondegB.comp (isBalanced_pi_map fun _ => isBalanced_div_cast hq)
  have hLogCardLeT : Real.log (Fintype.card (ZMod ((L.q₀ : ℕ) ^ (2 * L.b * L.n + L.b₀ - n')))) ≤ sc.T := by
    rw [ZMod.card]
    refine le_trans ?_ hT
    push_cast
    exact Real.log_le_log (pow_pos (by linarith) _) (pow_le_pow_right₀ hOneLeQZero (by omega))
  have hvol : (w.A.pl L.q₀).volume3 ((w.A.pl L.q₀).nu2 (g.β.toNNReal • L.exists_renaming_shift_digit w (fun r => (t.trunc r).toBoundedStep) shiftedFamily4)) = 0 :=
    ((w.A.pl L.q₀).center_properties _ 0).2.1
  have hε : (0 : ℝ) < (sc.T ^ 3)⁻¹ := by positivity
  have hInvTCubeLeOne : (sc.T ^ 3)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hOneLeT)
  have hsum := card_mul_partition_pairing_le w _ hvol (fun (j : Fin L.N) ω => ((((yLow j ω).val / (L.q₀ : ℕ) ^ (n' - L.n) : ℕ)) :
      ZMod ((L.q₀ : ℕ) ^ (2 * L.b * L.n + L.b₀ - n')))) hY' (by positivity) hLogCardLeT hε hInvTCubeLeOne
    (fun j => hcop j j.2)
  have hX : norm2 (L.exists_renaming_shift_digit w (fun r => (t.trunc r).toBoundedStep) shiftedFamily4) ≤ L.n * (2 * √sc.T) := by
    unfold LevelData.exists_renaming_shift_digit
    have h0 := boxSum_zero2 (X := w.A.M.F) (Finset.range L.n)
    calc norm2 (coneSum (Finset.range L.n) fun k => (shiftedFamily4 (L.n - k) k).Y (L.X k))
        = dist (coneSum (Finset.range L.n) fun k => (shiftedFamily4 (L.n - k) k).Y (L.X k))
            (coneSum (Finset.range L.n) fun _ => (0 : w.A.M.F)) := by rw [h0]; rfl
      _ ≤ ∑ k ∈ Finset.range L.n, dist ((shiftedFamily4 (L.n - k) k).Y (L.X k)) 0 := dist_finset_box_sum_le_sum_dist _ _ _
      _ ≤ ∑ _k ∈ Finset.range L.n, 2 * √sc.T :=
          Finset.sum_le_sum fun k hk => hBound _ _ _ (L.nondegenerate_X2 (Finset.mem_range.1 hk))
      _ = L.n * (2 * √sc.T) := by simp
  have hD : dist ((w.A.pl L.q₀).nu2 (g.β.toNNReal • L.exists_renaming_shift_digit w (fun r => (t.trunc r).toBoundedStep) shiftedFamily4)) ImportedChain.o ≤
      g.β * norm2 (L.exists_renaming_shift_digit w (fun r => (t.trunc r).toBoundedStep) shiftedFamily4) := by
    rw [(w.A.pl L.q₀).dist_center_origin]
    calc norm2 (g.β.toNNReal • L.exists_renaming_shift_digit w (fun r => (t.trunc r).toBoundedStep) shiftedFamily4).center2
        ≤ norm2 (g.β.toNNReal • L.exists_renaming_shift_digit w (fun r => (t.trunc r).toBoundedStep) shiftedFamily4) := Filtration2.norm_truncation_le (w.A.pl L.q₀).mass_eq_one _
      _ = g.β * norm2 (L.exists_renaming_shift_digit w (fun r => (t.trunc r).toBoundedStep) shiftedFamily4) := by
          rw [MetricCone.normOf_smul, Real.coe_toNNReal _ hBetaNonneg]
  have hErrLe : entropyScale (((L.n : ℝ) + 2) / L.u) sc'.T ≤ 3 * (sc.T ^ 3)⁻¹ := by
    have hT12Le : sc.T ^ 12 ≤ sc'.T ^ 2 := by
      rw [hT', ← pow_mul]; exact pow_le_pow_right₀ hOneLeT (by norm_num)
    apply entropy_error_le hx0 (by positivity) hu
    · calc ((L.n : ℝ) + 2) / L.u ≤ (sc'.T ^ 2)⁻¹ := hRatioLe
        _ ≤ (sc.T ^ 12)⁻¹ := inv_anti₀ (by positivity) hT12Le
        _ ≤ 2 * ((sc.T ^ 3)⁻¹) ^ 4 := by
            rw [inv_pow, ← pow_mul]
            have : (0 : ℝ) ≤ (sc.T ^ 12)⁻¹ := by positivity
            linarith
    · apply mul_le_sqrt_of_sq_le_one hx0 (by positivity)
      have := mul_le_mul_of_nonneg_right hRatioLe (sq_nonneg sc'.T)
      rwa [inv_mul_cancel₀ (by positivity)] at this
  have hF0 : 0 ≤ entropyScale (((L.n : ℝ) + 2) / L.u) sc'.T := Real.sqrt_nonneg _
  exact alpha_le_inv_two_T_of_main_bound hHundredLeT hT' hN1 hN2 hβ heBound (Nat.cast_nonneg _) hTwentyFourNLe hKappaAux hF0 hErrLe dist_nonneg hX dist_nonneg hD
    le_rfl le_rfl hsum

end LevelData
end ZeroEstimates
