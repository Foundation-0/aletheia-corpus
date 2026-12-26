/- Reading edition
Defines period shifts supported on selected places, proves the empty shift vanishes, and
gives a comparison involving the reweighted ternary carry family.
-/

module

public import P.Zeta.A.ActionReweightingAndCarryDefinitions
public import P.Zeta.S.SingleUpperShiftDistanceReduction
public import P.Zeta.E.EntropyAndNinthRootScaleBounds
public import P.ZeroEstimates.V.VanishingWeightShiftStability

@[expose] public section

open scoped NNReal

noncomputable section

namespace ZetaTheory.WeightedStepFiberCompatibility.ScaledBoxTransfer

open ZetaTheory.WeightedStepFiberCompatibility.ScaledBoxTransfer.UpperTranslations

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.WeightedStepFiberCompatibility ZetaTheory.WeightedStepFiberCompatibility.PairedProjectionTests

namespace PeriodShiftComparison

theorem zero_box2 {A : ArithmeticModel} (x : A.M.F) : (0 : A.M.F) ⊞₂ x = x := by
  have h := smul_box_smul_same (0 : ℝ≥0) 1 x
  rwa [MetricCone.zero_smul', one_smul, zero_add, one_smul] at h

variable {σ Pl Rest : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] (e : PairDecomposition Pl Rest σ)

def periodCarryShift (a : ℕ) (q : σ → ℕ) (S : Finset Pl) (c : Pl → Fin 3) : Pl → ℤ := fun π =>
  if π ∈ S then -((a : ℤ) * q (e.up π) * decodeTernaryCarry (c π)) else 0

theorem shift_period_empty (a : ℕ) (q : σ → ℕ) (c : Pl → Fin 3) : periodCarryShift e a q ∅ c = 0 := by
  funext π
  simp [periodCarryShift]

theorem up_injective : Function.Injective e.up := by
  intro π π' h
  simpa [PairDecomposition.up] using h

end PeriodShiftComparison

theorem reweighted_family_approx_low_digit_sum {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {σ Pl Rest : Type} [Fintype σ] [DecidableEq σ] [Nonempty σ] [Fintype Pl] [DecidableEq Pl]
    [Fintype Rest] {e : PairDecomposition Pl Rest σ} {q Q : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (Q α)] {a : ℕ}
    [∀ α, NeZero (e.scaledModuli a q α)] [∀ α, NeZero (e.scaledModuli a Q α)] (ha : e.AdmissibleScale a q) (hCompatible5 : e.AdmissibleScale a Q) (hALeTwo2 : a ≤ 2)
    (hT : PrimePowerApproximation.isAdmissible2 sc) (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) {wi : ℤ} {Hn J : ℝ} (hw : 0 ≤ wi)
    (hwH : (wi : ℝ) ≤ Hn) (hOneLeHn3 : 1 ≤ Hn) (hGapBound4 : ∀ π, Hn * J * q (e.lo π) ≤ q (e.up π)) (hIndexJ : 4 ≤ J)
    (hQGrowth : ∀ π, Hn * sc.T ^ 4 * Q (e.lo π) ≤ Q (e.up π)) (hQ : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α)
    (hLogQBound4 : ∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ)) {st' : σ → ℕ → ℝ → ℝ≥0}
    (J' : ∀ α, w.VanishingWeights sc (e.scaledModuli a Q α) (st' α)) (hVanishing : ∀ π, w.VanishingWeights sc (Q (e.lo π)) (st' (e.lo π))) :
    Le (fun b c => translateSlot e 0 (fun π => -((a : ℤ) * q (e.up π) * e.rescalingCarry a wi c π)) b)
      (gluedFamily e hCompatible5 (fun α => (J' α).toRationalApproximantFamily.toStructuralData) (fun π => (hVanishing π).toRationalApproximantFamily.toStructuralData))
      (reweight 1 (e.rescalingCarryClass a wi) (topPath : StructuralData w (Box (e.scaledModuli a q))))
      (PrimePowerApproximation.lowDigitSum sc 2 * Real.sqrt (Fintype.card σ)) := by
  refine ⟨fun d => translate_variable_bijective e _, fun A X hAX => ?_⟩
  beta_reduce
  obtain ⟨hA, hX, hAXCompat⟩ := nondegenerate_pair_iff.mp hAX
  set β : SampleDomain → Pl → Fin 3 := fun o => e.rescalingCarryClass a wi (X o) with hBetaDef4
  have hBetaDependsOnX : determinedBy β X := fun ω ω' h => by simp only [hBetaDef4, h]
  have hLocBeta : Loc β := hX.1.of_determined hBetaDependsOnX
  set blockFamily := gluedFamily e hCompatible5 (fun α => (J' α).toRationalApproximantFamily.toStructuralData) (fun π => (hVanishing π).toRationalApproximantFamily.toStructuralData) with hFApplied
  set c0 : ℝ := 50 * sc.e + 20 * entropyScale (2 * (sc.T ^ 10)⁻¹ + 2 * sc.τ) sc.T with hc0
  have hy : (reweight 1 (e.rescalingCarryClass a wi) (topPath : StructuralData w (Box (e.scaledModuli a q)))).Y X = partitionValue w.A.toEquivariantModel β := by
    show (0 : w.A.M.F) ⊞₂ (1 : ℝ≥0) • partitionValue w.A.toEquivariantModel β = partitionValue w.A.toEquivariantModel β
    rw [one_smul, PeriodShiftComparison.zero_box2]
  set B : Finset Pl → SampleDomain → Box (e.scaledModuli a Q) :=
    fun S o => translateSlot e 0 (PeriodShiftComparison.periodCarryShift e a q S (β o)) (A o) with hIntermediate8
  have hact : (fun o => translateSlot e 0 (fun π => -((a : ℤ) * q (e.up π) * e.rescalingCarry a wi (X o) π)) (A o)) =
      B Finset.univ := by
    funext o
    simp only [hIntermediate8]
    congr 1
    funext π
    simp only [PeriodShiftComparison.periodCarryShift, Finset.mem_univ, if_true, hBetaDef4]
    rw [expansion_carry_eq_decode e ha.1 hALeTwo2 hw hwH hOneLeHn3 hGapBound4 hIndexJ (X o) π]
  rw [hy, hact]
  have hBlocksNondegenerateIndep : ∀ S, Uniform2 (B S) ∧ Indep β (B S) := by
    intro S
    have h := Indep.shearMatrix hA hAXCompat (fun x : Box (e.scaledModuli a q) =>
      Equiv.ofBijective _ (translate_variable_bijective e (Q' := e.scaledModuli a Q) (PeriodShiftComparison.periodCarryShift e a q S (e.rescalingCarryClass a wi x))))
    exact ⟨h.1, (h.2.mono (fun _ _ h => h) hBetaDependsOnX).symm⟩
  have hCardPlLeCardSigma : Fintype.card Pl ≤ Fintype.card σ := Fintype.card_le_of_injective _ (PeriodShiftComparison.up_injective e)
  have hPl : (Fintype.card Pl : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := le_trans (by exact_mod_cast hCardPlLeCardSigma) hσ
  have hH : H β ≤ sc.G := ternary_label_entropy_le hLocBeta sc hT hPl
  have hFourLe : (4 : ℝ) ≤ sc.T ^ 10 :=
    le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) sc.hundred_le_T 10)
  have hInvLe : (sc.T ^ 10)⁻¹ ≤ 1 / 4 := by
    have h1 := inv_anti₀ (by norm_num : (0 : ℝ) < 4) hFourLe
    simpa [one_div] using h1
  have hκ : ∀ (π₀ : Pl) (c : Pl → Fin 3), |(((-((a : ℤ) * q (e.up π₀) * decodeTernaryCarry (c π₀))) : ℤ) : ℝ)| ≤
      (sc.T ^ 10)⁻¹ * (e.scaledModuli a Q (e.up π₀) : ℝ) := by
    intro π₀ c
    have hd : |((decodeTernaryCarry (c π₀) : ℤ) : ℝ)| ≤ 1 := by
      generalize c π₀ = i
      fin_cases i <;> simp [decodeTernaryCarry]
    have hq : (q (e.up π₀) : ℝ) ≤ (sc.T ^ 10)⁻¹ * Q (e.up π₀) := by
      rw [le_inv_mul_iff₀ (by positivity)]
      linarith [hQ (e.up π₀)]
    have ha0 : (0 : ℝ) ≤ a := by positivity
    have hQUpNonneg : (0 : ℝ) ≤ q (e.up π₀) := by positivity
    rw [scaled_modulus_up2 e a Q π₀]
    push_cast
    rw [abs_neg, abs_mul, abs_mul, abs_of_nonneg ha0, abs_of_nonneg hQUpNonneg]
    calc (a : ℝ) * q (e.up π₀) * |((decodeTernaryCarry (c π₀) : ℤ) : ℝ)| ≤ a * q (e.up π₀) * 1 := by gcongr
      _ ≤ a * ((sc.T ^ 10)⁻¹ * Q (e.up π₀)) := by rw [mul_one]; gcongr
      _ = (sc.T ^ 10)⁻¹ * (a * Q (e.up π₀)) := by ring
  have hFreshPoint : ∀ (S : Finset Pl) (π₀ : Pl), π₀ ∉ S →
      dist (blockFamily.Y (B S) ⊞₂ partitionValue w.A.toEquivariantModel β) (blockFamily.Y (B (insert π₀ S)) ⊞₂ partitionValue w.A.toEquivariantModel β) ≤ c0 := by
    intro S π₀ hπ₀
    set k : (Pl → Fin 3) → ℤ := fun c => -((a : ℤ) * q (e.up π₀) * decodeTernaryCarry (c π₀)) with projHeight_factorial
    have hk : ∀ c, (a : ℤ) ∣ k c := fun c => by
      simp only [projHeight_factorial]
      exact (Dvd.dvd.mul_right (Dvd.dvd.mul_right (dvd_refl _) _) _).neg_right
    have hB' : B (insert π₀ S) = fun o => translateSlot e 0 (fun π => if π = π₀ then k (β o) else 0) (B S o) := by
      funext o
      simp only [hIntermediate8]
      rw [translate_up_translate_up]
      congr 1
      funext π
      simp only [projHeight_factorial, Pi.add_apply, PeriodShiftComparison.periodCarryShift, Finset.mem_insert]
      by_cases hπ : π = π₀
      · rw [hπ]
        simp [hπ₀]
      · simp [hπ]
    refine (glued_dist_le_upper_shift_dist hCompatible5 (fun α => (J' α).toRationalApproximantFamily.toStructuralData) (fun π => (hVanishing π).toRationalApproximantFamily.toStructuralData) hLocBeta
      (hBlocksNondegenerateIndep S).1 (hBlocksNondegenerateIndep _).1 (hBlocksNondegenerateIndep S).2 (hBlocksNondegenerateIndep _).2 π₀ k hk hB').trans ?_
    have hU : Uniform2 (fun o => B S o (e.up π₀)) := Uniform2.comp (hBlocksNondegenerateIndep S).1 (proj_balanced (Q := e.scaledModuli a Q) (e.up π₀))
    have hBUpIndepBeta : Indep (fun o => B S o (e.up π₀)) β :=
      (hBlocksNondegenerateIndep S).2.symm.mono (fun ω ω' h => congrFun h _) (fun _ _ h => h)
    exact Setup2.VanishingWeights.dist_shift_box_le_with_entropy w (J' (e.up π₀)) hU hLocBeta hBUpIndepBeta hH k hInvLe (hκ π₀)
  have hchain : ∀ S : Finset Pl,
      dist (blockFamily.Y A ⊞₂ partitionValue w.A.toEquivariantModel β) (blockFamily.Y (B S) ⊞₂ partitionValue w.A.toEquivariantModel β) ≤ S.card * c0 := by
    intro S
    refine Finset.induction_on S ?_ ?_
    · have h0 : B ∅ = A := by
        funext o
        simp only [hIntermediate8, PeriodShiftComparison.shift_period_empty, translate_up_zero]
      rw [h0, dist_self]
      simp
    · intro π₀ S hπ₀ ih
      calc dist (blockFamily.Y A ⊞₂ partitionValue w.A.toEquivariantModel β) (blockFamily.Y (B (insert π₀ S)) ⊞₂ partitionValue w.A.toEquivariantModel β)
          ≤ dist (blockFamily.Y A ⊞₂ partitionValue w.A.toEquivariantModel β) (blockFamily.Y (B S) ⊞₂ partitionValue w.A.toEquivariantModel β) +
            dist (blockFamily.Y (B S) ⊞₂ partitionValue w.A.toEquivariantModel β) (blockFamily.Y (B (insert π₀ S)) ⊞₂ partitionValue w.A.toEquivariantModel β) :=
            dist_triangle _ _ _
        _ ≤ S.card * c0 + c0 := add_le_add ih (hFreshPoint S π₀ hπ₀)
        _ = (insert π₀ S).card * c0 := by
            rw [Finset.card_insert_of_notMem hπ₀]
            push_cast
            ring
  refine (hchain Finset.univ).trans ?_
  rw [Finset.card_univ]
  exact accumulated_error_le_low_digit_sum_mul_sqrt sc hT hCardPlLeCardSigma Fintype.card_pos hσ

end ZetaTheory.WeightedStepFiberCompatibility.ScaledBoxTransfer
