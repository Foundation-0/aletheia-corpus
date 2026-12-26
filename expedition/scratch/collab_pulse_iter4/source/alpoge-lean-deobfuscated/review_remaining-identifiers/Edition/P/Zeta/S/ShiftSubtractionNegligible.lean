/- Reading edition
Shows that replacing each coordinate family by its difference against an auxiliary
divisible family moves the assembled weighted sum by at most an inverse power of the scale
parameter.
-/

module

public import P.Zeta.L.LayeredModuliAndLifts
public import P.Zeta.M.ModularDifferenceNondegeneracy

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace Moduli

theorem dist_sum_sub_shift_le : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m : ℕ) (a : ι → GaloisWeightFamily L) (s : GaloisWeightFamily L) (modulus10 baseModulus : ι → ℕ) [∀ i, NeZero (modulus10 i)] [∀ i, NeZero (baseModulus i)]
      (X : ∀ i, SampleDomain → ResidueVector E.w.D (modulus10 i)) (D : ∀ i, SampleDomain → ResidueVector E.w.D (baseModulus i)),
      (Fintype.card ι : ℝ) ≤ E.Z ^ κ → (∀ i, E.SizeParams m (a i) (modulus10 i)) → (∀ i, E.SizeParams m s (baseModulus i)) →
      (∀ i τ j μ, a i τ j μ ≤ s τ j μ) → (∀ i, baseModulus i * E.Υ ≤ modulus10 i) →
      Uniform2 (fun ω => ((fun i => X i ω), (fun i => D i ω))) →
      dist (E.S.reduce2 (E.combinedOutput a modulus10 (fun i => subCastVal (X i) (D i)) ⊞₂ E.combinedOutput (fun _ => s) baseModulus D))
        (E.S.reduce2 (E.combinedOutput a modulus10 X ⊞₂ E.combinedOutput (fun _ => s) baseModulus D)) ≤ (E.Z ^ k)⁻¹ := by
  intro κ k
  refine ⟨κ + k + 2, fun E hE ι _ _ m a s modulus10 baseModulus _ _ X D hι haf hCond hle hq hXD => ?_⟩
  obtain ⟨hc, hZT, -⟩ := hE
  have hOneLeZ : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.hundred_le
  have hZPos : (0 : ℝ) < E.Z := by linarith
  have hOneLeT : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.hundred_le_T
  have hZLeT : E.Z ≤ E.sc.T := le_trans (le_self_pow₀ hOneLeZ (by omega)) hZT
  have hTwoCardLeT : 2 * (Fintype.card ι : ℝ) ≤ E.sc.T := by
    have h1 : E.Z ^ (κ + 1) ≤ E.sc.T := le_trans (pow_le_pow_right₀ hOneLeZ (by omega)) hZT
    have h2 : 2 * E.Z ^ κ ≤ E.Z ^ (κ + 1) := by
      rw [pow_succ]
      nlinarith [pow_pos hZPos κ, E.hundred_le]
    linarith
  have hc1 : 1 ≤ E.depth6 := by omega
  have hStepImp : ∀ {b : GaloisWeightFamily L} {q : ℕ}, E.SizeParams m b q → ShiftChainCondition E.w E.sc E.depth6 E.B m b :=
    fun h => ⟨h.1, h.2.1, E.g, E.width_params_exist, E.hAdmit, h.2.2.2.1⟩
  have hProbNe : ∀ i, prob (fun o => E.w.galoisIntegerLift 1 (subCastVal (X i) (D i)) o ≠
      E.w.galoisIntegerLift 1 (X i) o + (fun _ => (-1 : 𝓞 L)) i * E.w.galoisIntegerLift 1 (D i) o) ≤ E.sc.τ / 8 := by
    intro i
    have hw := (ZetaTheory.RealizationSystem.translation_nondegenerate_lift_bound (X i) (D i) (nondegenerate_pair_of_joint hXD i)
      (fun y => -lift2 (E.w.galoisConjugateBasis 1) y) (degreeBound19 := baseModulus i) (fun δ => max_coord_neg_lift_le E δ)).2
    rw [modular_sub_eq_transvection]
    refine le_trans (le_of_eq (Locality.prob_congr fun o => ?_)) (le_trans hw ?_)
    · beta_reduce
      rw [neg_one_mul]
    · have hqX : (0 : ℝ) < modulus10 i := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (modulus10 i))
      have hUpsilonPos : (0 : ℝ) < (E.Υ : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne E.Υ)
      have hWeightUpsilonLe : ((baseModulus i : ℕ) : ℝ) * (E.Υ : ℝ) ≤ modulus10 i := by exact_mod_cast hq i
      have hCardNonneg : (0 : ℝ) ≤ Fintype.card E.w.D := Nat.cast_nonneg _
      have hCardRatioLe : (Fintype.card E.w.D :  ℝ) * ((baseModulus i : ℕ) : ℝ) / modulus10 i ≤ (Fintype.card E.w.D : ℝ) / (E.Υ : ℝ) := by
        rw [div_le_div_iff₀ hqX hUpsilonPos]
        nlinarith [mul_le_mul_of_nonneg_left hWeightUpsilonLe hCardNonneg]
      exact le_trans hCardRatioLe (card_div_upsilon_le       E hc1 hZLeT)
  have hApply := ZetaTheory.RealizationSystem.dist_box_sums_signed_shift_le E.ℛ (q := modulus10) (q' := baseModulus) (q'' := modulus10) (a := a) (a' := fun _ => s)
    hTwoCardLeT hc1 (fun i => hStepImp (haf i)) (fun i => hStepImp (hCond i)) hle (fun i => (haf i).2.2.2.2) (fun i => (hCond i).2.2.2.2)
    (fun i => (haf i).2.2.2.2) (X := X) (Y := D) (X' := fun i => subCastVal (X i) (D i)) hXD (nondegenerate_modular_sub_pair hXD)
    (fun _ => -1) (fun _ => Or.inr rfl) hProbNe
  have he1 : E.sc.e ≤ (E.sc.T ^ E.depth6)⁻¹ := E.width_params_exist.1.1.1
  have hTPos : 0 < E.sc.T := by linarith
  have hETSqLeInvZPow : E.sc.e * E.sc.T ^ 2 ≤ (E.Z ^ k)⁻¹ := by
    calc E.sc.e * E.sc.T ^ 2 ≤ (E.sc.T ^ E.depth6)⁻¹ * E.sc.T ^ 2 := mul_le_mul_of_nonneg_right he1 (by positivity)
      _ ≤ (E.sc.T ^ (k + 2))⁻¹ * E.sc.T ^ 2 :=
          mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity) (pow_le_pow_right₀ hOneLeT (by omega))) (by positivity)
      _ = (E.sc.T ^ k)⁻¹ := by
          rw [pow_add, mul_inv, mul_assoc, inv_mul_cancel₀ (by positivity), mul_one]
      _ ≤ (E.Z ^ k)⁻¹ := inv_anti₀ (pow_pos hZPos k) (pow_le_pow_left₀ hZPos.le hZLeT k)
  calc _ ≤ _ := E.S.res.reduceFiltration_dist_le _ _
    _ ≤ _ := hApply
    _ ≤ _ := hETSqLeInvZPow

end Moduli

end ZetaTheory.ZeroDensityData2

end
