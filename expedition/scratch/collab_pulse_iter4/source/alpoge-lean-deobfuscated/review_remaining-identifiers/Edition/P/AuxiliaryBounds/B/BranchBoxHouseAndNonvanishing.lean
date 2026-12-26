/- Reading edition
Computes positive box coordinates and combines house bounds for scaled lifts and branch
offsets to bound branch values by Y² and establish nonvanishing.
-/

module
public import P.AuxiliaryBounds.B.BalancedLatticeSampling
public import P.AuxiliaryBounds.B.BranchCertificateShearCompatibility
public import P.AuxiliaryBounds.G.GeneralPositionOrbitData
public import P.AuxiliaryBounds.I.InjectiveBranchSampleConstruction

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroEstimates.Field.Quantitative2.BranchSampleConstruction
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates.Field ZeroEstimates.Field.Quantitative2

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : Setup2 L} {ω : PrimeWeights2} {Y : ℕ} {ζ : ℝ}
  (T : w.BranchCertificate ω Y ζ)


theorem repr_basis_sum (β : L ≃ₐ[ℚ] L) {H' : ℕ} (j : w.D → Fin H') (c : w.D) :
    (w.galoisConjugateBasis β).repr (w.positiveBoxLift β j) c = (((j c : ℕ) + 1 : ℕ) : ℤ) := by
  rw [Setup2.positiveBoxLift, Module.Basis.repr_sum_self]

theorem house_basis_sum_le (β : L ≃ₐ[ℚ] L) {H' : ℕ} (j : w.D → Fin H') (hc : 0 ≤ w.supportedSet) :
    NumberField.house ((w.positiveBoxLift β j : 𝓞 L) : L) ≤ w.supportedSet * (Fintype.card w.D * H') := by
  refine (w.reduction8.house β (w.positiveBoxLift β j)).2.trans ?_
  gcongr
  calc ∑ c, (|((w.galoisConjugateBasis β).repr (w.positiveBoxLift β j) c : ℝ)|) ≤ ∑ _c : w.D, (H' : ℝ) := by
        refine Finset.sum_le_sum fun c _ => ?_
        rw [repr_basis_sum]
        have hj : (j c : ℕ) + 1 ≤ H' := (j c).isLt
        push_cast
        rw [abs_of_nonneg (by positivity)]
        exact_mod_cast hj
    _ = Fintype.card w.D * H' := by simp

theorem house_mul_positiveBoxLift_le (β : L ≃ₐ[ℚ] L) {H' : ℕ} (j : w.D → Fin H') (hc : 0 ≤ w.supportedSet)
    (hd : (Fintype.card w.D : ℝ) ≤ w.supportedSet) :
    NumberField.house ((T.m₀ : L) * (w.positiveBoxLift β j : L)) ≤ w.supportedSet ^ 3 * H' := by
  rw [NumberField.house_nat_mul]
  have hu := house_basis_sum_le (w := w) β j hc
  have hH : (0 : ℝ) ≤ H' := Nat.cast_nonneg _
  calc (T.m₀ : ℝ) * NumberField.house ((w.positiveBoxLift β j : 𝓞 L) : L)
        ≤ w.supportedSet * (w.supportedSet * (Fintype.card w.D * H')) := mul_le_mul T.hMZeroLe2 hu (NumberField.house_nonneg _) hc
    _ ≤ w.supportedSet * (w.supportedSet * (w.supportedSet * H')) := by gcongr
    _ = w.supportedSet ^ 3 * H' := by ring

theorem house_branch_offset_le : NumberField.house ((T.H : 𝓞 L) : L) ≤ w.supportedSet * w.rootScale Y := by
  unfold NumberField.house
  exact (NumberField.canonicalEmbedding.norm_le_iff _ _).2 fun φ => (T.emb φ).2

theorem branch_value_eq_offset_add_lift (β : L ≃ₐ[ℚ] L) {H' : ℕ} (b : Bool × (w.D → Fin H')) :
    ((T.branchSpace (w.decodeTaggedCoefficients β b) : 𝓞 L) : L) =
      (if b.1 then (T.H : L) else 0) + (T.m₀ : L) * (w.positiveBoxLift β b.2 : L) := by
  obtain ⟨b1, b2⟩ := b
  cases b1 <;> simp [Setup2.BranchCertificate.branchSpace, Setup2.decodeTaggedCoefficients]

theorem house_branch_value_le_sq (β : L ≃ₐ[ℚ] L) {S : ℝ} (hc1 : 100 ≤ w.supportedSet) (hd : (Fintype.card w.D : ℝ) ≤ w.supportedSet)
    (hζ : ζ ≤ S⁻¹ ^ 300) (hS : 100 ≤ S) (h3 : 3 * w.supportedSet ^ 2 * w.branchBoxWidth Y S ≤ w.rootScale Y)
    (h2 : 2 * w.supportedSet * w.rootScale Y ≤ (Y : ℝ) ^ 2) (b : Bool × (w.D → Fin (w.branchBoxWidth Y S))) :
    NumberField.house ((T.branchSpace (w.decodeTaggedCoefficients β b) : 𝓞 L) : L) ≤ (Y : ℝ) ^ 2 := by
  have hc : 0 ≤ w.supportedSet := by linarith
  have hr : 0 ≤ w.rootScale Y := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hCRProductNonneg : 0 ≤ w.supportedSet * w.rootScale Y := mul_nonneg hc hr
  have hm := house_mul_positiveBoxLift_le T β b.2 hc hd
  have hCMulTripleLe : w.supportedSet * (3 * w.supportedSet ^ 2 * w.branchBoxWidth Y S) ≤ w.supportedSet * w.rootScale Y := mul_le_mul_of_nonneg_left h3 hc
  have hm' : w.supportedSet ^ 3 * (w.branchBoxWidth Y S : ℝ) ≤ w.supportedSet * w.rootScale Y / 3 := by nlinarith
  rw [branch_value_eq_offset_add_lift]
  obtain ⟨b1, b2⟩ := b
  cases b1
  · simp only [Bool.false_eq_true, if_false, zero_add]
    linarith
  · simp only [if_true]
    have hH := house_branch_offset_le T
    have hHouseAddLe := NumberField.house_add_le ((T.H : 𝓞 L) : L) ((T.m₀ : L) * (w.positiveBoxLift β b2 : L))
    linarith

theorem branch_value_ne_zero (β : L ≃ₐ[ℚ] L) {S : ℝ} (hc1 : 100 ≤ w.supportedSet) (hd : (Fintype.card w.D : ℝ) ≤ w.supportedSet)
    (hS : 100 ≤ S) (hc : w.supportedSet ^ 10 ≤ S) (h3 : 3 * w.supportedSet ^ 2 * w.branchBoxWidth Y S ≤ w.rootScale Y)
    (b : Bool × (w.D → Fin (w.branchBoxWidth Y S))) :
    T.branchSpace (w.decodeTaggedCoefficients β b) ≠ 0 := by
  have hc0 : 0 ≤ w.supportedSet := by linarith
  obtain ⟨b1, b2⟩ := b
  obtain ⟨c0⟩ := (w.galoisConjugateBasis β).index_nonempty
  have hn : 1 ≤ w.branchBoxWidth Y S := by
    have := (b2 c0).isLt
    omega
  have hu0 : w.positiveBoxLift β b2 ≠ 0 := by
    intro h
    have h' := repr_basis_sum β b2 c0
    rw [h, map_zero, Finsupp.zero_apply] at h'
    omega
  have hm0 : (T.m₀ : 𝓞 L) ≠ 0 := Nat.cast_ne_zero.2 T.hMZeroPos2.ne'
  cases b1
  · simpa [Setup2.BranchCertificate.branchSpace, Setup2.decodeTaggedCoefficients] using mul_ne_zero hm0 hu0
  · intro h0
    have hz := congrArg (fun x : 𝓞 L => (x : L)) h0
    rw [branch_value_eq_offset_add_lift] at hz
    have hHAddMulEqZero : (T.H : L) + (T.m₀ : L) * (w.positiveBoxLift β b2 : L) = 0 := by simpa using hz
    obtain ⟨φ⟩ := (inferInstance : Nonempty (L →+* ℂ))
    have hHEqNegMul : (T.H : L) = -((T.m₀ : L) * (w.positiveBoxLift β b2 : L)) := by linear_combination hHAddMulEqZero
    have h1 := (T.emb φ).1
    have h2 : ‖φ (T.H : L)‖ ≤ w.supportedSet ^ 3 * w.branchBoxWidth Y S := by
      rw [hHEqNegMul, map_neg, norm_neg]
      exact (NumberField.norm_embedding_le_house _ φ).trans (house_mul_positiveBoxLift_le T β b2 hc0 hd)
    have hr : 0 ≤ w.rootScale Y := Real.rpow_nonneg (Nat.cast_nonneg _) _
    have hnl : (w.branchBoxWidth Y S : ℝ) ≤ w.rootScale Y * S⁻¹ ^ 200 :=
      Nat.floor_le (mul_nonneg hr (pow_nonneg (inv_nonneg.2 (by linarith)) _))
    have hn' : (1 : ℝ) ≤ w.branchBoxWidth Y S := by exact_mod_cast hn
    have hRPos : 0 < w.rootScale Y := by nlinarith
    have hSPos : 0 < S := by linarith
    have hInvSNonneg : 0 ≤ S⁻¹ := inv_nonneg.2 hSPos.le
    have ht : S⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    have hp : S⁻¹ ^ 200 ≤ S⁻¹ ^ 2 := pow_le_pow_of_le_one hInvSNonneg ht (by norm_num)
    have hCFourthLeS : w.supportedSet ^ 4 ≤ S := (pow_le_pow_right₀ (by linarith) (by norm_num : 4 ≤ 10)).trans hc
    have hSt : S * S⁻¹ ^ 2 = S⁻¹ := by field_simp
    have hinv : S⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
    have hq : w.supportedSet ^ 4 * S⁻¹ ^ 200 < 1 := by
      calc w.supportedSet ^ 4 * S⁻¹ ^ 200 ≤ S * S⁻¹ ^ 2 := by gcongr
        _ = S⁻¹ := hSt
        _ < 1 := hinv
    have e1 : w.supportedSet * ‖φ (T.H : L)‖ ≤ w.supportedSet * (w.supportedSet ^ 3 * w.branchBoxWidth Y S) := mul_le_mul_of_nonneg_left h2 hc0
    have e2 : w.supportedSet ^ 4 * (w.branchBoxWidth Y S : ℝ) ≤ w.supportedSet ^ 4 * (w.rootScale Y * S⁻¹ ^ 200) :=
      mul_le_mul_of_nonneg_left hnl (by positivity)
    have hScaledRLtR : w.supportedSet ^ 4 * S⁻¹ ^ 200 * w.rootScale Y < 1 * w.rootScale Y := mul_lt_mul_of_pos_right hq hRPos
    have hCMulCubeEq : w.supportedSet * (w.supportedSet ^ 3 * w.branchBoxWidth Y S) = w.supportedSet ^ 4 * (w.branchBoxWidth Y S : ℝ) := by ring
    have hFourthMulReorder : w.supportedSet ^ 4 * (w.rootScale Y * S⁻¹ ^ 200) = w.supportedSet ^ 4 * S⁻¹ ^ 200 * w.rootScale Y := by ring
    linarith

end ZeroEstimates.Field.Quantitative2.BranchSampleConstruction
