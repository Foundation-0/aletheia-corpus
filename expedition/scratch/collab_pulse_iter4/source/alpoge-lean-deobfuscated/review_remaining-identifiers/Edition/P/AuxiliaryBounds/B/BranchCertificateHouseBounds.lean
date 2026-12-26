/- Reading edition
Bounds houses of the inverse certificate element, lift differences and frame variables via
the root Y^(1/|D|), then shows small coordinates for products with a frame variable.
-/

module
public import P.AuxiliaryBounds.S.ShiftedHeightResidueRescaling
public import P.AuxiliaryBounds.N.NumberFieldScaleAndDefectEstimates
public import P.AuxiliaryBounds.B.BoxEstimatesForConjugateBases
public import P.ZeroEstimates.I.InfinitePlaceGridAndHouseBounds

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace ZeroEstimates.Field.Quantitative2.BranchCertificateBounds
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates.Field NumberField

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : Setup2 L} {ω : PrimeWeights2} {Y : ℕ} {ζ : ℝ}

theorem normRoot_pos [NeZero Y] : 0 < w.rootScale Y := by
  unfold Setup2.rootScale
  exact Real.rpow_pos_of_pos (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Y)) _

theorem house_inv_H_le_and_ne_zero (T : w.BranchCertificate ω Y ζ) [NeZero Y] (hc : 0 < w.supportedSet) :
    house ((T.H : L)⁻¹) ≤ w.supportedSet / w.rootScale Y ∧ (T.H : L) ≠ 0 := by
  have hr : 0 < w.rootScale Y := normRoot_pos
  have hH : ∀ φ : L →+* ℂ, w.rootScale Y / w.supportedSet ≤ ‖φ (T.H : L)‖ := fun φ => by
    rw [div_le_iff₀ hc]
    linarith [(T.emb φ).1]
  refine ⟨?_, ?_⟩
  · rw [ZeroEstimates.house_le_iff_forall_embedding_norm_le (div_nonneg hc.le hr.le)]
    intro φ
    have hpos : 0 < ‖φ (T.H : L)‖ := lt_of_lt_of_le (div_pos hr hc) (hH φ)
    rw [map_inv₀, norm_inv, inv_le_comm₀ hpos (div_pos hc hr), inv_div]
    exact hH φ
  · intro h0
    have h1 := hH (Classical.arbitrary (InfinitePlace L)).embedding
    rw [h0, map_zero, norm_zero] at h1
    linarith [div_pos hr hc]

theorem house_U_diff_le (T : w.BranchCertificate ω Y ζ) (β : L ≃ₐ[ℚ] L) {N' : ℕ} [NeZero Y] [NeZero N'] (o : SampleDomain) :
    house (((T.U' β N' o - T.U β N' o : 𝓞 L)) : L) ≤ w.supportedSet ^ 2 * ((Y : ℝ) * N') := by
  have hb := w.reduction8.conjugate_basis_bound β
  have hj : ∀ j, (|(w.galoisConjugateBasis β).repr (T.U' β N' o - T.U β N' o) j| : ℝ) ≤ (Y : ℝ) * N' := by
    intro j
    have e1 : (w.galoisConjugateBasis β).repr (T.U' β N' o) j = ((T.secondBranchVector β N' o j).val : ℤ) := repr_integerLift _ _ _
    have e2 : (w.galoisConjugateBasis β).repr (T.U β N' o) j = ((T.firstBranchVector β N' o j).val : ℤ) := repr_integerLift _ _ _
    have h1 : ((T.secondBranchVector β N' o j).val : ℝ) < (Y : ℝ) * N' := by
      exact_mod_cast ZMod.val_lt (T.secondBranchVector β N' o j)
    have h2 : ((T.firstBranchVector β N' o j).val : ℝ) < (Y : ℝ) * N' := by
      exact_mod_cast ZMod.val_lt (T.firstBranchVector β N' o j)
    have h3 : (0 : ℝ) ≤ ((T.secondBranchVector β N' o j).val : ℝ) := Nat.cast_nonneg _
    have h4 : (0 : ℝ) ≤ ((T.firstBranchVector β N' o j).val : ℝ) := Nat.cast_nonneg _
    rw [map_sub, Finsupp.sub_apply, e1, e2]
    push_cast
    rw [abs_le]
    constructor <;> linarith
  refine (hb.houseBound3 _).trans ?_
  calc w.supportedSet * ∑ j, (|(w.galoisConjugateBasis β).repr (T.U' β N' o - T.U β N' o) j| : ℝ)
      ≤ w.supportedSet * ∑ _j : w.D, ((Y : ℝ) * N') :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => hj j) (by linarith [hb.one_le])
    _ = w.supportedSet * ((Fintype.card w.D : ℝ) * ((Y : ℝ) * N')) := by simp
    _ ≤ w.supportedSet * (w.supportedSet * ((Y : ℝ) * N')) := by
        gcongr
        · linarith [hb.one_le]
        · exact hb.card_le
    _ = w.supportedSet ^ 2 * ((Y : ℝ) * N') := by ring

theorem house_frameVariable_le (T : w.BranchCertificate ω Y ζ) (β : L ≃ₐ[ℚ] L) {N' : ℕ} [NeZero Y] [NeZero N'] (o : SampleDomain) :
    house ((T.scaledDifferenceQuotient β N' o : 𝓞 L) : L) ≤ w.supportedSet ^ 4 * ((Y : ℝ) * N') / w.rootScale Y := by
  classical
  have hb := w.reduction8.conjugate_basis_bound β
  have hc : 0 < w.supportedSet := lt_of_lt_of_le one_pos hb.one_le
  have hr : 0 < w.rootScale Y := normRoot_pos
  have hq : 0 ≤ (Y : ℝ) * N' := by positivity
  have hrhs : 0 ≤ w.supportedSet ^ 4 * ((Y : ℝ) * N') / w.rootScale Y := div_nonneg (mul_nonneg (by positivity) hq) hr.le
  obtain ⟨hLeftBound, hRightBound⟩ := house_inv_H_le_and_ne_zero T hc
  unfold Setup2.BranchCertificate.scaledDifferenceQuotient
  split_ifs with hDivisible2
  · have hspec := hDivisible2.choose_spec
    have hcoe : (((T.m₀ : 𝓞 L) * (T.U' β N' o - T.U β N' o) : 𝓞 L) : L) =
        (T.H : L) * ((hDivisible2.choose : 𝓞 L) : L) := by
      exact (congrArg (fun x : 𝓞 L => (x : L)) hspec).trans rfl
    have ht : ((hDivisible2.choose : 𝓞 L) : L) =
        (T.H : L)⁻¹ * ((T.m₀ : L) * ((T.U' β N' o - T.U β N' o : 𝓞 L) : L)) := by
      rw [← inv_mul_cancel_left₀ hRightBound ((hDivisible2.choose : 𝓞 L) : L), ← hcoe]
      congr 1
    rw [ht]
    have hScaledHouseDiffLe : (T.m₀ : ℝ) * house (((T.U' β N' o - T.U β N' o : 𝓞 L)) : L) ≤
        w.supportedSet * (w.supportedSet ^ 2 * ((Y : ℝ) * N')) :=
      mul_le_mul T.hMZeroLe2 (house_U_diff_le T β o) (house_nonneg _) hc.le
    calc house ((T.H : L)⁻¹ * ((T.m₀ : L) * ((T.U' β N' o - T.U β N' o : 𝓞 L) : L)))
        ≤ house ((T.H : L)⁻¹) * house ((T.m₀ : L) * ((T.U' β N' o - T.U β N' o : 𝓞 L) : L)) :=
          house_mul_le _ _
      _ = house ((T.H : L)⁻¹) * ((T.m₀ : ℝ) * house (((T.U' β N' o - T.U β N' o : 𝓞 L)) : L)) := by
          rw [house_nat_mul]
      _ ≤ (w.supportedSet / w.rootScale Y) * (w.supportedSet * (w.supportedSet ^ 2 * ((Y : ℝ) * N'))) :=
          mul_le_mul hLeftBound hScaledHouseDiffLe (mul_nonneg (Nat.cast_nonneg _) (house_nonneg _)) (div_nonneg hc.le hr.le)
      _ = w.supportedSet ^ 4 * ((Y : ℝ) * N') / w.rootScale Y := by field_simp
  · have h0 : ((0 : 𝓞 L) : L) = 0 := rfl
    rw [h0]
    simpa [house] using hrhs

theorem repr_frame_product_small (T : w.BranchCertificate ω Y ζ) (β : L ≃ₐ[ℚ] L) {N' : ℕ} [NeZero Y] [NeZero N'] {S : ℝ}
    {P : Nat.Primes} (hP : P ∈ ω.S) (hY : 2 ≤ Y) (hN : 2 ≤ N') (hS : 100 ≤ S) (hζ : ζ ≤ S⁻¹ ^ 300) {u : 𝓞 L}
    (hu : NumberField.house (u : L) ≤ 3 * w.supportedSet ^ 2 * w.branchBoxWidth Y S) (o : SampleDomain) (j : w.D) :
    (|(w.galoisConjugateBasis β).repr (u * T.scaledDifferenceQuotient β N' o) j| : ℝ) ≤ 4 * w.supportedSet ^ 7 * S⁻¹ ^ 200 * ((Y : ℝ) * N') ∧
      (|(w.galoisConjugateBasis β).repr ((u + T.u P) * T.scaledDifferenceQuotient β N' o) j| : ℝ) ≤ 4 * w.supportedSet ^ 7 * S⁻¹ ^ 200 * ((Y : ℝ) * N') := by
  have hb := w.reduction8.conjugate_basis_bound β
  have hc1 : 1 ≤ w.supportedSet := hb.one_le
  have hc : 0 < w.supportedSet := lt_of_lt_of_le one_pos hc1
  have hr : 0 < w.rootScale Y := normRoot_pos
  have hq : 0 ≤ (Y : ℝ) * N' := by positivity
  have hS0 : 0 < S := by linarith
  have hs0 : 0 ≤ S⁻¹ ^ 200 := by positivity
  have hs' : S⁻¹ ^ 300 ≤ S⁻¹ ^ 200 :=
    pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ (by linarith)) (by norm_num)
  have hScaleDecay : (w.branchBoxWidth Y S : ℝ) ≤ w.rootScale Y * S⁻¹ ^ 200 := by
    unfold Setup2.branchBoxWidth
    exact Nat.floor_le (mul_nonneg hr.le hs0)
  have hHouseEstimate := house_frameVariable_le T β (N' := N') o
  have key : ∀ (x : 𝓞 L) (K : ℝ), 0 ≤ K → house (x : L) ≤ K * w.rootScale Y →
      (|(w.galoisConjugateBasis β).repr (x * T.scaledDifferenceQuotient β N' o) j| : ℝ) ≤ w.supportedSet ^ 5 * K * ((Y : ℝ) * N') := by
    intro x K hK hx
    refine (hb.hCoordBound9 _ j).trans ?_
    have hm : ((x * T.scaledDifferenceQuotient β N' o : 𝓞 L) : L) = (x : L) * ((T.scaledDifferenceQuotient β N' o : 𝓞 L) : L) := rfl
    have h1 : house ((x * T.scaledDifferenceQuotient β N' o : 𝓞 L) : L) ≤ (K * w.rootScale Y) * (w.supportedSet ^ 4 * ((Y : ℝ) * N') / w.rootScale Y) := by
      rw [hm]
      exact (house_mul_le _ _).trans (mul_le_mul hx hHouseEstimate (house_nonneg _) (mul_nonneg hK hr.le))
    have h2 : (K * w.rootScale Y) * (w.supportedSet ^ 4 * ((Y : ℝ) * N') / w.rootScale Y) = w.supportedSet ^ 4 * K * ((Y : ℝ) * N') := by
      field_simp
    calc w.supportedSet * house ((x * T.scaledDifferenceQuotient β N' o : 𝓞 L) : L) ≤ w.supportedSet * (w.supportedSet ^ 4 * K * ((Y : ℝ) * N')) :=
          mul_le_mul_of_nonneg_left (h1.trans h2.le) hc.le
      _ = w.supportedSet ^ 5 * K * ((Y : ℝ) * N') := by ring
  have hu' : house (u : L) ≤ (3 * w.supportedSet ^ 2 * S⁻¹ ^ 200) * w.rootScale Y := by
    calc house (u : L) ≤ 3 * w.supportedSet ^ 2 * w.branchBoxWidth Y S := hu
      _ ≤ 3 * w.supportedSet ^ 2 * (w.rootScale Y * S⁻¹ ^ 200) := by gcongr
      _ = (3 * w.supportedSet ^ 2 * S⁻¹ ^ 200) * w.rootScale Y := by ring
  have hPowFiveLeSeven : w.supportedSet ^ 5 ≤ w.supportedSet ^ 7 := pow_le_pow_right₀ hc1 (by norm_num)
  have hPowFiveNonneg : 0 ≤ w.supportedSet ^ 5 := by positivity
  constructor
  · refine (key u _ (by positivity) hu').trans ?_
    have : w.supportedSet ^ 5 * (3 * w.supportedSet ^ 2 * S⁻¹ ^ 200) = 3 * w.supportedSet ^ 7 * S⁻¹ ^ 200 := by ring
    rw [this]
    have h7 : 0 ≤ w.supportedSet ^ 7 * S⁻¹ ^ 200 := by positivity
    nlinarith
  · have hsum : house ((u + T.u P : 𝓞 L) : L) ≤ (3 * w.supportedSet ^ 2 * S⁻¹ ^ 200 + S⁻¹ ^ 300) * w.rootScale Y := by
      have ha : ((u + T.u P : 𝓞 L) : L) = (u : L) + (T.u P : L) := rfl
      rw [ha]
      have hHouseULe2 : house (T.u P : L) ≤ S⁻¹ ^ 300 * w.rootScale Y :=
        (T.hHouseBound6 P hP).trans (mul_le_mul_of_nonneg_right hζ hr.le)
      calc house ((u : L) + (T.u P : L)) ≤ house (u : L) + house (T.u P : L) := house_add_le _ _
        _ ≤ (3 * w.supportedSet ^ 2 * S⁻¹ ^ 200) * w.rootScale Y + S⁻¹ ^ 300 * w.rootScale Y := add_le_add hu' hHouseULe2
        _ = _ := by ring
    refine (key _ _ (by positivity) hsum).trans ?_
    have hScaledPowLe : w.supportedSet ^ 5 * S⁻¹ ^ 300 ≤ w.supportedSet ^ 7 * S⁻¹ ^ 200 := mul_le_mul hPowFiveLeSeven hs' (by positivity) (by positivity)
    have : w.supportedSet ^ 5 * (3 * w.supportedSet ^ 2 * S⁻¹ ^ 200 + S⁻¹ ^ 300) =
        3 * w.supportedSet ^ 7 * S⁻¹ ^ 200 + w.supportedSet ^ 5 * S⁻¹ ^ 300 := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_right (by linarith) hq

end ZeroEstimates.Field.Quantitative2.BranchCertificateBounds
