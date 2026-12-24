/- Reading edition
Combines congruence reduction and house estimates for positive box lifts and their
translates to establish a local prime power condition for branch data.
-/

module
public import P.AuxiliaryBounds.P.PrimePowerLiftApproximation
public import P.AuxiliaryBounds.B.BalancedLatticeSampling
public import P.AuxiliaryBounds.B.BranchCertificateShearCompatibility
public import P.AuxiliaryBounds.D.DigitEdgeConfigurationData
public import P.AuxiliaryBounds.G.GaloisIntegerLiftBasics

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroEstimates.Field.Quantitative2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates.Field

namespace GaloisBounds
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem house_sub_le5 (a b : L) : NumberField.house (a - b) ≤ NumberField.house a + NumberField.house b := by
  rw [sub_eq_add_neg]
  calc NumberField.house (a + -b) ≤ NumberField.house a + NumberField.house (-b) := NumberField.house_add_le _ _
    _ = NumberField.house a + NumberField.house b := by
        rw [show NumberField.house (-b) = NumberField.house b by simp [NumberField.house]]

theorem zmod_add_eq_of_dvd {m k : ℕ} (hd : m ∣ k) {a b : ℤ} {c : ℕ}
    (h : ((a : ℤ) : ZMod k) = ((b : ℤ) : ZMod k) + (c : ZMod k)) :
    ((a : ℤ) : ZMod m) = ((b : ℤ) : ZMod m) + (c : ZMod m) := by
  have := congrArg (ZMod.castHom hd (ZMod m)) h
  simpa [map_add, map_intCast, map_natCast] using this

theorem house_positiveBoxLift_le (w : Setup2 L) (β : L ≃ₐ[ℚ] L) {H' : ℕ} (j : w.D → Fin H') :
    NumberField.house ((w.positiveBoxLift β j : 𝓞 L) : L) ≤ w.supportedSet * Fintype.card w.D * ((H' + 1 : ℕ) : ℝ) := by
  have hx : w.positiveBoxLift β j = lift2 (w.galoisConjugateBasis β) (fun c => (((j c : ℕ) + 1 : ℕ) : ZMod (H' + 1))) := by
    unfold Setup2.positiveBoxLift lift2
    refine Finset.sum_congr rfl fun c _ => ?_
    have hlt : (j c : ℕ) + 1 < H' + 1 := by have := (j c).isLt; omega
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
  rw [hx]
  exact w.house_integerLift_le β _

end GaloisBounds

namespace Setup2.BranchCertificate
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : Setup2 L} {ω : PrimeWeights2} {Y : ℕ} {ζ : ℝ}
  (T : w.BranchCertificate ω Y ζ)

theorem house_box_lift_and_translate_le (β : L ≃ₐ[ℚ] L) {S : ℝ} {P : Nat.Primes} (hP : P ∈ ω.S) (hS : 100 ≤ S)
    (hc1 : 100 ≤ w.supportedSet) (hd : (Fintype.card w.D : ℝ) ≤ w.supportedSet) (hζ : ζ ≤ S⁻¹ ^ 300) (hHPos3 : 1 ≤ w.branchBoxWidth Y S)
    (j : w.D → Fin (w.branchBoxWidth Y S)) :
    NumberField.house ((w.positiveBoxLift β j : 𝓞 L) : L) ≤ 3 * w.supportedSet ^ 2 * w.branchBoxWidth Y S ∧
      NumberField.house ((w.positiveBoxLift β j - T.u P : 𝓞 L) : L) ≤ 3 * w.supportedSet ^ 2 * w.branchBoxWidth Y S := by
  have hr : 0 ≤ w.rootScale Y := by unfold Setup2.rootScale; positivity
  have hfl : w.rootScale Y * S⁻¹ ^ 200 < (w.branchBoxWidth Y S : ℝ) + 1 := by
    unfold Setup2.branchBoxWidth; exact Nat.lt_floor_add_one _
  have hOneLeSize : (1 : ℝ) ≤ w.branchBoxWidth Y S := by exact_mod_cast hHPos3
  have hInvSNonneg : 0 ≤ S⁻¹ := inv_nonneg.mpr (by linarith)
  have hInvSLeOne : S⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hInvSPowAntitone : S⁻¹ ^ 300 ≤ S⁻¹ ^ 200 := pow_le_pow_of_le_one hInvSNonneg hInvSLeOne (by norm_num)
  have hu : NumberField.house ((T.u P : 𝓞 L) : L) ≤ 2 * w.branchBoxWidth Y S := by
    calc NumberField.house ((T.u P : 𝓞 L) : L) ≤ ζ * w.rootScale Y := T.hHouseBound6 P hP
      _ ≤ S⁻¹ ^ 300 * w.rootScale Y := mul_le_mul_of_nonneg_right hζ hr
      _ ≤ S⁻¹ ^ 200 * w.rootScale Y := mul_le_mul_of_nonneg_right hInvSPowAntitone hr
      _ ≤ (w.branchBoxWidth Y S : ℝ) + 1 := by rw [mul_comm]; exact hfl.le
      _ ≤ 2 * w.branchBoxWidth Y S := by linarith
  have hCastEstimate := GaloisBounds.house_positiveBoxLift_le w β j
  push_cast at hCastEstimate
  have hc0 : 0 ≤ w.supportedSet := by linarith
  have hcd : w.supportedSet * Fintype.card w.D ≤ w.supportedSet * w.supportedSet := mul_le_mul_of_nonneg_left hd hc0
  have hJ2 : NumberField.house ((w.positiveBoxLift β j : 𝓞 L) : L) ≤ 2 * w.supportedSet ^ 2 * w.branchBoxWidth Y S := by
    calc NumberField.house ((w.positiveBoxLift β j : 𝓞 L) : L) ≤ w.supportedSet * Fintype.card w.D * ((w.branchBoxWidth Y S : ℝ) + 1) := hCastEstimate
      _ ≤ (w.supportedSet * w.supportedSet) * (2 * w.branchBoxWidth Y S) :=
          mul_le_mul hcd (by linarith) (by linarith) (by positivity)
      _ = 2 * w.supportedSet ^ 2 * w.branchBoxWidth Y S := by ring
  have hTwoLeSq : 2 ≤ w.supportedSet ^ 2 := by nlinarith
  have hTwoSizeLeSqMulSize : 2 * (w.branchBoxWidth Y S : ℝ) ≤ w.supportedSet ^ 2 * w.branchBoxWidth Y S :=
    mul_le_mul_of_nonneg_right hTwoLeSq (by linarith)
  have hSqMulSizeNonneg : 0 ≤ w.supportedSet ^ 2 * (w.branchBoxWidth Y S : ℝ) := by positivity
  refine ⟨by linarith, ?_⟩
  have hsub : ((w.positiveBoxLift β j - T.u P : 𝓞 L) : L) = ((w.positiveBoxLift β j : 𝓞 L) : L) - ((T.u P : 𝓞 L) : L) := by push_cast; rfl
  rw [hsub]
  have := GaloisBounds.house_sub_le5 ((w.positiveBoxLift β j : 𝓞 L) : L) ((T.u P : 𝓞 L) : L)
  linarith

theorem branch_local_condition_of_residues (β : L ≃ₐ[ℚ] L) {N' : ℕ} [NeZero Y] [NeZero N'] {S : ℝ} {P : Nat.Primes} {n k : ℕ}
    (hIn : w.Support2 ω) (hP : P ∈ ω.S) (hn : 1 ≤ n) (hY : 2 ≤ Y) (hN : 2 ≤ N') (hCompatible6 : Y < (P : ℕ))
    (hPLeYAddH : (P : ℕ) ≤ 2 * Y) (hQ : (P : ℕ) ^ (n + 1) ≤ Y * N') (hS : 100 ≤ S) (hc : w.supportedSet ^ 10 ≤ S)
    (hc1 : 100 ≤ w.supportedSet) (hd : (Fintype.card w.D : ℝ) ≤ w.supportedSet) (hζ : ζ ≤ S⁻¹ ^ 300)
    {E : Fin 2 → SampleDomain → ZMod ((P : ℕ) ^ n)} (hE : w.Bounds5 P n (LocalEstimates10.totalLocalDefect P n N') E (T.V β N'))
    (hτ : w.branchResidueError S P n Y N' ≤ 1) (hHPos3 : 1 ≤ w.branchBoxWidth Y S) (h3 : 3 * w.supportedSet ^ 2 * w.branchBoxWidth Y S ≤ w.rootScale Y)
    (hPowerLtP : (2 * w.supportedSet ^ 3 * w.branchBoxWidth Y S) ^ Fintype.card w.D < P)
    (hk : 2 * w.branchBoxWidth Y S ^ Fintype.card w.D + k ≤ (P : ℕ))
    (hSqrtLogLe2 : Real.sqrt (2 * Real.log ((Y : ℝ) * w.cosetFiberSize Y N')) ≤ S) :
    GeneralPosition2.canTransfer (w.core P).W' n (E 0) (T.rescale6 P n (E 1)) (w.branchIndexSet Y N') (T.avoidingResidues β P n (w.branchBoxWidth Y S) k)
      (w.branchEntropyError S P n Y N') (w.branchBoundaryError Y S) (1 / (w.branchBoxWidth Y S : ℝ)) S
      (w.decodeTaggedCoefficients β (H' := w.branchBoxWidth Y S)) (w.taggedSample β (H' := w.branchBoxWidth Y S)) (T.shiftedBranchLabel β P (H' := w.branchBoxWidth Y S))
      (T.normalizedBranchResidue P n) (T.integerBranchValue β N') := by
  have h0 : 0 < w.branchBoxWidth Y S := hHPos3
  have hdP : (P : ℕ) ∣ (P : ℕ) ^ (n + 1) := dvd_pow_self _ (by omega)
  have hPPowDvdSuccPow : (P : ℕ) ^ n ∣ (P : ℕ) ^ (n + 1) := pow_dvd_pow _ (Nat.le_succ n)
  have hHouseBoundImplies := fun (u : 𝓞 L) (hu : NumberField.house (u : L) ≤ 3 * w.supportedSet ^ 2 * w.branchBoxWidth Y S) =>
    T.nonempty_lifted_approximation β hIn hP hn hY hN hCompatible6 hPLeYAddH hQ hS hc hζ hE hτ hu
  have hCertificateModSuccPow : ∀ u : 𝓞 L, ((T.normalizedBranchResidue P n (true, u) : ℤ) : ZMod ((P : ℕ) ^ (n + 1))) =
      ((T.normalizedBranchResidue P n (false, u - T.u P) : ℤ) : ZMod ((P : ℕ) ^ (n + 1))) + ((P : ℕ) : ZMod ((P : ℕ) ^ (n + 1))) := by
    intro u
    have e := T.certificateBoxes_true_shift hIn hP hn (u - T.u P)
    rwa [sub_add_cancel] at e
  have hCertificateModP : ∀ u : 𝓞 L, ((T.normalizedBranchResidue P n (true, u) : ℤ) : ZMod (P : ℕ)) =
      ((T.normalizedBranchResidue P n (false, u - T.u P) : ℤ) : ZMod (P : ℕ)) := by
    intro u
    have e := GaloisBounds.zmod_add_eq_of_dvd hdP (hCertificateModSuccPow u)
    rwa [ZMod.natCast_self, add_zero] at e
  have hCertificateModPow : ∀ u : 𝓞 L, ((T.normalizedBranchResidue P n (true, u) : ℤ) : ZMod ((P : ℕ) ^ n)) =
      ((T.normalizedBranchResidue P n (false, u - T.u P) + (P : ℕ) : ℤ) : ZMod ((P : ℕ) ^ n)) := by
    intro u
    have e := GaloisBounds.zmod_add_eq_of_dvd hPPowDvdSuccPow (hCertificateModSuccPow u)
    push_cast
    exact e
  have hFiberNonempty : ∀ j : w.D → Fin (w.branchBoxWidth Y S), Nonempty (ShearLiftData (w.core P).W' n
      (T.normalizedBranchResidue P n (false, w.positiveBoxLift β j - T.u P)) (E 0) (T.rescale6 P n (E 1)) (w.branchIndexSet Y N')
      (T.integerBranchValue β N' (false, w.positiveBoxLift β j - T.u P)) (T.integerBranchValue β N' (true, w.positiveBoxLift β j)) (w.branchEntropyError S P n Y N')) := by
    intro j
    have e := hHouseBoundImplies _ (T.house_box_lift_and_translate_le β hP hS hc1 hd hζ hHPos3 j).2
    rwa [sub_add_cancel] at e
  refine
    { nonemptyTheta := ⟨(false, fun _ => ⟨0, h0⟩)⟩
      indexNonempty := ⟨fun _ => ⟨0, h0⟩⟩
      slotCongr := ?_, edge := ?_, top_and_neg_decomposition := ?_, law := ?_, atom := ?_, off := ?_, partition_norm_le := ?_, liftWitness2 := ?_ }
  · intro j
    have e := hCertificateModP (w.positiveBoxLift β j + T.u P)
    rw [add_sub_cancel_right] at e
    exact e
  · intro j
    exact hHouseBoundImplies _ (T.house_box_lift_and_translate_le β hP hS hc1 hd hζ hHPos3 j).1
  · rintro ⟨b, j⟩
    cases b with
    | false =>
      exact ⟨T.normalizedBranchResidue P n (false, w.positiveBoxLift β j), T.integerBranchValue β N' (true, w.positiveBoxLift β j + T.u P), rfl,
        Or.inl (hHouseBoundImplies _ (T.house_box_lift_and_translate_le β hP hS hc1 hd hζ hHPos3 j).1)⟩
    | true =>
      exact ⟨T.normalizedBranchResidue P n (false, w.positiveBoxLift β j - T.u P), T.integerBranchValue β N' (false, w.positiveBoxLift β j - T.u P),
        (hCertificateModP (w.positiveBoxLift β j)).symm, Or.inr (hFiberNonempty j)⟩
  · intro f C hf
    exact T.branch_average_le_shifted_average β hIn hP hS hc hζ hHPos3 f C hf
  · intro c
    exact T.certificate_residue_freq_le β hIn hP hn hHPos3 (by linarith) hPowerLtP c
  · intro θ
    exact (T.avoidingResidues_spec β P n (w.branchBoxWidth Y S) k hk).2 θ
  · intro l
    exact (T.branch_partition_norm_le (w.core P).W' β hY hN l).trans hSqrtLogLe2
  · rintro ⟨b, j⟩
    cases b with
    | false =>
      exact ⟨T.normalizedBranchResidue P n (false, w.positiveBoxLift β j), T.integerBranchValue β N' (true, w.positiveBoxLift β j + T.u P),
        Or.inl ⟨rfl, hHouseBoundImplies _ (T.house_box_lift_and_translate_le β hP hS hc1 hd hζ hHPos3 j).1⟩⟩
    | true =>
      exact ⟨T.normalizedBranchResidue P n (false, w.positiveBoxLift β j - T.u P), T.integerBranchValue β N' (false, w.positiveBoxLift β j - T.u P),
        Or.inr ⟨(hCertificateModPow (w.positiveBoxLift β j)).symm, hFiberNonempty j⟩⟩

end Setup2.BranchCertificate

end ZeroEstimates.Field.Quantitative2
