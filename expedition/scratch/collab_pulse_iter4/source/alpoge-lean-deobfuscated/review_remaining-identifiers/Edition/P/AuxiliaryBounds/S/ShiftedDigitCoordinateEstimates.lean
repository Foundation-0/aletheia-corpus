/- Reading edition
For a shifted transport setup, bounds houses of lifted shift variables, shows combined
digit coordinates are nondegenerate and rarely differ from the translated model, and
bounds the shifted correction mismatch probability.
-/

module
public import P.AuxiliaryBounds.D.DigitRealizationNormBounds
public import P.ZeroEstimates.M.MixedRadixTupleRepackingAndRenaming
public import P.AuxiliaryBounds.I.IntegerLiftCarryBounds
public import P.AuxiliaryBounds.L.LiftCarryMismatchProbability
public import P.AuxiliaryBounds.N.NondegeneracyOfPackedCoordinates
public import P.ZeroEstimates.S.ShiftedDigitPacking
public import P.AuxiliaryBounds.S.SmallMultiplierDigitBound

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace ZeroEstimates.Field.Quantitative2
open AuxiliaryTheory MetricCone AuxiliaryTheory.PrimeCoordinates ZeroEstimates.Field ShiftRepacking

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {w : Setup2 L} {sc : InfiniteDepthScaling} {g : ExtendedGridPoint} {component2 : L ≃ₐ[ℚ] L} {σ : Type} [Fintype σ] [DecidableEq σ]
  {S : σ → RectangleRepresentation g} {hi : σ → ℝ} {q : σ → ℕ} [∀ α, NeZero (q α)] {J : ∀ α, w.VanishingWeights sc component2 (q α) (S α).toBoundedStep}
  {p : Place2 L} {s : σ → ℝ} {cS : ℕ}

theorem shifted_lift_house_bounds (ST : FactorizationScaleData w sc g component2 S hi q J p s cS)
    (hq : ∀ α, (Fintype.card w.D : ℝ) * Real.log (q α) ≤ sc.T) {π : 𝓞 L}
    (hHousePiLeT : NumberField.house (π : L) ≤ sc.T) (hW : w.supportedSet ^ 10 ≤ sc.T) {fiber3 : σ → Type} [∀ α, Fintype (fiber3 α)]
    (X : SampleDomain → ∀ α, ResidueVector w.D (q α)) (Rx : SampleDomain → ∀ α, fiber3 α) (U : SampleDomain → ∀ α, ResidueVector w.D (ST.hU2 α))
    (V₀ : SampleDomain → ∀ _ : σ, ResidueVector w.D (ST.h ^ 2)) (H : SampleDomain → ∀ _ : σ, ResidueVector w.D ST.h)
    (Lt : SampleDomain → ∀ α, ResidueVector w.D (ST.D α)) (Y₀ : SampleDomain → ∀ α, ResidueVector w.D (ST.D α))
    (hWitness : Uniform2 (pair2 (pair2 X Rx) (pair2 (pair2 U (pair2 V₀ (pair2 H Lt))) Y₀))) :
    let values4 := packedCoordinate (fun _ => ST.h) ST.D V₀ Y₀
    let Z := shiftedX2 (w.galoisConjugateBasis component2) q ST.hU2 (fun _ => ST.h) ST.D (fun _ => π) X U values4
    let U₀ : SampleDomain → ∀ α, ResidueVector w.D (ST.hU2 α) := fun ω α =>
      U ω α - coordReduce (w.galoisConjugateBasis component2) (ST.hU2 α) (π * lift2 (w.galoisConjugateBasis component2) (values4 ω α))
    Uniform2 (fun ω α => (Z ω α, U₀ ω α, values4 ω α)) ∧ Uniform2 U₀ ∧
      (∀ α, determinedBy (fun ω => X ω α) (fun ω => (Z ω α, U₀ ω α, values4 ω α))) ∧
      (∀ α, Uniform2 (pair2 (fun ω => X ω α) (fun ω => values4 ω α))) ∧
      ∀ α, prob (fun ω => w.galoisIntegerLift component2 (fun ω => X ω α) ω ≠
        w.galoisIntegerLift component2 (fun ω => Z ω α) ω + w.galoisIntegerLift component2 (fun ω => U₀ ω α) ω) ≤ 4 * (sc.T ^ 40)⁻¹ := by
  intro values4 Z U₀
  have hT : Uniform2 (fun ω α => (Z ω α, U₀ ω α, values4 ω α)) :=
    PackedCoordinates.nondegenerate_packed_triple (w.galoisConjugateBasis component2) π X Rx U V₀ H Lt Y₀ hWitness
  have hXY : Uniform2 (fun ω α => (X ω α, values4 ω α)) := PackedCoordinates.nondegenerate_packedCoordinate X Rx U V₀ H Lt Y₀ hWitness
  have hUNondegenerate : Uniform2 U := Locality.nondegenerate_fst_of_pair (Locality.nondegenerate_fst_of_pair (Locality.nondegenerate_snd_of_pair hWitness))
  have k : ∀ ω α, X ω α = Z ω α + coordReduce (w.galoisConjugateBasis component2) (q α) (lift2 (w.galoisConjugateBasis component2) (U ω α)) -
      coordReduce (w.galoisConjugateBasis component2) (q α) (π * lift2 (w.galoisConjugateBasis component2) (values4 ω α)) := by
    intro ω α
    simp only [Z, shiftedX2]
    ring
  refine ⟨hT, ?_, ?_, fun α => (nondegenerate_family_iff.1 hXY).1 α, ?_⟩
  · let e : (∀ α, ResidueVector w.D (q α) × ResidueVector w.D (ST.hU2 α) × ResidueVector w.D (ST.D α * ST.h ^ 2)) ≃
        (∀ α, ResidueVector w.D (ST.hU2 α)) × (∀ α, ResidueVector w.D (q α) × ResidueVector w.D (ST.D α * ST.h ^ 2)) :=
      { toFun := fun t => (fun α => (t α).2.1, fun α => ((t α).1, (t α).2.2))
        invFun := fun p α => ((p.2 α).1, p.1 α, (p.2 α).2)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact Locality.nondegenerate_fst_of_pair (Locality.nondegenerate_comp_equiv hT e)
  · intro α ω ω' he
    simp only [Prod.mk.injEq] at he
    obtain ⟨eZ, hUEq4, hFrameEq4⟩ := he
    have hU : U ω α = U ω' α := by
      have h1 : U ω α = U₀ ω α + coordReduce (w.galoisConjugateBasis component2) (ST.hU2 α) (π * lift2 (w.galoisConjugateBasis component2) (values4 ω α)) :=
        (sub_add_cancel _ _).symm
      have h2 : U ω' α = U₀ ω' α + coordReduce (w.galoisConjugateBasis component2) (ST.hU2 α) (π * lift2 (w.galoisConjugateBasis component2) (values4 ω' α)) :=
        (sub_add_cancel _ _).symm
      rw [h1, h2, hUEq4, hFrameEq4]
    show X ω α = X ω' α
    rw [k ω α, k ω' α, eZ, hU, hFrameEq4]
  · intro α
    obtain ⟨B, hB, hnum⟩ := BoundedNumerators.exists_numerator_bound ST hHousePiLeT hW α
    have hZNondeg : Uniform2 (fun ω => Z ω α) := Locality.nondegenerate_fst_of_pair ((nondegenerate_family_iff.1 hT).1 α)
    have hUCoordNondeg : Uniform2 (fun ω => U ω α) := (nondegenerate_family_iff.1 hUNondegenerate).1 α
    exact le_trans (LiftCarry.lift_mismatch_prob_le (w.galoisConjugateBasis component2) (Z := fun ω => Z ω α) (X := fun ω => X ω α)
      (U := fun ω => U ω α) (t := fun ω => π * lift2 (w.galoisConjugateBasis component2) (values4 ω α)) hZNondeg hUCoordNondeg (fun ω => k ω α)
      (fun ω => hB (values4 ω α))) hnum

theorem combined_digit_coords_nondegenerate (ST : FactorizationScaleData w sc g component2 S hi q J p s cS) {fiber3 : σ → Type} [∀ α, Fintype (fiber3 α)]
    (X : SampleDomain → ∀ α, ResidueVector w.D (q α)) (Rx : SampleDomain → ∀ α, fiber3 α) (U : SampleDomain → ∀ α, ResidueVector w.D (ST.hU2 α))
    (V₀ : SampleDomain → ∀ _ : σ, ResidueVector w.D (ST.h ^ 2)) (H : SampleDomain → ∀ _ : σ, ResidueVector w.D ST.h)
    (Lt : SampleDomain → ∀ α, ResidueVector w.D (ST.D α)) (Y₀ : SampleDomain → ∀ α, ResidueVector w.D (ST.D α))
    (hWitness : Uniform2 (pair2 (pair2 X Rx) (pair2 (pair2 U (pair2 V₀ (pair2 H Lt))) Y₀))) :
    Uniform2 (combineDigitCoords ST V₀ H Lt) ∧ ∀ α, prob (fun ω => translatedCoordinate (fun _ => ST.h) ST.D
      (packedCoordinate (fun _ => ST.h) ST.D V₀ Y₀) (translationOffset (fun _ => ST.h) ST.D H Lt Y₀) ω α ≠ combineDigitCoords ST V₀ H Lt ω α) ≤
        2 * (Fintype.card w.D : ℝ) / ST.h := by
  haveI : ∀ α, NeZero (ST.h * ST.D α) := fun α => ⟨Nat.mul_ne_zero (NeZero.ne _) (NeZero.ne _)⟩
  have hG : Uniform2 (pair2 U (pair2 V₀ (pair2 H Lt))) := Locality.nondegenerate_fst_of_pair (Locality.nondegenerate_snd_of_pair hWitness)
  refine ⟨PackedCoordinates.nondegenerate_shifted_packed_digits (n := ST.D) hG, fun α => ?_⟩
  have hHNondeg : Uniform2 H := Locality.nondegenerate_fst_of_pair (Locality.nondegenerate_snd_of_pair (Locality.nondegenerate_snd_of_pair hG))
  have hH : Uniform2 (fun ω => H ω α) := (nondegenerate_family_iff.1 hHNondeg).1 α
  have hb := LiftCarry.mixed_radix_carry_mismatch_le (n := ST.D α) (V₀ := fun ω => V₀ ω α) (Lt := fun ω => Lt ω α)
    (Y₀ := fun ω => Y₀ ω α) hH
  have hh : (0 : ℝ) < ST.h := by exact_mod_cast NeZero.pos ST.h
  have hd : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
  exact le_trans hb (div_le_div_of_nonneg_right (by linarith) hh.le)

theorem shifted_correction_mismatch_le (ST : FactorizationScaleData w sc g component2 S hi q J p s cS) {π : 𝓞 L} {fiber3 : σ → Type}
    [∀ α, Fintype (fiber3 α)] (X : SampleDomain → ∀ α, ResidueVector w.D (q α)) (Rx : SampleDomain → ∀ α, fiber3 α)
    (U : SampleDomain → ∀ α, ResidueVector w.D (ST.hU2 α)) (V₀ : SampleDomain → ∀ _ : σ, ResidueVector w.D (ST.h ^ 2))
    (H : SampleDomain → ∀ _ : σ, ResidueVector w.D ST.h) (Lt : SampleDomain → ∀ α, ResidueVector w.D (ST.D α)) (Y₀ : SampleDomain → ∀ α, ResidueVector w.D (ST.D α))
    (hWitness : Uniform2 (pair2 (pair2 X Rx) (pair2 (pair2 U (pair2 V₀ (pair2 H Lt))) Y₀))) (perm6 : RenamingGroup)
    (hRenameZ6 : rename2 perm6 (shiftedX2 (w.galoisConjugateBasis component2) q ST.hU2 (fun _ => ST.h) ST.D (fun _ => π) X U
        (packedCoordinate (fun _ => ST.h) ST.D V₀ Y₀)) =
      shiftedX2 (w.galoisConjugateBasis component2) q ST.hU2 (fun _ => ST.h) ST.D (fun _ => π) X U (packedCoordinate (fun _ => ST.h) ST.D V₀ Y₀))
    (hRenameU3 : rename2 perm6 U = U)
    (hRenameY : rename2 perm6 (translationOffset (fun _ => ST.h) ST.D H Lt Y₀) = translationOffset (fun _ => ST.h) ST.D H Lt Y₀)
    (hRenameX2 : rename2 perm6 (packedCoordinate (fun _ => ST.h) ST.D V₀ Y₀) =
      translatedCoordinate (fun _ => ST.h) ST.D (packedCoordinate (fun _ => ST.h) ST.D V₀ Y₀) (translationOffset (fun _ => ST.h) ST.D H Lt Y₀)) :
    Uniform2 (fun ω α => (X ω α, translationOffset (fun _ => ST.h) ST.D H Lt Y₀ ω α)) ∧
      ∀ α, prob (fun ω => rename2 perm6 X ω α ≠ w.shiftByIntegralVector component2 (fun ω => X ω α)
        (fun ω => -(π * w.galoisIntegerLift component2 (fun ω => translationOffset (fun _ => ST.h) ST.D H Lt Y₀ ω α) ω)) ω) ≤
          (Fintype.card w.D : ℝ) / ST.h := by
  haveI : ∀ α, NeZero (ST.h * ST.D α) := fun α => ⟨Nat.mul_ne_zero (NeZero.ne _) (NeZero.ne _)⟩
  refine ⟨PackedCoordinates.nondegenerate_pair_of_joint_nondegenerate X Rx U V₀ H Lt Y₀ hWitness, fun α => ?_⟩
  have hCoordNondeg : Uniform2 (fun ω => packedCoordinate (fun _ => ST.h) ST.D V₀ Y₀ ω α) :=
    Locality.nondegenerate_snd_of_pair ((nondegenerate_family_iff.1 (PackedCoordinates.nondegenerate_packedCoordinate X Rx U V₀ H Lt Y₀ hWitness)).1 α)
  set values4 := packedCoordinate (fun _ => ST.h) ST.D V₀ Y₀ with hEigen2
  set W := translationOffset (fun _ => ST.h) ST.D H Lt Y₀ with hW
  set Z := shiftedX2 (w.galoisConjugateBasis component2) q ST.hU2 (fun _ => ST.h) ST.D (fun _ => π) X U values4 with hDataZ
  have k : ∀ ω, X ω α = Z ω α + coordReduce (w.galoisConjugateBasis component2) (q α) (lift2 (w.galoisConjugateBasis component2) (U ω α)) -
      coordReduce (w.galoisConjugateBasis component2) (q α) (π * lift2 (w.galoisConjugateBasis component2) (values4 ω α)) := by
    intro ω
    rw [hDataZ]
    simp only [shiftedX2]
    ring
  have hX' : ∀ ω, rename2 perm6 X ω α = X ω α + coordReduce (w.galoisConjugateBasis component2) (q α) (π * lift2 (w.galoisConjugateBasis component2) (values4 ω α)) -
      coordReduce (w.galoisConjugateBasis component2) (q α) (π * lift2 (w.galoisConjugateBasis component2)
        (fun j => values4 ω α j + (((W ω α j).val : ℕ) : ZMod (ST.D α * ST.h ^ 2)))) := by
    intro ω
    have eZ : Z (perm6.1.symm ω) α = Z ω α := congrFun (congrFun hRenameZ6 ω) α
    have hUEq4 : U (perm6.1.symm ω) α = U ω α := congrFun (congrFun hRenameU3 ω) α
    have hFrameEq4 : values4 (perm6.1.symm ω) α = fun j => values4 ω α j + (((W ω α j).val : ℕ) : ZMod (ST.D α * ST.h ^ 2)) :=
      congrFun (congrFun hRenameX2 ω) α
    show X (perm6.1.symm ω) α = _
    rw [k (perm6.1.symm ω), eZ, hUEq4, hFrameEq4, k ω]
    ring
  have hh : (0 : ℝ) < ST.h := by exact_mod_cast NeZero.pos ST.h
  have hM : ((ST.h * ST.D α : ℕ) : ℝ) ≤ 1 / ST.h * ((ST.D α * ST.h ^ 2 : ℕ) : ℝ) := by
    rw [show ((ST.D α * ST.h ^ 2 : ℕ) : ℝ) = ST.h * ((ST.h * ST.D α : ℕ) : ℝ) by push_cast; ring,
      ← mul_assoc, one_div_mul_cancel hh.ne', one_mul]
  have hb := LiftCarry.carry_shift_mismatch_le (w.galoisConjugateBasis component2) π (X := fun ω => X ω α) (X' := fun ω => rename2 perm6 X ω α)
    (Y := fun ω => values4 ω α) (W := fun ω => W ω α) hCoordNondeg hX' hM
  have e : (Fintype.card w.D : ℝ) * (1 / ST.h) = Fintype.card w.D / ST.h := by ring
  exact le_trans hb e.le

end ZeroEstimates.Field.Quantitative2
