/- Reading edition
Bounds the probability that a nondegenerate ZMod q variable shifted by a bounded integer
leaves a truncated window by (2a+Q)/q, then applies this to basis coordinates of
branch-certificate variables.
-/

module
public import P.AuxiliaryBounds.B.BranchCertificateShearCompatibility
public import P.ZeroEstimates.I.IntegralBasisCoordinateAndHouseBounds
public import P.AuxiliaryBounds.B.BoxSumReindexingLemmas
public import P.AuxiliaryBounds.M.ModularSamplingProbabilities

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace ZeroEstimates.Field.Quantitative2.ShiftedWindowBounds
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.PrimeCoordinates.Locality MetricCone ZeroEstimates.Field

theorem prob_shift_out_of_window_le {q : ℕ} [NeZero q] {X : SampleDomain → ZMod q} (hX : Uniform2 X) {s : SampleDomain → ℤ} {a : ℝ} (ha : 0 ≤ a)
    {Q : ℕ} (hQ : 0 < Q) (hs : ∀ o, (|s o| : ℝ) ≤ a) :
    prob (fun o => ¬ (0 ≤ ((X o).val : ℤ) + s o ∧ ((X o).val : ℤ) + s o < ((q / Q * Q : ℕ) : ℤ))) ≤
      (2 * a + Q) / q := by
  classical
  set M := q / Q * Q
  set c := ⌈a⌉₊
  set f := ⌊a⌋₊
  have hfl : ((f : ℕ) : ℤ) = ⌊a⌋ := Int.natCast_floor_eq_floor ha
  have hsub : ∀ o, ¬ (0 ≤ ((X o).val : ℤ) + s o ∧ ((X o).val : ℤ) + s o < (M : ℤ)) →
      (X o).val < c ∨ M ≤ (X o).val + f := by
    intro o h
    have hso := hs o
    have h1 : (s o : ℝ) ≤ a := le_trans (le_abs_self _) hso
    have h2 : -(s o : ℝ) ≤ a := le_trans (neg_le_abs _) hso
    by_cases h0 : 0 ≤ ((X o).val : ℤ) + s o
    · right
      have hlt : ¬ (((X o).val : ℤ) + s o < (M : ℤ)) := fun hh => h ⟨h0, hh⟩
      have hFloor : s o ≤ ⌊a⌋ := Int.le_floor.mpr (by exact_mod_cast h1)
      rw [← hfl] at hFloor
      omega
    · left
      have hneg : (((X o).val : ℤ) : ℝ) + (s o : ℝ) < 0 := by exact_mod_cast (lt_of_not_ge h0)
      have hx : ((X o).val : ℝ) < a := by push_cast at hneg; linarith
      exact Nat.lt_ceil.mpr hx
  have hA : prob (fun o => (X o).val < c) ≤ (c : ℝ) / q := by
    rw [ZeroEstimates.ModularSampling.prob_val_eq_card_div hX (· < c)]
    gcongr
    calc ((Finset.range q).filter (· < c)).card ≤ (Finset.range c).card :=
          Finset.card_le_card (fun v hWitness => by simp only [Finset.mem_filter] at hWitness; simpa using hWitness.2)
      _ = c := by simp
  have hB : prob (fun o => M ≤ (X o).val + f) ≤ ((q - (M - f) : ℕ) : ℝ) / q := by
    rw [ZeroEstimates.ModularSampling.prob_val_eq_card_div hX (fun v => M ≤ v + f)]
    gcongr
    calc ((Finset.range q).filter (fun v => M ≤ v + f)).card ≤ (Finset.Ico (M - f) q).card :=
          Finset.card_le_card (fun v hWitness => by
            simp only [Finset.mem_filter, Finset.mem_range] at hWitness
            simp only [Finset.mem_Ico]
            omega)
      _ = q - (M - f) := by simp
  have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hModAdd : q % Q + M = q := Nat.mod_add_div' q Q
  have hmodlt : q % Q < Q := Nat.mod_lt q hQ
  have hCastBound : ((q - (M - f) : ℕ) : ℝ) ≤ (Q : ℝ) - 1 + f := by
    have : q - (M - f) ≤ Q - 1 + f := by omega
    calc ((q - (M - f) : ℕ) : ℝ) ≤ ((Q - 1 + f : ℕ) : ℝ) := by exact_mod_cast this
      _ = (Q : ℝ) - 1 + f := by
          rw [Nat.cast_add, Nat.cast_sub (by omega)]
          simp
  have hCeilLt : (c : ℝ) < a + 1 := Nat.ceil_lt_add_one ha
  have hFloorLe : (f : ℝ) ≤ a := Nat.floor_le ha
  calc prob (fun o => ¬ (0 ≤ ((X o).val : ℤ) + s o ∧ ((X o).val : ℤ) + s o < ((M : ℕ) : ℤ)))
      ≤ prob (fun o => (X o).val < c ∨ M ≤ (X o).val + f) := by
        unfold prob
        exact measureReal_mono (fun o ho => hsub o ho)
    _ ≤ prob (fun o => (X o).val < c) + prob (fun o => M ≤ (X o).val + f) := by
        unfold prob
        rw [Set.setOf_or]
        exact measureReal_union_le _ _
    _ ≤ (c : ℝ) / q + ((q - (M - f) : ℕ) : ℝ) / q := add_le_add hA hB
    _ ≤ (2 * a + Q) / q := by
        rw [← add_div]
        exact div_le_div_of_nonneg_right (by linarith) hq.le

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : Setup2 L} {ω : PrimeWeights2} {Y : ℕ} {ζ : ℝ}

theorem prob_coords_out_of_window_le (T : w.BranchCertificate ω Y ζ) (β : L ≃ₐ[ℚ] L) {N' : ℕ} [NeZero Y] [NeZero N'] (hY : 2 ≤ Y)
    (hN : 2 ≤ N') {Q : ℕ} (hQ : 0 < Q) (hQq : Q ≤ Y * N') {t : ℝ} {u u' : 𝓞 L}
    (hb : ∀ o j, (|(w.galoisConjugateBasis β).repr (u * T.scaledDifferenceQuotient β N' o) j| : ℝ) ≤ t * ((Y : ℝ) * N') ∧
      (|(w.galoisConjugateBasis β).repr (u' * T.scaledDifferenceQuotient β N' o) j| : ℝ) ≤ t * ((Y : ℝ) * N')) :
    prob (fun o => ¬ ∀ j, (0 ≤ (w.galoisConjugateBasis β).repr (T.affineBranchValue β N' (false, u) o) j ∧
             (w.galoisConjugateBasis β).repr (T.affineBranchValue β N' (false, u) o) j < ((Y * N' / Q * Q : ℕ) : ℤ)) ∧
      (0 ≤ (w.galoisConjugateBasis β).repr (T.affineBranchValue β N' (true, u') o) j ∧
        (w.galoisConjugateBasis β).repr (T.affineBranchValue β N' (true, u') o) j < ((Y * N' / Q * Q : ℕ) : ℤ))) ≤
      2 * Fintype.card w.D * (2 * t + Q / ((Y : ℝ) * N')) := by
  classical
  have hYPos : (0 : ℝ) < Y := by exact_mod_cast (show 0 < Y by omega)
  have hNPos : (0 : ℝ) < N' := by exact_mod_cast (show 0 < N' by omega)
  have hq : (0 : ℝ) < (Y : ℝ) * N' := mul_pos hYPos hNPos
  rcases lt_or_ge t 0 with ht | ht
  · by_cases hD : IsEmpty w.D
    · have h0 : prob (fun o => ¬ ∀ j, (0 ≤ (w.galoisConjugateBasis β).repr (T.affineBranchValue β N' (false, u) o) j ∧
          (w.galoisConjugateBasis β).repr (T.affineBranchValue β N' (false, u) o) j < ((Y * N' / Q * Q : ℕ) : ℤ)) ∧
          (0 ≤ (w.galoisConjugateBasis β).repr (T.affineBranchValue β N' (true, u') o) j ∧
          (w.galoisConjugateBasis β).repr (T.affineBranchValue β N' (true, u') o) j < ((Y * N' / Q * Q : ℕ) : ℤ))) = 0 := by
        unfold prob
        simp [IsEmpty.forall_iff]
      rw [h0, Fintype.card_eq_zero]
      simp
    · exfalso
      obtain ⟨j⟩ := not_isEmpty_iff.mp hD
      obtain ⟨o⟩ := nonempty_of_isProbabilityMeasure (pairConsistencyIndicator)
      have h1 := (hb o j).1
      have h2 : t * ((Y : ℝ) * N') < 0 := mul_neg_of_neg_of_pos ht hq
      linarith [abs_nonneg ((((w.galoisConjugateBasis β).repr (u * T.scaledDifferenceQuotient β N' o) j : ℤ)) : ℝ)]
  · set a := t * ((Y : ℝ) * N') with hAEq6
    have ha : 0 ≤ a := mul_nonneg ht hq.le
    have hReprFalse : ∀ o j, (w.galoisConjugateBasis β).repr (T.affineBranchValue β N' (false, u) o) j =
        ((T.firstBranchVector β N' o j).val : ℤ) + (w.galoisConjugateBasis β).repr (u * T.scaledDifferenceQuotient β N' o) j := by
      intro o j
      change (w.galoisConjugateBasis β).repr (lift2 (w.galoisConjugateBasis β) (T.firstBranchVector β N' o) + u * T.scaledDifferenceQuotient β N' o) j = _
      rw [map_add, Finsupp.add_apply, repr_integerLift]
    have hReprTrue : ∀ o j, (w.galoisConjugateBasis β).repr (T.affineBranchValue β N' (true, u') o) j =
        ((T.secondBranchVector β N' o j).val : ℤ) + (w.galoisConjugateBasis β).repr (u' * T.scaledDifferenceQuotient β N' o) j := by
      intro o j
      change (w.galoisConjugateBasis β).repr (lift2 (w.galoisConjugateBasis β) (T.secondBranchVector β N' o) + u' * T.scaledDifferenceQuotient β N' o) j = _
      rw [map_add, Finsupp.add_apply, repr_integerLift]
    have hcast : (((Y * N' : ℕ) : ℝ)) = (Y : ℝ) * N' := by push_cast; ring
    have hProbFalse : ∀ j, prob (fun o => ¬ (0 ≤ (w.galoisConjugateBasis β).repr (T.affineBranchValue β N' (false, u) o) j ∧
        (w.galoisConjugateBasis β).repr (T.affineBranchValue β N' (false, u) o) j < ((Y * N' / Q * Q : ℕ) : ℤ))) ≤
        (2 * a + Q) / ((Y : ℝ) * N') := by
      intro j
      simp only [hReprFalse]
      have hX : Uniform2 (fun o => T.firstBranchVector β N' o j) :=
        ZeroEstimates.nondegenerate_apply_of_nondegenerate2 (E := fun j o => T.firstBranchVector β N' o j) (T.first_branch_nondegenerate β hY hN) j
      have := prob_shift_out_of_window_le (q := Y * N') hX (s := fun o => (w.galoisConjugateBasis β).repr (u * T.scaledDifferenceQuotient β N' o) j) ha hQ
        (fun o => (hb o j).1)
      rwa [hcast] at this
    have hProbTrue : ∀ j, prob (fun o => ¬ (0 ≤ (w.galoisConjugateBasis β).repr (T.affineBranchValue β N' (true, u') o) j ∧
        (w.galoisConjugateBasis β).repr (T.affineBranchValue β N' (true, u') o) j < ((Y * N' / Q * Q : ℕ) : ℤ))) ≤
        (2 * a + Q) / ((Y : ℝ) * N') := by
      intro j
      simp only [hReprTrue]
      have hX : Uniform2 (fun o => T.secondBranchVector β N' o j) :=
        ZeroEstimates.nondegenerate_apply_of_nondegenerate2 (E := fun j o => T.secondBranchVector β N' o j) (T.second_branch_nondegenerate β hY hN) j
      have := prob_shift_out_of_window_le (q := Y * N') hX (s := fun o => (w.galoisConjugateBasis β).repr (u' * T.scaledDifferenceQuotient β N' o) j) ha hQ
        (fun o => (hb o j).2)
      rwa [hcast] at this
    calc _ ≤ prob (fun o => ∃ j ∈ (Finset.univ : Finset w.D),
          (¬ (0 ≤ (w.galoisConjugateBasis β).repr (T.affineBranchValue β N' (false, u) o) j ∧
            (w.galoisConjugateBasis β).repr (T.affineBranchValue β N' (false, u) o) j < ((Y * N' / Q * Q : ℕ) : ℤ))) ∨
          (¬ (0 ≤ (w.galoisConjugateBasis β).repr (T.affineBranchValue β N' (true, u') o) j ∧
            (w.galoisConjugateBasis β).repr (T.affineBranchValue β N' (true, u') o) j < ((Y * N' / Q * Q : ℕ) : ℤ)))) := by
          unfold prob
          refine measureReal_mono (fun o ho => ?_)
          obtain ⟨j, hj⟩ := not_forall.mp ho
          exact ⟨j, Finset.mem_univ _, not_and_or.mp hj⟩
      _ ≤ ∑ j ∈ (Finset.univ : Finset w.D), prob (fun o =>
          (¬ (0 ≤ (w.galoisConjugateBasis β).repr (T.affineBranchValue β N' (false, u) o) j ∧
            (w.galoisConjugateBasis β).repr (T.affineBranchValue β N' (false, u) o) j < ((Y * N' / Q * Q : ℕ) : ℤ))) ∨
          (¬ (0 ≤ (w.galoisConjugateBasis β).repr (T.affineBranchValue β N' (true, u') o) j ∧
            (w.galoisConjugateBasis β).repr (T.affineBranchValue β N' (true, u') o) j < ((Y * N' / Q * Q : ℕ) : ℤ)))) := by
          unfold prob
          refine (measureReal_mono (fun o ho => ?_) (measure_ne_top _ _)).trans (measureReal_biUnion_finset_le _ _)
          obtain ⟨j, hj, hB⟩ := ho
          exact Set.mem_biUnion hj hB
      _ ≤ ∑ _j ∈ (Finset.univ : Finset w.D), 2 * ((2 * a + Q) / ((Y : ℝ) * N')) := by
          refine Finset.sum_le_sum (fun j _ => ?_)
          have hUnionBound : ∀ A B : SampleDomain → Prop, prob (fun o => A o ∨ B o) ≤ prob A + prob B := by
            intro A B
            unfold prob
            rw [Set.setOf_or]
            exact measureReal_union_le _ _
          refine (hUnionBound _ _).trans ?_
          linarith [hProbFalse j, hProbTrue j]
      _ = 2 * Fintype.card w.D * (2 * t + Q / ((Y : ℝ) * N')) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hAEq6]
          field_simp

end ZeroEstimates.Field.Quantitative2.ShiftedWindowBounds
