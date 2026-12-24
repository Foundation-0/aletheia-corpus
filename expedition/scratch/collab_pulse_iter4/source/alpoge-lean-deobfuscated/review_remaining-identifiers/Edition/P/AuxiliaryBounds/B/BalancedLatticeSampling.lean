/- Reading edition
Defines lattice points from coefficient boxes in a Galois twisted basis, avoids their
residues with a fresh set of size k, and bounds residue collisions and averages over the
two sampling branches.
-/

module
public import P.AuxiliaryBounds.S.ShiftedHeightResidueRescaling
public import P.AuxiliaryBounds.N.NumberFieldScaleAndDefectEstimates
public import P.AuxiliaryBounds.P.PrimePowerReductionOfIntegers
public import P.ZeroEstimates.I.IntegralBasisCoordinateAndHouseBounds
public import P.ZeroEstimates.B.BoundedFunctionShiftSumBounds

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroEstimates.Field.Quantitative2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates.Field

namespace Setup2
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : Setup2 L)

def positiveBoxLift (β : L ≃ₐ[ℚ] L) {H' : ℕ} (j : w.D → Fin H') : 𝓞 L := ∑ c, (((j c : ℕ) + 1 : ℕ) : ℤ) • w.galoisConjugateBasis β c

def decodeTaggedCoefficients (β : L ≃ₐ[ℚ] L) {H' : ℕ} (θ : Bool × (w.D → Fin H')) : Bool × 𝓞 L := (θ.1, w.positiveBoxLift β θ.2)

def taggedSample (β : L ≃ₐ[ℚ] L) {H' : ℕ} (j : w.D → Fin H') : Bool × 𝓞 L := (false, w.positiveBoxLift β j)

end Setup2

namespace Setup2.BranchCertificate
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : Setup2 L} {ω : PrimeWeights2} {Y : ℕ} {ζ : ℝ}
  (T : w.BranchCertificate ω Y ζ)

def shiftedBranchLabel (β : L ≃ₐ[ℚ] L) (P : Nat.Primes) {H' : ℕ} (j : w.D → Fin H') : Bool × 𝓞 L := (true, w.positiveBoxLift β j + T.u P)

def certificateResidues (β : L ≃ₐ[ℚ] L) (P : Nat.Primes) (n H' : ℕ) : Finset (ZMod P) :=
  Finset.univ.image fun θ : Bool × (w.D → Fin H') => ((T.normalizedBranchResidue P n (w.decodeTaggedCoefficients β θ) : ℤ) : ZMod P)

theorem exists_disjoint_residue_set (β : L ≃ₐ[ℚ] L) (P : Nat.Primes) (n H' k : ℕ)
    (h : (T.certificateResidues β P n H').card + k ≤ (P : ℕ)) :
    ∃ N' : Finset (ZMod P), N'.card = k ∧ Disjoint N' (T.certificateResidues β P n H') := by
  haveI : NeZero (P : ℕ) := ⟨P.2.ne_zero⟩
  have hc : k ≤ (Finset.univ \ T.certificateResidues β P n H').card := by
    rw [Finset.card_univ_diff, ZMod.card]
    omega
  obtain ⟨N', hSubset, hCard⟩ := Finset.exists_subset_card_eq hc
  exact ⟨N', hCard, Finset.disjoint_left.2 fun x hx hm => (Finset.mem_sdiff.1 (hSubset hx)).2 hm⟩

open Classical in
def avoidingResidues (β : L ≃ₐ[ℚ] L) (P : Nat.Primes) (n H' k : ℕ) : Finset (ZMod P) :=
  if h : (T.certificateResidues β P n H').card + k ≤ (P : ℕ) then (T.exists_disjoint_residue_set β P n H' k h).choose else ∅

theorem card_certificateResidues_le (β : L ≃ₐ[ℚ] L) (P : Nat.Primes) (n H' : ℕ) :
    (T.certificateResidues β P n H').card ≤ 2 * H' ^ Fintype.card w.D := by
  unfold certificateResidues
  refine Finset.card_image_le.trans ?_
  simp

theorem avoidingResidues_spec (β : L ≃ₐ[ℚ] L) (P : Nat.Primes) (n H' k : ℕ)
    (h : 2 * H' ^ Fintype.card w.D + k ≤ (P : ℕ)) :
    (T.avoidingResidues β P n H' k).card = k ∧
      ∀ θ : Bool × (w.D → Fin H'), ((T.normalizedBranchResidue P n (w.decodeTaggedCoefficients β θ) : ℤ) : ZMod P) ∉ T.avoidingResidues β P n H' k := by
  have h' : (T.certificateResidues β P n H').card + k ≤ (P : ℕ) := by
    have := T.card_certificateResidues_le β P n H'
    omega
  have hoff : T.avoidingResidues β P n H' k = (T.exists_disjoint_residue_set β P n H' k h').choose := by
    unfold avoidingResidues
    rw [dif_pos h']
  obtain ⟨h1, h2⟩ := (T.exists_disjoint_residue_set β P n H' k h').choose_spec
  refine ⟨by rw [hoff]; exact h1, fun θ hθ => ?_⟩
  rw [hoff] at hθ
  have hm : ((T.normalizedBranchResidue P n (w.decodeTaggedCoefficients β θ) : ℤ) : ZMod P) ∈ T.certificateResidues β P n H' := by
    unfold certificateResidues
    exact Finset.mem_image.2 ⟨θ, Finset.mem_univ _, rfl⟩
  exact Finset.disjoint_left.1 h2 hθ hm

theorem branch_average_le_shifted_average (β : L ≃ₐ[ℚ] L) {S : ℝ} {P : Nat.Primes} (hIn : w.Support2 ω) (hP : P ∈ ω.S) (hS : 100 ≤ S)
    (hc : w.supportedSet ^ 10 ≤ S) (hζ : ζ ≤ S⁻¹ ^ 300) (hHPos3 : 1 ≤ w.branchBoxWidth Y S) (f : Bool × 𝓞 L → ℝ) (C : ℝ)
    (hf : ∀ l, |f l| ≤ C) :
    𝔼 θ : Bool × (w.D → Fin (w.branchBoxWidth Y S)), f (w.decodeTaggedCoefficients β θ) ≤
      𝔼 j : w.D → Fin (w.branchBoxWidth Y S), (f (w.taggedSample β j) + f (T.shiftedBranchLabel β P j)) / 2 + C * w.branchBoundaryError Y S := by
  have hd : 1 ≤ Fintype.card w.D := Fintype.card_pos_iff.2 (w.galoisConjugateBasis β).index_nonempty
  have hC : 0 ≤ C := (abs_nonneg _).trans (hf (true, 0))
  have hc0 : 0 ≤ w.supportedSet := by linarith [w.reduction8.hundred]
  have hr0 : 0 ≤ w.rootScale Y := Real.rpow_nonneg (Nat.cast_nonneg _) _
  unfold Setup2.branchBoundaryError
  set H' := w.branchBoxWidth Y S with hHPrimeEq
  have hOneLeHPrime : (1 : ℝ) ≤ H' := by exact_mod_cast hHPos3
  have hHPos : (0 : ℝ) < H' := by linarith
  set t : w.D → ℤ := fun c => (w.galoisConjugateBasis β).repr (T.u P) c with ht
  set g : (w.D → ℤ) → ℝ := fun x => f (true, ∑ c, (x c + 1) • w.galoisConjugateBasis β c) with hg
  have e1 : ∀ j : w.D → Fin H', f (true, w.positiveBoxLift β j) = g (fun c => (j c : ℤ)) := by
    intro j
    simp only [hg, Setup2.positiveBoxLift]
    congr 2
  have e2 : ∀ j : w.D → Fin H', f (T.shiftedBranchLabel β P j) = g (fun c => (j c : ℤ) + t c) := by
    intro j
    simp only [hg, Setup2.BranchCertificate.shiftedBranchLabel, Setup2.positiveBoxLift]
    congr 2
    conv_lhs => rw [← (w.galoisConjugateBasis β).sum_repr (T.u P)]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← add_smul]
    congr 1
    simp only [ht]
    push_cast
    ring
  have hBound := ShiftedSumBounds.abs_sub_vector_shift_le H' g (fun x => hf _) t
  have hT : ∑ c, |(t c : ℝ)| ≤ Fintype.card w.D * (w.supportedSet * (S⁻¹ ^ 300 * w.rootScale Y)) := by
    have hu := T.hHouseBound6 P hP
    have hzr : ζ * w.rootScale Y ≤ S⁻¹ ^ 300 * w.rootScale Y := mul_le_mul_of_nonneg_right hζ hr0
    calc ∑ c, |(t c : ℝ)| ≤ ∑ _c : w.D, w.supportedSet * (S⁻¹ ^ 300 * w.rootScale Y) := by
          apply Finset.sum_le_sum
          intro c _
          exact ((w.reduction8.house β (T.u P)).1 c).trans (mul_le_mul_of_nonneg_left (hu.trans hzr) hc0)
      _ = _ := by simp
  have hL : 𝔼 θ : Bool × (w.D → Fin H'), f (w.decodeTaggedCoefficients β θ) =
      (∑ j : w.D → Fin H', g (fun c => (j c : ℤ)) + ∑ j : w.D → Fin H', f (w.taggedSample β j)) /
        (2 * (H' : ℝ) ^ Fintype.card w.D) := by
    rw [Finset.expect_eq_sum_div_card, Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [Setup2.decodeTaggedCoefficients, Setup2.taggedSample, e1, Finset.card_univ, Fintype.card_prod, Fintype.card_bool,
      Fintype.card_fun, Fintype.card_fin]
    push_cast
    ring
  have hR : 𝔼 j : w.D → Fin H', (f (w.taggedSample β j) + f (T.shiftedBranchLabel β P j)) / 2 =
      (∑ j : w.D → Fin H', f (w.taggedSample β j) + ∑ j : w.D → Fin H', g (fun c => (j c : ℤ) + t c)) /
        (2 * (H' : ℝ) ^ Fintype.card w.D) := by
    rw [Finset.expect_eq_sum_div_card, ← Finset.sum_div, Finset.sum_add_distrib]
    simp only [e2, Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
    push_cast
    ring
  rw [hL, hR]
  set A := ∑ j : w.D → Fin H', f (w.taggedSample β j)
  set B := ∑ j : w.D → Fin H', g (fun c => (j c : ℤ))
  set B' := ∑ j : w.D → Fin H', g (fun c => (j c : ℤ) + t c)
  set M := (H' : ℝ) ^ (Fintype.card w.D - 1)
  set sumAbsT := ∑ c, |(t c : ℝ)|
  have hN : (H' : ℝ) ^ Fintype.card w.D = H' * M := by
    rw [← pow_succ']
    congr 1
    omega
  have hM : 0 < M := by positivity
  have habs : B - B' ≤ 2 * C * sumAbsT * M := (le_abs_self _).trans hBound
  rw [hN]
  have key : (B + A) / (2 * (H' * M)) - (A + B') / (2 * (H' * M)) = (B - B') / (2 * (H' * M)) := by ring
  have hDiffDivLe : (B - B') / (2 * (H' * M)) ≤ C * sumAbsT / H' := by
    rw [div_le_div_iff₀ (by positivity) hHPos]
    have := mul_le_mul_of_nonneg_right habs hHPos.le
    nlinarith
  have hBoundLe : C * sumAbsT / H' ≤ C * ((Fintype.card w.D : ℝ) * w.supportedSet * S⁻¹ ^ 300 * w.rootScale Y / H') := by
    rw [mul_div_assoc]
    apply mul_le_mul_of_nonneg_left _ hC
    apply div_le_div_of_nonneg_right _ hHPos.le
    linarith [hT]
  linarith

private theorem repr_positiveBoxLift (β : L ≃ₐ[ℚ] L) {H' : ℕ} (j : w.D → Fin H') (c : w.D) :
    (w.galoisConjugateBasis β).repr (w.positiveBoxLift β j) c = (((j c : ℕ) + 1 : ℕ) : ℤ) := by
  unfold Setup2.positiveBoxLift
  exact congrFun ((w.galoisConjugateBasis β).repr_sum_self _) c

open Classical in
theorem certificate_residue_freq_le (β : L ≃ₐ[ℚ] L) {P : Nat.Primes} {n H' : ℕ} (hIn : w.Support2 ω) (hP : P ∈ ω.S) (hn : 1 ≤ n)
    (hHPos3 : 1 ≤ H') (hc : 1 ≤ w.supportedSet) (hPowerLtP : (2 * w.supportedSet ^ 3 * H') ^ Fintype.card w.D < P) (c : ZMod P) :
    ((Finset.univ.filter fun θ : Bool × (w.D → Fin H') => ((T.normalizedBranchResidue P n (w.decodeTaggedCoefficients β θ) : ℤ) : ZMod P) = c).card : ℝ) /
      Fintype.card (Bool × (w.D → Fin H')) ≤ 1 / H' := by
  have hPMem : P ∈ w.SubFamily := hIn hP
  have hd : 1 ≤ Fintype.card w.D := Fintype.card_pos_iff.2 (w.galoisConjugateBasis β).index_nonempty
  have hOneLeHPrime : (1 : ℝ) ≤ H' := by exact_mod_cast hHPos3
  have hc3 : 1 ≤ w.supportedSet ^ 3 := one_le_pow₀ hc
  have hcc : w.supportedSet ≤ w.supportedSet ^ 3 := le_self_pow₀ hc (by norm_num)
  have hbase : (1 : ℝ) ≤ 2 * w.supportedSet ^ 3 * H' := by nlinarith
  have hBaseLePow : 2 * w.supportedSet ^ 3 * H' ≤ (2 * w.supportedSet ^ 3 * H') ^ Fintype.card w.D := le_self_pow₀ hbase (by omega)
  have hMLtP : (T.m₀ : ℝ) < (P : ℕ) := by
    have : w.supportedSet ≤ 2 * w.supportedSet ^ 3 * H' := by nlinarith
    linarith [T.hMZeroLe2]
  have key : ∀ (b : Bool) (j j' : w.D → Fin H'),
      ((T.normalizedBranchResidue P n (w.decodeTaggedCoefficients β (b, j)) : ℤ) : ZMod P) = ((T.normalizedBranchResidue P n (w.decodeTaggedCoefficients β (b, j')) : ℤ) : ZMod P) → j = j' := by
    intro b j j' hEq
    have hι : w.ι P hPMem (T.branchSpace (w.decodeTaggedCoefficients β (b, j))) = w.ι P hPMem (T.branchSpace (w.decodeTaggedCoefficients β (b, j'))) := by
      rw [T.iota_branchSpace_eq hIn hP hn, T.iota_branchSpace_eq hIn hP hn]
      congr 1
      have := congrArg (algebraMap (ZMod (P : ℕ)) (algClosureZMod P)) hEq
      simpa only [map_intCast] using this
    have hDiffEq : T.branchSpace (w.decodeTaggedCoefficients β (b, j)) - T.branchSpace (w.decodeTaggedCoefficients β (b, j')) =
        (T.m₀ : 𝓞 L) * (w.positiveBoxLift β j - w.positiveBoxLift β j') := by
      cases b <;> simp only [Setup2.BranchCertificate.branchSpace, Setup2.decodeTaggedCoefficients, if_true, if_false, Bool.false_eq_true] <;> ring
    have hm : w.ι P hPMem ((T.m₀ : 𝓞 L) * (w.positiveBoxLift β j - w.positiveBoxLift β j')) = 0 := by
      rw [← hDiffEq, map_sub, hι, sub_self]
    have hx : w.primePowerReduction P 1 (w.positiveBoxLift β j - w.positiveBoxLift β j') = 0 := by
      rw [map_mul] at hm
      rcases mul_eq_zero.1 hm with h | h
      · exfalso
        rw [w.iota_eq_zero_iff_gatherAt hPMem, w.gatherAt_natCast hPMem] at h
        have hPDvdM := (CharP.cast_eq_zero_iff (ZMod ((P : ℕ) ^ 1)) ((P : ℕ) ^ 1) T.m₀).1 h
        rw [pow_one] at hPDvdM
        have := Nat.le_of_dvd T.hMZeroPos2 hPDvdM
        have : ((P : ℕ) : ℝ) ≤ T.m₀ := by exact_mod_cast this
        linarith
      · exact (w.iota_eq_zero_iff_gatherAt hPMem _).1 h
    by_contra hNonzero
    have hx0 : w.positiveBoxLift β j - w.positiveBoxLift β j' ≠ 0 := by
      intro h0
      apply hNonzero
      funext c
      apply Fin.ext
      have := congrArg (fun v => (w.galoisConjugateBasis β).repr v c) h0
      simp only [map_sub, Finsupp.sub_apply, repr_positiveBoxLift, map_zero, Finsupp.coe_zero, Pi.zero_apply] at this
      omega
    have hdvd := w.prime_dvd_norm_of_gatherAt_eq_zero hPMem hx
    have hNormNeZero : Algebra.norm ℤ (w.positiveBoxLift β j - w.positiveBoxLift β j') ≠ 0 := Algebra.norm_ne_zero_iff.2 hx0
    have hPLeAbsNorm : ((P : ℕ) : ℝ) ≤ Ideal.absNorm (Ideal.span {w.positiveBoxLift β j - w.positiveBoxLift β j'}) := by
      rw [Ideal.absNorm_span_singleton]
      have := Int.natAbs_le_of_dvd_ne_zero hdvd hNormNeZero
      rw [Int.natAbs_natCast] at this
      exact_mod_cast this
    have hReprLeH : ∀ c, |(((w.galoisConjugateBasis β).repr (w.positiveBoxLift β j - w.positiveBoxLift β j') c : ℤ) : ℝ)| ≤ H' := by
      intro c
      rw [map_sub, Finsupp.sub_apply, repr_positiveBoxLift, repr_positiveBoxLift]
      have h1 : ((j c : ℕ) : ℝ) < H' := by exact_mod_cast (j c).isLt
      have h2 : ((j' c : ℕ) : ℝ) < H' := by exact_mod_cast (j' c).isLt
      have h3 : (0 : ℝ) ≤ ((j c : ℕ) : ℝ) := Nat.cast_nonneg _
      have h4 : (0 : ℝ) ≤ ((j' c : ℕ) : ℝ) := Nat.cast_nonneg _
      rw [abs_le]
      push_cast
      constructor <;> linarith
    have hsum : ∑ c, |(((w.galoisConjugateBasis β).repr (w.positiveBoxLift β j - w.positiveBoxLift β j') c : ℤ) : ℝ)| ≤ w.supportedSet * H' := by
      calc ∑ c, |(((w.galoisConjugateBasis β).repr (w.positiveBoxLift β j - w.positiveBoxLift β j') c : ℤ) : ℝ)| ≤ ∑ _c : w.D, (H' : ℝ) :=
            Finset.sum_le_sum fun c _ => hReprLeH c
        _ = (Fintype.card w.D : ℝ) * H' := by simp
        _ ≤ w.supportedSet * H' := mul_le_mul_of_nonneg_right w.reduction8.filtrationScore_le_genericInner (by linarith)
    have hHouseLe : NumberField.house ((w.positiveBoxLift β j - w.positiveBoxLift β j' : 𝓞 L) : L) ≤ 2 * w.supportedSet ^ 3 * H' := by
      have h1 := (w.reduction8.house β (w.positiveBoxLift β j - w.positiveBoxLift β j')).2
      have h2 : w.supportedSet * ∑ c, |(((w.galoisConjugateBasis β).repr (w.positiveBoxLift β j - w.positiveBoxLift β j') c : ℤ) : ℝ)| ≤ w.supportedSet * (w.supportedSet * H') :=
        mul_le_mul_of_nonneg_left hsum (by linarith)
      have h3 : w.supportedSet * (w.supportedSet * H') ≤ 2 * w.supportedSet ^ 3 * H' := by nlinarith
      linarith
    have hPowerBound15 := pow_le_pow_left₀ (NumberField.house_nonneg _) hHouseLe (Fintype.card w.D)
    have hN := absNorm_span_singleton_le_house_pow (w.galoisConjugateBasis β) (w.positiveBoxLift β j - w.positiveBoxLift β j')
    linarith
  have hcard : (Finset.univ.filter fun θ : Bool × (w.D → Fin H') =>
      ((T.normalizedBranchResidue P n (w.decodeTaggedCoefficients β θ) : ℤ) : ZMod P) = c).card ≤ 2 := by
    have hCountLeOne : ∀ b : Bool, ∑ j : w.D → Fin H',
        (if ((T.normalizedBranchResidue P n (w.decodeTaggedCoefficients β (b, j)) : ℤ) : ZMod P) = c then 1 else 0) ≤ 1 := by
      intro b
      rw [← Finset.card_filter, Finset.card_le_one]
      intro j hj j' hj'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj hj'
      exact key b j j' (hj.trans hj'.symm)
    rw [Finset.card_filter, Fintype.sum_prod_type, Fintype.sum_bool]
    have := hCountLeOne true
    have := hCountLeOne false
    omega
  have hPowerBound15 : (H' : ℝ) ≤ (H' : ℝ) ^ Fintype.card w.D := le_self_pow₀ hOneLeHPrime (by omega)
  have h2 : ((Finset.univ.filter fun θ : Bool × (w.D → Fin H') =>
      ((T.normalizedBranchResidue P n (w.decodeTaggedCoefficients β θ) : ℤ) : ZMod P) = c).card : ℝ) ≤ 2 := by exact_mod_cast hcard
  rw [Fintype.card_prod, Fintype.card_bool, Fintype.card_fun, Fintype.card_fin,
    div_le_div_iff₀ (by positivity) (by linarith)]
  push_cast
  nlinarith

end Setup2.BranchCertificate

end ZeroEstimates.Field.Quantitative2
