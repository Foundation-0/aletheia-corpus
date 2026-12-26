/- Reading edition
Builds compatible families closed under nonnegative rational sums and extremal witnesses,
then uses witness order bounds to obtain affine profile realizations.
-/

module

public import P.PrimeCoordinates.E.ExtremalWitnessConstruction
public import P.PrimeCoordinates.E.ExtremalPairOrderAndStarDecomposition
public import P.PrimeCoordinates.D.DenseScaleApproximationExistence
public import P.PrimeCoordinates.A.AffineWeightedSystemTransport
import P.PrimeCoordinates.C.CompatibleFamilyLimitConstruction

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone CompleteCATZeroSpace

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable [IsAlgClosed K]
open EquivariantFiltrationPair
theorem exists_saturated_compatible_family (O : AdmissibleData K (finitaryGL p)) (X : EquivariantFiltrationPair O.a) :
    ∃ (O' : AdmissibleData K (finitaryGL p)) (d : EquivariantDimensionMap O.a O'.a) (X' : EquivariantFiltrationPair O'.a) (𝒟 : Set (EquivariantFiltrationPair O'.a)),
      d.AffineCompatible X X' ∧ X' ∈ 𝒟 ∧ (∀ Y ∈ 𝒟, ∀ Z ∈ 𝒟, Compatible3 Y Z) ∧
      (∀ Y ∈ 𝒟, ∀ Z ∈ 𝒟, ∀ s t : ℚ≥0, ∃ W ∈ 𝒟,
        IsCompatibleSum ((s : ℝ≥0) • Y) ((t : ℝ≥0) • Z) W) ∧
      ∀ Y ∈ 𝒟, ∃ P ∈ 𝒟, IsExtremalWitness Y P := by
  obtain ⟨τ, hτ⟩ := Recurrence.exists_enumeration_infinitely_often
  obtain ⟨Ω, d, Y, hX, hY, hExtensionCondition⟩ := Recurrence.exists_compatible_sequence_realizing O X τ
  have hArbitrarilyLargeIndices : ∀ t m, ∃ n ≥ m, Recurrence.ExtensionRequirement Y n t := fun t m => by
    obtain ⟨n, hnm, rfl⟩ := hτ t m
    exact ⟨n, hnm, hExtensionCondition n⟩
  refine ⟨Ω, d, Y 0, Set.range Y, hX, Set.mem_range_self 0, ?_, ?_, ?_⟩
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩; exact hY i j
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ s t
    obtain ⟨n, hn, h⟩ := hArbitrarilyLargeIndices (.comb i j s t) (i + j)
    exact ⟨Y (n + 1), Set.mem_range_self _, h (by omega) (by omega)⟩
  · rintro _ ⟨i, rfl⟩
    obtain ⟨n, hn, h⟩ := hArbitrarilyLargeIndices (.adj i) i
    exact ⟨Y (n + 1), Set.mem_range_self _, h hn⟩
private theorem dense_range_nnrat_cast : Dense (Set.range (NNRat.cast : ℚ≥0 → ℝ≥0)) := by
  refine dense_of_exists_between fun a b hab => ?_
  obtain ⟨q, haq, hqb⟩ := exists_rat_btwn (NNReal.coe_lt_coe.2 hab)
  have hq : (0 : ℚ) ≤ q := by exact_mod_cast a.2.trans haq.le
  refine ⟨_, ⟨⟨q, hq⟩, rfl⟩, ?_, ?_⟩ <;> rw [← NNReal.coe_lt_coe] <;>
    simpa using by assumption
section Mono
variable {M : FiniteRankModel.{0} K} {a : GroupAction2 (finitaryGL p) M} (hM : M.mass2 = 1) {X Y P P' : EquivariantFiltrationPair a}
include hM
private theorem extremal_witness_congr_left (h : IsExtremalWitness X P) (e : Eqv X Y) : IsExtremalWitness Y P :=
  ⟨h.compat.congr e ⟨rfl, rfl⟩, h.hPreservesExtremal2, by rw [← e.S hM, h.eq, scaledInftyDist, scaledInftyDist, e.coordinateSetoid]⟩
private theorem smul_witness_le_of_scale_eq {l l' c c' : ℝ≥0} (h : IsExtremalWitness (l • X) P) (h' : IsExtremalWitness (l' • X) P')
    (hc : Compatible3 P P') (e : c * (p * l) = c' * l') : Le (c • P) (c' • P') := by
  have up := (h.le hM).2.smul c
  have down := (h'.le hM).1.smul c'
  rw [EquivariantFiltrationPair.smul_smul2, EquivariantFiltrationPair.smul_smul2, mul_assoc c, e, ← EquivariantFiltrationPair.smul_smul2] at up
  exact up.trans down (hc.smul c c')
private theorem witness_order_bounds_of_scale_gap {l l' : ℝ≥0} (h : IsExtremalWitness (l • X) P) (h' : IsExtremalWitness (l' • X) P')
    (hc : Compatible3 P P')
    (sat : ∀ s t : ℚ≥0, ∃ Y Q : EquivariantFiltrationPair a, IsCompatibleSum ((s : ℝ≥0) • P) ((t : ℝ≥0) • P') Y ∧
      IsExtremalWitness Y Q ∧ Compatible3 P Q ∧ Compatible3 P' Q)
    (h0 : 0 < l) (h₁ : l < l') (h₂ : l' < p * l) : Le P P' ∧ Le P' ((p : ℝ≥0) • P) := by
  have hp : (p : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have hl' : l' ≠ 0 := (h0.trans h₁).ne'
  have hPLNeZero : p * l ≠ 0 := mul_ne_zero hp h0.ne'
  have lift : ∀ {Q : EquivariantFiltrationPair a}, Compatible3 P Q → Compatible3 ((p : ℝ≥0) • P) Q := fun hQ => by
    simpa only [EquivariantFiltrationPair.one_smul3] using hQ.smul p 1
  refine ⟨le_of_smul_le_of_saturated_extremals hM h'.hPreservesExtremal2 h.hPreservesExtremal2 hc sat (θ := l' / (p * l)) ?_ ?_, ?_⟩
  · rwa [← mul_div_assoc, mul_div_mul_left _ _ hp, one_lt_div h0]
  · simpa only [EquivariantFiltrationPair.one_smul3] using smul_witness_le_of_scale_eq hM h h' hc (c := l' / (p * l)) (c' := 1)
      (by rw [one_mul, div_mul_cancel₀ _ hPLNeZero])
  refine le_of_smul_le_of_saturated_extremals hM ((extremal_smul_p_iff hM).2 h.hPreservesExtremal2) h'.hPreservesExtremal2 (lift hc).symm (θ := l / l') ?_ ?_ ?_
  · intro s t
    obtain ⟨Y, Q, hY, hQ, hPQ, hP'Q⟩ := sat (t * p) s
    refine ⟨Y, Q, ?_, hQ, hP'Q, lift hPQ⟩
    rw [EquivariantFiltrationPair.smul_smul2]
    simpa using hY.symm
  · rwa [← mul_div_assoc, one_lt_div (h0.trans h₁)]
  · exact smul_witness_le_of_scale_eq hM h' h hc.symm (by field_simp)
end Mono
theorem nonempty_of_saturated_family {M : FiniteRankModel.{0} K} {a : GroupAction2 (finitaryGL p) M} (hM : M.mass2 = 1) {X : EquivariantFiltrationPair a}
    {𝒟 : Set (EquivariantFiltrationPair a)}
    (hX : X ∈ 𝒟) (hc : ∀ Y ∈ 𝒟, ∀ Z ∈ 𝒟, Compatible3 Y Z)
    (hs : ∀ Y ∈ 𝒟, ∀ Z ∈ 𝒟, ∀ s t : ℚ≥0, ∃ W ∈ 𝒟,
      IsCompatibleSum ((s : ℝ≥0) • Y) ((t : ℝ≥0) • Z) W)
    (hP : ∀ Y ∈ 𝒟, ∃ P ∈ 𝒟, IsExtremalWitness Y P) : Nonempty (DenseScaleApproximation X) := by
  have pick : ∀ l : ℝ≥0, ∃ P ∈ 𝒟, ∀ q : ℚ≥0, (q : ℝ≥0) = l → IsExtremalWitness (l • X) P := by
    intro l
    by_cases hl : ∃ q : ℚ≥0, (q : ℝ≥0) = l
    · obtain ⟨q, rfl⟩ := hl
      obtain ⟨W, hW, hsum⟩ := hs X hX X hX q 0
      obtain ⟨P, hPD, hPCondition⟩ := hP W hW
      have e := is_sum_smul_add X q 0; rw [add_zero] at e
      refine ⟨P, hPD, fun _ _ => extremal_witness_congr_left hM hPCondition ?_⟩
      simp only [NNRat.cast_zero] at hsum
      exact ⟨hsum.2.1.trans e.2.1.symm, hsum.2.2.trans e.2.2.symm⟩
    · exact ⟨X, hX, fun q hq => (hl ⟨q, hq⟩).elim⟩
  choose P hPD hExtremalOfCast using pick
  have hRationalSmulProperty : ∀ l ∈ Set.range (NNRat.cast : ℚ≥0 → ℝ≥0), IsExtremalWitness (l • X) (P l) := by
    rintro _ ⟨q, rfl⟩; exact hExtremalOfCast _ q rfl
  refine ⟨⟨_, dense_range_nnrat_cast, P, hRationalSmulProperty, fun l _ => hc X hX _ (hPD l),
    fun l _ l' _ => hc _ (hPD l) _ (hPD l'),
    fun l hl l' hl' => witness_order_bounds_of_scale_gap hM (hRationalSmulProperty l hl) (hRationalSmulProperty l' hl') (hc _ (hPD l) _ (hPD l'))
      fun s t => ?_⟩⟩
  obtain ⟨W, hW, hsum⟩ := hs _ (hPD l) _ (hPD l') s t
  obtain ⟨Q, hQ, hQCondition⟩ := hP W hW
  exact ⟨W, Q, hsum, hQCondition, hc _ (hPD l) _ hQ, hc _ (hPD l') _ hQ⟩
theorem exists_affine_profile_realization (O : AdmissibleData K (finitaryGL p)) (X : EquivariantFiltrationPair O.a) :
    ∃ (O' : AdmissibleData K (finitaryGL p)) (d : EquivariantDimensionMap O.a O'.a) (X' : EquivariantFiltrationPair O'.a),
      d.AffineCompatible X X' ∧ Nonempty (ProfileRealization X') := by
  obtain ⟨O', d, X', 𝒟, hd, hX, hc, hs, hP⟩ := exists_saturated_compatible_family O X
  exact ⟨O', d, X', hd, (nonempty_of_saturated_family O'.one hX hc hs hP).elim fun P => P.coordinateTransport O'.one⟩
end AuxiliaryTheory.PrimeCoordinates
