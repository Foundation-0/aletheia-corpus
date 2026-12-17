/- Reading edition
Extends the single-digit comparison recursively using order preservation, compatibility
with scaling and commutation of projection with digit prepending.
-/

import P.Arithmetic.P.PreliminaryComparisonPrinciplesPart2

open scoped NNReal
noncomputable section
namespace ArithmeticCore.E.PreliminaryApproximation
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates

namespace IteratedPreEstimate
variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} {Γ : Type} [Fintype Γ]

theorem symmetric_congr_nondegenerate {x y : (SampleDomain → Γ) → W.M.F} (h : ∀ E, Uniform2 E → x E = y E) (hy : EquivariantPolarFamily y) : EquivariantPolarFamily x where
  eqv g E hE := by rw [h E hE, h _ (hE.rename2 g), hy.eqv g E hE]
  outputNode E hE := h E hE ▸ hy.outputNode E hE

theorem le_congr_nondegenerate [AddCommGroup Γ] {x y z : (SampleDomain → Γ) → W.M.F} (h : ∀ E, Uniform2 E → x E = y E) (hy : Le y z) : Le x z :=
  fun E E' hE => by rw [h _ (show Uniform2 fun ω => E ω + E' ω from (hE.pair_add_function_of_snd id).toPaired), h E hE.toPaired, hy E E' hE]

theorem symmetric_smul {x : (SampleDomain → Γ) → W.M.F} (hx : EquivariantPolarFamily x) (c : ℝ≥0) : EquivariantPolarFamily fun E => c • x E where
  eqv g E hE := by rw [smul_comm, hx.eqv g E hE]
  outputNode E hE := (hx.outputNode E hE).smul c

theorem pre_one_eq_prependDigit {j : ℕ} (x : LevelFunction W j) : pre 1 x = prependDigit x :=
  funext fun L => by simp only [pre, prependDigit, one_smul]

theorem pre_smul_eq_smul_prependDigit {j : ℕ} (c : ℝ≥0) (x : LevelFunction W j) : pre c (fun E => c • x E) = fun E => c • prependDigit x E :=
  funext fun L => by simp only [pre, prependDigit, MetricCone.smul_box]

theorem iterated_prepend_succ_succ {D : WeightedSupportSystem W} {η l : ℝ} (L : OrderedLevels D η l) (i j : ℕ) :
    prependedLevelFunction L (i + 1) (j + 1) = prependDigit (prependedLevelFunction L i j) := by
  simp only [prependedLevelFunction]

theorem iterated_prepend_symmetric_le [NeZero p] [W.IsDense] (hPreBounds : PreTransformBounds) {D : WeightedSupportSystem W} {η l : ℝ} (growthLabelVertex : PrimeCoordinates.WindowParameterBounds p η l)
    (L : OrderedLevels D η l) : ∀ i j, EquivariantPolarFamily (prependedLevelFunction L i j) ∧ Le (prependedLevelFunction L i j) (partitionValue W)
  | 0, j => ⟨(L.good j).symmetric2, (L.good j).le_partition growthLabelVertex⟩
  | i + 1, 0 => ⟨(L.good 0).symmetric2, (L.good 0).le_partition growthLabelVertex⟩
  | i + 1, j + 1 => by
    obtain ⟨hn, hle⟩ := iterated_prepend_symmetric_le hPreBounds growthLabelVertex L i j
    have h := hPreBounds (c := 1) hn (by simpa only [one_smul] using hle)
    simp only [pre_one_eq_prependDigit, one_smul] at h
    rw [iterated_prepend_succ_succ]
    exact ⟨h.1, h.2.1⟩

end IteratedPreEstimate

open IteratedPreEstimate in
theorem iterate_pre (hLevelComparison : PrependDigitLevelComparison) (hPreBounds : PreTransformBounds)
    (hComparisonLift : PrependDigitComparisonLift) (hProjectionCommutes : ProjectionPreCommutation) : IteratedPreEstimate := by
  intro p _ _ W _ n i j l ρ t J η D L hN growthLabelVertex hρ hij hjn
  induction i generalizing j with
  | zero => exact ⟨L.q j, hLevelComparison L hN growthLabelVertex hjn hρ⟩
  | succ i ih =>
    obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    obtain ⟨q, hq, hm, hle⟩ := ih (j := j) (by omega) (by omega)
    refine ⟨pre (upperScaleNN η l) q, hComparisonLift hN.seven_le_p hN.sum hq, ?_⟩
    have eq := hProjectionCommutes (hN.le.2.1.trans (le_mul_of_one_le_left (by positivity) hρ)) hq.symmetric2.2.2
    have hu := iterated_prepend_symmetric_le hPreBounds growthLabelVertex L i (j + 1)
    have h := hPreBounds hm (projected_shift_le_scaled_partition (hq.symmetric2.2.2.eqv.smul ρ) l)
    refine ⟨symmetric_congr_nondegenerate eq h.1, le_congr_nondegenerate eq ?_⟩
    have := h.2.2 _ (symmetric_smul hu.1 l) hle
    rwa [pre_smul_eq_smul_prependDigit] at this

end ArithmeticCore.E.PreliminaryApproximation
