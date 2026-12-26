/- Reading edition
Uses the exceptional prime estimate for logarithmically weighted sums and a supplied
comparison hypothesis to derive a transfer statement for weighted coordinates.
-/

import P.Arithmetic.D.DegreeTransferReductionStatementsPart2

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.E.DegreeCompatible.isWindowWeight.LogWeightedPrimeTransfer
open AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels AuxiliaryTheory.GrowthScaleModels.ScaleAssembly MetricCone ArithmeticCore.E ArithmeticCore.E.DegreeCompatible

theorem transfer_of_log_weighted_estimate : LogWeightedPrimeTransferReduction := by
  intro _ hW _ _ _ hK
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hWAux, -⟩ := hW
  intro A d n S σ _ _ Z z π p a r hRBound hr hcard hπ
  have hx : ∀ x : σ × Fin n, ∃ y, A.isFiniteBasic y ∧ LocalModels.IsIntegerStep y (⌈(a x : ℝ) * S.floorLe⌉₊ + 1) ∧
      d.D y ≤ a x * ((1 + S.hL) * ((x.2 : ℕ) + 1) * S.κ * z x.1 + S.bounds_spec) ∧
      ∀ P ∈ S.W, ∀ E, ModApprox ((P : ℕ) ^ n) Z E p →
        dist (A.reduceFiltration P y) (S.ζ P E (Pi.single x (a x))) ≤
            a x * (S.eL + S.entropyErrorBound (S.scale25 + π + p)) + 2 :=
    fun x => hK S Z z π p x.1 x.2 (a x) (hRBound x.1).1 (hRBound x.1).2 hπ
  choose y compatibility_of_successive_data ly hTermLe8 ry using hx
  have hs : (Finset.univ : Finset (σ × Fin n)).card * r ≤ S.depth5 := by
    rw [Finset.card_univ]; exact hcard
  obtain ⟨Y, err, hErrSpec, hY⟩ := exists_sum_certificate d y S.hA (r := r) S.one_le compatibility_of_successive_data
      (fun x => (ly x).of_le2 (hr x))
    Finset.univ hs
  rw [Finset.card_univ] at hErrSpec
  have hD : ∑ x ∈ (Finset.univ : Finset (σ × Fin n)), d.D (y x) +
      (Finset.univ : Finset (σ × Fin n)).card * (2 * S.c₀ * (S.depth5 : ℝ) ^ 2) ≤ weightedDegreeBudget S z a := by
    rw [Finset.card_univ, weightedDegreeBudget]
    have := Finset.sum_le_sum (s := (Finset.univ : Finset (σ × Fin n))) fun x _ => hTermLe8 x
    linarith
  have hFinite := d.D_nonneg hY.fin
  have hM := hWAux S err (weightedDegreeBudget S z a) S.η hY.err_nonneg S.inv_sq_pos fun s => by
    linarith [hY.height s]
  refine ⟨Y, hY.fin, hErrSpec, ?_, ?_⟩
  · have h0 := hY.height ∅
    simp only [Finset.sum_empty, add_zero] at h0
    linarith
  obtain ⟨B, hB, hBControl2⟩ := hM
  refine ⟨B, hB, fun P hP hBControl E hE => ?_⟩
  have hBound := hBControl2 P hP hBControl
  have hz := S.scheme_tensor_admissible P hP
  have hZetaZero : S.ζ P E 0 = 0 := by
    have h := hz.smul E 0 0 hE.1
    rwa [zero_smul, zero_smul'] at h
  have red := hY.red P (fun w => S.ζ P E w) (fun x => Pi.single x (a x)) hZetaZero
    (fun u v => hz.add E u v hE.1)
  rw [Finset.univ_sum_single a] at red
  have hSumOverPairs : ∑ x ∈ (Finset.univ : Finset (σ × Fin n)),
      dist (A.reduceFiltration P (y x)) (S.ζ P E (Pi.single x (a x))) ≤
      (∑ x, (a x : ℝ)) * (S.eL + S.entropyErrorBound (S.scale25 + π + p)) + Fintype.card (σ × Fin n) * 2 := by
    refine (Finset.sum_le_sum fun x _ => ry x P hP E hE).trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib, Finset.sum_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hsq : √(8 * (S.depth5 : ℝ) * err P) ≤ S.translateWitt :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hBound (by positivity))
  have hcs := mul_le_mul_of_nonneg_left hsq
      (Nat.cast_nonneg (α := ℝ) (Finset.univ : Finset (σ × Fin n)).card)
  rw [Finset.card_univ] at hcs
  have hDistLeSum : dist (A.reduceFiltration P Y) (S.ζ P E a) ≤
      ∑ x ∈ (Finset.univ : Finset (σ × Fin n)),
          dist (A.reduceFiltration P (y x)) (S.ζ P E (Pi.single x (a x))) +
        (Finset.univ : Finset (σ × Fin n)).card * √(8 * (S.depth5 : ℝ) * err P) := red
  rw [Finset.card_univ] at hDistLeSum
  calc dist (A.reduceFiltration P Y) (S.ζ P E a) ≤ _ := hDistLeSum
    _ ≤ _ := add_le_add hSumOverPairs hcs
    _ = _ := by ring

end ArithmeticCore.E.DegreeCompatible.isWindowWeight.LogWeightedPrimeTransfer
