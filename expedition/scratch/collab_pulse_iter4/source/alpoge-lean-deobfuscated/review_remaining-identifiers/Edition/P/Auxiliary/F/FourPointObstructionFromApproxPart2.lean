/- Reading edition
Uses a labeled-tensor valuation lower bound to rule out flat cubic-growth realizations
when the hard fine-approximation property fails, deducing both the diagonal and
permutation approximation hypotheses.
-/

module

public import P.Auxiliary.S.ShortOffDiagonalTensorDecompositions
public import P.Auxiliary.W.WeightedEdgeTensorEntropyBoundsPart2
public import P.Auxiliary.P.PermutationApproximationFromFourPoints
public import P.Auxiliary.F.FourPointViolationFlatnessPart2
import P.Auxiliary.B.BoundedMultiplicityDistanceRestrictionPart2

@[expose] public section

open Finset Filter Topology

namespace AuxiliaryTheory

namespace ProductExpansion
open SignedSumProduct TensorWordExpansion

private theorem log_card_mul_le_val {P : Type} (F : TensorValuation P) {κ : ℕ} {Q : Type} [Fintype Q] [DecidableEq Q]
    [Nonempty Q] (y : Compatibility κ → P) {l : ℝ} (hy : ∀ i j, F.d (y (i, true, j)) (y (i, false, j)) = l) :
    2 * κ * (l * Real.log (Fintype.card Q)) ≤ F.val (mkLabeled (line_estimates κ Q) y) := by
  have h := F.upper_companion (IntRestricts.sub'
    (S := edgeDiagonal (fun (e : Fin 2 × Fin κ) (b : Bool) => ((e.1, !b, e.2) : Compatibility κ)) fun _ => Q)
    (T := line_estimates κ Q) (fun v z => z (v.1, v.2.2))
    fun x => by simp [edgeDiagonal, line_estimates, Prod.forall]).upper_companion y
  rw [F.edgeDiagonal] at h
  simpa [hy, Fintype.card_prod, mul_assoc] using h

theorem not_realizableByFlat (h : ¬ hardFineApprox) : ¬ RealizableByFlat cubicGrowth := by
  rintro ⟨F, hF⟩
  obtain ⟨κ, hκ⟩ : ∃ κ : ℕ, κ = 100 := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β : ℕ, β = 12000 := ⟨_, rfl⟩
  obtain ⟨Λ, _, _, pos, hm, hinj, hlen, hdiam, hLambdaAux⟩ := exists_weighted_grid_edge_placement κ
  have hBoolImagesNe : hm (0, true, ⟨0, by omega⟩) ≠ hm (0, false, ⟨0, by omega⟩) := fun he => by
    simpa [he, hκ] using hlen 0 ⟨0, by omega⟩
  haveI : Nontrivial Λ := ⟨⟨_, _, hBoolImagesNe⟩⟩
  set G := F.toTensorValuation.comap2 pos
  have hd : ∀ p q, G.d p q = dist (pos p) (pos q) := fun p q => by simp [G, F.distEq]
  set c := 4 * (κ : ℝ) + 8 + G.g (id : Λ → Λ) * Real.log #(univ : Finset Λ).offDiag
  obtain ⟨u, ⟨L, J, hJNonneg, hJBound, hS, hL⟩, hu, hcu⟩ :=
    ((eventually_split_of_not_hardFineApprox h (δ := 1 / 100) (by norm_num) 1100).and
      ((eventually_ge_atTop 300).and (eventually_ge_atTop ⌈10 * c⌉₊))).exists
  obtain ⟨H, hHSpec, hH⟩ := fixedMultiplicityTensor_expansion hJNonneg L hS
  have hT := GridRestriction.grid_asymp_restricts_cubic (β := β) hinj (by omega) hLambdaAux hu hJNonneg hJBound hHSpec hH hL (by
    rw [hκ, hβ]; have := Real.log_two_lt_d9; push_cast; nlinarith)
  have hE : (univ : Finset Λ).offDiag.Nonempty := ⟨(_, _), by simpa using hBoolImagesNe⟩
  have key := TensorValuation.AsympMonotone.le' (hF.comap2 pos) (integral_weighted_edge_tensor.scale2 β) (tensorPow_ne_zero (weighted_edge_tensor_ne_zero hE) β)
    hT id
  rw [TensorValuation.push', TensorValuation.pow] at key
  have lo := log_card_mul_le_val G (Q := Fin (2 ^ u)) hm (l := κ) fun i j => by rw [hd, hlen]
  have hi := G.weighted_edge_tensor_val_le (E := (univ : Finset Λ).offDiag) (len := fun e => dist (pos e.1) (pos e.2))
    (ρ := u) u.cast_nonneg (L := 4 * κ + 8) (by positivity) fun e he =>
      ⟨dist_pos.2 (hinj.ne (mem_offDiag.1 he).2.2), hdiam _ _, (hd _ _).le⟩
  have hc : 10 * c ≤ u := (Nat.le_ceil _).trans (by exact_mod_cast hcu)
  have hu' : (300 : ℝ) ≤ u := by exact_mod_cast hu
  simp only [Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow,
    Function.id_comp] at lo key
  have := Real.log_two_gt_d9
  have hKappaCastEqHundred : (κ : ℝ) = 100 := by exact_mod_cast hκ
  rw [hKappaCastEqHundred] at lo hi
  rw [show (β : ℝ) = 12000 by exact_mod_cast hβ] at key
  nlinarith

theorem not_fourPointViolation (h : ¬ hardFineApprox) : ¬ FourPointViolation cubicGrowth := fun hn => not_realizableByFlat h hn.realizableByFlat

theorem obstruction_of_not_hardFineApprox (h : ¬ hardFineApprox) : DiagonalApproximationHypothesis := main_of_not_violation_cubic (not_fourPointViolation h)

theorem cubeCover_of_not_hardFineApprox (h : ¬ hardFineApprox) : PermutationApproximationHypothesis := of_not_fourPointViolation (not_fourPointViolation h)

end ProductExpansion

end AuxiliaryTheory
