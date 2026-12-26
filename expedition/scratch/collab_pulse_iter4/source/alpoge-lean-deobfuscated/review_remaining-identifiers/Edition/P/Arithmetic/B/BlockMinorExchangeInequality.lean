/- Reading edition
Expands a minor times a coordinate as a sum of replacement minors and uses a maximal
summand to obtain the blockwise exchange inequality.
-/

import P.Arithmetic.P.ParametrizationFrameBoundReductions

noncomputable section
namespace ArithmeticCore.WeightedCopyFamily.parametrizationPoles
open Finset V V.CenteredGaussianCombinations

namespace BlockMinorExchangeBound

theorem minor_mul_coord_eq_sum_updates (S : System) {F : Type} [Field F] {x : S.σ ⊕ S.ν → F} {v : S.σ → S.σ ⊕ S.ν → F}
    (h : S.satisfiesStageHypotheses x v) (I : S.σ → S.σ ⊕ S.ν) (s : S.σ) {b : S.σ ⊕ S.ν} (hb : S.β b = S.β (.inl s)) :
    MaximalMinorSelection.minorDet S v I * x b = ∑ t, (if S.β (I t) = S.β (.inl s) then x (I t) else 0) *
      MaximalMinorSelection.minorDet S v (Function.update I t b) := by
  classical
  set A : Matrix S.σ S.σ F := Matrix.of fun r t => v r (I t) with hA
  have hc : ∀ t, Matrix.cramer A (fun r => v r b) t = MaximalMinorSelection.minorDet S v (Function.update I t b) := by
    intro t
    rw [Matrix.cramer_apply, MaximalMinorSelection.minorDet]
    congr 1
    ext r t'
    by_cases ht : t' = t
    · subst ht
      simp
    · simp [hA, ht]
  have e := congrArg (fun y : S.σ → F =>
    ∑ r ∈ univ.filter (fun r => S.β (.inl r) = S.β (.inl s)), x (.inl r) * y r)
    (Matrix.mulVec_cramer A (fun r => v r b))
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, hc] at e
  have lhs : ∑ r ∈ univ.filter (fun r => S.β (.inl r) = S.β (.inl s)),
      x (.inl r) * ∑ t, A r t * MaximalMinorSelection.minorDet S v (Function.update I t b) =
      ∑ t, (if S.β (I t) = S.β (.inl s) then x (I t) else 0) *
        MaximalMinorSelection.minorDet S v (Function.update I t b) := by
    simp only [Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [← Finset.sum_mul, ← MaximalMinorSelection.block_weighted_tangent_sum S h]
    rfl
  have rhs : ∑ r ∈ univ.filter (fun r => S.β (.inl r) = S.β (.inl s)), x (.inl r) * (A.det * v r b) =
      MaximalMinorSelection.minorDet S v I * x b := by
    simp only [mul_left_comm _ A.det, ← Finset.mul_sum, MaximalMinorSelection.block_weighted_tangent_sum S h, hb, ite_true]
    rfl
  rw [← lhs, ← rhs]
  exact e.symm

end BlockMinorExchangeBound

theorem block_minor_exchange_bound : BlockMinorExchangeBound := by
  classical
  intro S F _ x v h abv κ hκ I hI s b hb
  obtain ⟨t0, ht0Mem, ht0Max⟩ := Finset.exists_max_image (univ.filter fun t => S.β (.inl t) = S.β (.inl s))
    (fun t => abv (x (I t)) * abv (MaximalMinorSelection.minorDet S v (Function.update I t b))) ⟨s, by simp⟩
  refine ⟨t0, (Finset.mem_filter.mp ht0Mem).2, ?_⟩
  have hsum := hκ (fun t => (if S.β (I t) = S.β (.inl s) then x (I t) else 0) *
      MaximalMinorSelection.minorDet S v (Function.update I t b))
    (abv (x (I t0)) * abv (MaximalMinorSelection.minorDet S v (Function.update I t0 b)))
    (by positivity) (fun t => by
      split_ifs with hInLambda
      · rw [map_mul]
        exact ht0Max t (by simp [← hI t, hInLambda])
      · simp only [zero_mul, map_zero]
        positivity)
  rw [← BlockMinorExchangeBound.minor_mul_coord_eq_sum_updates S h I s hb, map_mul] at hsum
  rw [mul_comm (abv (x b)), mul_assoc]
  exact hsum

end ArithmeticCore.WeightedCopyFamily.parametrizationPoles
