/- Reading edition
Finds a nonnegative divisor on a subfield dominating a given divisor through ramification,
and bounds the dimension of subfield sections inside the larger Riemann–Roch space by the
descended space.
-/

import P.Arithmetic.P.PairArgumentStepStatements
import P.Arithmetic.P.PlaceOrderAndDivisorDegreeBasics

namespace ArithmeticCore.ValuedFunctionFields.Pair.DivisorDescent

open Module

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F]
  (L : IntermediateField k F) [IsCurveFunctionField k L] [FiniteDimensional L F]

theorem exists_base_divisor_of_effective (hL : FunctionFieldInputs) (D : Divisor2 k F) (hD : ∀ Q, 0 ≤ D Q) :
    ∃ E₀ : Divisor2 k L, 0 ≤ E₀.indexWeight ∧
      (∀ P : Place5 k L, ∃ Q : Place5 k F, Q.le_ack_five_factorial_add L = P ∧ 0 < Q.ramificationIndex L ∧
        D Q < (Q.ramificationIndex L : ℤ) * (E₀ P + 1)) ∧
      (finrank L F : ℤ) * E₀.indexWeight ≤ D.indexWeight := by
  classical
  choose S hMemIff31 hSumEq53 using fun P : Place5 k L => hL.regularExt k L F P
  have hpos : 0 < finrank L F := Module.finrank_pos
  have hExistsPosRam : ∀ P : Place5 k L, ∃ Q ∈ S P, 0 < Q.ramificationIndex L ∧
      ∀ Q' ∈ S P, 0 < Q'.ramificationIndex L → D Q / (Q.ramificationIndex L : ℤ) ≤ D Q' / (Q'.ramificationIndex L : ℤ) := by
    intro P
    have hFilterNonempty : ((S P).filter fun Q => 0 < Q.ramificationIndex L).Nonempty := by
      obtain ⟨Q, hQ, hTermNeZero⟩ := Finset.exists_ne_zero_of_sum_ne_zero (s := S P)
        (f := fun Q => Q.ramificationIndex L) (by rw [hSumEq53 P]; omega)
      exact ⟨Q, Finset.mem_filter.mpr ⟨hQ, Nat.pos_of_ne_zero hTermNeZero⟩⟩
    obtain ⟨Q, hQ, hQMin⟩ := Finset.exists_min_image _ (fun Q => D Q / (Q.ramificationIndex L : ℤ)) hFilterNonempty
    rw [Finset.mem_filter] at hQ
    exact ⟨Q, hQ.1, hQ.2, fun Q' hQ' h' => hQMin Q' (Finset.mem_filter.mpr ⟨hQ', h'⟩)⟩
  choose lift25 hPlaceProp hRamPos hMinLe4 using hExistsPosRam
  set φ : Place5 k L → ℤ := fun P => D (lift25 P) / ((lift25 P).ramificationIndex L : ℤ) with hφ
  have hPhiNonneg : ∀ P, 0 ≤ φ P := fun P => Int.ediv_nonneg (hD _) (Int.natCast_nonneg _)
  have hWeightedLe : ∀ Q : Place5 k F, (Q.ramificationIndex L : ℤ) * φ (Q.le_ack_five_factorial_add L) ≤ D Q := by
    intro Q
    have hMemS14 : Q ∈ S (Q.le_ack_five_factorial_add L) := (hMemIff31 _ Q).mp rfl
    rcases Nat.eq_zero_or_pos (Q.ramificationIndex L) with h0 | h0
    · simp [h0, hD Q]
    · calc (Q.ramificationIndex L : ℤ) * φ (Q.le_ack_five_factorial_add L) ≤ (Q.ramificationIndex L : ℤ) * (D Q / (Q.ramificationIndex L : ℤ)) :=
            mul_le_mul_of_nonneg_left (hMinLe4 _ Q hMemS14 h0) (Int.natCast_nonneg _)
        _ ≤ D Q := Int.mul_ediv_self_le (by omega)
  set B : Finset (Place5 k L) := D.support.image fun Q => Q.le_ack_five_factorial_add L with hB
  have hsupp : ∀ P, φ P ≠ 0 → P ∈ B := by
    intro P hP
    have hQ : D (lift25 P) ≠ 0 := fun h => hP (by simp [hφ, h])
    exact Finset.mem_image.mpr ⟨lift25 P, Finsupp.mem_support_iff.mpr hQ, (hMemIff31 P (lift25 P)).mpr (hPlaceProp P)⟩
  have hDegreeSum : Divisor2.indexWeight (Finsupp.onFinset B φ hsupp : Divisor2 k L) = ∑ P ∈ B, φ P := by
    unfold Divisor2.indexWeight
    exact Finsupp.onFinset_sum _ fun _ => rfl
  refine ⟨Finsupp.onFinset B φ hsupp, ?_, ?_, ?_⟩
  · rw [hDegreeSum]
    exact Finset.sum_nonneg fun P _ => hPhiNonneg P
  · intro P
    refine ⟨lift25 P, (hMemIff31 P (lift25 P)).mpr (hPlaceProp P), hRamPos P, ?_⟩
    rw [Finsupp.onFinset_apply, mul_comm]
    exact Int.lt_ediv_add_one_mul_self _ (by exact_mod_cast hRamPos P)
  · rw [hDegreeSum, Finset.mul_sum]
    calc ∑ P ∈ B, (finrank L F : ℤ) * φ P
        = ∑ P ∈ B, ∑ Q ∈ S P, (Q.ramificationIndex L : ℤ) * φ P := by
          refine Finset.sum_congr rfl fun P _ => ?_
          rw [← hSumEq53 P, Nat.cast_sum, Finset.sum_mul]
      _ ≤ ∑ P ∈ B, ∑ Q ∈ S P, D Q := by
          refine Finset.sum_le_sum fun P _ => Finset.sum_le_sum fun Q hQ => ?_
          have hb : Q.le_ack_five_factorial_add L = P := (hMemIff31 P Q).mpr hQ
          exact hb ▸ hWeightedLe Q
      _ = ∑ P ∈ B, ∑ Q ∈ D.support with Q.le_ack_five_factorial_add L = P, D Q := by
          refine Finset.sum_congr rfl fun P _ => (Finset.sum_subset ?_ ?_).symm
          · intro Q hQ
            rw [Finset.mem_filter] at hQ
            exact (hMemIff31 P Q).mp hQ.2
          · intro Q hMemS14 hQRel
            by_contra h
            exact hQRel (Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr h, (hMemIff31 P Q).mpr hMemS14⟩)
      _ = ∑ Q ∈ D.support, D Q :=
          Finset.sum_fiberwise_of_maps_to (fun Q hQ => Finset.mem_image_of_mem _ hQ) _
      _ = D.indexWeight := rfl

theorem finrank_le_of_descent_divisor (hL : FunctionFieldInputs) (D : Divisor2 k F) (E₀ : Divisor2 k L)
    (hE : ∀ P : Place5 k L, ∃ Q : Place5 k F, Q.le_ack_five_factorial_add L = P ∧ 0 < Q.ramificationIndex L ∧
      D Q < (Q.ramificationIndex L : ℤ) * (E₀ P + 1))
    (V : Submodule k F) (hMemL4 : ∀ v ∈ V, v ∈ L) (hLeCombined : V ≤ riemannRochSpace2 k D) :
    finrank k V ≤ finrank k (riemannRochSpace2 k E₀) := by
  have hmem : ∀ v (hWitness : v ∈ V), (⟨v, hMemL4 v hWitness⟩ : L) ∈ riemannRochSpace2 k E₀ := by
    intro v hWitness
    rw [hL.spaceMono k L]
    intro P
    by_cases h0 : v = 0
    · subst h0
      exact Or.inl rfl
    obtain ⟨Q, hQP, hQAbove, hQBound⟩ := hE P
    have hEltNeZero : (⟨v, hMemL4 v hWitness⟩ : L) ≠ 0 := fun h => h0 (congrArg Subtype.val h)
    have hLocalVal := hL.regular6 k L F Q _ hEltNeZero
    have hSpaceMem := (hL.spaceMono k F D v).mp (hLeCombined hWitness) Q
    rw [Place5.upperTail_iff_of_ne_zero _ h0] at hSpaceMem
    change Q.order3 v = _ at hLocalVal
    rw [hQP] at hLocalVal
    refine Or.inr ?_
    have hlt : (Q.ramificationIndex L : ℤ) * (-(E₀ P) - 1) < (Q.ramificationIndex L : ℤ) * P.order3 ⟨v, hMemL4 v hWitness⟩ := by
      rw [← hLocalVal]; linarith
    have := lt_of_mul_lt_mul_left hlt (Int.natCast_nonneg _)
    omega
  have := hL.finiteDim k L E₀
  let f : V →ₗ[k] riemannRochSpace2 k E₀ :=
    { toFun := fun v => ⟨⟨v.1, hMemL4 v.1 v.2⟩, hmem v.1 v.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine LinearMap.finrank_le_finrank_of_injective (f := f) fun a b h => ?_
  exact Subtype.ext (congrArg (fun x : riemannRochSpace2 k E₀ => ((x : L) : F)) h)

end ArithmeticCore.ValuedFunctionFields.Pair.DivisorDescent
