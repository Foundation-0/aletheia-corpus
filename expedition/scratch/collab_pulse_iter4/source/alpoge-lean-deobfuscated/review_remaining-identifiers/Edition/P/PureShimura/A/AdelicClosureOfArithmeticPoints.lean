/- Reading edition
Defines the subgroup of adelic tuples approximable by arithmetic elements at every
congruence level and shows exponential-generated local groups lie inside it.
-/

import P.PureShimura.P.PadicCongruenceNeighborhoods

set_option autoImplicit false
noncomputable section
namespace PureShimura2.PadicLevelBounds.AdelicCongruence
open Matrix L
open Transfer4 (Lower2 queryKey)
open W (reindexRat isIrreducibleDatum)
variable {D : Datum2} {M N : ℕ}
def approxClosure (D : Datum2) : Subgroup (∀ l : pairConsistencyIndicator, padicGL D.n l) where
  carrier := {a | ∀ M, 0 < M → ∃ q ∈ Q D, ∀ l : pairConsistencyIndicator, (a l)⁻¹ * shiftedCoordEval l q ∈ levelCongruenceSubgroup D M l}
  one_mem' _ _ := ⟨1, one_mem _, fun l => by simp⟩
  mul_mem' {a b} p q M m := by
    obtain ⟨y, hyMem23, y2⟩ := q M m
    obtain ⟨N, n⟩ := exists_denominator_bound2 y
    obtain ⟨x, x1, hxBound9⟩ := p (M * N ^ 2) (mul_pos m (pow_pos n.1 2))
    refine ⟨x * y, mul_mem x1 hyMem23, fun l => ?_⟩
    convert mul_mem (y2 l) (conj_mem_congruence_of_denominator n.1 (local_image_mem_aut hyMem23 l) ((intMatrix_denom_iff n.1).2 n l) (hxBound9 l)) using 1
    rw [map_mul, Pi.mul_apply]; group
  inv_mem' {a} p M m := by
    obtain ⟨y, hyMem23, y2⟩ := p 1 one_pos
    obtain ⟨N, n⟩ := exists_denominator_bound2 y
    obtain ⟨x, x1, hxBound9⟩ := p (M * N ^ 2) (mul_pos m (pow_pos n.1 2))
    refine ⟨x⁻¹, inv_mem x1, fun l => ?_⟩
    convert conj_mem_congruence_of_denominator n.1 (mul_mem (mem_aut_of_mem_congruence (y2 l)) (inv_mem (local_image_mem_aut hyMem23 l))) (one_mul (‖(N : ℚ_[l])‖⁻¹) ▸ coeff_degree_bound_mul (bounded_of_mem_congruence (y2 l))
      (isLinearApproach_inv ((intMatrix_denom_iff n.1).2 n l)) one_pos.le (by positivity)) (inv_mem (hxBound9 l)) using 1
    rw [map_inv, Pi.inv_apply]; group
theorem exp_generated_le_automorphisms (hGaloisImage : NilpotentExpEstimates) (l : ℕ) [Fact l.Prime] : generatedGroup D.L ℚ_[l] ≤ G D.L ℚ_[l] := by
  obtain ⟨C, h⟩ := hGaloisImage (D.n + 2)
  exact (h _ D.L _ (padicVal l) _ ⟨le_rfl, (inv_mul_cancel₀ ((padicVal l).ν.ne_zero (mul_ne_zero
    (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)) (killing_det_ne_zero D.mem)))).ge⟩).1
theorem exp_generated_le_closure_comap (approximate_nilpotent_ad_exp : E.ArithmeticElementsLiftToSiegel) (hGaloisImage : NilpotentExpEstimates) (s : isIrreducibleDatum D) (l : pairConsistencyIndicator) : generatedGroup D.L ℚ_[l] ≤ (approxClosure D).comap (MonoidHom.mulSingle _ l) := by
  refine (Subgroup.closure_le _).2 fun g ⟨y, hyMem23, y2⟩ M m => ?_
  obtain ⟨p, hpGe, hp⟩ := Nat.exists_infinite_primes (l.1 + 3)
  haveI := Fact.mk hp
  have c : p.Coprime l := (Nat.coprime_primes hp l.2).2 (by omega)
  obtain ⟨e, M', d, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd m.ne' l l.2.ne_one
  obtain ⟨B, hBPos, hB⟩ := (Set.finite_range fun x : Fin D.n × Fin D.n => g⁻¹.1 x.1 x.2).isBounded.exists_pos_norm_le
  have o := norm_natCast_pos (p := l) (mul_pos m l.2.pos)
  obtain ⟨α, ⟨a1, ⟨j, a2⟩, a3⟩, hAlphaProp⟩ := approximate_nilpotent_ad_exp D l (p * M') y (hNormHeight2 s) (mul_pos hp.pos (Nat.pos_of_mul_pos_left m))
    (c.mul_left (l.2.coprime_iff_not_dvd.2 d).symm) hyMem23 _ (div_pos o hBPos)
  obtain ⟨q, hqProp, rfl⟩ := exists_arithmetic_of_congruent p (by omega) a1 c (dvd_mul_right _ _) a3
  refine ⟨q, hqProp, fun l' => ?_⟩
  rw [MonoidHom.mulSingle_apply]
  obtain rfl | o' := eq_or_ne l' l
  · rw [Pi.mulSingle_eq_same]
    have t := RationalPeriodMap.mul (v := padicVal l') (A := g⁻¹.1) (B := (shiftedCoordEval l' q).1 - g.1) (fun i j => hB _ ⟨(i, j), rfl⟩)
      (fun i j => (y2 ▸ hAlphaProp i j :).le) hBPos.le (div_pos o hBPos).le
    rw [mul_div_cancel₀ _ hBPos.ne', mul_sub, g.inv_mul] at t
    exact model_dimension_formula (norm_nonneg _) (norm_natCast_le_one7 _) (mul_mem (inv_mem (exp_generated_le_automorphisms hGaloisImage _ (Subgroup.subset_closure ⟨y, hyMem23, y2⟩))) (local_image_mem_aut hqProp _))
      (entry_bound_mono t (padic_norm_natCast_anti_dvd (dvd_mul_right _ _))) (entry_bound_of_near_one_mul t o.le ((padic_norm_natCast_anti_dvd (dvd_mul_left _ _)).trans_lt Padic.norm_p_lt_one)
        (g⁻¹ * shiftedCoordEval l' q).mul_inv entryBound_one)
  · have c' := (Nat.coprime_primes l'.2 l.2).2 fun e => o' (Subtype.ext e)
    have u := Padic.norm_natCast_eq_one_iff.2 c'
    rw [Pi.mulSingle_eq_of_ne o', inv_one, one_mul]
    exact model_dimension_formula (norm_nonneg _) (norm_natCast_le_one7 _) (local_image_mem_aut hqProp _) (entry_bound_mono (entry_bound_sub_one_of_congruent a3 c') ((padic_norm_natCast_anti_dvd (dvd_mul_left _ _)).trans (by simp [u])))
      (entry_bound_mono ((intMatrix_denom_iff a2.1).2 a2 l').2 (by simp [u]))
theorem auxiliary_bound_of_function_estimate (approximate_nilpotent_ad_exp : E.ArithmeticElementsLiftToSiegel) (hGaloisImage : NilpotentExpEstimates) : LocalIntegrality2 := fun D s T g M m a b => by
  refine (?_ : g ∈ approxClosure D) M m
  induction T using Finset.induction_on generalizing g with
  | empty => exact (funext fun l => b l (by simp) : g = 1) ▸ one_mem _
  | insert l T n ih =>
    convert mul_mem (Subgroup.mem_comap.1 (exp_generated_le_closure_comap approximate_nilpotent_ad_exp hGaloisImage s l (a l (by simp)))) (ih (Function.update g l 1)
      (fun l' c => by rw [Function.update_of_ne (by rintro rfl; exact n c)]; exact a l' (by simp [c]))
      fun l' c => by by_cases e : l' = l <;> [(subst e; simp); (rw [Function.update_of_ne e]; exact b l' (by simp [c, e]))]) using 1
    funext l'
    rw [Pi.mul_apply, MonoidHom.mulSingle_apply]
    obtain rfl | e := eq_or_ne l' l <;> simp [*]
end PureShimura2.PadicLevelBounds.AdelicCongruence
