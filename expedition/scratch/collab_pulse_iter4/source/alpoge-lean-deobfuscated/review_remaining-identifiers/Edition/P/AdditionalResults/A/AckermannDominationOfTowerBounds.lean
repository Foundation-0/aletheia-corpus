/- Reading edition
Compares iterated tower growth functions with the Ackermann function, proving composition
and iteration rules for Ackermann-dominated maps, and uses them to derive explicit uniform
bounds from smallness hypotheses.
-/

import P.AdditionalResults.G.GrowthFunctionMonotonicity
import P.AdditionalResults.C.CanonicalHeightIterationAndGap
import P.AdditionalResults.B.BoundedDimensionRationalOrbitReduction
set_option autoImplicit false

namespace ValuationHeights3.Z
open SupplementaryConsequences SupplementaryConsequences.C Function
attribute [local irreducible] slotDegree W T
variable {i c c' : ℕ} {f g : ℕ → ℕ}

theorem iterate_ack_le_ack_succ3 (i n x : ℕ) : (ack i)^[n] x ≤ ack (i + 1) (x + n) := by
  induction n with
  | zero => exact (lt_ack_right _ _).le
  | succ n ih => rw [iterate_succ_apply', ← add_assoc, ack_succ_succ]; exact ack_mono_right i ih
def Control (i c : ℕ) (f : ℕ → ℕ) : Prop := ∀ x, f x ≤ (ack i)^[c] x
theorem Control.comp (h : Control i c f) (h' : Control i c' g) : Control i (c + c') fun x => f (g x) := fun x =>
  ((h _).trans ((ack_mono_right i).iterate c (h' x))).trans_eq (iterate_add_apply _ _ _ _).symm
theorem slotDegree_le_iterate_ack (h : 3 ≤ i) (k x : ℕ) : slotDegree k x ≤ (ack i)^[k] x := by
  induction k with
  | zero => rw [slotDegree]; rfl
  | succ k ih =>
    rw [iterate_succ_apply', slotDegree_succ]
    refine le_trans ?_ ((ack_mono_left _ h).trans (ack_mono_right i ih))
    have := Nat.one_le_two_pow (n := slotDegree k x)
    show _ ≤ ack 3 _
    rw [ack_three, pow_add]
    omega
theorem isLinearApproach_tower (h : 3 ≤ i) (k : ℕ) : Control i (k + 6) (T k) := fun x => by
  have b : ScaleAtLeast65536 (slotDegree 5 x) := le_trans (by simp [slotDegree]) (tower_mono_base 5 x.zero_le)
  rw [T]
  exact ((tower_mono_base k ((Le.add (j := 0) (Le.pairSub (exponent_le_slotDegree 5 x)) (Le.of_nat2 le_rfl) b).trans_eq (slotDegree_comp _ _ _))).trans_eq (slotDegree_comp _ _ _)).trans
    (slotDegree_le_iterate_ack h _ _)
theorem Control.iterate_le_dominating_scale (h : Control i c f) (one_le_second_constant : 3 ≤ i) (k : ℕ) (hc : c ≤ 65536 := by omega) : Control (i + 1) (1 + (k + 2 + 6)) fun x => f^[T k x] x :=
  fun x => ((iterate_le_iterate_mul (ack_mono_right i) h _ x).trans ((iterate_ack_le_ack_succ3 _ _ _).trans (ack_mono_right _ (boostedConfig 2 k ((Le.pairSub (self_le_T _ _)).add
    ((Le.of_nat2 hc).mul (Le.pairSub le_rfl))))))).trans (Control.comp (c := 1) (f := ack (i + 1)) (fun _ => le_rfl) (isLinearApproach_tower (by omega) (k + 2)) x)
theorem isLinearApproach_W : Control 4 17 W := fun x => by
  rw [W]
  exact ((slotDegree_le_iterate_ack le_rfl _ _).trans ((iterate_ack_le_ack_succ3 _ _ _).trans (ack_mono_right _ (boostedConfig 1 9 (Le.add Le.discriminant_estimates_le_bound (Le.pairSub le_rfl)))))).trans
    (Control.comp (c := 1) (f := ack 4) (fun _ => le_rfl) (isLinearApproach_tower (by omega) 10) x)
theorem tower_le_ack_six2 (k x : ℕ) (h : k ≤ 10 := by omega) : T k x ≤ ack 6 x := by
  have a : x + (k + 6) ≤ ack 5 x := by
    refine le_trans ?_ ((ack_succ_right_le_ack_succ_left 3 (x + 1)).trans (ack_succ_right_le_ack_succ_left 4 x))
    have := Nat.lt_two_pow_self (n := x)
    rw [ack_three, add_assoc, add_assoc, pow_add]
    omega
  exact ((isLinearApproach_tower le_rfl k x).trans (iterate_ack_le_ack_succ3 _ _ _)).trans (((ack_mono_right 4 a).trans_eq (ack_succ_succ 4 x).symm).trans
    (ack_succ_right_le_ack_succ_left 5 x))

theorem discriminant_estimates_le_bound {N δ d M : ℕ} (two : 2 ≤ δ) (d1 : 0 < d) (hM : M ≤ ((N + 1) * d) ^ d) :
    T 9 ((iterationDepthBound level2)^[M + 2] (M + δ + (d + 1))) + 2 ≤ ack 7 (N + δ + d) := by
  obtain ⟨n, hn⟩ : ∃ n, N + δ + d = n + 3 := Nat.exists_eq_add_of_le' (by omega)
  have b : Control 5 _ (iterationDepthBound level2) := (isLinearApproach_tower (by omega) 12).comp ((isLinearApproach_W.iterate_le_dominating_scale (by omega) 110).comp (isLinearApproach_tower (by omega) 40))
  replace hM : M ≤ T 4 (n + 3) := hM.trans (boostedConfig 4 0 ((((Le.pairSub (le_tower3 0)).add Le.discriminant_estimates_le_bound).mul (Le.pairSub (le_tower3 0))).pow (Le.pairSub (le_tower3 0))))
  rw [hn, ack_succ_succ, ack_succ_succ, ack_succ_succ]
  exact ((boostedConfig 1 9 ((Le.pairSub le_rfl).add Le.discriminant_estimates_le_bound) le_rfl).trans (tower_le_ack_six2 _ _)).trans (ack_mono_right _ (((iterate_le_iterate_mul (ack_mono_right 5) b _ _).trans
    (iterate_ack_le_ack_succ3 _ _ _)).trans (ack_mono_right _ (((boostedConfig 3 4 ((((Le.pairSub hM).add (Le.pairSub (le_tower3 4))).add (Le.pairSub (le_tower3 4))).add
      (Le.mul Le.discriminant_estimates_le_bound ((Le.pairSub hM).add Le.discriminant_estimates_le_bound))) le_rfl).trans (tower_le_ack_six2 _ _)).trans (ack_mono_right _ (by
        have := add_lt_ack (6 + 1) n; omega))))))

open IntegralBasis.IntegralChangeOfBasis DerivationHeights.S in
theorem top : UniformBoundStatement6 := fun red no N δ two K _ _ f => not_lt.1 fun h => by
  obtain ⟨M, hM, st⟩ := exists_bounded_dim_orbit_configuration (k := ArithmeticBackground.Qbar) N (Module.finrank ℚ K)
  have b := discriminant_estimates_le_bound two Module.finrank_pos hM
  generalize ack 7 _ = B at b h
  obtain ⟨b', rfl⟩ : ∃ b', B = b' + 1 := ⟨B - 1, by omega⟩
  obtain ⟨S⟩ := st δ (T 9 ((iterationDepthBound level2)^[M + 2] (M + δ + (Module.finrank ℚ K + 1)))) K f.F f.hom f.hTrivialZero rfl BoundContext.algebraicTupleLogHeight _
    Height.logHeight_nonneg (fun e L hL => by
      choose P hMulBound6 BinaryPolynomial2 using hL
      refine (IntegralBasis.absLogHeight2 P hMulBound6).imp fun C hC x => ?_
      rw [show L (DerivationHeights.IntegralChangeOfBasis.toTensor2 fun s j => e s (x j)) = _ from funext fun t => (BinaryPolynomial2 t _).symm]
      refine (hC _).trans (add_le_add (mul_le_mul_of_nonneg_left ((affine_height_tensor_le_sum _ _).trans_eq ?_) (Nat.cast_nonneg _)) le_rfl)
      rw [Finset.sum_congr rfl fun s _ => affine_height_embedding_eq_normalized (e s) x, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
        mul_div_cancel₀ _ (Nat.cast_ne_zero.2 Module.finrank_pos.ne')])
    ((lt_of_le_of_lt (Nat.cast_le.2 (by omega)) h).trans_le (Set.encard_le_encard fun x hx => by
      obtain ⟨C, hC⟩ := logHeight_iterate_le2 two f x.rep
      refine IntegralBasis.Condition.mono Height.logHeight_nonneg (l := b') (by omega) ⟨(b' + 1) * C, fun n =>
        (mul_le_mul_of_nonneg_left (hC n) (by positivity)).trans ?_⟩
      rw [mul_add, ← mul_assoc, ← Nat.cast_succ]
      exact add_le_add (mul_le_of_le_one_left (by positivity) hx) le_rfl))
  obtain ⟨_, _, k, D, o⟩ := red level2 (fun _ _ h => iterate_W_mono (T_mono le_rfl h) h) (fun k => iterate_W_mono (Nat.zero_le _) le_rfl) M δ _ _ _ two le_rfl
    le_rfl S
  exact no _ _ _ D k o

open DerivationHeights.S in
theorem uniform_preperiodic_bound (h : Small2) : Uniform3 := fun N δ two K _ _ f => le_trans (Set.encard_le_encard fun x ⟨m, n, c, l, e⟩ => by
  have a := congrArg f.canonicalHeight8 e
  rw [canon_smul f _ (left_ne_zero_of_smul (e.symm.trans_ne (iterate_ne_zero f x.rep_nonzero n))), canon_iterate f two, canon_iterate f two] at a
  rw [Set.mem_setOf_eq, (mul_eq_mul_right_iff.1 a).resolve_left (pow_lt_pow_right₀ (by exact_mod_cast two) l).ne', mul_zero]
  exact zero_le_one) (h N δ two K f)
open DerivationHeights.S in
theorem importedHeightGapProof (h : Small2) : DegreeBalance := fun N δ two K _ _ f x x0 hBound => not_le.1 fun l => by
  replace h := h N δ two K f
  generalize ack 7 _ = B at h l
  have i : Injective fun j : Fin (B + 1) => Projectivization.mk K _ (iterate_ne_zero f x0 j) :=
    Injective.of_lt_imp_ne fun a b r e => ((Projectivization.mk_eq_mk_iff' K _ _ _ _).1 e.symm).elim fun c e => hBound ⟨a, b, c, r, e.symm⟩
  have := (i.encard_range.ge.trans (Set.encard_le_encard (Set.range_subset_iff.2 fun j => ?_))).trans h
  · simp only [ENat.card_eq_coe_fintype_card, Fintype.card_fin, Nat.cast_le] at this
    omega
  obtain ⟨c, e⟩ := Projectivization.exists_smul_eq_mk_rep K _ (iterate_ne_zero f x0 j)
  rw [Set.mem_setOf_eq, ← e, Units.smul_def, canon_smul f _ c.ne_zero, canon_iterate f two, ← mul_assoc]
  refine (mul_le_mul_of_nonneg_right ?_ (ge_of_tendsto' (conv f two x) fun n =>
    div_nonneg (Height.logHeight_nonneg _) (by positivity))).trans l
  exact_mod_cast Nat.mul_le_mul_left B (Nat.pow_le_pow_right (by omega) j.is_le)

end ValuationHeights3.Z
