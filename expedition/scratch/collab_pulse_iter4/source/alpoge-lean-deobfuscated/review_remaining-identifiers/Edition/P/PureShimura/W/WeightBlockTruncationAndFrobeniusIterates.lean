/- Reading edition
Defines truncation of matrices to equal-weight blocks, proves it is multiplicative on
weight-lower-triangular matrices, and factors Frobenius-twisted iterates through powers of
the weight grading matrix.
-/

import P.PureShimura.E.EtaleModPChartsAndFrobeniusStructures
import P.PureShimura.F.FrobeniusIterateDivisibility

set_option autoImplicit false
noncomputable section
namespace PureShimura2.FrobeniusLiftNormalForm
open Matrix PureShimura2.LatticeModel PureShimura2.LatticeModel.TriBits
open Transfer4 (WeightedLieData)
variable {n l p N : ℕ} {H : WeightedLieData n l} {μ : Fin l → ℤ} {A : Type} [CommRing A] {φ : A →+* A} {g g' u G' Γ : SquareMatrix n A} {Z x : Vec2 n A}
variable (H μ) in
def inducedMap (g : SquareMatrix n A) : SquareMatrix n A := of fun i j => if H.wt i ⬝ᵥ μ = H.wt j ⬝ᵥ μ then g i j else 0
variable (H μ) in
def IsWeightBlockDiagonal (g : SquareMatrix n A) : Prop := ∀ i j, H.wt i ⬝ᵥ μ ≠ H.wt j ⬝ᵥ μ → g i j = 0
theorem isWeightTriangular_neg_iff : isWeightTriangular H (-μ) g ↔ ∀ i j, H.wt j ⬝ᵥ μ < H.wt i ⬝ᵥ μ → g i j = 0 := by simp only [isWeightTriangular, dotProduct_neg, neg_lt_neg_iff]
theorem graphSubgroup_mul (a : isWeightTriangular H (-μ) g) (b : isWeightTriangular H (-μ) g') : inducedMap H μ (g * g') = inducedMap H μ g * inducedMap H μ g' := by
  ext i j
  rw [isWeightTriangular_neg_iff] at a b
  simp only [inducedMap, of_apply, Matrix.mul_apply]
  split_ifs with h
  · refine Finset.sum_congr rfl fun m _ => ?_
    rcases lt_trichotomy (H.wt m ⬝ᵥ μ) (H.wt i ⬝ᵥ μ) with c | c | c
    · simp [a i m c]
    · rw [if_pos c.symm, if_pos (c.trans h)]
    · simp [b m j (h ▸ c)]
  · exact (Finset.sum_eq_zero fun m _ => by
      split_ifs with c d
      exacts [absurd (c.trans d) h, mul_zero _, zero_mul _, zero_mul _]).symm
theorem IsWeightBlockDiagonal.eq (a : IsWeightBlockDiagonal H μ g) : inducedMap H μ g = g := Matrix.ext fun i j => by
  rw [inducedMap, of_apply]; split_ifs with h
  exacts [rfl, (a i j h).symm]
theorem IsWeightBlockDiagonal.lo (a : IsWeightBlockDiagonal H μ g) : isWeightTriangular H (-μ) g := isWeightTriangular_neg_iff.2 fun i j h => a i j h.ne'
theorem groundRelation_graphSubgroup : IsWeightBlockDiagonal H μ (inducedMap H μ g) := fun _ _ h => if_neg h
theorem diagonal_same_weight (d : Fin n → A) : IsWeightBlockDiagonal H μ (diagonal d) := fun _ _ h => diagonal_apply_ne _ fun e => h (e ▸ rfl)
theorem graphSubgroup_map : inducedMap H μ (g.map φ) = (inducedMap H μ g).map φ := Matrix.ext fun i j => by simp [inducedMap, apply_ite φ]
theorem groundRelation_iff : IsWeightBlockDiagonal H μ g ↔ ∀ i j, g i j ≠ 0 → H.wt i - H.wt j ∈ FiniteGrowthAlgebra.hPrimeCase ⊤ μ := forall₂_congr fun i j =>
  not_imp_comm.trans (imp_congr_right fun _ => by
    rw [← sub_eq_zero, ← sub_dotProduct]; exact ⟨fun h => ⟨trivial, h⟩, fun h => h.2⟩)
theorem IsWeightBlockDiagonal.hCofWeight (a : IsWeightBlockDiagonal H μ g) : Commute g (hCofWeight p H μ A) := Matrix.ext fun i j => by
  rw [LatticeModel.hCofWeight, mul_diagonal, diagonal_mul, mul_comm]
  by_cases c : H.wt i ⬝ᵥ μ = H.wt j ⬝ᵥ μ
  · rw [c]
  · rw [a i j c, mul_zero, mul_zero]
theorem grading_pow_mulVec_of_weight {s : ℕ} (h : ∀ i, x i ≠ 0 → H.wt i ⬝ᵥ μ + s = 1) : (hCofWeight p H μ A ^ N) *ᵥ x = (p : A) ^ (s * N) • x := funext fun i => by
  rw [hCofWeight, diagonal_pow, mulVec_diagonal, Pi.smul_apply, smul_eq_mul, Pi.pow_apply, pow_mul]
  by_cases c : x i = 0
  · rw [c, mul_zero, mul_zero]
  · rw [show (1 - H.wt i ⬝ᵥ μ).toNat = s by have := h i c; omega]
variable (E : TriBits.TaggedIndex H μ A)
include E
omit E in
theorem ex_lo_eq (z : ActiveKeysBounded H μ ⊤ Z) : isWeightTriangular H (-μ) (ex H Z) ∧ inducedMap H μ (ex H Z) = 1 := by
  have a := TriBits.TaggedIndex.lo z
  have b := a.mul (U := {s | s ⬝ᵥ μ = -2}) a fun s (c : _ = _) t (d : _ = _) => by rw [Set.mem_setOf, add_dotProduct, c, d]; rfl
  have q : ∀ i j, H.wt j ⬝ᵥ μ ≤ H.wt i ⬝ᵥ μ → ex H Z i j = (1 : SquareMatrix n A) i j := fun i j h => by
    rw [ex, Matrix.add_apply, Matrix.add_apply, Matrix.smul_apply, pow_two,
      not_not.1 (mt (a i j) (by rw [Set.mem_setOf, sub_dotProduct]; omega)),
      not_not.1 (mt (b i j) (by rw [Set.mem_setOf, sub_dotProduct]; omega)), smul_zero, add_zero, add_zero]
  refine ⟨isWeightTriangular_neg_iff.2 fun i j h => (q i j h.le).trans (one_apply_ne fun e => h.ne (e ▸ rfl)), Matrix.ext fun i j => ?_⟩
  rw [inducedMap, of_apply]; split_ifs with h
  exacts [q i j h.ge, (one_apply_ne fun e : i = j => h (e ▸ rfl)).symm]
variable (r : IsRegular (p : A))
include r
theorem exists_conj_pow_of_triangular (N : ℕ) : ∀ g, isLatticeAutomorphism H ⊤ g → isWeightTriangular H (-μ) g → ∃ g', isLatticeAutomorphism H ⊤ g' ∧ hCofWeight p H μ A ^ N * g = g' * hCofWeight p H μ A ^ N := by
  induction N with
  | zero => exact fun g a _ => ⟨g, a, by simp⟩
  | succ N ih =>
    intro g a b
    have e := E.neg2.mul_index_eq_index_mul_shift (p := p) b
    obtain ⟨g', c, d⟩ := ih _ (E.neg2.automorphism_of_shift_conj r a e) (isWeightTriangular_iff_subFamily.2 (shift_preserves_subfamily (isWeightTriangular_iff_subFamily.1 b)))
    have f : hCofWeight p H μ A * g = scaleByWeightDiffPower p H (-μ) g * hCofWeight p H μ A := smul_left_cancel_of_isRegular (r.pow 2) (by
      have h := E.shift_mul_shift_neg (p := p)
      have h' := (diagonal_same_weight _).hCofWeight.eq.trans h
      rw [← mul_one (_ * g), ← mul_smul_comm, ← h', ← one_mul (scaleByWeightDiffPower p H (-μ) g * _), ← smul_mul_assoc, ← h, mul_assoc, mul_assoc,
        ← mul_assoc g, ← mul_assoc (hCofWeight p H (-μ) A), ← e]
      rfl)
    exact ⟨g', c, by rw [pow_succ, mul_assoc, f, ← mul_assoc, d, mul_assoc]⟩
theorem exists_frobenius_iterate_factor (a : isLatticeAutomorphism H ⊤ g) (b : isWeightTriangular H (-μ) g) (N : ℕ) : ∃ k, isLatticeAutomorphism H ⊤ k ∧ iterate_shifted_ack_le φ (hCofWeight p H μ A * g) N = k * hCofWeight p H μ A ^ N := by
  induction N with
  | zero => exact ⟨1, isLatticeAutomorphism_one, by simp [iterate_shifted_ack_le]⟩
  | succ N ih =>
    obtain ⟨k, c, d⟩ := ih
    obtain ⟨g', e, f⟩ := exists_conj_pow_of_triangular E r (N + 1) g a b
    exact ⟨_, bounded_mul4 (map_ringHom2 c φ) e, by
      rw [iterate_shifted_ack_le, d, Matrix.map_mul, Matrix.map_pow, pScaling_map, mul_assoc, ← mul_assoc _ _ g, ← pow_succ, f, mul_assoc]⟩
theorem split (a : Upper p H ⊤ N Γ) (b : isWeightTriangular H (-μ) Γ) : Upper p H (FiniteGrowthAlgebra.hPrimeCase ⊤ μ) N (inducedMap H μ Γ) ∧
    ∃ k, isLatticeAutomorphism H ⊤ k ∧ hCofWeight p H μ A ^ N * Γ = k * (hCofWeight p H μ A ^ N * inducedMap H μ Γ) := by
  have y := E.iterate_mulVec_h_sub_pow_supported r a b
  generalize hY : Γ *ᵥ E.h - (p : A) ^ N • E.h = Y at y
  have y' : ActiveKeysBounded H μ ⊤ (-Y) := fun i h => y i (neg_ne_zero.1 h)
  have d : ∀ N, Upper p H ⊤ N (hCofWeight p H μ A ^ N) := fun N => by
    induction N with
    | zero => exact upper_zero_of_automorphism isLatticeAutomorphism_one
    | succ N ih => exact pow_succ (hCofWeight p H μ A) N ▸ upper_mul ih (E.level_one_of_gauge_input ⟨1, isLatticeAutomorphism_one, (mul_one _).symm⟩)
  have dg : IsWeightBlockDiagonal H μ (hCofWeight p H μ A ^ N) := by rw [hCofWeight, diagonal_pow]; exact diagonal_same_weight _
  have t := (upper_mul (upper_zero_of_automorphism (p := p) (E.exp_isLatticeAutomorphism y')) (upper_mul (d N) a)).1
  have t1 := t E.h
  rw [← mulVec_mulVec, ← mulVec_mulVec, eq_add_of_sub_eq hY, mulVec_add, mulVec_smul, grading_pow_mulVec_of_weight (s := 2) fun i h => by rw [(y i h).1]; rfl,
    grading_pow_mulVec_of_weight (s := 1) fun i h => by rw [show H.wt i = 0 from E.gradingElement_weight_zero i h, zero_dotProduct]; rfl, smul_smul, ← pow_add, one_mul, two_mul,
    ← smul_add, mulVec_smul, mulVec_add, E.ex_lo_eq y' y, E.exp_mulVec_gradingElement y', add_comm E.h, add_neg_cancel_left, L.ad_smul, smul_mul_assoc,
    zero_add, E.ad_gradingElement] at t1
  have t2 : IsWeightBlockDiagonal H μ (ex H (-Y) * (hCofWeight p H μ A ^ N * Γ)) := fun i j h => by
    have := congrFun (congrFun (smul_left_cancel_of_isRegular (r.pow _) t1) i) j
    rw [weightDiagonal2, mul_diagonal, diagonal_mul, mul_comm, ← sub_eq_zero, ← sub_mul, ← Int.cast_sub] at this
    refine (isUnit_of_dvd_unit ?_ E.six_isUnit).mul_right_eq_zero.1 this
    have := abs_le.1 (E.w i); have := abs_le.1 (E.w j)
    have : H.wt j ⬝ᵥ μ - H.wt i ⬝ᵥ μ ∣ 6 := by
      generalize hz : H.wt j ⬝ᵥ μ - H.wt i ⬝ᵥ μ = z
      obtain rfl | rfl | rfl | rfl : z = -2 ∨ z = -1 ∨ z = 1 ∨ z = 2 := by omega
      all_goals decide
    exact_mod_cast Int.cast_dvd_cast (α := A) _ _ this
  have hRewrittenEq := t2.eq
  rw [graphSubgroup_mul (ex_lo_eq y').1 (isWeightTriangular_mul dg.lo b), graphSubgroup_mul dg.lo b, (ex_lo_eq y').2, one_mul, dg.eq] at hRewrittenEq
  obtain ⟨Γ', e⟩ := a.2.1
  have hMatrixRegular := isRegular_of_isLeftRegular_det (isRegular_det_of_upper r a).left
  have s : IsWeightBlockDiagonal H μ ((p : A) ^ (2 * N) • (1 : SquareMatrix n A)) := by rw [smul_one_eq_diagonal]; exact diagonal_same_weight _
  have b' : isWeightTriangular H (-μ) Γ' := weightLowerTriangular_of_mul_right b (isRegular_det_of_upper r a) (by
    rw [show Γ' * Γ = (p : A) ^ (2 * N) • 1 from hMatrixRegular.left (by
      dsimp only; rw [← mul_assoc, e, smul_mul_assoc, mul_smul_comm, one_mul, mul_one])]
    exact s.lo)
  refine ⟨⟨fun x => (isRegular_of_isLeftRegular_det (isRegular_det_of_upper r (d N)).left).left (smul_left_cancel_of_isRegular (r.pow N) ?_),
    ⟨inducedMap H μ Γ', by rw [← graphSubgroup_mul b b', e, s.eq]⟩, groundRelation_iff.1 groundRelation_graphSubgroup⟩, _, E.exp_isLatticeAutomorphism y, by
      rw [hRewrittenEq, ← mul_assoc, mul_eq_one_comm.1 (E.ex_neg_mul_ex y), one_mul]⟩
  have := t x
  rw [← hRewrittenEq, ← mulVec_mulVec, ← mul_assoc (ad _ _ _), ← (d N).1, zero_add, pow_add, mul_smul, mul_assoc, smul_mul_assoc, mul_assoc] at this
  dsimp only
  rw [mul_smul_comm, this]
omit r in
theorem reduce2 (P : TorsionApproximation p A) (z : ActiveKeysBounded H μ ⊤ Z) (hu : isLatticeAutomorphism H (FiniteGrowthAlgebra.hPrimeCase ⊤ μ) u) (h : IsUnit (weightOneMinor H μ G'))
    (q : Pair p H μ ⊤ φ N (hCofWeight p H μ A * ex H Z * u) G' Γ) : ∃ Γ₀ w k, Upper p H (FiniteGrowthAlgebra.hPrimeCase ⊤ μ) N Γ₀ ∧ Γ₀.map φ * u = w * Γ₀ ∧
      isLatticeAutomorphism H ⊤ k ∧ frobTwist φ (hCofWeight p H μ A * ex H Z * u) Γ N = k * (Γ₀ * hCofWeight p H μ A ^ N) := by
  rw [mul_assoc] at q ⊢
  obtain ⟨k, g, hK, -, g1, g2, c⟩ := E.exists_triangular_factorization2 P φ q.wn.2 h
  have u1 := groundRelation_iff.2 hu.2
  have c1 := computable_nat_mul q.stabilizer_proj_eq_of_cond_indep c
  have hLowerProduct := isWeightTriangular_mul (ex_lo_eq z).1 u1.lo
  have b := E.isWeightTriangular_neg_of_commutesWithCalc P g1 hLowerProduct g2 c1 (bounded_det2 (bounded_mul4 (E.exp_isLatticeAutomorphism z) ⟨hu.1, fun _ _ _ => trivial⟩))
  obtain ⟨a, k', hSplitBound, e⟩ := split E P.1 (N := N) (by simpa using upper_mul (upper_zero_of_automorphism (p := p) hK) q.up) b
  obtain ⟨k'', hPowerBound, e'⟩ := exists_frobenius_iterate_factor (φ := φ) E P.1 g1 g2 N
  have dg : IsWeightBlockDiagonal H μ (hCofWeight p H μ A) := diagonal_same_weight _
  have c2 := congrArg (inducedMap H μ) c1
  rw [graphSubgroup_mul (isWeightTriangular_mul dg.lo g2) b, graphSubgroup_mul dg.lo g2, graphSubgroup_mul (isWeightTriangular_map b φ) (isWeightTriangular_mul dg.lo hLowerProduct), graphSubgroup_mul dg.lo hLowerProduct, graphSubgroup_mul (ex_lo_eq z).1 u1.lo,
    (ex_lo_eq z).2, one_mul, dg.eq, u1.eq, ← mul_assoc (inducedMap H μ _), groundRelation_graphSubgroup.hCofWeight.eq, graphSubgroup_map, mul_assoc, mul_assoc] at c2
  have hPhiPow := map_ringHom2 hK (φ ^ N : A →+* A)
  refine ⟨_, _, _, a, (pScaling_mul_left_cancel P.1 c2).symm, bounded_mul4 (nonsing_inv hPhiPow) (bounded_mul4 hPowerBound hSplitBound), ?_⟩
  rw [(groundRelation_graphSubgroup.hCofWeight.pow_right N).eq, mul_assoc, mul_assoc, ← e, ← mul_assoc k'', ← e', iterate_conjugation_comm c1, Matrix.map_mul, mul_assoc,
    nonsing_inv_mul_cancel_left _ _ (bounded_det2 hPhiPow), frobTwist]
end PureShimura2.FrobeniusLiftNormalForm
