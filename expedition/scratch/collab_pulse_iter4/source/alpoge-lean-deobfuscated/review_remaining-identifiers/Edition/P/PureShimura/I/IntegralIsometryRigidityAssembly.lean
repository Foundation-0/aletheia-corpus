/- Reading edition
Shows that an isometry of a positive definite form congruent to the identity modulo 3
fixes the integral points of an invariant subspace, and combines structural inputs into an
algebraic Galois statement.
-/

import P.PureShimura.R.RationalSubspaceRealSpans
import P.PureShimura.A.ArithmeticActionsOnLieDomains

set_option autoImplicit false
noncomputable section
namespace PureShimura2.TranscendenceData
open Matrix PureShimura2.L
variable {n : ℕ}

theorem mulVec_eq_self_of_integral_isometry {Q : SquareMatrix n ℝ} (hQ : Q.PosDef) (A : SquareMatrix n ℤ) {β : SquareMatrix n ℝ} (e : β = 1 + (3 : ℝ) • A.map (Int.cast : ℤ → ℝ))
    (W : Submodule ℝ (Vec2 n ℝ)) (hW : ∀ v ∈ W, β *ᵥ v ∈ W) (iso : ∀ u ∈ W, ∀ v ∈ W, (β *ᵥ u) ⬝ᵥ Q *ᵥ β *ᵥ v = u ⬝ᵥ Q *ᵥ v)
    (z : Vec2 n ℤ) (hz : (fun i => (z i : ℝ)) ∈ W) : β *ᵥ (fun i => (z i : ℝ)) = fun i => (z i : ℝ) := by
  obtain ⟨B, hB⟩ : ∃ B, B = A.map (Int.cast : ℤ → ℝ) := ⟨_, rfl⟩
  rw [← hB] at e
  have e1 : ∀ v, β *ᵥ v = v + (3 : ℝ) • B *ᵥ v := fun v => by rw [e, add_mulVec, one_mulVec, smul_mulVec]
  have m1 : ∀ v ∈ W, B *ᵥ v ∈ W := fun v h => (W.smul_mem_iff three_ne_zero).1 ((W.add_mem_iff_right h).1 (e1 v ▸ hW v h))
  have mk : ∀ k, ∀ v ∈ W, B ^ k *ᵥ v ∈ W := fun k v h => by
    induction k with
    | zero => rwa [pow_zero, one_mulVec]
    | succ k ih => rw [pow_succ', ← mulVec_mulVec]; exact m1 _ ih
  have pos : ∀ v, 0 ≤ v ⬝ᵥ Q *ᵥ v := fun v => hQ.posSemidef.dotProduct_mulVec_nonneg v
  have predicate_bound_at_level : ∀ v, v ⬝ᵥ Q *ᵥ v = 0 → v = 0 := fun v h => by_contra fun ne => (hQ.dotProduct_mulVec_pos ne).ne' h
  have hContract : ∀ v ∈ W, (B *ᵥ v) ⬝ᵥ Q *ᵥ B *ᵥ v ≤ 2⁻¹ * (v ⬝ᵥ Q *ᵥ v) := fun v h => by
    have a := iso v h v h
    have b := pos ((2 : ℝ) • v + (3 : ℝ) • B *ᵥ v)
    have c := pos v
    rw [e1] at a
    simp only [mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul] at a b
    linarith
  have nil : ∀ v ∈ W, B *ᵥ B *ᵥ v = 0 → B *ᵥ v = 0 := fun v h k => predicate_bound_at_level _ (by
    have a := iso v h _ (m1 v h)
    rw [e1, e1, k, smul_zero, add_zero, add_dotProduct, smul_dotProduct, smul_eq_mul] at a
    linarith)
  have nil' : ∀ k, ∀ v ∈ W, B ^ k *ᵥ v = 0 → B *ᵥ v = 0 := fun k => by
    induction k with
    | zero => intro v _ h; rw [pow_zero, one_mulVec] at h; rw [h, mulVec_zero]
    | succ k ih => intro v h a; rw [pow_succ, ← mulVec_mulVec] at a; exact nil v h (ih _ (m1 v h) a)
  obtain ⟨c, c0, hc⟩ : ∃ c : ℝ, 0 < c ∧ ∀ v : Vec2 n ℝ, 1 ≤ ‖v‖ → c ≤ v ⬝ᵥ Q *ᵥ v := by
    obtain ⟨c, c0, hc⟩ := (isCompact_sphere (0 : Vec2 n ℝ) 1).exists_forall_le' (f := fun v => v ⬝ᵥ Q *ᵥ v)
      (continuous_id.dotProduct (continuous_const.matrix_mulVec continuous_id)).continuousOn (a := 0)
      fun v hWitness => hQ.dotProduct_mulVec_pos (ne_zero_of_mem_sphere one_ne_zero ⟨v, hWitness⟩)
    refine ⟨c, c0, fun v hWitness => ?_⟩
    have p := one_pos.trans_le hWitness
    have := hc (‖v‖⁻¹ • v) (by rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ p.ne'])
    simp only [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul] at this
    have hInvLeOne := inv_le_one_of_one_le₀ hWitness
    have i0 := (inv_pos.2 p).le
    exact this.trans ((mul_le_of_le_one_left (mul_nonneg i0 (pos v)) hInvLeOne).trans (mul_le_of_le_one_left (pos v) hInvLeOne))
  generalize hw : (fun i => (z i : ℝ)) = w at hz
  have hIterBound : ∀ k, (B ^ k *ᵥ w) ⬝ᵥ Q *ᵥ B ^ k *ᵥ w ≤ 2⁻¹ ^ k * (w ⬝ᵥ Q *ᵥ w + 1) := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', ← mulVec_mulVec, pow_succ', mul_assoc]
      exact (hContract _ (mk k w hz)).trans (mul_le_mul_of_nonneg_left ih (by norm_num))
  have p1 : 0 < w ⬝ᵥ Q *ᵥ w + 1 := add_pos_of_nonneg_of_pos (pos w) one_pos
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (div_pos c0 p1) (show (2⁻¹ : ℝ) < 1 by norm_num)
  have lt := not_le.1 fun h => ((hIterBound k).trans_lt ((lt_div_iff₀ p1).1 hk)).not_ge (hc _ h)
  have hCoeffEq : ∀ i, (B ^ k *ᵥ w) i = ((A ^ k *ᵥ z) i : ℤ) := fun i => by
    rw [hB, ← hw, show A.map (Int.cast : ℤ → ℝ) ^ k = (A ^ k).map (Int.castRingHom ℝ) from
      (map_pow (Int.castRingHom ℝ).mapMatrix A k).symm]
    exact ((Int.castRingHom ℝ).map_mulVec (A ^ k) z i).symm
  rw [e1, nil' k w hz (funext fun i => ?_), smul_zero, add_zero]
  have := (norm_le_pi_norm _ i).trans_lt lt
  rw [hCoeffEq, Real.norm_eq_abs, ← Int.cast_abs, ← Int.cast_one, Int.cast_lt, Int.abs_lt_one_iff] at this
  rw [hCoeffEq, this, Int.cast_zero, Pi.zero_apply]

theorem level_three_stabilizer_fixes_lie_center_of_inputs (lv : F.CanonicalHeights2) (overflow_le_bucket_capacity : F.SpecialLieStructure) (minLie : F.MinimalLieDomainProperties) (map_arithmeticAction2 : F.LieDomainTransportByIsomorphism) : F.hTwoLeC := by
  intro D U y β hβ t e
  obtain ⟨a, cg⟩ := ((lv D 3).1 β).1 hβ
  obtain ⟨n1, hFixSpec, -, -, t1⟩ := map_arithmeticAction2 D D _ U y ((lv D 3).2 β a) t.1
  rw [PrimeFiltrationFamily.realMatrix_evalPolynomial_eq_cast, e] at hFixSpec
  have hMapEq : U.map (castMap2 β).mulVecLin = U :=
    le_antisymm (((minLie D _ _).2 (t1 t)).2.2 U y t.1 hFixSpec.ge) (((minLie D U y).2 t).2.2 _ _ n1 hFixSpec.le)
  refine ⟨hMapEq, fun z hz => ?_⟩
  have hm : harm D.L (hgZero2 ℝ β) := cast_matrix_intertwines_ad a
  have gi := cast_integral_matrix_inv_products (R := ℝ) β
  have arithmetic_action_of_mem : ∀ v, act2 β v = hgZero2 ℝ β *ᵥ v := fun _ => rfl
  have hW : ∀ v ∈ project2 (D.lieCenter U), hgZero2 ℝ β *ᵥ v ∈ project2 (D.lieCenter U) := fun v hWitness => mem_realSpan_centralizer_iff.2 fun x hx => by
    rw [← hMapEq, map_real_span_mem] at hx
    obtain ⟨x', h', rfl⟩ := hx
    rw [mulVecLin_apply, PrimeFiltrationFamily.realMatrix_evalPolynomial_eq_cast, arithmetic_action_of_mem, ← hm.monoElt, mem_realSpan_centralizer_iff.1 hWitness x' h', mulVec_zero]
  have hCompProp := (overflow_le_bucket_capacity D U y t.1).2.2.2.1
  have d : hgZero2 ℝ β *ᵥ y - y ∈ project2 U := (e.le ⟨y, PrimeFiltrationFamily.mem_own_lie_domain t.1.1, rfl⟩).2
  have hAdEq : ∀ v ∈ project2 (D.lieCenter U), ad D.L ℝ (hgZero2 ℝ β *ᵥ y) *ᵥ v = ad D.L ℝ y *ᵥ v := fun v hWitness => by
    rw [← sub_eq_zero, ← sub_mulVec, ← ad_sub, mem_realSpan_centralizer_iff.1 hWitness _ d]
  have hCommute : ∀ v ∈ project2 (D.lieCenter U), twistMatrix D.L y *ᵥ hgZero2 ℝ β *ᵥ v = hgZero2 ℝ β *ᵥ twistMatrix D.L y *ᵥ v := fun v hWitness => by
    simp only [twistMatrix, add_mulVec, one_mulVec, smul_mulVec, sq, ← mulVec_mulVec, mulVec_add, mulVec_smul]
    rw [hm.monoElt, hm.monoElt, hAdEq _ (hW v hWitness), hAdEq _ (PrimeFiltrationFamily.ad_mulVec_mem_real_span hCompProp (hW v hWitness))]
  choose A hA using cg
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) z
  choose x hx using hb
  have ex : (fun i => (x i : ℝ)) = ((b : ℤ) : ℝ) • countable_algebraicClosure_rat z := funext fun i => by
    have : ((x i : ℤ) : ℚ) = ((b : ℤ) : ℚ) * z i := (hx i).trans (zsmul_eq_mul _ _)
    show ((x i : ℤ) : ℝ) = ((b : ℤ) : ℝ) * (z i : ℝ)
    exact_mod_cast this
  have k := mulVec_eq_self_of_integral_isometry (PrimeFiltrationFamily.twisted_killing_posDef t.1.1) (Matrix.of A) (β := hgZero2 ℝ β) (Matrix.ext fun i j => by
      have := congrArg (Int.cast : ℤ → ℝ) (sub_eq_iff_eq_add'.1 (hA i j))
      simpa [Matrix.one_apply, apply_ite (Int.cast : ℤ → ℝ)] using this) _ hW (fun u _ v hWitness => by
      rw [PrimeFiltrationFamily.twisted_killing_pairing_eq, PrimeFiltrationFamily.twisted_killing_pairing_eq, hCommute v hWitness, ← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, cast_matrix_preserves_killing a])
    x (ex ▸ Submodule.smul_mem _ _ (cast_mem_realSpan hz))
  rw [ex, mulVec_smul, smul_right_inj (Int.cast_ne_zero.2 (nonZeroDivisors.coe_ne_zero b)), ← arithmetic_action_of_mem, ← PrimeFiltrationFamily.realMatrix_evalPolynomial_eq_cast, realMatrix_mulVec_cast] at k
  exact funext fun i => Rat.cast_injective (α := ℝ) (congrFun k i)

end PureShimura2.TranscendenceData
