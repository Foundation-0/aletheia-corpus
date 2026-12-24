/- Reading edition
Defines matrices with a positive denominator N ≤ B making all entries integral, proves
closure under transpose, products and sums, and bounds sl2 eigenvalues and Killing form
values.
-/

import P.PureShimura.C.CentralizersAndComplexifiedSubspaces

set_option autoImplicit false
noncomputable section
namespace PureShimura2.GeometricPointStabilizers.R
open Matrix Complex Module PureShimura2.L PureShimura2.LinearGroup PureShimura2.E PureShimura2.LT
open SubdataAndModularForms (hMem8)

section
variable {l m n B B' : ℕ} {ψ ψ' : weights5 m n ℂ}
def hScaled3 (B : ℕ) (ψ : weights5 m n ℂ) : Prop := ∃ N, 0 < N ∧ N ≤ B ∧ ∀ i j, IsIntegral ℤ (N * ψ i j)
theorem isIntegral_intCast3 (z : ℤ) : IsIntegral ℤ (z : ℂ) := isIntegral_algebraMap
theorem hScaled3.le (h : hScaled3 B ψ) (k : B ≤ B') : hScaled3 B' ψ := h.imp fun _ u => ⟨u.1, u.2.1.trans k, u.2.2⟩
theorem hScaled3.translateWitt (h : hScaled3 B ψ) : hScaled3 B ψᵀ := h.imp fun _ u => ⟨u.1, u.2.1, fun i j => u.2.2 j i⟩
theorem hScaled3.mul {χ : weights5 n l ℂ} : hScaled3 B ψ → hScaled3 B' χ → hScaled3 (B * B') (ψ * χ) := fun ⟨N, a, b, c⟩ ⟨N', a', b', c'⟩ =>
  ⟨N * N', Nat.mul_pos a a', Nat.mul_le_mul b b', fun i j => by
    rw [mul_apply, Finset.mul_sum]
    exact IsIntegral.sum _ fun k _ => by rw [Nat.cast_mul, mul_mul_mul_comm]; exact (c i k).mul (c' k j)⟩
theorem intCast_hasBoundedDenom_one (A : weights5 m n ℤ) : hScaled3 1 (A.map Int.cast) := ⟨1, one_pos, le_rfl, fun i j => by simpa using isIntegral_intCast3 (A i j)⟩
theorem zero_hasBoundedDenom : hScaled3 1 (0 : weights5 m n ℂ) := ⟨1, one_pos, le_rfl, fun i j => by simpa using isIntegral_zero⟩
theorem sum_hasBoundedDenom_pow {κ : Type} {s : Finset κ} {f : κ → weights5 m n ℂ} (h : ∀ i ∈ s, hScaled3 B (f i)) (b : 0 < B) (c : s.card ≤ l) :
    hScaled3 (B ^ l) (∑ i ∈ s, f i) := by
  choose! N a1 a2 a3 using h
  refine ⟨∏ i ∈ s, N i, Finset.prod_pos a1, (Finset.prod_le_pow_card _ _ _ a2).trans (Nat.pow_le_pow_right b c), fun i j => ?_⟩
  rw [Matrix.sum_apply, Finset.mul_sum]
  refine IsIntegral.sum _ fun k u => (Finset.dvd_prod_of_mem N u).elim fun c e => ?_
  rw [e, Nat.cast_mul, mul_right_comm]
  exact (a3 k u i j).mul (isIntegral_intCast3 c)
theorem rat_matrix_hasBoundedDenom (A : weights5 m n ℚ) : ∃ B, hScaled3 B (hMem8 A) := by
  obtain ⟨d, Z, -, p, e, -⟩ := exists_common_denominator_matrix A A
  exact ⟨d, d, p, le_rfl, fun i j => (show ((Z i j : ℤ) : ℂ) = d * (A i j : ℂ) by
    exact_mod_cast (show ((Z i j : ℤ) : ℚ) = d * A i j from congrFun₂ e i j)) ▸ isIntegral_intCast3 _⟩
theorem hScaled3.isBetweenAt_of_affine (h : hScaled3 B ψ') {a b : ℕ} (p : 0 < a) (e : (a : ℂ) • ψ = (b : ℂ) • ψ') : hScaled3 (B * a) ψ := h.elim fun N u =>
  ⟨N * a, Nat.mul_pos u.1 p, Nat.mul_le_mul_right a u.2.1, fun i j => by
    rw [Nat.cast_mul, mul_assoc, show a * ψ i j = b * ψ' i j from congrFun₂ e i j, mul_left_comm]
    exact (isIntegral_intCast3 b).mul (u.2.2 i j)⟩
end

variable {n n' : ℕ} {L : LieLattice2 n} {L' : LieLattice2 n'} {S : Submodule ℂ (Vec2 n ℂ)} {S' : Submodule ℂ (Vec2 n' ℂ)} {P : SquareMatrix n ℂ}
  {e : SquareMatrix n' ℂ} {A : weights5 n' n ℂ}
theorem mem_charpoly_roots_iff (M : SquareMatrix n ℂ) (z : ℂ) : z ∈ M.charpoly.roots ↔ ∃ v ≠ 0, M *ᵥ v = z • v := by
  rw [Polynomial.mem_roots M.charpoly_monic.ne_zero, Polynomial.IsRoot, eval_charpoly, ← exists_mulVec_eq_zero_iff]
  simp only [sub_mulVec, scalar_apply, diagonal_const_mulVec, sub_eq_zero, eq_comm]
theorem card_roots_charpoly_le (M : SquareMatrix n ℂ) : M.charpoly.roots.card ≤ n :=
  (Polynomial.card_roots' _).trans_eq (M.charpoly_natDegree_eq_dim.trans (Fintype.card_fin n))
theorem lt_add {x a b v : M.G L} (t : IsSl2Triple x a b) {k : ℤ} (d : v ≠ 0) (u : ⁅x, v⁆ = (k : ℂ) • v) : k < 2 * n := by
  classical
  refine lt_of_not_ge fun w => Nat.not_succ_le_self n ((Finset.card_range _).ge.trans ((Finset.card_le_card_of_injOn
    (fun i : ℕ => ((k - 2 * i : ℤ) : ℂ)) (fun i m => Multiset.mem_toFinset.2 ((mem_charpoly_roots_iff (ad L ℂ x) _).2 ?_)) fun i _ j _ e => by
      have := Int.cast_injective e; omega).trans ((Multiset.toFinset_card_le _).trans (card_roots_charpoly_le _))))
  replace m : i < n + 1 := Finset.mem_range.1 m
  induction i with
  | zero => exact ⟨v, d, u.trans (congrArg (· • v) (by simp))⟩
  | succ i ih =>
    obtain ⟨y, hYNeZero, hBracketXY⟩ : ∃ y : M.G L, y ≠ 0 ∧ ⁅x, y⁆ = ((k - 2 * i : ℤ) : ℂ) • y := ih (by omega)
    refine ⟨(⁅b, y⁆ : M.G L), fun z => ?_, show ⁅x, ⁅b, y⁆⁆ = ((k - 2 * (i + 1 : ℕ) : ℤ) : ℂ) • ⁅b, y⁆ from ?_⟩
    · obtain ⟨c, h⟩ := IsSl2Triple.HasPrimitiveVectorWith.exists_nat (t := t.symm) (μ := -((k - 2 * i : ℤ) : ℂ))
        ⟨hYNeZero, by rw [neg_lie, hBracketXY, neg_smul], z⟩
      have : -(k - 2 * i) = (c : ℤ) := by exact_mod_cast h
      omega
    · rw [leibniz_lie, t.lie_lie_smul_f ℂ, hBracketXY, neg_lie, smul_lie, lie_smul, ← neg_smul, ← add_smul]
      exact congrArg (· • _) (by push_cast; ring)
theorem degree_blockSum_ge {x a b : Vec2 n ℂ} (d : a ≠ 0) (h1 : monoElt L a b = x) (h2 : monoElt L x a = a + a) (h3 : monoElt L x b = -(b + b)) :
    ∃ m : ℕ, 0 < m ∧ m ≤ n * (2 * n) ^ 2 ∧ bounded_generated_field_properties L x x = m := by
  have t : IsSl2Triple (L := M.G L) x a b := ⟨fun (z : x = 0) => d (by
    rwa [z, monoElt, ad_zero, zero_mulVec, ← two_smul ℂ, eq_comm, smul_eq_zero_iff_right two_ne_zero] at h2), h1,
    h2.trans (two_nsmul a).symm, h3.trans (congrArg _ (two_nsmul b).symm)⟩
  have k : ∀ (z : ℂ) v, v ≠ 0 → ad L ℂ x *ᵥ v = z • v → ∃ j ≤ (2 * n) ^ 2, z ^ 2 = (j : ℕ) := fun z v v0 u => by
    obtain ⟨k, rfl⟩ := (M.integral_weight_and_shifted_vector_of_isSl2Triple (V := M.G L) t v0 u).1
    have := lt_add t v0 u
    have := lt_add t.symm (k := -k) v0 ((neg_lie _ _).trans ((congrArg _ u).trans (by
      rw [Int.cast_neg]; exact (neg_smul (k : ℂ) v).symm)))
    exact ⟨k.natAbs ^ 2, Nat.pow_le_pow_left (by omega) 2, by
      rw [← Int.cast_natCast, Nat.cast_pow, Int.natAbs_sq, Int.cast_pow]⟩
  have k' : ∀ μ ∈ (ad L ℂ x * ad L ℂ x).charpoly.roots, ∃ j ≤ (2 * n) ^ 2, μ = (j : ℕ) := fun μ u => by
    obtain ⟨z, rfl⟩ := IsAlgClosed.exists_pow_nat_eq μ two_pos
    obtain ⟨v, v0, w⟩ := (mem_charpoly_roots_iff _ _).1 u
    by_cases c : ad L ℂ x *ᵥ v + z • v = 0
    · exact neg_sq z ▸ k (-z) v v0 ((eq_neg_of_add_eq_zero_left c).trans (neg_smul z v).symm)
    · exact k z _ c (by rw [mulVec_add, mulVec_mulVec, w, mulVec_smul, smul_add, smul_smul, sq, add_comm])
  choose! j hFirstCond hSum8 using k'
  have u : (4 : ℂ) ∈ (ad L ℂ x * ad L ℂ x).charpoly.roots := (mem_charpoly_roots_iff _ _).2 ⟨a, d, by
    rw [← mulVec_mulVec, show _ *ᵥ a = _ from h2, mulVec_add, show _ *ᵥ a = _ from h2]; module⟩
  refine ⟨_, (Nat.pos_of_ne_zero fun z => by simpa [z] using hSum8 4 u).trans_le (Multiset.le_sum_of_mem (Multiset.mem_map_of_mem j u)),
    (Multiset.sum_le_card_nsmul _ _ (Multiset.forall_mem_map_iff.2 hFirstCond)).trans (Nat.mul_le_mul_right _ (by simpa using card_roots_charpoly_le _)), ?_⟩
  rw [bounded_generated_field_properties, killing_eq_trace_ad_mul, trace_eq_sum_roots_charpoly, Nat.cast_multiset_sum, Multiset.map_map]
  exact congrArg _ ((Multiset.map_id _).symm.trans (Multiset.map_congr rfl hSum8))
theorem RestIndex.compatible_weights_of_flow_estimates (h : RestIndex L S P) (s : hasBoundedSpanningSet L S) : ∃ x a b, P *ᵥ x = x ∧ P *ᵥ a = a ∧ a ≠ 0 ∧ monoElt L a b = x ∧ monoElt L x a = a + a ∧
    monoElt L x b = -(b + b) := by
  obtain ⟨𝔤, _, _, _, _, j, p, hFirstCond, hSum8, hLieWitness⟩ := h.uniform_points_of_bounds s
  obtain ⟨_, c⟩ := LieAlgebra.exists_isCartanSubalgebra_engel ℂ 𝔤
  obtain ⟨r, ⟨b⟩⟩ := exists_basis_of_isCartan c
  obtain ⟨i⟩ : Nonempty (Fin r) := not_isEmpty_iff.1 fun _ => LieAlgebra.IsSimple.non_abelian ℂ (L := 𝔤) ⟨fun x y => by
    simpa [Set.range_eq_empty] using b.span_ef.ge (LieSubalgebra.mem_top ⁅x, y⁆)⟩
  have t := b.sl2 i
  exact ⟨j (b.h i), j (b.e i), j (b.f i), by rw [← hSum8, hFirstCond], by rw [← hSum8, hFirstCond], fun z => t.e_ne_zero (by rw [← hFirstCond (b.e i), z, map_zero]),
    by rw [← hLieWitness, t.2], by rw [← hLieWitness, t.3, two_nsmul, map_add], by rw [← hLieWitness, t.4, two_nsmul, map_neg, map_add]⟩
theorem inv2 (s : hasBoundedSpanningSet L S) (s' : hasBoundedSpanningSet L' S') (h : RestIndex L S P) (h' : RestIndex L' S' e) (a1 : ∀ a b, A *ᵥ monoElt L a b = monoElt L' (A *ᵥ a) (A *ᵥ b))
    (a2 : ∀ a ∈ S, A *ᵥ a ∈ S') (a3 : ∀ b, ∃ a ∈ S, (e * A) *ᵥ a = e *ᵥ b) (d : e * A * P ≠ 0) {κ : SquareMatrix n ℂ} {κ' : SquareMatrix n' ℂ}
    (k : killingMatrix2 L ℂ * κ = 1) (k' : κ' * killingMatrix2 L' ℂ = 1) : (∀ a ∈ S, (e * A) *ᵥ a = (e * A) *ᵥ P *ᵥ a) ∧ ∃ g : weights5 n n' ℂ, g * e = g ∧
      P * g = g ∧ g * (e * A * P) = P ∧ ∃ m m' : ℕ, 0 < m ∧ m ≤ n * (2 * n) ^ 2 ∧ (m : ℂ) • P = (m' : ℂ) • (g * κ' * (gᵀ * killingMatrix2 L ℂ)) := by
  have f1 : ∀ a ∈ S, ∀ b, (e * A) *ᵥ monoElt L a b = monoElt L' ((e * A) *ᵥ a) ((e * A) *ᵥ b) := fun a u b => by
    simp only [← mulVec_mulVec, a1, h'.hom s' (s'.sub _ (a2 a u))]
  have f2 : ∀ a, e *ᵥ (e * A) *ᵥ a = (e * A) *ᵥ a := fun a => by rw [← mulVec_mulVec, h'.hIdem4]
  generalize e * A = f at a3 d f1 f2
  obtain ⟨v, v0⟩ : ∃ v, f *ᵥ P *ᵥ v ≠ 0 := not_forall.1 fun z => d (ext_iff_mulVec.2 fun v => by rw [← mulVec_mulVec, z, zero_mulVec])
  have hFixedKerTrivial : ∀ b, P *ᵥ b = b → f *ᵥ b = 0 → b = 0 := fun b u w => by_contra fun z => v0 (h.min (LinearMap.ker f.mulVecLin)
    (fun a u b (w : f *ᵥ b = 0) _ => (f1 a u b).trans (by rw [w, monoElt, mulVec_zero])) b w u z v)
  have hRangeContainsE : ∀ w, ∃ b, f *ᵥ P *ᵥ b = e *ᵥ w := h'.min (LinearMap.range (f.mulVecLin.comp P.mulVecLin)) (fun a u _ ⟨b, w⟩ t =>
    (a3 a).elim fun c o => ⟨monoElt L c b, show f *ᵥ P *ᵥ _ = _ by
      rw [h.mul_eq_smul_one_of_reverse s (s.sub c o.1), f1 c o.1, o.2, h'.act2 s' (s'.sub a u) t, ← w]; rfl⟩) _ ⟨v, rfl⟩ (f2 _) v0
  obtain ⟨g, g1, g2, hFGEqualsE⟩ : ∃ g : weights5 n n' ℂ, g * e = g ∧ P * g = g ∧ f * g = e := by
    choose r hr using fun i => hRangeContainsE (Pi.single i 1)
    refine ⟨P * (of r)ᵀ * e, by rw [Matrix.mul_assoc, h'.id], by rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h.id], ?_⟩
    rw [← Matrix.mul_assoc, show f * (P * (of r)ᵀ) = e from ext_of_mulVec_single fun i => by
      rw [← mulVec_mulVec, ← mulVec_mulVec, mulVec_single_one]; exact hr i, h'.id]
  have hGFPEqualsP : g * (f * P) = P := ext_iff_mulVec.2 fun w => sub_eq_zero.1 (hFixedKerTrivial _ (by
    rw [mulVec_sub, h.hIdem4, mulVec_mulVec, ← Matrix.mul_assoc, g2]) (by
    rw [mulVec_sub, mulVec_mulVec, ← Matrix.mul_assoc, hFGEqualsE, ← mulVec_mulVec, ← mulVec_mulVec, f2, sub_self]))
  have t1 : ∀ a b, bounded_generated_field_properties L ((P * κ * (fᵀ * killingMatrix2 L' ℂ * f)) *ᵥ b) a = bounded_generated_field_properties L' (f *ᵥ b) (f *ᵥ P *ᵥ a) := fun a b => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, h.haStep, bounded_generated_field_properties, killing_symm, mulVec_mulVec _ (killingMatrix2 L ℂ), k, one_mulVec, ← mulVec_mulVec,
      ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, killing_symm]
  obtain ⟨z, t2⟩ := h.exists_scalar_mul (P * κ * (fᵀ * killingMatrix2 L' ℂ * f)) fun b u => ⟨by
    rw [mulVec_mulVec, ← mul_assoc, ← mul_assoc, h.id], fun a w => s.ext fun c => by
      rw [t1, f1 a w, bounded_generated_field_properties, bounded_generated_field_properties, killing_ad_mulVec_left, killing_ad_mulVec_left, ← bounded_generated_field_properties, ← bounded_generated_field_properties, t1, ← monoElt, ← monoElt, h.mul_eq_smul_one_of_reverse s (s.sub a w), f1 a w]⟩
  have hPairingScaled : ∀ a b, bounded_generated_field_properties L' (f *ᵥ P *ᵥ b) (f *ᵥ P *ᵥ a) = z * bounded_generated_field_properties L (P *ᵥ b) a := fun a b => by
    rw [← t1, mulVec_mulVec, t2, smul_mulVec, bounded_generated_field_properties, smul_dotProduct, smul_eq_mul]
  have hKillingMatrixScaled : killingMatrix2 L' ℂ * (f * P) = z • (gᵀ * killingMatrix2 L ℂ) := Matrix.ext fun i j => by
    have := hPairingScaled (Pi.single j 1) (g *ᵥ Pi.single i 1)
    rw [mulVec_mulVec _ P, g2, mulVec_mulVec _ f, hFGEqualsE, h'.haStep, f2, bounded_generated_field_properties, bounded_generated_field_properties, ← vecMul_transpose g, ← dotProduct_mulVec] at this
    simp only [mulVec_mulVec] at this
    simp only [single_dotProduct, one_mul, mulVec_single_one] at this
    exact this
  obtain ⟨x, a, b, x1, hScaledConstantBound, hCubicBoundLeN, hDeltaLeExpBound, hNPos, hNLeT⟩ := h.compatible_weights_of_flow_estimates s
  obtain ⟨m, m1, hMRelation, hMBound⟩ := degree_blockSum_ge hCubicBoundLeN hDeltaLeExpBound hNPos hNLeT
  obtain ⟨m', -, -, hImageMBound⟩ := degree_blockSum_ge (L := L') (x := f *ᵥ x) (b := f *ᵥ b) (mt (hFixedKerTrivial a hScaledConstantBound) hCubicBoundLeN) (by rw [← f1 a (hScaledConstantBound ▸ h.le a), hDeltaLeExpBound])
    (by rw [← f1 x (x1 ▸ h.le x), hNPos, mulVec_add]) (by rw [← f1 x (x1 ▸ h.le x), hNLeT, mulVec_neg, mulVec_add])
  refine ⟨fun a u => sub_eq_zero.1 ((mulVec_sub _ _ _).symm.trans (h'.eq_zero_of_bracket_zero_on_range s' (f2 _) fun w t => (hRangeContainsE w).elim fun c o => ?_)),
    g, g1, g2, hGFPEqualsP, m, m', m1, hMRelation, ?_⟩
  · rw [← t, ← o, ← f1 _ (h.le c), monoElt, ad_mul_vec_antisymm, ad_sub, sub_mulVec, ← monoElt, h.act2 s (s.sub a u) (h.hIdem4 c), sub_self, neg_zero, mulVec_zero]
  · have := hPairingScaled x x
    rw [x1, hMBound, hImageMBound, mul_comm] at this
    rw [this, mul_smul, ← Matrix.mul_smul (g * κ'), ← hKillingMatrixScaled, Matrix.mul_assoc g, ← Matrix.mul_assoc κ', k', Matrix.one_mul, hGFPEqualsP]

variable {D : Datum2} {U : RationalSubspace D.n} {y : Vec2 D.n ℝ}
theorem complexMatrix_mul {a b c : ℕ} (A : weights5 a b ℚ) (B : weights5 b c ℚ) : hMem8 (A * B) = hMem8 A * hMem8 B := Matrix.map_mul (f := Rat.castHom ℂ)
theorem killing_mul_rat_inv_eq_one (D : Datum2) : killingMatrix2 D.L ℂ * hMem8 (killingMatrix2 D.L ℚ)⁻¹ = 1 := by
  rw [show killingMatrix2 D.L ℂ = hMem8 (killingMatrix2 D.L ℚ) from Matrix.ext fun _ _ => (Rat.cast_intCast _).symm, ← complexMatrix_mul,
    mul_nonsing_inv _ (killing_det_ne_zero D.mem).isUnit]
  exact Matrix.map_one _ Rat.cast_zero Rat.cast_one
theorem mulVec_eq_on_span_of_eq_on_rat {m : ℕ} {A B : weights5 m D.n ℂ} (h : ∀ a ∈ U, A *ᵥ hLowBound3 D.n a = B *ᵥ hLowBound3 D.n a) : ∀ a ∈ degreeBlock U, A *ᵥ a = B *ᵥ a :=
  (span_le_of_real_mem (S := LinearMap.eqLocus A.mulVecLin B.mulVecLin)).2 h
theorem exists_level_le_pow (o : D.TorsionMatrixCompatibility U y) (s : hasBoundedSpanningSet D.L (degreeBlock U)) {B : ℕ} (b : 0 < B) (h : ∀ P, RestIndex D.L (degreeBlock U) P → hScaled3 B P) :
    ∃ N ≤ B ^ D.n, D.PrimePowerOrbitLocalSpec U N := by
  obtain ⟨T, t0, t1, t2⟩ := s.exists_scaled_trace_projection
  obtain ⟨N, n1, hNCondition, hNWitness⟩ := sum_hasBoundedDenom_pow (f := id) (fun P u => h P ((t1 P).1 u)) b t0
  refine ⟨N, hNCondition, n1, fun a => ?_⟩
  obtain ⟨v, v1, v2⟩ := exists_killing_orthogonal_projection U (fun _ => PrimeFiltrationFamily.trace_form_nondegenerate o) (matrixCentralizer a)
  have e1 : ∀ x ∈ degreeBlock U, bounded_generated_field_properties D.L (hLowBound3 D.n (matrixCentralizer a - v)) x = 0 := fun x u => (toBilin'_apply' _ _ _).symm.trans
    ((span_le_of_real_mem (S := LinearMap.ker (toBilin' (killingMatrix2 D.L ℂ) _))).2 (fun c w => (toBilin'_apply' _ _ _).trans (by
      simpa [hLowBound3, killingMatrix2, mulVec, dotProduct] using congrArg (Rat.cast (K := ℂ)) (v2 c w))) u)
  have e2 : (∑ P ∈ T, id P) *ᵥ hLowBound3 D.n (matrixCentralizer a) = hLowBound3 D.n v := by
    rw [sum_mulVec, ← t2 _ (mem_degreeBlock2 v1)]
    exact Finset.sum_congr rfl fun P u => sub_eq_zero.1 ((mulVec_sub _ _ _).symm.trans (s.auxNode fun x => (((t1 P).1 u).haStep _ _).trans
      (map_sub (hLowBound3 D.n) _ _ ▸ e1 _ (((t1 P).1 u).le x))))
  have hScaledCoordsIntegral : ∀ i, ∃ z : ℤ, (z : ℚ) = N * v i := fun i => IsIntegrallyClosed.isIntegral_iff.1
    ((isIntegral_algHom_iff ((Algebra.ofId ℚ ℂ).restrictScalars ℤ) (algebraMap ℚ ℂ).injective).1
      (show IsIntegral ℤ (algebraMap ℚ ℂ (N * v i)) by
      rw [map_mul, map_natCast, show algebraMap ℚ ℂ (v i) = _ from (congrFun e2 i).symm, mulVec, dotProduct, Finset.mul_sum]
      exact IsIntegral.sum _ fun j _ => mul_assoc (N : ℂ) _ _ ▸ (hNWitness i j).mul ((congrArg _ (Rat.cast_intCast (α := ℂ) (a j))).mpr
        (isIntegral_intCast3 (a j)))))
  choose z hz using hScaledCoordsIntegral
  have hCastZEqSmul : matrixCentralizer z = (N : ℚ) • v := funext hz
  exact ⟨z, hCastZEqSmul ▸ U.smul_mem _ v1, fun x u => by rw [hCastZEqSmul, ← smul_sub, smul_dotProduct, v2 x u, smul_zero]⟩

end PureShimura2.GeometricPointStabilizers.R
