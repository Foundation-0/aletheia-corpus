/- Reading edition
Transports projective addition laws along additive and field homomorphisms, normalizes
coordinates, and combines height and parameter estimates with the supplied arithmetic
hypotheses.
-/

import P.Heights.C.CanonicalHeightModelsAndEffectiveBounds
import P.Heights.N.NonarchimedeanMinorsAndUniformBounds
set_option autoImplicit false

namespace CanonicalHeights2.P.AdditionLawArithmetic
open Matrix
variable {ι T G : Type} [Fintype ι] [AddCommGroup T] [AddCommGroup G] {x : T → ι → Q} {L : BiquadraticMatrix ι}
theorem hAdmissible4 (c : ProjectiveAdditionLaw x L) (φ : G →+ T) : ProjectiveAdditionLaw (fun a => x (φ a)) L := ⟨fun _ => c.ne _, fun a b => by
  rw [map_add, map_sub]
  exact c.add _ _⟩
theorem binary_assignment_map_ring_hom (c : ProjectiveAdditionLaw x L) (s : Q →+* Q) : ProjectiveAdditionLaw (fun a => s ∘ x a) (L.map s) := ⟨fun a e => c.ne a (funext fun i => (map_eq_zero s).1 (congrFun e i)), fun a b => by
  obtain ⟨r, hrNeZero2, e⟩ := c.add a b
  refine ⟨s r, (map_ne_zero s).2 hrNeZero2, funext fun p => ?_⟩
  have u : toTensor2 (tensorPower 2 (s ∘ x a)) (tensorPower 2 (s ∘ x b)) = s ∘ toTensor2 (tensorPower 2 (x a)) (tensorPower 2 (x b)) := funext fun w => by simp only [toTensor2, tensorPower, Function.comp_apply, map_mul, map_prod]
  refine (congrArg (fun z => (L.map s *ᵥ z) p) u).trans ((RingHom.map_mulVec s L _ p).symm.trans ((congrArg s (congrFun e p)).trans ?_))
  simp only [toTensor2, Pi.smul_apply, smul_eq_mul, Function.comp_apply, map_mul]⟩
theorem norm2 {k : GroundField} {z : ι → Q} (n : z ≠ 0) (h : Corresponds k z) : ∃ y o, Support2 k y ∧ NonzeroScalarProportional z y ∧ y o = 1 := by
  obtain ⟨y, i, c, c0, rfl⟩ := h
  obtain ⟨o, u⟩ := Function.ne_iff.1 (right_ne_zero_of_smul n)
  exact ⟨(y o)⁻¹ • y, o, fun l => mul_mem (inv_mem (i o)) (i l), ⟨c * y o, mul_ne_zero c0 u, by rw [smul_smul, mul_inv_cancel_right₀ u]⟩, inv_mul_cancel₀ u⟩
theorem hb (hk : ProjectiveHeightLaws) {y : ι → Q} {o : ι} (e : y o = 1) (s : Q →+* Q) : ht (one2 (toTensor2 y (s ∘ y))) ≤ 2 * ht y := by
  have e' : (s ∘ y) o = 1 := (congrArg s e).trans (map_one s)
  refine ((hk _ _ (toTensor2 y (s ∘ y)) _).2.2.2.2.2.1 fun j => .inr ?_).trans_eq ?_
  · cases j with
    | none => exact ⟨(o, o), 1, .one, ((one_mul _).trans ((congrArg₂ (· * ·) e e').trans (one_mul 1))).symm⟩
    | some j => exact ⟨j, 1, .one, (one_mul _).symm⟩
  · rw [(hk _ _ y (s ∘ y)).2.2.2.1 (Function.ne_iff.2 ⟨o, e.trans_ne one_ne_zero⟩) (Function.ne_iff.2 ⟨o, e'.trans_ne one_ne_zero⟩), (hk _ _ y y).2.2.1, two_mul]
theorem exists_common_bound_fourth_pow_le (hSlotBound8 : TowerGrowthBounds) {c R : ℕ} (l : c + 5 ≤ R) : ∃ B : ℕ, 9 ≤ B ∧ slotDegree 1 R ≤ B ∧ slotDegree 1 (R * R) ≤ B ∧ slotDegree 3 R ≤ B ∧ ((2 * 1 + 1) ^ c * (2 * 1 + 1) ^ c) ^ 2 ≤ B ∧ B ^ 4 ≤ slotDegree 5 R := by
  obtain ⟨t1, t2, hEquivSpec, hEquivBound, -⟩ := hSlotBound8
  have a := t2 3 R
  have b := t1 1 3 R R (by omega) le_rfl
  have r : R * R ≤ slotDegree 1 R := (sq R).ge.trans ((scale2 (by omega) (Nat.le_mul_self R |>.trans' (by omega))).trans (hEquivSpec 0 R R ((Nat.le_add_right _ _).trans (t2 0 R))))
  have d := (t1 1 1 _ _ le_rfl r).trans (hEquivBound 1 1 R)
  have e := (hEquivSpec 3 R _ le_rfl).trans (t1 4 5 R R (by omega) le_rfl)
  replace d : slotDegree 1 (R * R) ≤ slotDegree 3 R := d
  generalize slotDegree 3 R = A at a b d e
  generalize slotDegree 5 R = E at e
  generalize slotDegree 1 (R * R) = a₂ at d
  generalize slotDegree 1 R = a₁ at b
  have s : A ≤ A ^ A := Nat.le_self_pow (by omega) A
  exact ⟨A ^ A, le_trans (by omega) s, b.trans s, d.trans s, s, sq_three_pow_product_le_self_pow (by omega), (pow_mul A A 4).ge.trans ((scale2 (by omega) (Nat.mul_le_mul_left A (by omega))).trans e)⟩
end CanonicalHeights2.P.AdditionLawArithmetic

open CanonicalHeights2.P.AdditionLawArithmetic Module Matrix in
theorem CanonicalHeights2.P.addition_law_arithmetic_assembly (hSlotBound8 : CanonicalHeights2.TowerGrowthBounds) (hk : CanonicalHeights2.ProjectiveHeightLaws) (ql : CanonicalHeights2.QuadraticHeightLaws) (height_bound_of_growth_and_placement : CanonicalHeights2.SpanCongruenceBound) (vanishing_on_generated_subgroup : CanonicalHeights2.BihomogeneousVanishingPropagation) (extended_group_law_consequences : CanonicalHeights2.SubgroupClosureAndRationality) (sep : CanonicalHeights2.TorsionReductionRigidity) (hEmbedding8 : CanonicalHeights2.DefiningMatrixHeightBound) (height_comparison_of_addition_law : CanonicalHeights2.CanonicalHeightComparison) (height_bound_of_tower_and_projective_laws : CanonicalHeights2.GoodReductionBound2) : CanonicalHeights2.InertiaFixesTorsionInClosure := by
  intro ι T D _ _ _ k R β x ξ τ m K G _ ρ ψ S t H i t0 j h
  obtain ⟨L, E, e, hEProp, b⟩ := hEmbedding8 ι T D k R β x ξ τ m
  obtain ⟨⟨-, hDiv⟩, hRest⟩ := height_comparison_of_addition_law ι T D k R β x ξ τ m L E e
  have g := height_bound_of_tower_and_projective_laws ι T D k R β x ξ τ m L E e
  have c := e.ResidueVector
  have hCardLe : Fintype.card ι + 5 ≤ R := (Nat.add_le_add_right (Nat.le_add_right _ β) 5).trans m.le.1
  have fd := m.fd
  have H0 : 0 ≤ H := (hk _ Unit _ 0).1.trans (j 0 Fin.elim0)
  have h0 : 0 ≤ ht (co L E) := (hk _ Unit _ 0).1
  replace b := b H j
  obtain ⟨B, s1, s2, hThreeIter, hCurveBound, hAckScale, hDominates⟩ := exists_common_bound_fourth_pow_le hSlotBound8 (c := Fintype.card ι) (R := R) hCardLe
  have ch := fun (s : Q ≃ₐ[K] Q) p => vanishing_on_generated_subgroup ι ι G _ _ _ _ 1 1 p S (hAdmissible4 c (ψ.comp (ρ s).toAddMonoidHom)) (binary_assignment_map_ring_hom (hAdmissible4 c ψ) s.toRingEquiv.toRingHom)
  generalize (2 * 1 + 1) ^ Fintype.card ι * (2 * 1 + 1) ^ Fintype.card ι = n at hAckScale ch
  generalize ht (co L E) = η at hRest g h0 b
  generalize slotDegree 3 R = a₃ at hRest g hCurveBound
  generalize slotDegree 1 R = a₁ at b s2
  generalize slotDegree 5 R = a₅ at hDominates ⊢
  have w : ∀ a ∈ AddSubgroup.closure S, (∀ s, ρ s a = a) ∧ Corresponds k (x (ψ a)) := fun a u => by
    induction u using AddSubgroup.closure_induction with
    | mem a u => exact ⟨(h a u).1, (h a u).2.1⟩
    | zero => exact ⟨fun s => map_zero _, by rw [map_zero]; exact hEProp⟩
    | add a a' _ _ p p' => exact ⟨fun s => by rw [map_add, p.1, p'.1], by rw [map_add]; exact ((extended_group_law_consequences ι T x L c).2 k e.hSupported6 _ _ p.2 p'.2).1⟩
    | neg a _ p => exact ⟨fun s => by rw [map_neg, p.1], by rw [map_neg, ← zero_sub]; exact ((extended_group_law_consequences ι T x L c).2 k e.hSupported6 _ _ hEProp p.2).2⟩
  have ws : ∀ a : boundedSignedSums S n, a.1 ∈ AddSubgroup.closure S := by
    rintro ⟨_, l, -, u, rfl⟩
    exact list_sum_mem fun a p => (u a p).elim (fun z => AddSubgroup.subset_closure z) fun z => neg_mem_iff.1 (AddSubgroup.subset_closure z)
  choose y o hyMem29 y2 hFirstOne2 using fun a : boundedSignedSums S n => norm2 (c.ne _) (w _ (ws a)).2
  have hy : ∀ a, ht (y a) ≤ n ^ 2 * t + a₃ * (η + 1) := fun a => ((hk ι ι _ 0).2.1 _ (y2 a)).ge.trans ((hRest _).trans (add_le_add
    ((ql G (fun a => canonicalHeight3 (ht ∘ x) (ψ a)) ⟨fun _ => hDiv.1 _, fun a a' => by
      simp only [map_add, map_sub]
      exact hDiv.2 _ _⟩).2.2 S n t t0 (fun a u => (h a u).2.2) _ a.2) le_rfl))
  obtain ⟨A, _, f, F, hIsometry, f1, hExtend⟩ := exists_bounded_conjugate_representatives k
  have z0 : 0 ≤ 2 * (n ^ 2 * t + a₃ * (η + 1)) := by positivity
  have sp := fun σ => height_bound_of_growth_and_placement _ (ι × ι) (F σ) (R * R) _ (fun a => toTensor2 (y a) (f σ ∘ y a)) (f1 σ).1 ((Fintype.card_prod ι ι).trans_le
    (Nat.mul_self_le_mul_self ((Nat.le_add_right _ 5).trans hCardLe))) z0 fun a => ⟨fun p => mul_mem ((f1 σ).2.2 _ (hyMem29 a p.1)).1 ((f1 σ).2.2 _ (hyMem29 a p.2)).2,
      (hb hk (hFirstOne2 a) _).trans (mul_le_mul_of_nonneg_left (hy a) zero_le_two)⟩
  generalize slotDegree 1 (R * R) = a₂ at sp hThreeIter
  obtain ⟨N, hThetaBounds, hN1, N2⟩ := exists_common_exceptional_integer g (exists_common_denominator_log_le_sum sp)
  refine ⟨N, hThetaBounds, hN1.trans ((le_trans (add_le_add le_rfl ?_) (combined_height_le_cube_mul_bound (Nat.one_le_cast.2 finrank_pos) (Nat.ofNat_le_cast.2 s1) H0 t0 h0 b
    (Nat.cast_le.2 s2) (Nat.cast_le.2 hThreeIter) (Nat.cast_le.2 hCurveBound) (Nat.cast_nonneg _) (n := n ^ 2) (by exact_mod_cast hAckScale) (by exact_mod_cast hDominates)))), fun v u e' s r a p r1 hrNeZero2 z => ?_⟩
  · refine (Finset.sum_le_card_nsmul _ _ _ fun σ _ => ?_).trans ((nsmul_eq_mul _ _).trans_le (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hIsometry) (by positivity)))
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by exact_mod_cast (f1 σ).2.1) (Nat.cast_nonneg _)) (add_nonneg z0 zero_le_one)
  obtain ⟨σ, hSigma⟩ := hExtend s.toRingEquiv.toRingHom fun c => (congrArg _ (eq_ratCast _ c)).trans ((map_ratCast _ c).trans (eq_ratCast _ c).symm)
  have hN2Spec := (N2 v u e').2 σ
  have fs : ∀ a, f σ ∘ y a = s ∘ y a := fun a => funext fun l => hSigma _ (hyMem29 a l)
  simp only [fs] at hN2Spec
  have hSpanMem : toTensor2 (x (ψ (ρ s a))) (s ∘ x (ψ a)) ∈ Submodule.span Q (Set.range fun a => toTensor2 (y a) (s ∘ y a)) := mem_span_of_dot_product_annihilator fun φ d => (dot_product_fin_one_monomials φ _).symm.trans (z 1 _ fun a' l =>
    (dot_product_fin_one_monomials φ _).trans ((dot_product_fin_one_tensor_monomials φ (x (ψ (ρ s a'))) (s ∘ x (ψ a'))).symm.trans (ch s _ (fun a' l => (dot_product_fin_one_tensor_monomials φ (x (ψ (ρ s a'))) (s ∘ x (ψ a'))).trans (by
      obtain ⟨γ, -, e⟩ := y2 ⟨a', l⟩
      replace e : x (ψ a') = γ • y ⟨a', l⟩ := e
      have : toTensor2 (x (ψ (ρ s a'))) (s ∘ x (ψ a')) = (γ * s γ) • toTensor2 (y ⟨a', l⟩) (s ∘ y ⟨a', l⟩) := by
        rw [(w a' (ws ⟨a', l⟩)).1, e]
        funext q
        show γ * y _ q.1 * s (γ * y _ q.2) = γ * s γ * (y _ q.1 * s (y _ q.2))
        rw [map_mul, mul_mul_mul_comm]
      exact (congrArg (φ ⬝ᵥ ·) this).trans ((dotProduct_smul _ _ _).trans (smul_eq_zero_of_right _ (d _))))) a' l)))
  have nz : toTensor2 (x (ψ (ρ s a))) (s ∘ x (ψ a)) ≠ 0 := (Function.ne_iff.1 (c.ne (ψ (ρ s a)))).elim fun l p => (Function.ne_iff.1 (c.ne (ψ a))).elim fun l' p' =>
    Function.ne_iff.2 ⟨(l, l'), mul_ne_zero p ((map_ne_zero s).2 p')⟩
  refine i (sub_eq_zero.1 (m.inj _ _ (sep ι T x L v r _ _ c u (N2 v u e').1 r1 (by rw [← map_sub, ← map_nsmul, smul_sub, ← map_nsmul, hrNeZero2, map_zero, sub_zero, map_zero])
    fun l l' => minor_lt_of_twisted_minor_lt (s := s.toRingEquiv.toRingHom) u p (c.ne _) (c.ne _) (hN2Spec (l, l') (l', l) (fun a d => ?_) _ hSpanMem nz))))
  have d' : ∀ l, v (y a l) ≤ 1 := fun l => by simpa only [toTensor2, Function.comp_apply, hFirstOne2, map_one, mul_one] using d (l, o a)
  exact sym (s := s.toRingEquiv.toRingHom) u p (d' l) (d' l')
