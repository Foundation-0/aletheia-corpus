/- Reading edition
Shows casting rational matrices to real matrices respects multiplication and integer
inclusion, extracts bounded coset representatives, and combines basis and displacement
bounds to count reduced pairs polynomially in the height.
-/

import P.PureShimura.C.CongruenceClassCountingBounds

set_option autoImplicit false
noncomputable section
namespace PureShimura2.SubdataAndModularForms.U
open Matrix PureShimura2.L
open W (realSquareMatrix reindexRat hasBoundedDenominator IsReduced2 IsTrivialOn approxClosure SubFamily isIrreducibleDatum)
open N.A (cartanInnerProduct IsZeroWeightSupported TriBits Dual weightFiltration6 SizeAtMost2 inducedMap mem_weightSubmodule_iff weightSubmodule_le_of_basis_mem weightSubmodule_antitone basis_mem_weightSubmodule_self cartanForm_smul)
open N.NilpotentOrbitDegeneration (killingBilin twistTerm expAdLinear auxHeight2 mk_eq_of_eventuallyEq isLocalThetaSystem_of_mem)
open scoped N.NilpotentOrbitDegeneration
variable {n : ℕ} {D : Datum2}

theorem cast_intMatrix (γ : IntGL n) : realSquareMatrix (queryKey γ) = hgZero2 ℝ γ := Matrix.ext fun _ _ => Rat.cast_intCast _
theorem realSquareMatrix_mul2 (A B : SquareMatrix n ℚ) : realSquareMatrix (A * B) = realSquareMatrix A * realSquareMatrix B := ratMatrixToReal_mul A B

theorem exists_coset_representatives4 {Γ : Subgroup (IntGL D.n)} {Y : ℕ} (v : GradingRep D Γ Y) : ∃ R : Finset (IntGL D.n), R.card ≤ Y ∧ ∀ γ ∈ D.level2 3, ∃ δ ∈ R,
    δ ∈ D.level2 3 ∧ δ * γ ∈ Γ := by
  classical
  have : Finite (D.level2 3 ⧸ Γ.subgroupOf (D.level2 3)) := Nat.finite_of_card_ne_zero v.2.1.ne'
  have := Fintype.ofFinite (D.level2 3 ⧸ Γ.subgroupOf (D.level2 3))
  exact ⟨Finset.univ.image fun q : D.level2 3 ⧸ Γ.subgroupOf (D.level2 3) => (q.out⁻¹).1,
    Finset.card_image_le.trans ((Finset.card_univ.trans Nat.card_eq_fintype_card.symm).trans_le v.2.2), fun γ m =>
    ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ (QuotientGroup.mk ⟨γ, m⟩)), Subtype.prop _,
      by simpa only [Subgroup.mem_subgroupOf, Subgroup.coe_mul] using
        QuotientGroup.eq.1 (QuotientGroup.out_eq' (s := Γ.subgroupOf (D.level2 3)) (QuotientGroup.mk ⟨γ, m⟩))⟩⟩

theorem bounded_reduction_of_basis_displacement (w : boundedBasisAndDisplacement) : forAllPeriodPoints fun c D X => 0 < c ∧ ∀ Z y, IsReduced2 D Z y → ∃ P, BoundedSubdatumReduction D y P ((X + Z + 2) ^ c) := fun n =>
  let ⟨c, w⟩ := w n
  ⟨c + 1, fun D X l s d => ⟨c.succ_pos, fun Z y k =>
    have Y : (2 : ℝ) ≤ X + Z + 2 := le_add_of_nonneg_left (by positivity)
    (w D X l s d 3 Z y k).1.imp fun P a => ⟨k.1, Y.trans (le_self_pow₀ (by linarith) c.succ_ne_zero), fun i => by
      rw [basis_eq_cast_transpose_row, ← domainPairMatrix_eq_quadForm]
      exact (a i).trans (pow_le_pow_of_le6 Y c.le_succ)⟩⟩⟩

theorem exists_finite_representative_set (l : D.n ≤ n) {T : ℝ} (t : 2 ≤ T) : ∃ s : Finset (SquareMatrix D.n ℚ × Vec2 D.n ℝ),
    (s.card : ℝ) ≤ T ^ (e2 n + (hIdem4 n + 3 * n + 4 + 3) * (3 * (n * n))) ∧ ∀ (B : ℕ) α x P, B ≤ T → D.EquivariantBasisChanges D α → hasBoundedDenominator B α →
      reindexRat α x = x → BoundedSubdatumReduction D x P T → ∃ γ ∈ D.level2 3, ∃ p ∈ s, p.1 * queryKey γ = queryKey γ * α ∧ reindexRat p.1 p.2 = p.2 ∧ approxClosure D (1 / B) p.2 (act2 γ x) := by
  classical
  obtain ⟨S, c1, c2⟩ := weightLevelSet l t (A := {p : (SquareMatrix D.n ℚ × Vec2 D.n ℝ) × IntGL D.n × ℕ // BoundedSubdatumReduction D p.1.2 p.2.1 T ∧ N.isAutomorphismMatrix D (realSquareMatrix p.1.1) ∧
      realSquareMatrix p.1.1 *ᵥ p.1.2 = p.1.2 ∧ p.2.2 ≤ T ∧ ∀ i j, (p.1.1 i j).den ∣ p.2.2}) (ι := Fin 3 × Fin D.n × Fin D.n)
    (·.1.1.2) (·.1.2.1) (·.2.1) (fun a p => ![(a.1.2.2 : ℝ), (coordinateVector2 a.1.2.1).repr ((a.1.2.2 : ℝ) • realSquareMatrix a.1.1.1 *ᵥ coordinateVector2 a.1.2.1 p.2.1) p.2.2,
      T ^ (n + 2) * (coordinateVector2 a.1.2.1).repr a.1.1.2 p.2.1] p.1) (N := fun _ => T ^ (hIdem4 n + 3 * n + 4))
    (fun _ => pow_nonneg (by linarith) _) (by
      rintro ⟨⟨⟨α, x⟩, P, q⟩, s, a, e, b, -⟩ ⟨c, i, j⟩
      have k := sq_le_pow_double t q.cast_nonneg (b.trans_eq (pow_one T).symm)
      fin_cases c
      · exact exists_fourth_roots t k (by omega)
      · have := hodge_form_aut_invariant a x (coordinateVector2 P i) (coordinateVector2 P i)
        rw [e] at this
        exact exists_fourth_roots t (s.projective_chart_result_of_embedding l ((cartanForm_smul _ _).trans_le (mul_le_pow_add5 t k (this.trans_le (s.one2 i)) ((height_bound_of_offdiag s.1).nonneg8 _))) j) (by omega)
      · exact exists_fourth_roots t (s.point2 l _ i) (by omega))
  refine ⟨S.image (·.1.1), (Nat.cast_le.2 Finset.card_image_le).trans (c1.trans ?_), fun B α x P b a ⟨q, q0, hQLeB, d⟩ e s => ?_⟩
  · simp only [Finset.prod_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
    exact mul_le_pow_add5 t le_rfl (box_count_le_pow t _ (by gcongr)) (by positivity)
  obtain ⟨⟨⟨⟨α', x'⟩, P', q'⟩, s', a', e', b', d'⟩, m, v, k⟩ := c2 ⟨((α, x), P, q), s, (rational_aut_has_family_property a).1, e, (Nat.cast_le.2 hQLeB).trans b, d⟩
  dsimp only at v
  have r := congruence_has_family_property v
  refine ⟨_, v, _, Finset.mem_image_of_mem _ m, Matrix.map_injective (Rat.cast_injective (α := ℝ)) ((realSquareMatrix_mul2 _ _).trans
    (.trans ?_ (realSquareMatrix_mul2 _ _).symm)), e', s'.1, (mk_eq_of_eventuallyEq _ _ _).ge.trans (quadForm_sub_le (r.2 x s.1) (P := P') (sq_nonneg _)
      (R := fun _ => T ^ (n + 2)) (fun i => ?_) fun i => ?_).1⟩
  · rw [cast_intMatrix]
    refine toLin'.injective ((coordinateVector2 P).ext fun i => (coordinateVector2 P').ext_elem fun j => ?_)
    have hCastQEq : (q' : ℝ) = q := int_eq_of_abs_sub_lt_one ⟨q', rfl⟩ ⟨q, rfl⟩ (k (0, i, j))
    have hEntryEq := int_eq_of_abs_sub_lt_one (basis_repr_int_of_mem_lattice (cleared_rat_matrix_mulVec_mem d' (basis_mem_lattice i)) j) (basis_repr_int_of_mem_lattice (cleared_rat_matrix_mulVec_mem d (basis_mem_lattice i)) j) (k (1, i, j))
    simp only [map_smul, Finsupp.smul_apply, smul_eq_mul, hCastQEq] at hEntryEq
    simp only [toLin'_apply, ← mulVec_mulVec, basis_change_maps_basis, basis_change_repr_eq]
    exact mul_left_cancel₀ (Nat.cast_ne_zero.2 q0.ne') hEntryEq
  · rw [act2, basis_change_repr_eq]
    exact k (2, i, i)
  · have hCastBPos : (0 : ℝ) < B := Nat.cast_pos.2 (q0.trans_le hQLeB)
    rw [← basis_change_maps_basis (P := P), hodge_form_aut_invariant r.1, one_div, inv_pow, le_inv_mul_iff₀ (pow_pos hCastBPos 2), ← pow_mul]
    exact (mul_le_pow_add5 t (sq_le_pow_double t hCastBPos.le (b.trans_eq (pow_one T).symm)) (dim_sq_mul_le_pow l t ((height_bound_of_offdiag s.1).nonneg8 _) (s.one2 i))
      (mul_nonneg (sq_nonneg _) ((height_bound_of_offdiag s.1).nonneg8 _))).trans (pow_le_pow_of_le6 t (by omega))

theorem left_independent_input_proof (w : boundedBasisAndDisplacement) : SmallPointGapAndCounting := fun n => by
  classical
  obtain ⟨c, w⟩ := bounded_reduction_of_basis_displacement w n
  refine ⟨1 + c * (e2 n + (hIdem4 n + 3 * n + 4 + 3) * (3 * (n * n))), fun D X l s d Γ Y B v => ?_⟩
  obtain ⟨c0, w⟩ := w D X l s d
  have x0 : (0 : ℝ) ≤ X := X.cast_nonneg
  have hCastBNonneg : (0 : ℝ) ≤ B := B.cast_nonneg
  have t1 : (X + B + 2 : ℝ) ≤ (X + B + 2) ^ c := le_self_pow₀ (by linarith) c0.ne'
  obtain ⟨S, c1, c2⟩ := exists_finite_representative_set l (T := (X + B + 2) ^ c) (by linarith)
  obtain ⟨R, r1, r2⟩ := exists_coset_representatives4 v
  refine ⟨(R ×ˢ S).image fun p => (queryKey p.1 * p.2.1 * queryKey p.1⁻¹, act2 p.1 p.2.2), Finset.card_image_le.trans ?_, fun α x a b e k => ?_⟩
  · rw [← pow_mul] at c1
    rw [Finset.card_product, pow_add, pow_one]
    exact Nat.mul_le_mul (by omega) (le_trans (by exact_mod_cast c1) (Nat.pow_le_pow_left (show X + B + 2 ≤ _ by omega) _))
  obtain ⟨P, u⟩ := w B x k
  obtain ⟨γ, g, p, m, e1, e2, hGammaCondition, hGammaBound⟩ := c2 B α x P (by linarith) a b e u
  obtain ⟨δ, m', g', g2⟩ := r2 γ g
  have r := congruence_has_family_property g'
  refine ⟨_, g2, _, Finset.mem_image_of_mem _ (Finset.mk_mem_product m' m), ?_, ?_, r.2 _ hGammaCondition, ?_⟩
  · show hgZero2 ℚ δ * p.1 * hgZero2 ℚ δ⁻¹ * hgZero2 ℚ (δ * γ) = hgZero2 ℚ (δ * γ) * α
    rw [mul_assoc, ← cast_integral_matrix_mul, inv_mul_cancel_left, cast_integral_matrix_mul, mul_assoc, mul_assoc]
    exact congrArg _ e1
  · show realSquareMatrix _ *ᵥ hgZero2 ℝ δ *ᵥ p.2 = hgZero2 ℝ δ *ᵥ p.2
    rw [realSquareMatrix_mul2, realSquareMatrix_mul2, cast_intMatrix, cast_intMatrix, mulVec_mulVec, mul_assoc, (cast_integral_matrix_inv_products δ).2, mul_one, ← mulVec_mulVec]
    exact congrArg _ e2
  · rw [← mk_eq_of_eventuallyEq, ← hodge_form_aut_invariant r.1, mulVec_sub] at hGammaBound
    rw [← mk_eq_of_eventuallyEq, PrimeFiltrationFamily.arithmeticAction_mul_apply]
    exact hGammaBound

theorem of_impl : pointCountingAssembly := fun _ => left_independent_input_proof

end PureShimura2.SubdataAndModularForms.U
