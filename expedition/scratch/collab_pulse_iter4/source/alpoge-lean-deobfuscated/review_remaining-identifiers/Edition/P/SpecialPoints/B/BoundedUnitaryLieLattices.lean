/- Reading edition
Constructs bounded rational coordinates and integral Lie lattices for trace-zero matrices
preserving a diagonal form, using bounded spanning sets and linear estimates.
-/

import P.SpecialPoints.A.AlgebraicHeightBoundsForLieOperations
import P.PureShimura.W.WeightRepresentationsOfFrames
import P.SpecialPoints.A.AckermannIterationArithmetic

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.LatticeExpressionJoinBound.BoundedMatrixModels
open PureShimura2 Matrix PureShimuraBounds2.AlgebraicHeight Submodule
open PureShimura2.Top (TriBits)
open PureShimura2.LT.M (DegreeCompatible GaloisTraceDual unitaryLieAlgebra basisLinearCombination coordMap_ratCast lie_lattice_of_rational_basis eq_sum_single)
attribute [local instance 100] LieRing.ofAssociativeRing
variable {F G : Sc} {R n r : ℕ} {L : LieLattice2 n} {ι σ τ : Type} [Fintype ι] [DecidableEq ι] {E : TriBits} {h : ι → ℂ} {J : Vec2 n ℝ}

theorem mem_span_bounded_kernel [Fintype σ] [DecidableEq σ] (g : MonotoneWithAckermannLowerBound F) (b : ScaleAtLeast65536 R) (c : Fintype.card σ ≤ R) (ψ : τ → (σ → ℚ) →+ ℂ)
    (m : ∀ t s, flagWeightsSatisfy R (ψ t (Pi.single s 1))) {x : σ → ℚ} (e : ∀ t, ψ t x = 0) :
    x ∈ span ℚ {y | (∀ t, ψ t y = 0) ∧ IsIrreducibleClosed (F R) y} := by
  have z := (K.everyAtom.bounded_integral_kernel σ R (Set.range fun t s => ψ t (Pi.single s 1)) b c (by rintro _ ⟨t, rfl⟩ k; exact m t k.1)).1
  have U : ∀ y : σ → ℚ, (∀ l ∈ Set.range fun t s => ψ t (Pi.single s 1), l ⬝ᵥ (fun i => (y i : ℂ)) = 0) ↔ ∀ t, ψ t y = 0 :=
    fun y => Set.forall_mem_range.trans (forall_congr' fun t => Eq.congr_left (by
      conv_rhs => rw [pi_eq_sum_univ' y]
      simp only [map_sum, map_rat_smul, Rat.smul_def, dotProduct, mul_comm]))
  have d0 : ((∏ i, (x i).den : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun i _ => (x i).den_nz)
  rw [← inv_smul_smul₀ d0 x]
  refine Submodule.smul_mem _ _ ((AddSubgroup.closure_le (span ℚ {y | (∀ t, ψ t y = 0) ∧ IsIrreducibleClosed (F R) y}).toAddSubgroup).2
    (fun y a => subset_span (s := {y | (∀ t, ψ t y = 0) ∧ IsIrreducibleClosed (F R) y}) ⟨(U y).1 a.1, fun i => ?_⟩)
    (z _ ((U _).2 fun t => by rw [map_rat_smul, e, smul_zero]) fun i => ?_))
  · have := (a.2 i).2
    rw [← Rat.coe_int_num_of_den_eq_one (a.2 i).1] at this ⊢
    exact of_int_cast_abs_le (le_trans (by exact_mod_cast this) (Int.ofNat_le.2 (ack_le_ground (F := F) g R (k := 1)))) (b2 (exists_model_with_given_periods (F := F) g b))
  · obtain ⟨c, e⟩ := Finset.dvd_prod_of_mem (fun i => (x i).den) (Finset.mem_univ i)
    rw [Pi.smul_apply, smul_eq_mul, e, Nat.cast_mul, mul_right_comm, Rat.den_mul_eq_num, ← Int.cast_natCast, ← Int.cast_mul]
    exact Rat.den_intCast _
theorem exists_int_eq_factorial_mul (g : MonotoneWithAckermannLowerBound F) (b : ScaleAtLeast65536 R) {q : ℚ} (h : flagWeightsSatisfy R q) : ∃ z : ℤ, (z : ℚ) = R.factorial * q ∧ |z| ≤ F R := by
  have w := (K.everyAtom.algebraic_height_properties _ _ (height_bound_map (Rat.castHom ℂ) h)).2.2.2.2.2.2 _ rfl
  obtain ⟨t, e⟩ := Nat.dvd_factorial q.den_pos w.1
  refine ⟨t * q.num, by rw [e, Nat.cast_mul, mul_right_comm, Rat.den_mul_eq_num]; push_cast; ring, ?_⟩
  rw [abs_mul, Nat.abs_cast]
  exact (mul_le_mul (Int.ofNat_le.2 (Nat.le_of_dvd R.factorial_pos (Dvd.intro_left _ e.symm))) w.2 (abs_nonneg _)
    (Int.natCast_nonneg _)).trans (by exact_mod_cast (Setup6.segmentProfile b (Setup6.toPoint2 (j := 0) b le_rfl) (Setup6.standardProductBasis le_rfl)).trans (ack_le_ground (F := F) g R))
theorem coordinate_bound_of_inverse_basis (ln : BoundedLinearSystemSolutions F) (b : ScaleAtLeast65536 R) (c : n ≤ R) (e : unitaryLieAlgebra E h ≃ₗ[ℚ] Vec2 n ℚ) (s : ∀ k, Condition R (e.symm (Pi.single k 1)).1) (N : unitaryLieAlgebra E h)
    (m : Condition R N.1) : IsIrreducibleClosed (F R) (e N) := by
  let Θ := of fun (t : ι × ι) k => (e.symm (Pi.single k 1)).1 t.1 t.2
  have M : ∀ y : Vec2 n ℚ, Θ *ᵥ (fun j => (y j : ℂ)) = fun t => (e.symm y).1 t.1 t.2 := fun y => funext fun t => by
    rw [← coordMap_ratCast e y]; simp [Θ, basisLinearCombination, Fintype.linearCombination_apply, Matrix.sum_apply, mulVec, dotProduct, mul_comm]
  obtain ⟨y, u, v⟩ := (ln R _ _ Θ (fun t => N.1 t.1 t.2) ⊤ b ((Fintype.card_fin n).trans_le c) (fun t k => s k t.1 t.2)
    fun t => m t.1 t.2).2 (e N) ((M _).trans (by rw [e.symm_apply_apply]))
  rwa [← e.symm_apply_eq.1 (Subtype.ext (Matrix.ext fun p q => congrFun ((M y).symm.trans u) (p, q)) : e.symm y = N)]
theorem vector_bound_of_conjugate_images (ln : BoundedLinearSystemSolutions F) (b : ScaleAtLeast65536 R) (c : n ≤ R) (Q : DegreeCompatible L J E ι) (s : ∀ k, Condition R (Q.ρ (Pi.single k 1))) {x : Vec2 n ℂ}
    (m : ∀ σ : IsIntegralAutomorph, Condition R (Q.ρ (σ ∘ x))) : IsIrreducibleClosed (F R) x := by
  let Θ := of fun (t : IsIntegralAutomorph × ι × ι) k => t.1 (Q.ρ (Pi.single k 1) t.2.1 t.2.2)
  have M : ∀ y, Θ *ᵥ y = fun t => t.1 (Q.ρ (t.1.symm ∘ y) t.2.1 t.2.2) := fun y => funext fun t => by
    rw [eq_sum_single Q.ρ (_ ∘ y)]; simp [Θ, Matrix.sum_apply, mulVec, dotProduct, mul_comm]
  obtain ⟨y, u, v, -⟩ := ((ln R _ _ Θ (fun t => t.1 (Q.ρ (t.1.symm ∘ x) t.2.1 t.2.2)) ⊤ b ((Fintype.card_fin n).trans_le c)
    (fun t k => height_bound_map t.1.toRingHom (s k _ _)) fun t => height_bound_map t.1.toRingHom (m t.1.symm _ _)).1
      fun _ => ⟨IntermediateField.mem_top, fun _ => IntermediateField.mem_top⟩).2 x (M x)
  have : y - x = 0 := Q.inj _ fun σ => Matrix.ext fun p q => by
    have := congrFun (M (y - x)) (σ.symm, p, q)
    rw [mulVec_sub, u, M, sub_self] at this
    exact (map_eq_zero σ.symm).1 this.symm
  rwa [← sub_eq_zero.1 this]
theorem bound_f_of_e_and_reconstruction (g : MonotoneWithAckermannLowerBound F) (hJetRow : jetRowReconstruction F) (s : BoxRow R L) {A : IntSquareMatrix r} {U} (P : PureShimura2.Lie.RationalSlTwoFrame L J E A U) (i) (h : IsIrreducibleClosed R (P.e i)) :
    IsIrreducibleClosed (F^[5] R) (P.f i) := fun k => by
  have t := LT.A.degree_blockSum_ge P
  have hStarEntryProp : IsIrreducibleClosed R (star (P.e i)) := fun k => height_bound_map (starRingEnd ℂ) (h k)
  have e : ad L ℂ (ad L ℂ (P.e i) *ᵥ star (P.e i)) *ᵥ P.e i = (P.c i * 2) • P.e i := by
    rw [(P.mem i).2.2, mulVec_smul, PureShimura2.L.ad_smul, smul_mulVec, mul_smul]; exact congrArg _ (t.bracket_h_e_self i)
  have a := (hJetRow _ _ (large_growth_iterate g s.1 3) ((Fintype.card_fin n).trans_le (s.2.1.trans (up g R 0 3)))).2 _ _ _
    (matrix_height_bound_ad (F := F) g (s.mono (up g R 0 2)) (vector_height_bound_lie_bracket (F := F) g s h hStarEntryProp)) (t.e0 i) e
  have : P.f i k = (P.c i * 2)⁻¹ * (star (P.e i) k + star (P.e i) k) := by
    rw [(P.mem i).2.2, Pi.smul_apply, smul_eq_mul, ← mul_two, mul_right_comm, inv_mul_cancel_left₀ (mul_ne_zero (t.coe_coeff_ne_zero i) two_ne_zero)]
  exact this ▸ height_bound_mul (F := F) g (large_growth_iterate g s.1 4) (bounded_inv a) (alg_bound_mono (height_bound_add (F := F) g s.1 (hStarEntryProp k) (hStarEntryProp k)) (up g R 1 4))
section
variable [FiniteDimensional ℚ E] (g : MonotoneWithAckermannLowerBound F) (b : ScaleAtLeast65536 R) (c : Fintype.card ι ≤ R) (sh : IsIrreducibleClosed R h) (κ : GaloisTraceDual E) (d : κ.d ≤ R) (a : IsIrreducibleClosed R κ.a)
include g b c sh d a
theorem finrank_and_bounded_span : Module.finrank ℚ (unitaryLieAlgebra E h) ≤ F R ∧ ⊤ ≤ span ℚ {N : unitaryLieAlgebra E h | Condition (F^[5] R) N.1} := by
  let Φ : ((ι × ι) × Fin κ.d → ℚ) →+ Matrix ι ι ℂ := .mk' (fun y => of fun p q => ∑ k, (y ((p, q), k) : ℂ) * κ.a k)
    fun x y => Matrix.ext fun p q => by simp [add_mul, Finset.sum_add_distrib]
  have hPhiIterateProp : ∀ j y, IsIrreducibleClosed (F^[j] R) y → Condition (F (F^[j] R)) (Φ y) := fun j y s p q => height_bound_sum_mul (F := F) g (large_growth_iterate g b j)
    ((Finset.card_fin _).trans_le (d.trans (up g R 0 j))) (fun k => height_bound_map (Rat.castHom ℂ) (s ((p, q), k))) (a.mono (up g R 0 j))
  have on : ∀ N : unitaryLieAlgebra E h, ∃ x, Φ x = N.1 := fun N => by
    choose q _ e using fun p p' => κ.exp (N.2.1 p p')
    exact ⟨fun s => q s.1.1 s.1.2 s.2, Matrix.ext e⟩
  have cs : Fintype.card ((ι × ι) × Fin κ.d) ≤ F R := by
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin]
    exact (Setup6.segmentProfile b (Setup6.segmentProfile (j := 0) b c c) (Setup6.standardProductBasis d)).trans (ack_le_ground (F := F) g R)
  let T : Option (ι × ι) → Matrix ι ι ℂ →+ ℂ := fun t => t.elim (traceAddMonoidHom ι ℂ) fun p =>
    .mk' (fun N => (Nᴴ * diagonal h + diagonal h * N) p.1 p.2) fun M N => by
      rw [conjTranspose_add, add_mul, mul_add, add_add_add_comm]; rfl
  refine ⟨(Submodule.finrank_mono (s := (unitaryLieAlgebra E h).toSubmodule) (t := LinearMap.range Φ.toRatLinearMap) fun N m => on ⟨N, m⟩).trans
    ((LinearMap.finrank_range_le _).trans ((Module.finrank_fintype_fun_eq_card ℚ).trans_le cs)), fun N _ => ?_⟩
  obtain ⟨x, e⟩ := on N
  have l := mem_span_bounded_kernel g (large_growth_iterate g b 3) (cs.trans (up g R 1 3)) (fun t => (T t).comp Φ) (fun t s => by
    have u := hPhiIterateProp 0 _ (height_bound_single_one b s)
    have v := sh.mono (self_le_ground (F := F) g R)
    rcases t with _ | p
    · exact alg_bound_mono (height_bound_sum (F := F) g (exists_model_with_given_periods (F := F) g b) (c.trans (self_le_ground (F := F) g R)) fun i _ => u i i) (up g R 2 3)
    · show flagWeightsSatisfy _ (((Φ (Pi.single s 1))ᴴ * diagonal h) p.1 p.2 + (diagonal h * Φ (Pi.single s 1)) p.1 p.2)
      rw [mul_diagonal, diagonal_mul]
      exact height_bound_add (F := F) g (large_growth_iterate g b 2) (height_bound_mul (F := F) g (exists_model_with_given_periods (F := F) g b) (height_bound_map (starRingEnd ℂ) (u _ _)) (v _)) (height_bound_mul (F := F) g (exists_model_with_given_periods (F := F) g b) (v _) (u _ _)))
    (x := x) fun t => by
      rw [AddMonoidHom.comp_apply, e]
      rcases t with _ | p
      exacts [N.2.2.1, congrFun₂ N.2.2.2 p.1 p.2]
  obtain ⟨N', m, e'⟩ := (span_le (p := ((span ℚ {N : unitaryLieAlgebra E h | Condition (F^[5] R) N.1}).map (unitaryLieAlgebra E h).toSubmodule.subtype).comap
    Φ.toRatLinearMap)).2 (fun y u => ⟨⟨Φ y, fun p q => show ∑ k, (y ((p, q), k) : ℂ) * κ.a k ∈ E from
      sum_mem fun k _ => mul_mem (SubfieldClass.ratCast_mem E _) (κ.mem k).1,
      u.1 none, Matrix.ext fun p q => u.1 (some (p, q))⟩, subset_span (hPhiIterateProp 4 y u.2), rfl⟩) l
  exact (Subtype.ext (e'.trans e) : N' = N) ▸ m
theorem exists_bounded_unitary_lie_lattice (ln : BoundedLinearSystemSolutions F) : ∃ (n : ℕ) (L : LieLattice2 n) (e : unitaryLieAlgebra E h ≃ₗ[ℚ] Vec2 n ℚ), (∀ x y, e ⁅x, y⁆ = ad L ℚ (e x) *ᵥ e y) ∧
    BoxRow (F^[10] R) L ∧ ∀ k, Condition (F^[10] R) (e.symm (Pi.single k 1)).1 := by
  obtain ⟨f, sp⟩ := finrank_and_bounded_span g b c sh κ d a
  obtain ⟨β, s⟩ : ∃ β : Module.Basis (Fin (Module.finrank ℚ (unitaryLieAlgebra E h))) ℚ (unitaryLieAlgebra E h), ∀ k, Condition (F^[5] R) (β k).1 :=
    ⟨(Module.Basis.ofSpan sp).reindex ((Module.Basis.ofSpan sp).indexEquiv (Module.finBasis ℚ _)), fun k => by
      rw [Module.Basis.reindex_apply]; exact Module.Basis.ofSpan_subset sp ⟨_, rfl⟩⟩
  have e1 : ∀ k, β.equivFun.symm (Pi.single k 1) = β k := fun k => by simp [Pi.single_apply]
  have m := fun i j => matrix_height_bound_mul (F := F) g (large_growth_iterate g b 5) (c.trans (up g R 0 5)) (s i) (s j)
  choose t t1 t2 using fun p : _ × _ × _ => exists_int_eq_factorial_mul (F := F) g (large_growth_iterate g b 8) (coordinate_bound_of_inverse_basis (F := F) ln (large_growth_iterate g b 7) (f.trans (up g R 1 7)) β.equivFun
    (fun k => (e1 k).symm ▸ (s k).mono (up g R 5 7)) ⁅β p.1, β p.2.2⁆ (fun i j => height_bound_sub (F := F) g (large_growth_iterate g b 6) (m _ _ i j) (m _ _ i j)) p.2.1)
  obtain ⟨L, e, he, cl, hLieMapSpec⟩ := lie_lattice_of_rational_basis (LinearMap.mk₂ ℚ (fun x y : unitaryLieAlgebra E h => ⁅x, y⁆) add_lie smul_lie lie_add lie_smul)
    (fun x y => (lie_skew x y).symm) (fun x y z => (lie_lie x y z).symm) β (Nat.cast_ne_zero.2 (F^[8] R).factorial_ne_zero) t t1
  refine ⟨_, L, e, he, ⟨large_growth_iterate g b 10, f.trans (up g R 1 10), fun i k j => cl i k j ▸ (t2 _).trans (Int.ofNat_le.2 (up g R 9 10))⟩,
    fun k p q => ?_⟩
  rw [hLieMapSpec]
  show flagWeightsSatisfy _ (((F^[8] R).factorial : ℚ) • (β k).1 p q)
  rw [Rat.smul_def, Rat.cast_natCast, ← Int.cast_natCast]
  exact height_bound_mul (F := F) g (large_growth_iterate g b 9) (of_int_cast_abs_le ((Nat.abs_cast _).trans_le (Int.ofNat_le.2 ((Setup6.toPoint2 (j := 0) (large_growth_iterate g b 8) le_rfl).trans (ack_le_ground (F := F) g _))))
    (b2 (large_growth_iterate g b 9))) (alg_bound_mono (s k p q) (up g R 5 9))
end
theorem matrix_model_of_lattice_and_rep_bounds (h : DominatesIterates F G) (ln : BoundedLinearSystemSolutions F) (hJetRow : jetRowReconstruction F) (kt : BoundedNumberFieldAndConjugates F) (shifted_power_root_bound : boundedAbelianWeightRepresentation F) : NonabelianReduction G := fun D E r A P R s cm sp z hzSpec => by
  have g := h.1
  obtain ⟨t, ne, Q, c, sh, hQSpec⟩ := shifted_power_root_bound D E r A P R s cm sp hzSpec
  obtain ⟨_, -, ⟨κ, d, a, -⟩, -⟩ := kt R E s.1 sp.1
  have p := ne.card_pos
  obtain ⟨Q', e1, e2⟩ := Q.blockDiagonal_rep (Fintype.equivFinOfCardEq (α := t × Fin 3) (n := t.card * 3 - 1 + 1) (by simp; omega)).symm
  have b := large_growth_iterate g s.1
  have c' : Fintype.card (Fin (t.card * 3 - 1 + 1)) ≤ F^[2] R := by
    rw [Fintype.card_fin, Nat.sub_add_cancel (by omega)]
    exact (Setup6.segmentProfile (j := 0) (b 1) ((Fintype.card_coe t).ge.trans c) (b2 (b 1))).trans (ack_le_ground (F := F) g _)
  have h' : IsIrreducibleClosed (F R) Q'.h := e1 ▸ fun j => sh _
  have ρ' : ∀ k, Condition (F R) (Q'.ρ (Pi.single k 1)) := fun k p q => by
    rw [e2, submatrix_apply, blockDiagonal_apply]; split_ifs; exacts [hQSpec k _ _, bounded_zero3 (b2 (b 1))]
  obtain ⟨n, L, e, he, sl, hESpec⟩ := exists_bounded_unitary_lie_lattice g (b 2) c' (h'.mono (self_le_ground (F := F) g _)) κ (d.trans (self_le_ground (F := F) g _)) (a.mono (self_le_ground (F := F) g _)) ln
  rw [← Function.iterate_add_apply] at sl hESpec
  obtain ⟨α, pt, hAlphaSpec, P', ⟨hPProp, mu⟩, Q'', h2, hQAux, k, v⟩ := Q'.realize_typeA_frame cm (by omega) z e he
  have hEvaluationProp := fun x m => (vector_bound_of_conjugate_images (F := F) ln (b 12) sl.2.1 Q'' (x := x) (fun k => by
    rw [hQAux, basisLinearCombination, Fintype.linearCombination_apply_single, one_smul]; exact hESpec k) m).mono (Function.iterate_succ_apply' F 12 R).ge
  have sα : Condition (F^[13] R) α := fun i l => bound_of_injective_map (Rat.castHom ℂ) Rat.cast_injective (hEvaluationProp (fun i => (α i l : ℂ)) (fun σ => by
    rw [show σ ∘ (fun i => (α i l : ℂ)) = Top.U.hqMem3 ℂ α *ᵥ Pi.single l 1 from
      (funext fun _ => map_ratCast σ _).trans (mulVec_single_one (Top.U.hqMem3 ℂ α) l).symm, k]
    exact (ρ' l).mono (up g R 1 12)) i)
  have hPEntryProp : ∀ i, IsIrreducibleClosed (F^[13] R) (P'.e i) := fun i => hEvaluationProp _ fun σ p q => by
    have o : ∀ p q, flagWeightsSatisfy (F R) (Q''.ρ (P'.e i) p q) := fun p q => by
      rw [(v i).1, single_apply]; split_ifs; exacts [height_bound_one (b 1), bounded_zero3 (b2 (b 1))]
    rcases DegreeCompatible.galois_trichotomy_fixedPart σ cm (v i).2 (fun k => ((P'.mem i).2.1 k).1) with u | u | u <;> rw [u]
    · exact alg_bound_mono (o p q) (up g R 1 12)
    · rw [(eq_inv_mul_iff_mul_eq₀ (Q''.projective_height_properties p)).2 (Q''.hermitian_relation _ p q), h2]
      exact alg_bound_mono (height_bound_mul (F := F) g (b 3) (bounded_inv (alg_bound_mono (h' p) (up g R 1 3))) (height_bound_mul (F := F) g (b 2)
        (height_bound_neg (F := F) g (b 1) (height_bound_map (starRingEnd ℂ) (o q p))) (alg_bound_mono (h' q) (up g R 1 2)))) (up g R 4 12)
    · exact bounded_zero3 (b2 (b 12))
  exact ⟨⟨n, L, _, pt⟩, α, hAlphaSpec, sα.mono (h.iterate_le_dominating_scale R 13), bounded_datum_iff_lattice_and_point.2 ⟨sl.mono (h.iterate_le_dominating_scale R 12), (vector_height_bound_mul_vec (F := F) g (b 13) ((Fintype.card_fin _).trans_le
    (s.2.1.1.trans (up g R 0 13))) (sα.map (Rat.castHom ℝ)) ((bounded_datum_iff_lattice_and_point.1 s).2.mono (up g R 0 13))).mono
      ((Function.iterate_succ_apply' F 13 R).ge.trans (h.iterate_le_dominating_scale R 14))⟩, _, by omega, P', hPProp, mu, sp.1.mono (h.iterate_le_dominating_scale R 0), fun i =>
    ⟨(hPEntryProp i).mono (h.iterate_le_dominating_scale R 13), (bound_f_of_e_and_reconstruction g hJetRow (sl.mono (up g R 12 13)) P' i (hPEntryProp i)).mono
      ((Function.iterate_add_apply F 5 13 R).ge.trans (h.iterate_le_dominating_scale R 18))⟩⟩

end PureShimuraBounds2.LatticeExpressionJoinBound.BoundedMatrixModels
