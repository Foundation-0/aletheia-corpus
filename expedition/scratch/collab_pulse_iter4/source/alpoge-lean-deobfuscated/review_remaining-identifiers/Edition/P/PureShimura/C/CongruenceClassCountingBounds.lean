/- Reading edition
Relates adapted lattice bases under change of basis, counts bounded real families up to
unit distance, and shows nearby reduced points differ by level-three congruence elements.
-/

import P.PureShimura.A.AutomorphismsFixingCellAssignments

set_option autoImplicit false
noncomputable section
namespace PureShimura2.SubdataAndModularForms.U
open Matrix PureShimura2.L
open W (realSquareMatrix reindexRat hasBoundedDenominator IsReduced2 IsTrivialOn approxClosure SubFamily isIrreducibleDatum)
open N.A (cartanInnerProduct IsZeroWeightSupported TriBits Dual weightFiltration6 SizeAtMost2 inducedMap mem_weightSubmodule_iff weightSubmodule_le_of_basis_mem weightSubmodule_antitone basis_mem_weightSubmodule_self cartanForm_smul)
open N.NilpotentOrbitDegeneration (killingBilin twistTerm expAdLinear auxHeight2 mk_eq_of_eventuallyEq isLocalThetaSystem_of_mem)
open scoped N.NilpotentOrbitDegeneration
open NormedSpace (exp)
variable {n : ℕ} {D : Datum2} {x x' y u v : Vec2 D.n ℝ} {P P' γ : IntGL D.n} {T : ℝ}

theorem controlled_approx_of_same_point (hy : y ∈ D.X) (hu : u ∈ periodPoints2 D.L) (d : 𝐐[D, y] (u - y) (u - y) < 2 / 3) : u ∈ D.X := by
  have p := mem_periods_of_mem_domain hy
  have C := height_bound_of_offdiag hy
  obtain ⟨Y, a, z, b, t, e⟩ := isActiveSlot p hu
  suffices k : z = y by
    rw [e, k]
    exact exp_ad_mem_hermitianDomain Y hy
  obtain ⟨-, e1, e2, -⟩ := a.ex p
  have hFix : twistMatrix D.L y *ᵥ z = z := t ▸ involution_mulVec_self
  have hExpEq : exp (-ad D.L ℝ Y) *ᵥ z = twistTerm D y u := by
    show _ = twistMatrix D.L y *ᵥ u
    rw [e, ← hFix, mulVec_mulVec z (exp (ad D.L ℝ Y)), e1, ← mulVec_mulVec, encoding_of_combined_input p, hFix]
  have bu : exp (-ad D.L ℝ Y) *ᵥ u = z := by rw [e, mulVec_mulVec, mul_eq_one_comm.1 (exp_mul_exp_neg _), one_mulVec]
  have hNonneg := e2.posSemidef.dotProduct_mulVec_nonneg (u - z)
  rw [← mulVec_mulVec, mulVec_sub, bu, hExpEq] at hNonneg
  replace hNonneg := hNonneg.trans_eq (mk_eq_of_eventuallyEq y (u - z) (z - twistTerm D y u)).symm
  replace hFix : twistTerm D y z = z := hFix
  have hQuadEq : 𝐐[D, y] u (twistTerm D y u) = 𝐐[D, y] z z := by
    rw [IsZeroWeightSupported.mk_eq_of_eventuallyEq, IsZeroWeightSupported.mk_eq_of_eventuallyEq, C.sq, hFix, e]
    exact congrArg _ ((all_domains D).iso Y z z)
  have hSym := C.cartanForm_theta_invariant z u
  have hQSubadd := C.norm_sub_le3 (u - y) (twistTerm D y (u - y))
  have hQSubaddUZ := C.norm_sub_le3 (u - z) (u - y)
  rw [hFix] at hSym
  rw [C.cartanForm_theta_invariant, map_sub (twistTerm D y), show twistTerm D y y = y from involution_mulVec_self, sub_sub_sub_cancel_right] at hQSubadd
  rw [sub_sub_sub_cancel_left] at hQSubaddUZ
  generalize 𝐐[D, y] (u - y) (u - y) = δ at d hQSubadd hQSubaddUZ
  have hDistLt : 𝐐[D, y] (y - z) (y - z) < 4 := by
    generalize 𝐐[D, y] (y - z) (y - z) = ε at hQSubaddUZ ⊢
    simp only [map_sub, LinearMap.sub_apply, C.cartanForm_theta_invariant, C.cartanForm_symm (twistTerm D y u) u, C.cartanForm_symm u z] at hNonneg hQSubadd hQSubaddUZ
    linarith
  refine target_matches p b t fun k => ?_
  obtain ⟨v, v0, k⟩ := exists_mulVec_eq_zero_iff.2 k
  rw [← ad_sub, add_mulVec, ofNat_mulVec, pow_two, ← mulVec_mulVec, add_comm, add_eq_zero_iff_eq_neg, ← neg_smul] at k
  have hBracketIneq := C.weightedProductSum (y - z) ⁅y - z, v⁆
  rw [show ⁅y - z, ⁅y - z, v⁆⁆ = _ from k, cartanForm_smul] at hBracketIneq
  have hMulLe := mul_le_mul_of_nonneg_left (C.weightedProductSum (y - z) v) (C.nonneg8 (y - z))
  nlinarith [mul_lt_mul_of_pos_right (mul_self_lt_mul_self (C.nonneg8 _) hDistLt) (C.cartanForm_pos v0)]

theorem homogeneous_trans {g : SquareMatrix D.n ℝ} (H : ∀ u v : Vec2 D.n ℝ, g *ᵥ ⁅u, v⁆ = ⁅g *ᵥ u, g *ᵥ v⁆) : harm D.L g := fun u =>
  mulVec_injective (funext fun v => (mulVec_mulVec v _ _).symm.trans ((H u v).trans (mulVec_mulVec v _ _)))

theorem mem_congruence_of_residue (H : harm D.L (hgZero2 ℝ γ)) (m : x ∈ D.X) (m' : hgZero2 ℝ γ *ᵥ x ∈ D.X) {M : ℕ} (c : sameValueAt M γ.1 1) : γ ∈ D.level2 M :=
  Subgroup.subset_closure ⟨⟨fun a => mulVec_injective (funext fun b => castIntVec_injective (by
      rw [← mulVec_mulVec, ← mulVec_mulVec, castVec_mulVec2, ← bracket_castIntVec, ← bracket_castIntVec, castVec_mulVec2, castVec_mulVec2]
      exact H.monoElt _ _)),
    Set.Subset.antisymm (Set.image_subset_iff.2 fun _ k => R.mulVec_mem_domain_of_translate H (cast_integral_matrix_inv_products γ).1 (mem_periods_of_mem_domain m) m' ((component_eq_domain m).ge k)) fun v k =>
      ⟨_, (component_eq_domain m).le (R.inv_mulVec_mem_domain H (cast_integral_matrix_inv_products γ).1 (mem_periods_of_mem_domain m) m' k), by rw [act2, mulVec_mulVec, (cast_integral_matrix_inv_products γ).1, one_mulVec]⟩⟩, c⟩

theorem basis_change_maps_basis (i : Fin D.n) : hgZero2 ℝ (P' * P⁻¹) *ᵥ coordinateVector2 P i = coordinateVector2 P' i := by rw [← frame_mul, inv_mul_cancel_right]
theorem basis_change_repr_eq (v : Vec2 D.n ℝ) (i : Fin D.n) : (coordinateVector2 P').repr (hgZero2 ℝ (P' * P⁻¹) *ᵥ v) i = (coordinateVector2 P).repr v i := by
  rw [basis_repr_eq_inv_mulVec, basis_repr_eq_inv_mulVec, mulVec_mulVec, ← cast_integral_matrix_mul, inv_mul_cancel_left]

theorem mem_congruence_of_close (m : x ∈ D.X) (m' : x' ∈ D.X) (h1 : ∀ i j k, (coordinateVector2 P').repr ⁅coordinateVector2 P' i, coordinateVector2 P' j⁆ k = (coordinateVector2 P).repr ⁅coordinateVector2 P i, coordinateVector2 P j⁆ k)
    (h2 : ∀ i j, P'.1 i j % 3 = P.1 i j % 3)
    (h3 : 𝐐[D, x'] (hgZero2 ℝ (P' * P⁻¹) *ᵥ x - x') (hgZero2 ℝ (P' * P⁻¹) *ᵥ x - x') < 2 / 3) : P' * P⁻¹ ∈ D.level2 3 := by
  have k : ∀ i j, hgZero2 ℝ (P' * P⁻¹) *ᵥ ⁅coordinateVector2 P i, coordinateVector2 P j⁆ = ⁅coordinateVector2 P' i, coordinateVector2 P' j⁆ := fun i j =>
    (coordinateVector2 P').ext_elem fun k => (basis_change_repr_eq _ k).trans (h1 i j k).symm
  have H : harm D.L (hgZero2 ℝ (P' * P⁻¹)) := homogeneous_trans fun u v => by
    rw [← (coordinateVector2 P).sum_repr u, ← (coordinateVector2 P).sum_repr v]
    simp only [sum_lie, lie_sum, smul_lie, lie_smul, mulVec_sum, mulVec_smul, k, basis_change_maps_basis]
  refine mem_congruence_of_residue H m (controlled_approx_of_same_point m' (H.periodPoints2 (cast_integral_matrix_inv_products _).1 (mem_periods_of_mem_domain m)) h3) fun p q => ?_
  rw [Units.val_mul, ← P.mul_inv, ← sub_mul, mul_apply]
  exact Finset.dvd_sum fun k _ => Dvd.dvd.mul_right (Int.ModEq.dvd (h2 p k).symm) _

theorem exists_net_bound {A ι : Type} [Fintype ι] (f : A → ι → ℝ) {N : ι → ℝ} (hPos13 : ∀ i, 0 ≤ N i) (h : ∀ a i, |f a i| ≤ N i) :
    ∃ s : Finset A, (s.card : ℝ) ≤ ∏ i, (2 * N i + 3) ∧ ∀ a, ∃ a' ∈ s, ∀ i, |f a' i - f a i| < 1 := by
  classical
  rcases isEmpty_or_nonempty A with _ | _
  · exact ⟨∅, Nat.cast_zero.trans_le (Finset.prod_nonneg fun i _ => by linarith [hPos13 i]), fun a => isEmptyElim a⟩
  refine ⟨(Fintype.piFinset fun i => Finset.Icc (-(⌈N i⌉₊ : ℤ)) ⌈N i⌉₊).image (Function.invFun fun a i => ⌊f a i⌋),
    (Nat.cast_le.2 Finset.card_image_le).trans ?_, fun a => ⟨_, Finset.mem_image_of_mem _ (Fintype.mem_piFinset.2 fun i => ?_),
      fun i => Int.abs_sub_lt_one_of_floor_eq_floor (congrFun (Function.invFun_eq (f := fun a i => ⌊f a i⌋) ⟨a, rfl⟩) i)⟩⟩
  · rw [Fintype.card_piFinset, Nat.cast_prod]
    gcongr with i
    rw [Int.card_Icc, show ((⌈N i⌉₊ : ℤ) + 1 - -⌈N i⌉₊).toNat = 2 * ⌈N i⌉₊ + 1 by omega]
    push_cast
    linarith [Nat.ceil_lt_add_one (hPos13 i)]
  · have := abs_le.1 ((h a i).trans (Nat.le_ceil _))
    exact Finset.mem_Icc.2 ⟨Int.le_floor.2 (by exact_mod_cast this.1), by exact_mod_cast (Int.floor_le _).trans this.2⟩

theorem int_eq_of_abs_sub_lt_one {a b : ℝ} (p : ∃ m : ℤ, a = m) (q : ∃ m : ℤ, b = m) (h : |a - b| < 1) : a = b := by
  obtain ⟨⟨a, rfl⟩, b, rfl⟩ := And.intro p q
  have : |a - b| < 1 := by exact_mod_cast h
  rw [sub_eq_zero.1 (Int.abs_lt_one_iff.1 this)]
theorem exists_fourth_roots (t : 2 ≤ T) {r : ℝ} {i j : ℕ} (h : r ^ 2 ≤ T ^ i) (l : i ≤ j) : |r| ≤ T ^ j :=
  abs_le.2 (abs_le_of_sq_le_sq' (h.trans ((pow_le_pow_of_le6 t (by omega)).trans_eq (pow_mul T j 2))) (by positivity))
theorem sq_le_pow_double (t : 2 ≤ T) {r : ℝ} {i : ℕ} (z : 0 ≤ r) (h : r ≤ T ^ i) : r ^ 2 ≤ T ^ (i + i) := (pow_two r).trans_le (mul_le_pow_add5 t h h z)
theorem box_count_le_pow (t : 2 ≤ T) (i : ℕ) {k l : ℕ} (h : k ≤ l) : (2 * T ^ i + 3) ^ k ≤ T ^ ((i + 3) * l) := by
  have a : 1 ≤ T ^ i := one_le_pow₀ (by linarith)
  have b : 2 ^ 3 ≤ T ^ 3 := pow_le_pow_left₀ zero_le_two t 3
  refine (pow_le_pow_left₀ (by positivity) (show _ ≤ T ^ (i + 3) by rw [pow_add]; nlinarith) k).trans ?_
  rw [← pow_mul]
  exact pow_le_pow_of_le6 t (Nat.mul_le_mul_left _ h)

theorem quadForm_sub_le (m : x ∈ D.X) {A : ℝ} (hANonneg13 : 0 ≤ A) {R : Fin D.n → ℝ} (h : ∀ i, |R i * (coordinateVector2 P).repr u i - R i * (coordinateVector2 P).repr v i| < 1)
    (k : ∀ i, D.n ^ 2 * 𝐐[D, x] (coordinateVector2 P i) (coordinateVector2 P i) ≤ A * R i ^ 2) : 𝐐[D, x] (u - v) (u - v) ≤ A ∧ 𝐐[D, x] (v - u) (v - u) ≤ A := by
  refine (and_iff_left_of_imp fun a => ?_).2 ((quadratic_bound m (P := P) (A := A / D.n ^ 2) fun i => ?_).trans ?_)
  · rwa [← neg_sub, ← neg_one_smul ℝ, cartanForm_smul, neg_one_sq, one_mul]
  · have := (sq_lt_one_iff_abs_lt_one _).2 (h i)
    rw [le_div_iff₀ (pow_pos (Nat.cast_pos.2 i.pos) 2), map_sub, Finsupp.sub_apply]
    nlinarith [mul_le_mul_of_nonneg_left (k i) (sq_nonneg ((coordinateVector2 P).repr u i - (coordinateVector2 P).repr v i)),
      mul_le_mul_of_nonneg_left this.le hANonneg13]
  · by_cases z : (D.n : ℝ) ^ 2 = 0
    · rwa [z, zero_mul]
    · exact (mul_div_cancel₀ _ z).le

theorem BoundedSubdatumReduction.projective_chart_result_of_embedding (s : BoundedSubdatumReduction D x P T) (l : D.n ≤ n) {j : ℕ} (h : 𝐐[D, x] v v ≤ T ^ j) (i : Fin D.n) :
    (coordinateVector2 P).repr v i ^ 2 ≤ T ^ (j + hIdem4 n) := (U.projective_chart_result_of_embedding s.1 v i).trans (mul_le_pow_add5 s.2.1 h ((s.dualValuation l).2 i) ((height_bound_of_offdiag s.1).nonneg8 _))
theorem BoundedSubdatumReduction.one2 (s : BoundedSubdatumReduction D x P T) (i : Fin D.n) : 𝐐[D, x] (coordinateVector2 P i) (coordinateVector2 P i) ≤ T ^ 1 := (s.2.2 i).trans_eq (pow_one T).symm
theorem BoundedSubdatumReduction.point2 (s : BoundedSubdatumReduction D x P T) (l : D.n ≤ n) (j : ℕ) (i : Fin D.n) : (T ^ j * (coordinateVector2 P).repr x i) ^ 2 ≤ T ^ (j + j + (n + hIdem4 n)) :=
  (mul_pow _ _ 2).trans_le (mul_le_pow_add5 s.2.1 (sq_le_pow_double s.2.1 (pow_nonneg (by linarith [s.2.1]) j) le_rfl)
    (s.projective_chart_result_of_embedding l ((hodge_self_le_dim (mem_periods_of_mem_domain s.1)).trans (natCast_le_pow2 l s.2.1)) i) (sq_nonneg _))
theorem dim_sq_mul_le_pow (l : D.n ≤ n) (t : 2 ≤ T) {q : ℝ} (z : 0 ≤ q) (h : q ≤ T ^ 1) : D.n ^ 2 * q ≤ T ^ (n + n + 1) :=
  mul_le_pow_add5 t (sq_le_pow_double t (Nat.cast_nonneg _) (natCast_le_pow2 l t)) h z

def e2 (n : ℕ) : ℕ := (hIdem4 n + 3 * n + 2 + 3) * (3 * (n * (n * n)))
theorem weightLevelSet (l : D.n ≤ n) (t : 2 ≤ T) {A ι : Type} [Fintype ι] (x : A → Vec2 D.n ℝ) (P : A → IntGL D.n) (s : ∀ a, BoundedSubdatumReduction D (x a) (P a) T)
    (f : A → ι → ℝ) {N : ι → ℝ} (hPos13 : ∀ i, 0 ≤ N i) (h : ∀ a i, |f a i| ≤ N i) : ∃ S : Finset A,
      (S.card : ℝ) ≤ T ^ e2 n * ∏ i, (2 * N i + 3) ∧ ∀ a, ∃ a' ∈ S, P a' * (P a)⁻¹ ∈ D.level2 3 ∧ ∀ i, |f a' i - f a i| < 1 := by
  refine (exists_net_bound (ι := (Fin 3 × Fin D.n × Fin D.n × Fin D.n) ⊕ ι) (fun a => Sum.elim (fun p =>
    ![(coordinateVector2 (P a)).repr ⁅coordinateVector2 (P a) p.2.1, coordinateVector2 (P a) p.2.2.1⁆ p.2.2.2, ((P a).1 p.2.1 p.2.2.1 % 3 : ℤ),
      T ^ (n + 1) * (coordinateVector2 (P a)).repr (x a) p.2.1] p.1) (f a)) (N := Sum.elim (fun _ => T ^ (hIdem4 n + 3 * n + 2)) N)
    (Sum.forall.2 ⟨fun _ => pow_nonneg (by linarith) _, hPos13⟩) fun a => Sum.forall.2 ⟨fun ⟨c, i, j, k⟩ => ?_, h a⟩).imp fun S =>
      And.imp (le_trans' ?_) (forall_imp fun a => Exists.imp fun a' => And.imp_right fun k => ⟨?_, fun i => k (.inr i)⟩)
  · have C := height_bound_of_offdiag (s a).1
    fin_cases c
    · exact exists_fourth_roots t ((s a).projective_chart_result_of_embedding l ((C.weightedProductSum _ _).trans (mul_le_pow_add5 t ((s a).one2 i) ((s a).one2 j) (C.nonneg8 _))) k) (by omega)
    · have : |(P a).1 i j % 3| ≤ 2 := abs_le.2 (by omega)
      exact le_trans (b := 2) (show |(((P a).1 i j % 3 : ℤ) : ℝ)| ≤ 2 by exact_mod_cast this)
        (t.trans (le_self_pow₀ (by linarith) (by omega)))
    · exact exists_fourth_roots t ((s a).point2 l _ i) (by omega)
  · rw [Fintype.prod_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, Finset.prod_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
    exact mul_le_mul_of_nonneg_right (box_count_le_pow t _ (by gcongr)) (Finset.prod_nonneg fun i _ => by linarith [hPos13 i])
  · refine mem_congruence_of_close (s a).1 (s a').1 (fun i j r => int_eq_of_abs_sub_lt_one (basis_repr_int_of_mem_lattice (bracket_mem_lattice (basis_mem_lattice i) (basis_mem_lattice j)) r) (basis_repr_int_of_mem_lattice (bracket_mem_lattice (basis_mem_lattice i) (basis_mem_lattice j)) r)
      (k (.inl (0, i, j, r)))) (fun i j => Int.cast_injective (int_eq_of_abs_sub_lt_one ⟨_, rfl⟩ ⟨_, rfl⟩ (k (.inl (1, i, j, j)))))
      ((quadForm_sub_le (s a').1 (P := P a') (A := 1 / 2) (by norm_num) (R := fun _ => T ^ (n + 1)) (fun i => ?_) fun i => ?_).2.trans_lt
        (by norm_num))
    · rw [basis_change_repr_eq]
      exact k (.inl (2, i, i, i))
    · have := dim_sq_mul_le_pow l t ((height_bound_of_offdiag (s a').1).nonneg8 _) ((s a').one2 i)
      linarith [add_bound t this this, show (T ^ (n + 1)) ^ 2 = T ^ (n + n + 1 + 1) by ring]

end PureShimura2.SubdataAndModularForms.U
