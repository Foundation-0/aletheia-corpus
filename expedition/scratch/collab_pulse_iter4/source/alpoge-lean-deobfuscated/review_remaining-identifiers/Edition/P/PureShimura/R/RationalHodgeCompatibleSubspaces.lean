/- Reading edition
Studies rational subspaces compatible with a real vector via the Killing pairing, bracket
spans and centers, proving decompositions, orthogonality vanishing and bounded integral
eigenvalues for scaled adjoint operators.
-/

import P.PureShimura.B.BoundedDenominatorTracesInSemisimpleBlocks
import P.PureShimura.G.GaloisDensityAndEigenvectorLemmas

set_option autoImplicit false
set_option linter.ambiguousOpen false
noncomputable section
namespace PureShimura2.BinaryPolynomial2.IsAdStable
open Matrix Complex PureShimura2.L PureShimura2.HasPermutationExpansion Polynomial Submodule
open Lie (monoElt)
open scoped ComplexOrder
variable {D : Datum2} {y : Vec2 D.n ℝ} {T U V A B : RationalSubspace D.n} {v : Vec2 D.n ℚ}

theorem killing_cast_real (u v : Vec2 D.n ℚ) : countable_algebraicClosure_rat u ⬝ᵥ killingMatrix2 D.L ℝ *ᵥ countable_algebraicClosure_rat v = ((u ⬝ᵥ killingMatrix2 D.L ℚ *ᵥ v : ℚ) : ℝ) := by
  simp [countable_algebraicClosure_rat, killingMatrix2, dotProduct, mulVec]
theorem killing_orth_realSpan {u : Vec2 D.n ℝ} (o : ∀ v ∈ V, u ⬝ᵥ killingMatrix2 D.L ℝ *ᵥ countable_algebraicClosure_rat v = 0) : ∀ w ∈ project2 V, u ⬝ᵥ killingMatrix2 D.L ℝ *ᵥ w = 0 :=
  (realSpan_le_iff (W := LinearMap.ker (dotProductBilin ℝ ℝ u ∘ₗ (killingMatrix2 D.L ℝ).mulVecLin))).2 o
theorem auxNode (h : D.TorsionMatrixCompatibility V y) {u : Vec2 D.n ℝ} (m : u ∈ project2 V) (o : ∀ v ∈ V, u ⬝ᵥ killingMatrix2 D.L ℝ *ᵥ countable_algebraicClosure_rat v = 0) : u = 0 :=
  by_contra fun n => (killing_twist_neg_definite h.1 n).ne (killing_orth_realSpan o _ (involution_mem_of_adapted h u m))
theorem eq_zero_of_killing_orthogonal5 (h : D.TorsionMatrixCompatibility V y) (m : v ∈ V) (o : ∀ w ∈ V, v ⬝ᵥ killingMatrix2 D.L ℚ *ᵥ w = 0) : v = 0 :=
  funext fun i => (Rat.cast_eq_zero (α := ℝ)).1 (congrFun (auxNode h (cast_mem_realSpan m) fun w b => by rw [killing_cast_real, o w b, Rat.cast_zero]) i)
theorem trace_zero_on_real_span (l : A ≤ V) (h : ∀ v ∈ V, (∀ a ∈ A, v ⬝ᵥ killingMatrix2 D.L ℚ *ᵥ a = 0) → v = 0) : A = V :=
  eq_of_le_of_finrank_le l ((LinearMap.finrank_le_finrank_of_injective
    (f := LinearMap.domRestrict₁₂ (Matrix.toBilin' (killingMatrix2 D.L ℚ)) V A) ((injective_iff_map_eq_zero _).2 fun v e =>
      Subtype.ext (h v v.2 fun a m => (Matrix.toBilin'_apply' _ _ _).symm.trans (LinearMap.congr_fun e ⟨a, m⟩)))).trans
    Subspace.dual_finrank_eq.le)
theorem diagonal_equalizer_stable (l : A ≤ V) (h : ∀ φ : ℝ →ₗ[ℚ] ℚ, ∀ v ∈ V, ad D.L ℚ (φ ∘ y) *ᵥ v ∈ A) :
    ∀ x ∈ D.partner y, ∀ v ∈ V, ad D.L ℚ x *ᵥ v ∈ A := by
  obtain ⟨N, n⟩ : ∃ N : RationalSubspace D.n, ∀ x, x ∈ N ↔ ∀ v ∈ V, ad D.L ℚ x *ᵥ v ∈ A :=
    ⟨⨅ v ∈ V, A.comap (ad D.L ℚ v).mulVecLin, fun x => by
      simp only [mem_iInf, mem_comap, mulVecLin_apply, ad_mul_vec_antisymm x, neg_mem_iff]⟩
  refine fun x m => (n x).1 (sInf_le (s := {U | D.Sub U ∧ y ∈ project2 U}) (a := N)
    ⟨fun a p b q => (n _).2 fun v c => ?_, mem_real_span_iff_rho_add_central.2 fun φ => (n _).2 (h φ)⟩ m)
  rw [ad_bracket_eq_commutator, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]
  exact sub_mem ((n a).1 p _ (l ((n b).1 q v c))) ((n b).1 q _ (l ((n a).1 p v c)))
theorem perm_apply_eq_of_fixes_torsion (h : ad D.L ℝ y *ᵥ countable_algebraicClosure_rat v = 0) : v ∈ D.lieCenter (D.partner y) := mem_centralizer_iff2.2 fun x m =>
  diagonal_equalizer_stable (A := ⊥) (V := ⨅ φ : ℝ →ₗ[ℚ] ℚ, LinearMap.ker (ad D.L ℚ (φ ∘ y)).mulVecLin) bot_le
    (fun φ _ c => (mem_iInf _).1 c φ) x m v
    ((mem_iInf _).2 fun φ => (functional_comp_ad_mulVec φ y v).symm.trans (by rw [h]; exact funext fun _ => map_zero φ))
theorem defectIdeal (h : D.TorsionMatrixCompatibility V y) : ∀ x ∈ D.partner y, ∀ v ∈ V, ad D.L ℚ x *ᵥ v ∈ V :=
  diagonal_equalizer_stable le_rfl fun φ v c => functional_comp_ad_mulVec φ y v ▸ mem_real_span_iff_rho_add_central.1 (h.2.2 v c) φ
theorem ad_mem_of_compatible_swap (h : D.TorsionMatrixCompatibility V y) : ∀ x ∈ D.partner y, ∀ v ∈ V, ad D.L ℚ v *ᵥ x ∈ V := fun x a v c => by
  rw [ad_mul_vec_antisymm]; exact neg_mem (defectIdeal h x a v c)
theorem left_combined_of_linear_input (hy : y ∈ D.X) (l : V ≤ D.partner y) (h : ∀ x ∈ D.partner y, ∀ v ∈ V, ad D.L ℚ x *ᵥ v ∈ V) : D.TorsionMatrixCompatibility V y :=
  ⟨hy, fun x a => h x (l a), fun v c => mem_real_span_iff_rho_add_central.2 fun φ => by
    rw [functional_comp_ad_mulVec]; exact h _ (mem_real_span_iff_rho_add_central.1 (admissible_minimal_subspace hy).2.2 φ) v c⟩
theorem ad_mem_bracketSpan {x : Vec2 D.n ℚ} (a : x ∈ V) (b : v ∈ V) : ad D.L ℚ x *ᵥ v ∈ D.shiftDerivation V := subset_span ⟨x, a, v, b, rfl⟩
theorem bracketSpan_le (s : ∀ x ∈ V, ∀ z ∈ V, ad D.L ℚ x *ᵥ z ∈ A) : D.shiftDerivation V ≤ A :=
  span_le.2 (by rintro _ ⟨x, a, z, b, rfl⟩; exact s x a z b)
theorem complexDimension2 (hy : y ∈ D.X) : D.shiftDerivation (D.partner y) ≤ D.partner y := bracketSpan_le (admissible_minimal_subspace hy).2.1
theorem compatible_bracketSpan_partner (hy : y ∈ D.X) : D.TorsionMatrixCompatibility (D.shiftDerivation (D.partner y)) y := left_combined_of_linear_input hy (complexDimension2 hy) fun _ a _ c => ad_mem_bracketSpan a (complexDimension2 hy c)
theorem eq_zero_of_bracketSpan_center (hy : y ∈ D.X) (a : v ∈ D.shiftDerivation (D.partner y)) (c : v ∈ D.lieCenter (D.partner y)) : v = 0 :=
  eq_zero_of_killing_orthogonal5 (compatible_bracketSpan_partner hy) a (bracketSpan_le (A := LinearMap.ker (dotProductBilin ℚ ℚ v ∘ₗ (killingMatrix2 D.L ℚ).mulVecLin)) fun x m z _ => by
    change v ⬝ᵥ killingMatrix2 D.L ℚ *ᵥ ad D.L ℚ x *ᵥ z = 0
    rw [← neg_eq_zero, ← killing_ad_mulVec_left, mem_centralizer_iff2.1 c x m, zero_dotProduct])
theorem compatible_inf_center (t : D.TorsionMatrixCompatibility T y) (l : T ≤ D.partner y) (h : D.TorsionMatrixCompatibility V y) : D.TorsionMatrixCompatibility (T ⊓ D.lieCenter V) y :=
  left_combined_of_linear_input h.1 (inf_le_left.trans l) fun x a v c => ⟨defectIdeal t x a v c.1, mem_centralizer_iff2.2 fun u b => by
    rw [base_scale_input, mem_centralizer_iff2.1 c.2 u b, mem_centralizer_iff2.1 c.2 _ (ad_mem_of_compatible_swap h x a u b), mulVec_zero, add_zero]⟩
theorem split (t : D.TorsionMatrixCompatibility T y) (l : T ≤ D.partner y) (h : D.TorsionMatrixCompatibility V y) (w : D.shiftDerivation V ≤ A) (w' : A ≤ T) : T ⊓ D.lieCenter V ⊔ A = T :=
  trace_zero_on_real_span (sup_le inf_le_left w') fun v m o => eq_zero_of_killing_orthogonal5 (compatible_inf_center t l h) ⟨m, mem_centralizer_iff2.2 fun u a => eq_zero_of_killing_orthogonal5 h (ad_mem_of_compatible_swap h v (l m) u a) fun z b => by
    rw [killing_ad_mulVec_left, o _ (mem_sup_right (w (ad_mem_bracketSpan a b))), neg_zero]⟩ fun w c => o w (mem_sup_left c)
theorem reduce2 (hy : y ∈ D.X) : traceOrthogonalCenter y ⊔ D.shiftDerivation (D.partner y) = D.partner y :=
  split (compatible_of_admissible (admissible_minimal_subspace hy)) le_rfl (compatible_of_admissible (admissible_minimal_subspace hy)) le_rfl (complexDimension2 hy)
theorem hConv2 (h : D.TorsionMatrixCompatibility V y) (l : V ≤ D.shiftDerivation (D.partner y)) : D.IsMinimalLie V y :=
  ⟨h, fun U' _ p => inf_eq_left.1 (trace_zero_on_real_span inf_le_left fun v m o => eq_zero_of_bracketSpan_center h.1 (l m) (perm_apply_eq_of_fixes_torsion (auxNode h (h.2.2 v m) fun w b => by
    rw [killing_ad_mulVec_left, killing_orth_realSpan (V := V ⊓ U') (fun z c => by rw [killing_cast_real, o z c, Rat.cast_zero]) _
      (realSpan_inf.ge ⟨h.2.2 w b, p ⟨h.2.2 w b, _, rfl⟩⟩), neg_zero])))⟩
theorem eq_zero_of_mem_center (h : D.TorsionMatrixCompatibility V y) (l : V ≤ D.shiftDerivation (D.partner y)) (a : v ∈ V) (c : v ∈ D.lieCenter V) : v = 0 :=
  eq_zero_of_bracketSpan_center h.1 (l a) (mem_centralizer_iff2.2 fun x m => eq_zero_of_killing_orthogonal5 h (defectIdeal h x m v a) fun u b => by
    rw [ad_mul_vec_antisymm, neg_dotProduct, killing_ad_mulVec_left, ad_mul_vec_antisymm v, mem_centralizer_iff2.1 c u b]; simp)

theorem bilinear_vanishes_on_span {M : Type} [AddCommGroup M] [Module ℂ M] (Φ : Vec2 D.n ℂ →ₗ[ℂ] Vec2 D.n ℂ →ₗ[ℂ] M)
    (h : ∀ x ∈ A, ∀ z ∈ B, Φ (permutationTags (countable_algebraicClosure_rat x)) (permutationTags (countable_algebraicClosure_rat z)) = 0) : ∀ x ∈ degreeBlock A, ∀ z ∈ degreeBlock B, Φ x z = 0 := fun _ a z b =>
  span_le_of_real_mem (W := LinearMap.ker (Φ.flip z)) (fun x a => span_le_of_real_mem (W := LinearMap.ker (Φ _)) (h x a) b) a
theorem ad_cast_mulVec4 (x z : Vec2 D.n ℚ) : ad D.L ℂ (permutationTags (countable_algebraicClosure_rat x)) *ᵥ permutationTags (countable_algebraicClosure_rat z) = permutationTags (countable_algebraicClosure_rat (ad D.L ℚ x *ᵥ z)) := by
  rw [← ad_cast_mulVec_cast, complexify_ad]; rfl
theorem coe_coeff_ne_zero {n : ℕ} : permutationTags (countable_algebraicClosure_rat (0 : Vec2 n ℚ)) = 0 := funext fun _ => by simp [permutationTags, countable_algebraicClosure_rat]
theorem stabilizer_proj_eq_of_cond_indep (h : B ≤ D.lieCenter A) : ∀ x ∈ degreeBlock A, ∀ z ∈ degreeBlock B, ad D.L ℂ x *ᵥ z = 0 :=
  bilinear_vanishes_on_span (toLin'.toLinearMap ∘ₗ adLinear D.L ℂ) fun x a z b => (ad_cast_mulVec4 x z).trans (by rw [mem_centralizer_iff2.1 (h b) x a, coe_coeff_ne_zero])
theorem embed2 (W : Condition D.n ℂ) : ∃ U : RationalSubspace D.n, ∀ x, x ∈ U ↔ permutationTags (countable_algebraicClosure_rat x) ∈ W :=
  ⟨(W.restrictScalars ℚ).comap ((Algebra.linearMap ℚ ℂ).compLeft _), fun x => by rw [complexify_ratCast2]; rfl⟩
theorem genericFiberMap (m : v ∈ U) : permutationTags (countable_algebraicClosure_rat v) ∈ degreeBlock U := complexify_mem_iff_mem_real.2 (cast_mem_realSpan m)
theorem eq_zero_of_rational_functionals {x : Vec2 D.n ℂ} (h : ∀ φ : ℂ →ₗ[ℚ] ℚ, φ ∘ x = 0) : x = 0 :=
  span_le_of_real_mem (U := ⊥) (W := ⊥) (fun x a => by rw [(mem_bot ℚ).1 a, coe_coeff_ne_zero]; rfl) (mem_rationalSpan_iff_forall_functional.2 h)

theorem polynomial_matrix_degree_bounds {ι : Type} [Fintype ι] [DecidableEq ι] {H X : Matrix ι ι ℂ} (p : H.PosDef) (e : Xᴴ * H = H * X) {c : ℕ}
    (h : ∀ (t : ℂ) v, v ≠ 0 → X *ᵥ v = t • v → ‖t‖ ≤ c ∧ ∃ k : ℤ, t = k) : residualTerm2 c X := by
  unfold residualTerm2
  generalize hq : (∏ i ∈ Finset.Icc (-c : ℤ) c, (Polynomial.X - C i : ℤ[X])) = q
  have k := aeval_pow_card_eq_zero (X := X) (p := q.map (algebraMap ℤ ℂ)) fun t v n a => by
    obtain ⟨hq2, k, rfl⟩ := h t v n a
    rw [← hq, Polynomial.map_prod, eval_prod]
    rw [Complex.norm_intCast] at hq2
    exact Finset.prod_eq_zero (i := k) (Finset.mem_Icc.2 (abs_le.1 (by exact_mod_cast hq2))) (by simp)
  rw [map_pow, aeval_map_algebraMap] at k
  have e' : (aeval X q)ᴴ * H = H * aeval X q := by
    clear hq k
    induction q using Polynomial.induction_on with
    | C a => rw [aeval_C, eq_intCast, conjTranspose_intCast, Int.cast_comm]
    | add p q a b => rw [map_add, conjTranspose_add, add_mul, mul_add, a, b]
    | monomial n a h =>
      rw [pow_succ, ← mul_assoc]
      generalize C a * Polynomial.X ^ n = r at h
      conv_rhs => rw [mul_comm r]
      rw [map_mul, map_mul, aeval_X, conjTranspose_mul, mul_assoc, h, ← mul_assoc, e, mul_assoc]
  generalize aeval X q = N at k e'
  have z : ∀ j u, N ^ j *ᵥ N *ᵥ u = 0 → N *ᵥ u = 0 := fun j => by
    induction j with
    | zero => simp
    | succ j ih => exact fun u h => by_contra fun n => (p.dotProduct_mulVec_pos n).ne' (by
        rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, e', ← mulVec_mulVec,
          ih _ (by rwa [pow_succ, ← mulVec_mulVec] at h)]; simp)
  exact toLin'.map_eq_zero_iff.1 (LinearMap.ext fun u => z _ u (by rw [k, zero_mulVec]))
theorem ad_bounded_eigen_scaled (hy : y ∈ D.X) {a b : Vec2 D.n ℝ} (haMem19 : a ∈ project2 (traceOrthogonalCenter y)) (hbMem14 : b ∈ project2 (D.shiftDerivation (D.partner y))) (e : a + b = y) :
    residualTerm2 (D.n.factorial * (1 + D.n ^ 2)) (ad D.L ℂ ((D.n.factorial : ℂ) • I • permutationTags a)) := by
  have hySpec := (admissible_minimal_subspace hy).2.2
  refine polynomial_matrix_degree_bounds (H := complexifyMatrixHom (D.twistedKillingForm y)) (posDef_complexify (mem_periodPoints2 hy).2) ?_ fun t v n h => ?_
  · have := transpose_ad_mul_twistedKilling hy a
    rw [involution_mulVec_eq, mem_realSpan_centralizer_iff.1 (realSpan_le_realSpan_iff.2 inf_le_right haMem19) y hySpec, mulVec_zero, smul_zero, add_zero] at this
    have := congrArg complexifyMatrixHom this
    rw [map_mul, map_neg, map_mul, ← conjTranspose_complexify, show complexifyMatrixHom (ad D.L ℝ a) = ad D.L ℂ (permutationTags a) from (ad_complexify a).symm] at this
    generalize complexifyMatrixHom (D.twistedKillingForm y) = H at this
    simp [ad_smul, this]
  have c : ∀ x ∈ degreeBlock (D.partner y), ad D.L ℂ x *ᵥ (I • permutationTags a) = 0 := fun x m =>
    stabilizer_proj_eq_of_cond_indep (B := traceOrthogonalCenter y) inf_le_right x m _ (smul_mem _ _ (complexify_mem_iff_mem_real.2 haMem19))
  have m : I • permutationTags y ∈ degreeBlock (D.partner y) := smul_mem _ _ (complexify_mem_iff_mem_real.2 hySpec)
  have hCubeEq : ∀ x, ad D.L ℂ (I • permutationTags y) *ᵥ ad D.L ℂ (I • permutationTags y) *ᵥ ad D.L ℂ (I • permutationTags y) *ᵥ x = ad D.L ℂ (I • permutationTags y) *ᵥ x := fun x => by
    rw [mulVec_mulVec, mulVec_mulVec, ← pow_three', ad_smul, _root_.smul_pow, ad_complex_cube (mem_periodPoints2 hy), I_pow_three, neg_smul_neg]
  have e' : I • permutationTags b = I • permutationTags y - I • permutationTags a := by rw [← e]; ext i; simp [permutationTags, mul_add]
  have st : ∀ x ∈ degreeBlock (D.partner y), ad D.L ℂ (I • permutationTags y) *ᵥ x ∈ degreeBlock (D.partner y) := complexBlock_isLieSub (admissible_minimal_subspace hy).2.1 _ m
  have k : ∀ x ∈ degreeBlock (D.partner y), ad D.L ℂ (I • permutationTags b) * ad D.L ℂ x - ad D.L ℂ x * ad D.L ℂ (I • permutationTags b) =
      ad D.L ℂ (ad D.L ℂ (I • permutationTags y) *ᵥ x) := fun x m => by
    rw [← ad_bracket_eq_commutator, e', ad_sub, sub_mulVec, ad_mul_vec_antisymm (I • permutationTags a), c x m, neg_zero, sub_zero]
  obtain ⟨Q, q⟩ := embed2 ((span ℂ {Z | ∃ Y ∈ ad D.L ℂ '' degreeBlock (D.partner y), ∃ Y' ∈ ad D.L ℂ '' degreeBlock (D.partner y),
    Y * Y' - Y' * Y = Z}).comap (adLinear D.L ℂ))
  have g := fun (l : ℂ) w => eigenvalue_bounded_and_integral (X := ad D.L ℂ (I • permutationTags b)) (span_le_of_real_mem (fun x a => (q x).1 (bracketSpan_le (fun x a z b => (q _).2
    (subset_span ⟨_, ⟨_, genericFiberMap a, rfl⟩, _, ⟨_, genericFiberMap b, rfl⟩, by rw [← ad_bracket_eq_commutator, ad_cast_mulVec4]; rfl⟩)) a)) (smul_mem _ I (complexify_mem_iff_mem_real.2 hbMem14)))
    (by
      rintro _ ⟨x, m, rfl⟩ _ _ rfl rfl
      rw [k x m, k _ (st x m), k _ (st _ (st x m)), hCubeEq]) (l := l) (v := w)
  have hTagRel := ad_bracket_eq_commutator (L := D.L) (I • permutationTags y) (I • permutationTags a)
  rw [c _ m, ad_zero, eq_comm, sub_eq_zero] at hTagRel
  rw [e', ad_sub, Fintype.card_fin] at g
  rw [ad_smul, smul_mulVec] at h
  have hFactNeZero : (D.n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 D.n.factorial_ne_zero
  obtain ⟨l, rfl⟩ : ∃ l, t = D.n.factorial * l := ⟨_, (mul_div_cancel₀ t hFactNeZero).symm⟩
  rw [mul_smul] at h
  replace h := smul_right_injective _ hFactNeZero h
  generalize ad D.L ℂ (I • permutationTags y) = Y at g hTagRel hCubeEq
  generalize ad D.L ℂ (I • permutationTags a) = A at g hTagRel h
  have u : ∀ w, A *ᵥ w = l • w → A *ᵥ Y *ᵥ w = l • Y *ᵥ w := fun w h => by
    rw [mulVec_mulVec, ← hTagRel, ← mulVec_mulVec, h, mulVec_smul]
  obtain ⟨s, s1, w, hwNeZero, hWidthBound, hAEigen⟩ : ∃ s : ℤ, ‖(s : ℂ)‖ ≤ 1 ∧ ∃ w ≠ 0, Y *ᵥ w = (s : ℂ) • w ∧ A *ᵥ w = l • w := by
    by_cases h1 : Y *ᵥ v = 0
    · exact ⟨0, by simp, v, n, by simpa, h⟩
    by_cases h2 : Y *ᵥ Y *ᵥ v = Y *ᵥ v
    · exact ⟨1, by simp, _, h1, by rw [h2, Int.cast_one, one_smul], u _ h⟩
    exact ⟨-1, by simp, _, sub_ne_zero.2 h2, by rw [mulVec_sub, hCubeEq, Int.cast_neg, Int.cast_one, neg_one_smul, neg_sub],
      by rw [mulVec_sub, u _ h, u _ (u _ h), smul_sub]⟩
  obtain ⟨g1, j, g2⟩ := g (s - l) w hwNeZero (by rw [sub_mulVec, hWidthBound, hAEigen, sub_smul])
  refine ⟨?_, D.n.factorial * s - j, by push_cast; linear_combination -g2⟩
  rw [norm_mul, Complex.norm_natCast]; push_cast
  exact mul_le_mul_of_nonneg_left ((norm_le_norm_add_norm_sub _ _).trans (add_le_add s1 g1)) (Nat.cast_nonneg _)
theorem isBounded_iff2 (a2 : Siegel2.F.GaloisTransitivity) (D : Datum2) : ∃ c : ℕ, ∀ y ∈ D.X, degreeBlock (traceOrthogonalCenter y) ≤ span ℂ {z ∈ degreeBlock (traceOrthogonalCenter y) | residualTerm2 c (ad D.L ℂ z)} := by
  refine ⟨D.n.factorial * (1 + D.n ^ 2), fun y hy => ?_⟩
  obtain ⟨a, haMem19, b, hbMem14, e⟩ := mem_sup.1 (realSpan_sup.le (realSpan_le_realSpan_iff.2 (reduce2 hy).ge (admissible_minimal_subspace hy).2.2))
  have k := ad_bounded_eigen_scaled hy haMem19 hbMem14 e
  generalize D.n.factorial * (1 + D.n ^ 2) = c at k
  obtain ⟨Q, q⟩ := embed2 (span ℂ {z ∈ degreeBlock (traceOrthogonalCenter y) | residualTerm2 c (ad D.L ℂ z)})
  have l : Q ≤ traceOrthogonalCenter y := fun x m => cast_mem_realSpan_iff.1 (complexify_mem_iff_mem_real.1 (span_le.2 (fun _ => And.left) ((q x).1 m)))
  have d : _ ≤ degreeBlock Q := dual_apply_sum_mul_eval (fun _ => PureShimura2.scaleFactor5.SpecialPointStructure.rational_of_galois_fixed a2) (W := span ℂ {z ∈ degreeBlock (traceOrthogonalCenter y) | residualTerm2 c (ad D.L ℂ z)}) (fun τ w m => by
    induction m using span_induction with
    | mem z m =>
      refine subset_span ⟨galois_mem_complexBlock τ m.1, ?_⟩
      rw [show ad D.L ℂ (τ ∘ z) = τ.toRingHom.mapMatrix.toIntAlgHom (ad D.L ℂ z) by ext; simp [ad, Matrix.sum_apply], residualTerm2,
        aeval_algHom_apply, m.2, map_zero]
    | zero => rw [show τ ∘ (0 : Vec2 D.n ℂ) = 0 from funext fun _ => map_zero τ]; exact zero_mem _
    | add x z _ _ p r => rw [show τ ∘ (x + z) = τ ∘ x + τ ∘ z from funext fun _ => map_add τ _ _]; exact add_mem p r
    | smul s x _ p => rw [show τ ∘ (s • x) = τ s • τ ∘ x from funext fun _ => map_mul τ _ _]; exact smul_mem _ _ p)
    fun x m => by rw [← complexify_ratCast2] at m ⊢; exact genericFiberMap ((q x).2 m)
  have l' : Q ⊔ D.shiftDerivation (D.partner y) ≤ D.partner y := sup_le (l.trans inf_le_left) (complexDimension2 hy)
  have s : D.partner y ≤ Q ⊔ D.shiftDerivation (D.partner y) := sInf_le ⟨fun _ a _ b => mem_sup_right (ad_mem_bracketSpan (l' a) (l' b)),
    realSpan_sup.ge (mem_sup.2 ⟨a, complexify_mem_iff_mem_real.1 ((smul_mem_iff _ I_ne_zero).1 ((smul_mem_iff _ (Nat.cast_ne_zero.2 D.n.factorial_ne_zero)).1
      (d (subset_span ⟨smul_mem _ _ (smul_mem _ _ (complexify_mem_iff_mem_real.2 haMem19)), k⟩)))), b, hbMem14, e⟩)⟩
  refine span_le_of_real_mem fun z m => (q z).1 ?_
  obtain ⟨u, u1, w, hWidthBound, rfl⟩ := mem_sup.1 (s m.1)
  rwa [eq_zero_of_bracketSpan_center hy hWidthBound ((Submodule.add_mem_iff_right _ (l u1)).1 m).2, add_zero]

theorem branch_witness_mul_self {g : ℕ} {τ : Siegel2.CoordinateFamily g} (h : τ ∈ Siegel2.siegelProof g) : Siegel2.hcLe2 τ * Siegel2.hcLe2 τ = -1 := by
  have u := (isUnit_iff_isUnit_det _).1 h.2.isUnit
  have a := mul_nonsing_inv _ u
  have b := nonsing_inv_mul _ u
  unfold Siegel2.hcLe2
  generalize (τ.map im)⁻¹ = R at a b
  generalize τ.map im = Q at a b
  generalize τ.map re = P
  have c : Q * (R * P) = P := by rw [← mul_assoc, a, one_mul]
  rw [fromBlocks_multiply, ← fromBlocks_one, fromBlocks_neg, fromBlocks_inj]
  simp only [mul_neg, neg_mul, mul_add, add_mul, mul_assoc, a, b, c, mul_one]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> abel
section
variable {E : Type} [Ring E] [Algebra ℂ E] {σ : Vec2 D.n ℂ →ₗ[ℂ] E}
variable (y U σ) in
def SubFamily : Prop := ∀ x ∈ degreeBlock U, (∀ x' ∈ degreeBlock U, σ (monoElt D.L ℂ x x') = σ x * σ x' - σ x' * σ x) ∧
  (D.bracket2 y *ᵥ x = x ∨ D.pm y *ᵥ x = x → ∀ τ : ℂ ≃+* ℂ, σ (τ ∘ x) ^ 2 = 0)
theorem SubFamily.exists_injective_representation [FiniteDimensional ℂ E] (s : SubFamily y U σ) (i : ∀ x ∈ degreeBlock U, σ x = 0 → x = 0) :
    ∃ (m : ℕ) (σ : Vec2 D.n ℂ →ₗ[ℂ] SquareMatrix m ℂ), SpecialSet2 y U σ ∧ Set.InjOn σ (degreeBlock U) :=
  ⟨_, (Algebra.leftMulMatrix (Module.finBasis ℂ E)).toLinearMap ∘ₗ σ, fun x a =>
    ⟨fun z b => by simp [(s x a).1 z b], fun p τ => (map_pow (Algebra.leftMulMatrix (Module.finBasis ℂ E)) _ _).symm.trans
      (by rw [(s x a).2 p τ, map_zero])⟩,
    fun x a z b e => sub_eq_zero.1 (i _ (sub_mem a b) ((map_sub σ x z).trans
      (sub_eq_zero.2 (Algebra.leftMulMatrix_injective (Module.finBasis ℂ E) e))))⟩
theorem degreeBlock_sup : degreeBlock (A ⊔ B) ≤ degreeBlock A ⊔ degreeBlock B := by
  obtain ⟨Q, q⟩ := embed2 (degreeBlock A ⊔ degreeBlock B)
  exact span_le_of_real_mem fun x a => (q x).1 (sup_le (c := Q) (fun x a => (q x).2 (mem_sup_left (genericFiberMap a)))
    (fun x a => (q x).2 (mem_sup_right (genericFiberMap a))) a)
theorem frame_projection_entries (h : D.TorsionMatrixCompatibility A y) {x : Vec2 D.n ℂ} (a : x ∈ degreeBlock A) : D.bracket2 y *ᵥ x ∈ degreeBlock A ∧ D.pm y *ᵥ x ∈ degreeBlock A := by
  have k : ∀ x ∈ degreeBlock A, D.complexAdjoint y *ᵥ x ∈ degreeBlock A := span_le_of_real_mem (W := (degreeBlock A).comap (D.complexAdjoint y).mulVecLin) fun x a =>
    (congrArg (· ∈ degreeBlock A) (complexify_ad y (countable_algebraicClosure_rat x))).mp (complexify_mem_iff_mem_real.2 (h.2.2 x a))
  simp only [Datum2.bracket2, Datum2.pm, neg_mulVec, smul_mulVec, add_mulVec, sub_mulVec, pow_two, ← mulVec_mulVec]
  exact ⟨neg_mem (smul_mem _ _ (add_mem (smul_mem _ _ (k x a)) (k _ (k x a)))),
    smul_mem _ _ (sub_mem (smul_mem _ _ (k x a)) (k _ (k x a)))⟩
theorem SubFamily.ext (s : SubFamily y A σ) (h : D.TorsionMatrixCompatibility A y) (h' : D.TorsionMatrixCompatibility B y) (c : B ≤ D.lieCenter A) {π : Vec2 D.n ℂ →ₗ[ℂ] Vec2 D.n ℂ}
    (p : ∀ a ∈ degreeBlock A, ∀ b ∈ degreeBlock B, π (a + b) = a) : SubFamily y (A ⊔ B) (σ ∘ₗ π) := fun x m => by
  obtain ⟨a, haMem19, b, hbMem14, rfl⟩ := mem_sup.1 (degreeBlock_sup m)
  refine ⟨fun z m => ?_, fun e τ => ?_⟩
  · obtain ⟨a', ma', b', mb', rfl⟩ := mem_sup.1 (degreeBlock_sup m)
    simp only [LinearMap.comp_apply]
    rw [p a haMem19 b hbMem14, p a' ma' b' mb', ← (s a haMem19).1 a' ma', ← p _ (complexBlock_isLieSub h.2.1 a haMem19 a' ma') _ (complexBlock_isLieSub h'.2.1 b hbMem14 b' mb')]
    simp only [monoElt, ad_add, add_mulVec, mulVec_add, stabilizer_proj_eq_of_cond_indep c a haMem19 b' mb', ad_mul_vec_antisymm b a', stabilizer_proj_eq_of_cond_indep c a' ma' b hbMem14, neg_zero, add_zero,
      zero_add]
  rw [LinearMap.comp_apply, show τ ∘ (a + b) = τ ∘ a + τ ∘ b from funext fun _ => map_add τ _ _,
    p _ (galois_mem_complexBlock τ haMem19) _ (galois_mem_complexBlock τ hbMem14)]
  exact (s a haMem19).2 (e.imp (fun e => by rw [← p _ (frame_projection_entries h haMem19).1 _ (frame_projection_entries h' hbMem14).1, ← mulVec_add, e, p a haMem19 b hbMem14])
    fun e => by rw [← p _ (frame_projection_entries h haMem19).2 _ (frame_projection_entries h' hbMem14).2, ← mulVec_add, e, p a haMem19 b hbMem14]) τ
theorem sq_eq_zero_of_eigen_commutator {J X : E} {s : ℂ} (j : J * J = -1) (s0 : s ≠ 0) (h : J * X - X * J = s • X) : X ^ 2 = 0 := by
  have a : J * X = -(X * J) := smul_right_injective _ s0 (by
    change s • _ = s • _
    rw [smul_neg, ← mul_smul_comm, ← smul_mul_assoc, ← h, mul_sub, sub_mul, ← mul_assoc, mul_assoc X, j]; noncomm_ring)
  refine (smul_eq_zero_iff_right (mul_ne_zero two_ne_zero s0)).1 ?_
  have b : J * X * X = X * X * J := by rw [a, neg_mul, mul_assoc, a, mul_neg, neg_neg, mul_assoc]
  rw [mul_smul, two_smul, pow_two]
  nth_rewrite 1 [← smul_mul_assoc]
  rw [← mul_smul_comm, ← h, sub_mul, b]; noncomm_ring
end
theorem real_ceiling_bound {g : ℕ} {ρ : Vec2 D.n ℚ →ₗ[ℚ] Siegel2.MatrixFamily g ℚ} {τ : Siegel2.CoordinateFamily g} (h : Real D U ρ y τ) :
    SubFamily y U (guardedPhi ρ ℂ) ∧ ∀ x ∈ degreeBlock U, guardedPhi ρ ℂ x = 0 → x = 0 := by
  obtain ⟨t, s, i, b, r, r1, r2⟩ := h
  have q : ∀ x, guardedPhi ρ ℂ (permutationTags (countable_algebraicClosure_rat x)) = (Rat.castHom ℂ).mapMatrix (ρ x) := fun x => by rw [complexify_ratCast2, linearExtension_ratCast]; rfl
  refine ⟨fun x m => ⟨fun z m' => sub_eq_zero.1 (bilinear_vanishes_on_span ((toLin'.toLinearMap ∘ₗ adLinear D.L ℂ).compr₂ (guardedPhi ρ ℂ) -
    ((LinearMap.mul ℂ _).compl₁₂ (guardedPhi ρ ℂ) (guardedPhi ρ ℂ) - ((LinearMap.mul ℂ _).compl₁₂ (guardedPhi ρ ℂ) (guardedPhi ρ ℂ)).flip))
    (fun x a z c => ?_) x m z m'), fun e τ' => ?_⟩, fun x m e => eq_zero_of_rational_functionals fun φ => i (mem_rationalSpan_iff_forall_functional.1 m φ) (zero_mem U) ?_⟩
  · change guardedPhi ρ ℂ (ad D.L ℂ _ *ᵥ _) - (guardedPhi ρ ℂ _ * guardedPhi ρ ℂ _ - guardedPhi ρ ℂ _ * guardedPhi ρ ℂ _) = 0
    rw [ad_cast_mulVec4, q, q, q, (b x a).2 z c, map_sub, map_mul, map_mul, sub_self]
  · have hRComp : ∀ x, complexifyMatrixHom (r x) = guardedPhi ρ ℂ (permutationTags x) := fun x => (congrArg complexifyMatrixHom ((realSpan_le_iff (U := ⊤) (W := LinearMap.eqLocus r (guardedPhi ρ ℝ))).2
      (fun x _ => (r1 x).trans (linearExtension_real_ratCast ρ x).symm) mem_realSpan_top)).trans (linearExtension_complexify ρ x).symm
    have k : complexifyMatrixHom (Siegel2.hcLe2 τ) * guardedPhi ρ ℂ x - guardedPhi ρ ℂ x * complexifyMatrixHom (Siegel2.hcLe2 τ) = (2 : ℂ) • guardedPhi ρ ℂ (D.complexAdjoint y *ᵥ x) :=
      span_le_of_real_mem (W := LinearMap.eqLocus ((LinearMap.mulLeft ℂ (complexifyMatrixHom (Siegel2.hcLe2 τ)) - LinearMap.mulRight ℂ (complexifyMatrixHom (Siegel2.hcLe2 τ))) ∘ₗ guardedPhi ρ ℂ)
        ((2 : ℂ) • guardedPhi ρ ℂ ∘ₗ (D.complexAdjoint y).mulVecLin)) (fun x a => by
          have := congrArg complexifyMatrixHom (r2 _ (cast_mem_realSpan a))
          rw [two_smul, map_sub, map_mul, map_mul, map_add, hRComp, hRComp, complexify_ad, ← two_smul ℂ] at this
          exact this) m
    have hCubeEq : D.complexAdjoint y * D.complexAdjoint y ^ 2 = -D.complexAdjoint y := (pow_succ' _ 2).symm.trans (ad_complex_cube (mem_periodPoints2 t.1.1))
    obtain ⟨c, c0, c1⟩ : ∃ c : ℂ, c ≠ 0 ∧ D.complexAdjoint y *ᵥ x = c • x := by
      refine e.elim (fun e => ⟨I, I_ne_zero, ?_⟩) fun e => ⟨-I, neg_ne_zero.2 I_ne_zero, ?_⟩ <;>
        rw [← e, mulVec_mulVec, ← smul_mulVec] <;> congr 1 <;>
        simp only [Datum2.bracket2, Datum2.pm, mul_neg, mul_smul_comm, mul_add, mul_sub, hCubeEq, ← pow_two] <;>
        match_scalars <;> ring_nf <;> norm_num
    rw [c1, map_smul, smul_smul] at k
    rw [show guardedPhi ρ ℂ (τ' ∘ x) = τ'.toRingHom.mapMatrix (guardedPhi ρ ℂ x) by
      ext; simp [guardedPhi, Fintype.linearCombination_apply, Matrix.sum_apply], ← map_pow,
      sq_eq_zero_of_eigen_commutator (by rw [← map_mul, branch_witness_mul_self s, map_neg, map_one]) (mul_ne_zero two_ne_zero c0) k, map_zero]
  rw [map_zero, pi_eq_sum_univ' (φ ∘ x), map_sum]
  ext i j
  have := congrArg φ (congrFun (congrFun e i) j)
  simp only [guardedPhi, Fintype.linearCombination_apply, Matrix.sum_apply, map_sum, Matrix.smul_apply, map_apply, smul_eq_mul,
    mul_comm (x _), ← Rat.smul_def, map_smul, Matrix.zero_apply, map_zero] at this
  simpa [Matrix.sum_apply, mul_comm] using this
theorem ex (D : Datum2) (y : Vec2 D.n ℝ) (hy : y ∈ D.X) : ∃ 𝔢 U, isAdmissible (D := D) y U 𝔢 := by
  obtain ⟨U, ⟨n, l, m, σ, s, i⟩, hUMin⟩ := wellFounded_gt.has_min {U : RationalSubspace D.n | D.TorsionMatrixCompatibility U y ∧ U ≤ D.shiftDerivation (D.partner y) ∧
    ∃ (m : ℕ) (σ : Vec2 D.n ℂ →ₗ[ℂ] SquareMatrix m ℂ), SpecialSet2 y U σ ∧ Set.InjOn σ (degreeBlock U)} ⟨⊥, left_combined_of_linear_input hy bot_le (by simp), bot_le,
      SubFamily.exists_injective_representation (E := ℂ) (σ := 0) (fun _ _ => by simp) fun _ a _ => eq_zero_of_rational_functionals (mem_rationalSpan_iff_forall_functional.1 a)⟩
  refine ⟨_, U, ⟨hConv2 (compatible_inf_center (compatible_bracketSpan_partner hy) (complexDimension2 hy) n) inf_le_left, inf_le_left.trans (complexDimension2 hy), fun V l' n0 g ρ τ r => ?_⟩,
    hConv2 n l, split (compatible_bracketSpan_partner hy) (complexDimension2 hy) n (bracketSpan_le n.2.1) l, inf_le_right, m, σ, s, i⟩
  have d : ∀ v ∈ U, v ∈ V → v = 0 := fun v a b => eq_zero_of_mem_center n l a (l' b).2
  have hSupLe := sup_le l (l'.trans inf_le_left)
  obtain ⟨f, f1⟩ := LinearMap.exists_leftInverse_of_injective ((degreeBlock V).mkQ ∘ₗ (degreeBlock U).subtype) (LinearMap.ker_eq_bot'.2
    fun x e => Subtype.ext (eq_zero_of_rational_functionals fun φ => d _ (mem_rationalSpan_iff_forall_functional.1 x.2 φ) (mem_rationalSpan_iff_forall_functional.1 ((Quotient.mk_eq_zero _).1 e) φ)))
  obtain ⟨π, p⟩ : ∃ π : Vec2 D.n ℂ →ₗ[ℂ] Vec2 D.n ℂ, ∀ a ∈ degreeBlock U, ∀ b ∈ degreeBlock V, π (a + b) = a :=
    ⟨(degreeBlock U).subtype ∘ₗ f ∘ₗ (degreeBlock V).mkQ, fun a c b e => by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, map_add, mkQ_apply _ b, (Quotient.mk_eq_zero _).2 e, add_zero]
      exact congrArg Subtype.val (LinearMap.congr_fun f1 ⟨a, c⟩)⟩
  have p' : ∀ b ∈ degreeBlock V, ∀ a ∈ degreeBlock U, (1 - π) (b + a) = b := fun b e a c => by
    rw [add_comm, LinearMap.sub_apply, p a c b e]; exact add_sub_cancel_left a b
  have s1 := SubFamily.ext (σ := σ) s n r.1.1 (l'.trans inf_le_right) p
  have s2 := (real_ceiling_bound r).1.ext r.1.1 n (fun u a => mem_centralizer_iff2.2 fun v b => by rw [ad_mul_vec_antisymm, mem_centralizer_iff2.1 (l' b).2 u a, neg_zero]) p'
  rw [sup_comm] at s2
  refine hUMin (U ⊔ V) ⟨left_combined_of_linear_input hy (hSupLe.trans (complexDimension2 hy)) fun x a => sup_le (c := (U ⊔ V).comap (ad D.L ℚ x).mulVecLin)
    (fun v c => mem_sup_left (defectIdeal n x a v c)) fun v c => mem_sup_right (defectIdeal r.1.1 x a v c), hSupLe,
    SubFamily.exists_injective_representation (σ := (σ ∘ₗ π).prod (guardedPhi ρ ℂ ∘ₗ (1 - π))) (fun x a => ⟨fun z b => Prod.ext ((s1 x a).1 z b) ((s2 x a).1 z b),
      fun e τ => Prod.ext ((s1 x a).2 e τ) ((s2 x a).2 e τ)⟩) fun x c e => ?_⟩
    (left_lt_sup.2 fun c => n0 (eq_bot_iff.2 fun v a => d v (c a) a))
  obtain ⟨a, haMem19, b, hbMem14, rfl⟩ := mem_sup.1 (degreeBlock_sup c)
  have e1 : σ (π (a + b)) = σ 0 := (congrArg Prod.fst e).trans σ.map_zero.symm
  have e2 : guardedPhi ρ ℂ ((1 - π) (a + b)) = 0 := congrArg Prod.snd e
  rw [p a haMem19 b hbMem14] at e1
  rw [add_comm, p' b hbMem14 a haMem19] at e2
  rw [i haMem19 (zero_mem _) e1, (real_ceiling_bound r).2 b hbMem14 e2, add_zero]

end PureShimura2.BinaryPolynomial2.IsAdStable
