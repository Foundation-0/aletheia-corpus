/- Reading edition
Shows commuting separable rational matrices admit a single generator of small integer
combination, and bounds denominators for torus data, under the stated hypotheses.
-/

import P.PureShimura.R.RationalMatrixPolynomialTransfer

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura2.EffectiveLieBound.TransferLemmas
open Matrix Polynomial PureShimura2.L
open Transfer4 (queryKey Lower2)
open SubdataAndModularForms (hMem8)
open PadicLevelBounds (Val RationalPeriodMap)
variable {n : ℕ}

theorem dual_apply_sum_mul_eval {M B : SquareMatrix n ℚ} {P : ℂ[X]} (h : aeval (hMem8 M) P = hMem8 B) : B ∈ Algebra.adjoin ℚ {M} := by
  obtain ⟨φ, e⟩ := (Algebra.linearMap ℚ ℂ).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 (algebraMap ℚ ℂ).injective)
  have : B = ∑ k ∈ Finset.range (P.natDegree + 1), φ (P.coeff k) • M ^ k := by
    ext i j
    have a := congrArg (fun A => φ (A i j)) h
    simp only [aeval_eq_sum_range, Matrix.sum_apply, map_sum] at a
    rw [Matrix.sum_apply]
    refine (LinearMap.congr_fun e (B i j)).symm.trans (a.symm.trans (Finset.sum_congr rfl fun k _ => ?_))
    rw [← show hMem8 (M ^ k) = hMem8 M ^ k from map_pow complexMatrixHom M k, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul, mul_comm, mul_comm (φ _),
      ← smul_eq_mul ((M ^ k) i j), ← map_smul, Rat.smul_def]
    rfl
  exact this ▸ sum_mem fun k _ => Subalgebra.smul_mem _ (pow_mem (Algebra.self_mem_adjoin_singleton ℚ M) k) _
theorem exists_iterated_contraction {A : SquareMatrix n ℚ} (a : (minpoly ℚ A).Separable) : ∃ S : Finset ℂ, S.card ≤ n ∧ aeval (hMem8 A) (∏ z ∈ S, (X - C z)) = 0 := by
  obtain ⟨S, c, -, e⟩ := branchSelector ((minpoly.monic (Matrix.isIntegral A)).map (algebraMap ℚ ℂ)) a.map
  refine ⟨S, c.trans (natDegree_map_le.trans (natDegree_minpoly_le2 A)), ?_⟩
  rw [← e, aeval_map_algebraMap]
  exact (aeval_algHom_apply complexMatrixHom A _).trans (by rw [minpoly.aeval, map_zero])
theorem exists_scalar_mul_integral_poly {A B : SquareMatrix n ℚ} (c : Commute A B) (a : (minpoly ℚ A).Separable) (b : (minpoly ℚ B).Separable) :
    ∃ k : ℕ, k ≤ n ^ 4 ∧ B ∈ Algebra.adjoin ℚ {A + (k : ℚ) • B} := by
  obtain ⟨S, cS, hSContract⟩ := exists_iterated_contraction a
  obtain ⟨T, hTCond, eT⟩ := exists_iterated_contraction b
  obtain ⟨s1, s2⟩ := spectralProjection_spec hSContract
  obtain ⟨t1, t2⟩ := spectralProjection_spec eT
  obtain ⟨_, hMem, hNotMem⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := ((S ×ˢ T) ×ˢ (S ×ˢ T)).image fun q => (q.1.1 - q.2.1) / (q.2.2 - q.1.2))
    (t := (Finset.range (n ^ 4 + 1)).image (Nat.cast : ℕ → ℂ)) (by
      rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
      refine Nat.lt_succ_of_le (Finset.card_image_le.trans ?_)
      rw [Finset.card_product, Finset.card_product]
      exact (Nat.mul_le_mul (Nat.mul_le_mul cS hTCond) (Nat.mul_le_mul cS hTCond)).trans_eq (by ring))
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hMem
  have j : Set.InjOn (fun q : ℂ × ℂ => q.1 + k * q.2) (S ×ˢ T : Finset _) := fun q h q' h' (e : q.1 + k * q.2 = q'.1 + k * q'.2) => by
    by_cases o : q'.2 - q.2 = 0
    · exact Prod.ext (by linear_combination e + k * o) (sub_eq_zero.1 o).symm
    · exact (hNotMem (Finset.mem_image.2 ⟨(q, q'), Finset.mem_product.2 ⟨h, h'⟩, by rw [div_eq_iff o]; linear_combination e⟩)).elim
  refine ⟨k, Nat.lt_succ_iff.1 (Finset.mem_range.1 hk), dual_apply_sum_mul_eval (P := Lagrange.interpolate (S ×ˢ T) (fun q => q.1 + k * q.2) Prod.snd) ?_⟩
  have o : ∑ q ∈ S ×ˢ T, spectralProjection S (hMem8 A) q.1 * spectralProjection T (hMem8 B) q.2 = 1 := by
    rw [Finset.sum_product' (f := fun z w => spectralProjection S (hMem8 A) z * spectralProjection T (hMem8 B) w), ← Finset.sum_mul_sum, s1, t1, one_mul]
  refine (mul_one _).symm.trans (Eq.trans ?_ (mul_one _))
  rw [← o, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q h => ext_iff_mulVec.2 fun u => ?_
  obtain ⟨h1, h2⟩ := Finset.mem_product.1 h
  have e2 : hMem8 B * (spectralProjection S (hMem8 A) q.1 * spectralProjection T (hMem8 B) q.2) = q.2 • (spectralProjection S (hMem8 A) q.1 * spectralProjection T (hMem8 B) q.2) := by
    rw [← mul_assoc, (s2 _ h1).2 (hMem8 B) (c.symm.map complexMatrixHom), mul_assoc]
    exact (congrArg _ (t2 _ h2).1).trans (mul_smul_comm _ _ _)
  rw [e2, ← mulVec_mulVec, ev (z := q.1 + k * q.2), Lagrange.eval_interpolate_at_node _ j h, smul_mulVec]
  rw [show hMem8 (A + (k : ℚ) • B) = hMem8 A + hMem8 ((k : ℚ) • B) from map_add complexMatrixHom _ _, complexMatrix_natCast_smul, mulVec_mulVec, add_mul, smul_mul_assoc, e2,
    ← mul_assoc, (s2 _ h1).1, smul_mul_assoc, smul_smul, ← add_smul, smul_mulVec]

variable {D : Datum2} {𝔱 : RationalSubspace D.n} {x : Vec2 D.n ℝ}
theorem den (o : D.IsAdmissibleExtension 𝔱 x) {δ : SquareMatrix D.n ℚ} {N : ℕ} (h : D.Hom D δ) (d : Lower2 N δ) (fx : ∀ a, a ∈ 𝔱 ↔ δ *ᵥ a = a) :
    ∃ d ≤ (2 * N) ^ ((D.n + 1) * (D.n + 1)), D.PrimePowerOrbitLocalSpec 𝔱 d := by
  obtain ⟨p, u, A, -, eA, -⟩ := d
  have f : realMatrix δ *ᵥ x = x := sub_eq_zero.1 (PrimeFiltrationFamily.map_real_span_mem ((realMatrix δ).mulVecLin - LinearMap.id) ⊥
    (fun a m => sub_eq_zero.2 ((realMatrix_mulVec_cast δ a).trans (congrArg countable_algebraicClosure_rat ((fx a).1 m)))) o.2.2)
  obtain ⟨s, b⟩ := first_joint_of_inputs o.1 h.1 u (by rw [realMatrix_mul_ad_eq_ad_mul h, f]) N
  obtain ⟨g, G, e⟩ := exists_tagged_annihilating_poly (eA ▸ (Matrix.isIntegral A).map intMatrixHom) s b
  obtain ⟨k, K, r, e'⟩ := G.exists_root_of_pow_eq N (by simp)
  obtain ⟨d, d0, d1, v, w, e1⟩ := K.additional_joint_input_proof p
  have i := mul_nonsing_inv δ u.isUnit
  have q : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.2 p.ne'
  have c : ∀ a, matrixCentralizer (aeval A (k * C (w.eval (N : ℤ))) *ᵥ a) = aeval ((N : ℚ) • δ) (k * C (w.eval (N : ℤ))) *ᵥ matrixCentralizer a := fun a => by
    rw [PrimeFiltrationFamily.int_cast_mulVec_rat, ← eA]
    exact congrArg (· *ᵥ matrixCentralizer a) (aeval_algHom_apply intMatrixHom A _).symm
  refine ⟨d, d1, d0, fun a => ⟨_, (congrArg (· ∈ 𝔱) (c a)).mpr ((fx _).2 ?_), fun y m => ?_⟩⟩
  · have := congrArg (fun p => aeval ((N : ℚ) • δ) (p * C (w.eval (N : ℤ))) *ᵥ matrixCentralizer a) e'
    beta_reduce at this
    rw [mul_assoc, mul_assoc g, map_mul, map_mul _ g, e, zero_mul, zero_mulVec, ← mulVec_mulVec, map_sub, aeval_X, aeval_C, sub_mulVec,
      sub_eq_zero, map_natCast, smul_mulVec, natCast_mulVec] at this
    exact smul_right_injective _ q this
  · have a1 : ((N : ℚ) • δ)ᵀ * killingMatrix2 D.L ℚ = killingMatrix2 D.L ℚ * (N : ℚ) • δ⁻¹ := by
      rw [transpose_smul, smul_mul_assoc, mul_smul_comm, ← mul_one (_ * killingMatrix2 D.L ℚ), ← i, ← mul_assoc, harm.killingMatrix2 h.1 i]
    have a2 : ((N : ℚ) • δ⁻¹) *ᵥ y = (N : ℚ) • y := by
      rw [smul_mulVec]
      congr 1
      conv_lhs => rw [← (fx y).1 m, mulVec_mulVec, mul_eq_one_comm.1 i, one_mulVec]
    have a3 : k.eval (N : ℤ) * w.eval (N : ℤ) = d := by
      have := congrArg (eval (N : ℤ)) e1
      simpa [mul_comm] using this
    rw [c, sub_dotProduct, extendModuli, adjoin_eq_ev a1, ← mulVec_mulVec, ← aeval_map_algebraMap ℚ, ev a2, mulVec_smul, dotProduct_smul, smul_dotProduct,
      eval_natCast_map, eval_mul, eval_C]
    exact sub_eq_zero.2 (congrArg (· • _) (((congrArg (algebraMap ℤ ℚ) a3).trans (map_natCast _ d)).symm))
theorem hSignSq (o : D.IsAdmissibleExtension 𝔱 x) (ce : D.lieCenter 𝔱 = 𝔱) {b : Vec2 D.n ℚ} (m : b ∈ 𝔱) : (minpoly ℚ (ad D.L ℚ b)).Separable := by
  have c : Commute (ad D.L ℝ (countable_algebraicClosure_rat b)) (ad D.L ℝ x) := by
    have := ad_bracket_eq_commutator (L := D.L) x (countable_algebraicClosure_rat b)
    rw [mem_realSpan_centralizer_iff.1 (cast_mem_realSpan (ce.ge m)) x o.2.2, ad_zero] at this
    exact (sub_eq_zero.1 this.symm).symm
  refine separable_minpoly_of_selfAdjoint (R' := -ad D.L ℝ (countable_algebraicClosure_rat b)) (PrimeFiltrationFamily.twisted_killing_posDef o.1) ?_ ?_ <;> rw [← ad_rat_cast_real]
  · rw [Datum2.twistedKillingForm, mul_neg, neg_mul_neg, ← mul_assoc, ad_transpose_killing, neg_mul, neg_neg, mul_assoc, mul_assoc,
      ((Commute.one_right _).add_right ((c.pow_right 2).smul_right (2 : ℝ))).eq]
  · exact (Commute.refl _).neg_right

theorem periodPoint2 (gatherAt : AdaptedPolynomialBasis) (smul_of_isIntegral : QuadraticProjectionBound) : FixesCombinedOffsets := fun D => by
  obtain ⟨c, PP, c0, R⟩ := gatherAt D
  choose C hC using fun P => LinearGroup.EffectiveHeightBounds4.exists_cell_projection_bound (D := D) smul_of_isIntegral P c0
  obtain ⟨K, hK⟩ := (Set.finite_range fun q : Fin D.n × Fin D.n × Fin D.n => (D.L.c q.1 q.2.1 q.2.2).natAbs).bddAbove
  generalize hm : (D.n + 1) * (D.n + 1) = m
  generalize hDataZ : 2 * (D.n ^ 7 * K * PP.sup C + 1) = Z
  refine ⟨(Z + 4 * m) * m, fun 𝔱 x δ N o ce h hCompat fx => ?_⟩
  obtain ⟨d₁, b₁, hDenBound⟩ := den o h hCompat fx
  obtain ⟨γ, hγ, P, hP, r⟩ := R x o.1
  have hIdealUnit := ((canonical_heights_holds3 D 3).1 γ).1 hγ |>.1
  have hTranslate := (PrimeFiltrationFamily.translateWitt canonical_heights_holds3 lie_domain_transport_by_isomorphism2 hIdealUnit (compatible_of_admissible o)).1
  obtain ⟨-, v, pj, bv⟩ := hC P _ _ _ r hTranslate (PrimeFiltrationFamily.projection_level_map_aut hIdealUnit hDenBound)
  have hAdZero : ∀ a ∈ 𝔱, ∀ b ∈ 𝔱, ad D.L ℚ a *ᵥ b = 0 := fun a p b q => mem_centralizer_iff2.1 (ce.ge q) a p
  have gi : ∀ y, castMap2 γ⁻¹ *ᵥ castMap2 γ *ᵥ y = y := fun y => by rw [mulVec_mulVec]; exact (congrArg (· *ᵥ y) (cast_integral_matrix_inv_products γ).2).trans (one_mulVec y)
  have tm : ∀ w, matrixCentralizer (γ⁻¹.1 *ᵥ v *ᵥ w) ∈ 𝔱 := fun w => by
    obtain ⟨y, p, e⟩ := (pj.2 w).1
    rw [PrimeFiltrationFamily.int_cast_mulVec_rat, ← e]
    exact (congrArg (· ∈ 𝔱) (gi y)).mpr p
  have I : ∀ s : Finset (Fin D.n), ∃ w : Vec2 D.n ℤ, (∀ i, |((v *ᵥ w) i : ℝ)| ≤ s.card * (D.n ^ 4 * (C P * d₁ ^ 2 : ℕ))) ∧ ∀ j ∈ s,
      ad D.L ℚ (matrixCentralizer (γ⁻¹.1 *ᵥ v *ᵥ Pi.single j 1)) ∈ Algebra.adjoin ℚ {ad D.L ℚ (matrixCentralizer (γ⁻¹.1 *ᵥ v *ᵥ w))} := fun s => by
    induction s using Finset.induction_on with
    | empty => exact ⟨0, by simp, by simp⟩
    | insert j s hLow5 ih =>
      obtain ⟨w, hWMem10, hWSpec13⟩ := ih
      obtain ⟨k, hkScalar, hIntegralPoly⟩ := exists_scalar_mul_integral_poly (sub_eq_zero.1 (by rw [← ad_bracket_eq_commutator, hAdZero _ (tm w) _ (tm (Pi.single j 1)), ad_zero])) (hSignSq o ce (tm w))
        (hSignSq o ce (tm (Pi.single j 1)))
      refine ⟨w + (k : ℤ) • Pi.single j 1, fun i => ?_, ?_⟩
      · rw [mulVec_add, mulVec_smul, Finset.card_insert_of_notMem hLow5, mulVec_single_one, Pi.add_apply, Int.cast_add, Nat.cast_succ,
          add_one_mul]
        refine (abs_add_le _ _).trans (add_le_add (hWMem10 i) ?_)
        rw [Pi.smul_apply, smul_eq_mul, Int.cast_mul, abs_mul, Int.cast_natCast, Nat.abs_cast]
        exact mul_le_mul (by exact_mod_cast hkScalar) (bv i j) (abs_nonneg _) (by positivity)
      · rw [show matrixCentralizer (γ⁻¹.1 *ᵥ v *ᵥ (w + (k : ℤ) • Pi.single j 1)) = matrixCentralizer (γ⁻¹.1 *ᵥ v *ᵥ w) + (k : ℚ) • matrixCentralizer (γ⁻¹.1 *ᵥ v *ᵥ Pi.single j 1) by
          rw [mulVec_add, mulVec_add, mulVec_smul, mulVec_smul]; ext i; simp only [matrixCentralizer, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; push_cast; rfl,
          ad_add, ad_smul]
        refine Finset.forall_mem_insert _ _ _ |>.2 ⟨hIntegralPoly, fun i p => Algebra.adjoin_singleton_le ?_ (hWSpec13 i p)⟩
        exact (add_mem_cancel_right (Subalgebra.smul_mem _ hIntegralPoly (k : ℚ))).1 (Algebra.self_mem_adjoin_singleton ℚ _)
  obtain ⟨w, hWMem10, hWSpec13⟩ := I Finset.univ
  have ta := tm w
  have ga : γ.1 *ᵥ γ⁻¹.1 *ᵥ v *ᵥ w = v *ᵥ w := by rw [mulVec_mulVec, Units.mul_inv, one_mulVec]
  generalize γ⁻¹.1 *ᵥ v *ᵥ w = a at ta ga hWSpec13
  have al : ∀ b ∈ 𝔱, ad D.L ℚ b ∈ Algebra.adjoin ℚ {ad D.L ℚ (matrixCentralizer a)} := fun b p => gi b ▸ LinearGroup.EffectiveHeightBounds4.le_of_basis_mem pj hTranslate
    (W := (Algebra.adjoin ℚ {ad D.L ℚ (matrixCentralizer a)}).toSubmodule.comap (adLinear D.L ℚ ∘ₗ (castMap2 γ⁻¹).mulVecLin))
    (fun j => by have := hWSpec13 j (Finset.mem_univ j); rwa [PrimeFiltrationFamily.int_cast_mulVec_rat] at this) ⟨b, p, rfl⟩
  have zc : intMatrixHom (ad D.L ℤ a) = ad D.L ℚ (matrixCentralizer a) := by
    ext i j; change ((ad D.L ℤ a i j : ℤ) : ℚ) = _; simp [ad, matrixCentralizer, Matrix.sum_apply, -zsmul_eq_mul]
  obtain ⟨g, G, e⟩ := exists_tagged_annihilating_poly (R := D.n ^ 7 * K * (C P * d₁ ^ 2) + 1) (zc ▸ (Matrix.isIntegral _).map intMatrixHom) (hSignSq o ce ta) fun z u ne e => by
    rw [show hMem8 (ad D.L ℚ (matrixCentralizer a)) = ad D.L ℂ fun i => a i by ext i j; simp [hMem8, ad, matrixCentralizer, Matrix.sum_apply]] at e
    have e' : hgZero2 ℂ γ *ᵥ _ = hgZero2 ℂ γ *ᵥ _ := congrArg (hgZero2 ℂ γ *ᵥ ·) e
    rw [mulVec_mulVec, cast_matrix_intertwines_ad hIdealUnit, ← mulVec_mulVec, mulVec_smul, show hgZero2 ℂ γ *ᵥ (fun i => (a i : ℂ)) = fun i => ((v *ᵥ w) i : ℂ) by
      rw [← ga]; ext i; simp [mulVec, dotProduct]] at e'
    refine (norm_eigenvalue_le (Y := D.n * (D.n * (D.n ^ 4 * (C P * d₁ ^ 2 : ℕ)) * K)) (by positivity) (fun i j => ?_) (fun z => ne ?_) e').trans ?_
    · rw [ad, Matrix.sum_apply]
      refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul Finset.univ _ (D.n * (D.n ^ 4 * (C P * d₁ ^ 2 : ℕ)) * K : ℝ) fun k _ => ?_).trans_eq
        (by simp))
      rw [Matrix.smul_apply, smul_eq_mul, norm_mul, Matrix.map_apply, Complex.norm_intCast, Complex.norm_intCast]
      refine mul_le_mul (by simpa using hWMem10 k) ?_ (abs_nonneg _) (by positivity)
      rw [← Int.cast_abs, ← Int.natCast_natAbs]
      exact_mod_cast hK ⟨(k, i, j), rfl⟩
    · rw [← one_mulVec u, ← (cast_integral_matrix_inv_products γ).2, ← mulVec_mulVec, z, mulVec_zero]
    · push_cast; linarith
  obtain ⟨k, F, s, e'⟩ := G.exists_root_of_pow_eq 0 (by rw [Int.cast_zero, norm_zero]; positivity)
  obtain ⟨d, d0, d1, u, u', e1⟩ := F.additional_joint_input_proof (Nat.succ_pos _)
  have B : 2 * (D.n ^ 7 * K * (C P * d₁ ^ 2) + 1) ≤ (N + 2) ^ (Z + 4 * m) := by
    have a1 : d₁ ^ 2 ≤ (N + 2) ^ (4 * m) := (Nat.pow_le_pow_left (b₁.trans (Nat.pow_le_pow_left
      (show 2 * N ≤ (N + 2) ^ 2 by nlinarith) _)) 2).trans_eq (by rw [hm, ← pow_mul, ← pow_mul]; congr 1; omega)
    have a2 : Z ≤ (N + 2) ^ Z := (Nat.lt_pow_self (by omega)).le
    have a3 := Nat.mul_le_mul_left (D.n ^ 7 * K) (Nat.mul_le_mul_right (d₁ ^ 2) (Finset.le_sup (f := C) hP))
    have hPowPos := Nat.pow_pos (n := 2) hDenBound.1
    rw [pow_add]
    refine le_trans ?_ (Nat.mul_le_mul a2 a1)
    rw [← hDataZ]; nlinarith
  refine ⟨a, _, d, fun b => ⟨⟨hAdZero _ ta b, fun z => ce.le (mem_centralizer_iff2.2 fun y p => ?_)⟩, al b⟩, ⟨F.hMonic26, F.dg, by simp, ?_, fun z p => ?_⟩,
    d0, d1.trans ?_, Ideal.mem_span_pair.2 ⟨u, u', e1⟩⟩
  · obtain ⟨q, e⟩ := (Algebra.adjoin_singleton_eq_range_aeval ℚ _).le (al y p)
    have e : aeval (ad D.L ℚ (matrixCentralizer a)) q = ad D.L ℚ y := e
    have a1 := ev ((hAdZero _ ta y p).trans (zero_smul ℚ y).symm) q
    have a2 := ev (z.trans (zero_smul ℚ b).symm) q
    rw [e] at a1 a2
    obtain h0 | rfl := smul_eq_zero.1 (a1.symm.trans (ad_mulVec_self y))
    · rw [a2, h0, zero_smul]
    · rw [ad_zero, zero_mulVec]
  · refine Matrix.map_injective (Int.cast_injective (α := ℚ)) ((aeval_algHom_apply intMatrixHom _ _).symm.trans (Eq.trans ?_ (map_zero intMatrixHom).symm))
    rw [zc, e', map_mul, e, zero_mul]
  · refine (F.mem_roots_map_of_eval_eq_zero z (aeval_eq_zero_of_mem_rootSet p)).trans (Nat.cast_le.2 ((Nat.le_mul_of_pos_left _ two_pos).trans (B.trans
      (Nat.pow_le_pow_right (by omega) (Nat.le_mul_of_pos_right _ (by rw [← hm]; positivity))))))
  · rw [hm, pow_mul]; exact Nat.pow_le_pow_left B m
end PureShimura2.EffectiveLieBound.TransferLemmas
