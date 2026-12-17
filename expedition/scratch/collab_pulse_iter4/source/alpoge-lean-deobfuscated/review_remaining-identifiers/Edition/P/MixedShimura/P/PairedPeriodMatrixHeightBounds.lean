/- Reading edition
Gives entrywise norm bounds for the symplectic form and graph matrices, extracts grid
membership from height–conductor data, and builds a finite quotient whose kernel is
congruent to identity modulo 32.
-/

import P.MixedShimura.P.ProductSiegelImaginaryPartBounds
import P.AdditionalResults.C.ComplexEmbeddingsAndFiniteOrbitBounds

set_option autoImplicit false
noncomputable section
namespace MixedShimura2.UniformizationLift
open Filter Topology Matrix Complex Siegel2 MixedShimura2.Special2 NumberField Siegel2.uniformHeightOrSubspace.I
open Siegel2.AnalyticUniformization (Point3 sym upperTriangularCoords act5 heightSubmodule DefiningMatrices)
open Siegel2.FrobeniusProjectiveFiltration (integralClosureSubring baseKernel val intPolyEval ImportedModel HasPermutationExpansion)
open Siegel2.uniformHeightOrSubspace (IsCharacteristicCover Control IsSmallRationalPoint netParams shiftedRenamedPoly complexify2 IsHeightBounded3)
open Siegel2.uniformHeightOrSubspace.R (sym_of_isSymm)
variable {g r M m n : ℕ}

theorem log_height_le_of_integral_norm_le {k κ : Type} [Field k] [NumberField k] [Fintype κ] {x : κ → k} {η : ℝ} (h0 : 0 ≤ η)
    (h : ∀ i, IsIntegral ℤ (x i) ∧ ∀ φ : k →+* ℂ, ‖φ (x i)‖ ≤ Real.exp η) :
    Height.logHeight x ≤ Module.finrank ℚ k * η := by
  obtain rfl | x0 := eq_or_ne x 0
  · rw [Height.logHeight_zero]; positivity
  have : Nonempty κ := ⟨(Function.ne_iff.1 x0).choose⟩
  rw [Height.logHeight_eq_log_mulHeight, Real.log_le_iff_le_exp (Height.mulHeight_pos _),
    NumberField.mulHeight_eq x0, Real.exp_nat_mul, ← InfinitePlace.sum_mult_eq, ← Finset.prod_pow_eq_pow_sum]
  have f := finprod_induction (f := fun v : FinitePlace k => ⨆ i, v (x i)) (fun t : ℝ => 0 ≤ t ∧ t ≤ 1)
    ⟨zero_le_one, le_rfl⟩ (fun a b ha hb => ⟨mul_nonneg ha.1 hb.1, mul_le_one₀ ha.2 hb.1 hb.2⟩) fun v =>
    ⟨Real.iSup_nonneg fun i => apply_nonneg v _, ciSup_le fun i => by
      rw [← FinitePlace.norm_embedding_eq]
      exact FinitePlace.norm_le_one k v.maximalIdeal ⟨_, (h i).1⟩⟩
  have a : ∀ v : InfinitePlace k, 0 ≤ ⨆ i, v (x i) := fun v => Real.iSup_nonneg fun i => apply_nonneg v _
  refine (mul_le_of_le_one_right (Finset.prod_nonneg fun v _ => pow_nonneg (a v) _) f.2).trans
    (Finset.prod_le_prod₀ (fun v _ => pow_nonneg (a v) _) fun v _ => pow_le_pow_left₀ (a v) (ciSup_le fun i => ?_) _)
  rw [← InfinitePlace.norm_embedding_eq]
  exact (h i).2 v.embedding

theorem two_pow_le_exp2 (X : ℕ) : (2 : ℝ) ^ X ≤ Real.exp X := by
  rw [← mul_one (X : ℝ), Real.exp_nat_mul]
  exact pow_le_pow_left₀ two_pos.le (by linarith [Real.add_one_le_exp 1]) X

theorem coeff_degree_bound_mul {a b c R : Type} [Fintype b] [SeminormedRing R] {A : Matrix a b R} {B : Matrix b c R} {x y : ℝ}
    (h : Control x A) (h' : Control y B) : Control (Fintype.card b * (x * y)) (A * B) := fun i j =>
  (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun l _ => (norm_mul_le _ _).trans
    (mul_le_mul (h i l) (h' l j) (norm_nonneg _) ((norm_nonneg _).trans (h i l)))).trans_eq (nsmul_eq_mul _ _))

theorem entry_bound_J (R : Type) [NormedField R] : Control 1 (J (Fin g) R) := by
  rintro (i | i) (j | j) <;> simp [J, one_apply, apply_ite norm] <;> split_ifs <;> simp

theorem exists_graph_entry_bound (hPullData : ComplexStructureEquivariance) : ∃ K : ℕ, ∀ (T : CoordinateFamily (g + r)) (c P : ℝ), IsReducedMixedPoint c T → 1 ≤ P → Control P (hcLe2 (tau2 T)) →
    (∀ i j, |(hSignSq T i j).im| ≤ P) → Control (K * P) (inducedMap T) := by
  obtain ⟨q, hq⟩ : ∃ q, Fintype.card (SymplecticIndex g) = q := ⟨_, rfl⟩
  refine ⟨q ^ 3 + q ^ 2 + q + 4, fun T c P h hMulBound6 h1 h2 => ?_⟩
  have v : Control 1 (lowerUnit T) := h.2.2.1
  have w := coeff_degree_bound_mul h1 v
  have x : Control (1 + Fintype.card (SymplecticIndex g) * (P * 1)) (I • local_rules (lowerUnit T) - local_rules (hcLe2 (tau2 T) * lowerUnit T)) := fun i j =>
    (norm_sub_le _ _).trans (add_le_add (by simpa [local_rules] using v i j) ((norm_real _).trans_le (w i j)))
  have x' := coeff_degree_bound_mul (A := _ᵀ) (fun i j => x j i) (entry_bound_J ℂ)
  have y := coeff_degree_bound_mul (coeff_degree_bound_mul (A := _ᵀ) (fun i j => w j i) (entry_bound_J ℝ)) v
  have y' := coeff_degree_bound_mul (coeff_degree_bound_mul (A := _ᵀ) (fun i j => v j i) (entry_bound_J ℝ)) w
  rw [hq] at x x' y y'
  have q0 : (0 : ℝ) ≤ q := q.cast_nonneg
  have := mul_le_mul_of_nonneg_left hMulBound6 q0
  have := mul_nonneg (pow_nonneg q0 2) (zero_le_one.trans hMulBound6)
  have := mul_nonneg (pow_nonneg q0 3) (zero_le_one.trans hMulBound6)
  have o : ∀ (c : ℂ) (a b : Fin r), ‖c‖ = 1 → ‖(c • (1 : ReducedFourVertexData r ℂ)) a b‖ ≤ 1 := fun c a b h => by
    rw [Matrix.smul_apply, one_apply]; split_ifs <;> simp [h]
  rw [(hPullData g r T h.1).2.2.1]
  intro i j
  rw [toSubmodule2, matrixBlock, reindex_apply, submatrix_apply]
  generalize (e3 g r).symm i = a, (e3 g r).symm j = b
  push_cast
  obtain a | a | a := a <;> obtain b | b | b := b
  exacts [((norm_real _).trans_le (h1 a b)).trans (by linarith), norm_zero.trans_le (by linarith),
    (x a b).trans (by linarith), ((norm_neg _).trans_le (x' a b)).trans (by linarith),
    (o _ a b (by simp)).trans (by linarith), ((norm_sub_le _ _).trans (add_le_add ((norm_mul _ _).trans_le
      (mul_le_mul (show ‖(2 * I : ℂ)‖ ≤ 2 by simp) ((norm_le_abs_re_add_abs_im _).trans (add_le_add (h.2.2.2 a b) (h2 a b)))
        (norm_nonneg _) zero_le_two)) ((norm_mul _ _).trans_le (mul_le_mul (show ‖(2 : ℂ)⁻¹‖ ≤ 2⁻¹ by simp)
      ((norm_real _).trans_le ((norm_sub_le _ _).trans (add_le_add (y a b) (y' a b)))) (norm_nonneg _)
        (by norm_num))))).trans (by linarith), norm_zero.trans_le (by linarith), norm_zero.trans_le (by linarith),
    (o _ a b (by simp)).trans (by linarith)]

theorem cond_mem_grid_and_coords {I : RefinementWitness g r M m} {c₀ T T'} {s : Fin m → ℂ} (h : FieldInequalityAt I c₀ T T' s) (j) : cond j T' T ∈ siegelBlockMatrices g r ∧
    MixedShimura2.co M (cond j T' T) (none, c₀) ≠ 0 ∧ F.embed2 (MixedShimura2.co M) (none, c₀) (cond j T' T) = s ∘ cond j I.u' I.u :=
  j.rec ⟨h.1, h.2.2.1, funext fun c => (h.2.2.2.2.2 c).1.symm⟩
    ⟨h.2.1, h.2.2.2.1, funext fun c => (h.2.2.2.2.2 c).2.symm⟩

theorem admissible_of_index (routing_lower_bound : GramDeterminantBounds) (hComp11 : ThetaAndLieBounds.hTwoLeShift) (hSizeBound9 : ThetaAndLieBounds.IntegerRelationBound) (f2 : ThetaMatrixArithmetic.BinaryField) (c1 : ThetaMatrixArithmetic.PointMorphisms) (rho_inv_mul_rho : JacobiGroupLiftStatement) (base_ad_cube_mul_vec : MixedCoordinateStatement) (hPullData : ComplexStructureEquivariance)
    (hAuxRel2 : ProductCompatibilityStatement) (b1 : hBOne) {c 𝒯} (hRelation3 : Good g M c 𝒯) (b : ThetaFamilyStructure g r M 𝒯) (lc : LieSizeBound (g + g) M) :
    ∃ C e : ℕ, ∀ (I : RefinementWitness g r M m) c₀ T T' (s : Fin m → ℂ) (k : ComplexSubfield) [FiniteDimensional ℚ k] (D : ℂ) (η P : ℝ),
      FieldInequalityAt I c₀ T T' s → D ≠ 0 → 1 ≤ η → (∀ i, s i ∈ k ∧ D * s i ∈ k ∧ IsIntegral ℤ (D * s i) ∧
        ∀ σ : ℂ ≃+* ℂ, ‖σ (D * s i)‖ ≤ Real.exp η) → C * ((Module.finrank ℚ k + 1) * η + 1) ≤ P →
      (∃ N : ℕ, SizeAtMost2 (beta2 ⊥ (reindexedBlockDiagonal T T')) N ∧ (N : ℝ) ≤ P ^ e) ∧
        ∀ j, ∃ α : SubFamily (g + r), FixesLowVectors α ∧ Control P (inducedMap (act2 α.1 (cond j T' T))) := by
  obtain ⟨C1, H1⟩ := hSizeBound9 g M c 𝒯 hRelation3.base hRelation3.red.1
  obtain ⟨C1Prime, h1⟩ := exists_nat_ge C1
  obtain ⟨hTwoLeC, H2⟩ := tagCoordMap b hRelation3.base.card
  obtain ⟨K, hKBound⟩ := exists_graph_entry_bound (g := g) (r := r) hPullData
  obtain ⟨e, hExponentSpec⟩ := lc (r + r)
  obtain ⟨π₁, π₂, hπ, -⟩ := (b1 g r).2 g r M
  obtain ⟨q, hq⟩ : ∃ q, Fintype.card (PreservesUpper (g + g) (r + r) M × PreservesUpper (g + g) (r + r) M) = q := ⟨_, rfl⟩
  refine ⟨K * (C1Prime + hTwoLeC + 1) + (2 * q + 2), e, fun I c₀ T T' s k _ D η P h hD2 hη hs hP => ?_⟩
  have : NumberField k := ⟨⟩
  have d0 : (0 : ℝ) < Module.finrank ℚ k := Nat.cast_pos.2 Module.finrank_pos
  have hCoordFactorization : ∀ j c, MixedShimura2.co M (cond j T' T) c = MixedShimura2.co M (cond j T' T) (none, c₀) / D * (D * s (cond j I.u' I.u c)) :=
    fun j c => by
      rw [← show _ = s (cond j I.u' I.u c) from congrFun (cond_mem_grid_and_coords h j).2.2 c, F.embed2, ← mul_assoc,
        div_mul_cancel₀ _ hD2, mul_div_cancel₀ _ (cond_mem_grid_and_coords h j).2.1]
  have n0 := fun j => div_ne_zero (cond_mem_grid_and_coords h j).2.1 hD2
  have hKPow := mul_le_mul_of_nonneg_left hη d0.le
  obtain ⟨E, hE⟩ : ∃ E, (Module.finrank ℚ k + 1) * η + 1 = E := ⟨_, rfl⟩
  have hOneLeE : 1 ≤ E := by linarith
  rw [hE] at hP
  push_cast at hP
  refine ⟨?_, fun j => ?_⟩
  · let a : PreservesUpper (g + g) (r + r) M → k := fun c =>
      ⟨D * s (I.u (π₁ c)) * (D * s (I.u' (π₂ c))), mul_mem (hs _).2.1 (hs _).2.1⟩
    have ha : ∀ c, IsIntegral ℤ (a c) ∧ ∀ φ : k →+* ℂ, ‖φ (a c)‖ ≤ Real.exp (η + η) := fun c =>
      ⟨(isIntegral_algHom_iff (algebraMap k ℂ).toIntAlgHom Subtype.val_injective).1
        ((hs _).2.2.1.mul (hs _).2.2.1), fun φ => by
        obtain ⟨σ, e⟩ := ThetaMatrixArithmetic.exists_complex_aut_extending_embedding c1 k φ.toRatAlgHom
        rw [← show σ (_ * _) = φ (a c) from e (a c), map_mul, norm_mul, Real.exp_add]
        exact mul_le_mul ((hs _).2.2.2 σ) ((hs _).2.2.2 σ) (norm_nonneg _) (Real.exp_nonneg _)⟩
    obtain ⟨N, n1, neg_one_zpow_mul_self3⟩ := hExponentSpec (reindexedBlockDiagonal T T') k (fun i => a i.1 / a i.2) ⟨((hAuxRel2 g r g r).1 _ _).1.2 ⟨h.1, h.2.1⟩,
      h.2.2.2.2.1 ▸ (hs _).1, fun i => by
        have : ∀ c, MixedShimura2.co M (reindexedBlockDiagonal T T') c = _ * _ * (a c : ℂ) := fun c => (hπ T h.1 T' h.2.1 c).trans
          ((congrArg₂ _ (hCoordFactorization false _) (hCoordFactorization true _)).trans (mul_mul_mul_comm _ _ _ _))
        rw [coordinateRatio, this, this, mul_div_mul_left _ _ (mul_ne_zero (n0 false) (n0 true))]
        rfl⟩
    have t0 : 0 ≤ ht fun i : _ × _ => a i.1 / a i.2 :=
      div_nonneg (Finset.sum_nonneg fun _ _ => Height.zero_le_logHeight₁ _) d0.le
    have t1 : (ht fun i : _ × _ => a i.1 / a i.2) ≤ q * (η + η) := (div_le_iff₀ d0).2 ((Finset.sum_le_card_nsmul _ _ _
      fun i _ => (Height.logHeight₁_div_eq_logHeight _ _).trans_le (log_height_le_of_integral_norm_le (by linarith)
        (Fin.forall_fin_two.2 ⟨ha _, ha _⟩))).trans_eq (by rw [nsmul_eq_mul, Finset.card_univ, hq]; ring))
    refine ⟨N, n1, neg_one_zpow_mul_self3.trans (pow_le_pow_left₀ (by positivity) ?_ e)⟩
    have := mul_le_mul_of_nonneg_left (show η ≤ E by linarith) q.cast_nonneg
    have : 0 ≤ K * (C1Prime + hTwoLeC + 1) * E := by positivity
    linarith
  · obtain ⟨t1, t2, -⟩ := cond_mem_grid_and_coords h j
    replace hCoordFactorization := hCoordFactorization j
    replace n0 := n0 j
    generalize cond j T' T = T₀, cond j I.u' I.u = u at t1 t2 hCoordFactorization n0
    have nu : ∀ c, thetaConstantAtLevel M (tau2 T₀) c = _ := fun c => (((b1 g r).1 T₀ t1).2.2.2 M (none, c)).2.symm.trans (hCoordFactorization _)
    obtain ⟨α, a1, a2⟩ := (base_ad_cube_mul_vec g r).2.2.2.2.2.2 c hRelation3.red.2 T₀ t1
    obtain ⟨-, -, ⟨γ, a3⟩, hMulLeftLe⟩ := arithmetic_action_domain_and_fiber routing_lower_bound rho_inv_mul_rho base_ad_cube_mul_vec a1 t1
    obtain ⟨hCompLeft, hCompRight⟩ := (hComp11 g γ (tau2 T₀)).2 M c 𝒯 k hRelation3.base hRelation3.grading_rep.1 ⟨t1.2, ‹_›,
      (h.2.2.2.2.1 ▸ (hs I.ζ).1 : Special2.seq2 M ∈ k), fun c c' => by
      rw [valueRatio, nu, nu, mul_div_mul_left _ _ n0]
      exact div_mem (hs _).2.1 (hs _).2.1⟩
    have b1 := H1 _ k η (a3 ▸ a2.2.1) hCompLeft (hCompRight η ⟨by linarith, _, inv_ne_zero n0, fun c => by
      rw [nu, inv_mul_cancel_left₀ n0]; exact (hs _).2⟩)
    have b2 := H2 T₀ t1 (MixedShimura2.co M T₀ · ≠ 0) E hOneLeE ((b.off _ t1).1.imp fun U h =>
      ⟨h.1, Finset.prod_ne_zero_iff.1 h.2⟩) (b.off _ t1).2 fun c hc c' => by
        rw [hCoordFactorization c, hCoordFactorization c', norm_mul, norm_mul _ (D * _), mul_left_comm]
        refine mul_le_mul_of_nonneg_left (((hs _).2.2.2 (RingEquiv.refl ℂ)).trans (le_trans ?_
          (mul_le_mul_of_nonneg_left (f2 k _ η (hs _).2.1 (right_ne_zero_of_mul (hCoordFactorization c ▸ hc)) (by linarith)
            (hs _).2.2.1 (hs _).2.2.2) (Real.exp_nonneg _)))) (norm_nonneg _)
        rw [← Real.exp_add, Real.exp_le_exp]
        linarith
    rw [hE, ← a3] at b1
    have := mul_le_mul_of_nonneg_right h1 (zero_le_one.trans hOneLeE)
    have : 0 ≤ C1Prime * E := by positivity
    have : 0 ≤ hTwoLeC * E := by positivity
    have : 0 ≤ q * E := by positivity
    exact ⟨α, a1, fun x y => (hKBound _ c ((C1Prime + hTwoLeC + 1) * E) a2 (by linarith) (fun i j => (b1 i j).trans (by linarith))
      (fun i j => hMulLeftLe i j ▸ (b2 i j).trans (by linarith)) x y).trans (by linarith)⟩

section
variable {L : Type} [Field L] [CharZero L] {C X Z N : ℕ} {S : Fin m → ℂ} {T : Fin (n + 1) → L} {ξ : Fin m → L}
  {ev : integralClosureSubring T →+* ℂ} {I : RefinementWitness g r M m} {t : CaseIndex g r M}

theorem exists_number_field_and_denominator [IsAlgClosed L] (p1 : FrobeniusProjectiveFiltration.hMulBound6) (h3 : FrobeniusProjectiveFiltration.MinpolyLiftBound) (polynomialGrowthLiftSubring : ImportedModel S X Z T ξ ev N) (φ : integralClosureSubring T →+* ℂ) {W : ℝ}
    (hW : 0 ≤ W) (h : IsSmallRationalPoint W (netParams fun i => val φ (T i))) : ∃ (k : ComplexSubfield) (D : ℂ), FiniteDimensional ℚ k ∧
      Module.finrank ℚ k ≤ X ^ m ∧ D ≠ 0 ∧ ∀ i, val φ (ξ i) ∈ k ∧ D * val φ (ξ i) ∈ k ∧ IsIntegral ℤ (D * val φ (ξ i)) ∧
        ∀ σ : ℂ ≃+* ℂ, ‖σ (D * val φ (ξ i))‖ ≤ Real.exp (X + 2 * (X * W)) := by
  obtain ⟨q, a, q0, cartanForm_map_one, ha⟩ := h
  have hT : ∀ i, val φ (T i) = (a (finSuccEquiv n i) : ℂ) / q := fun i => by rw [← (ha _).2]; simp [netParams]
  have hValMulN : ∀ i, val φ (N * ξ i) = N * val φ (ξ i) := fun i => by
    rw [FrobeniusProjectiveFiltration.val_mul52 φ (natCast_mem _ N) (coord_mem_integralClosure polynomialGrowthLiftSubring i), FrobeniusProjectiveFiltration.val_natCast2]
  have hi : ∀ i, IsIntegral ℤ ((q : ℂ) ^ X * (N * val φ (ξ i))) ∧
      (minpoly ℚ ((q : ℂ) ^ X * (N * val φ (ξ i)))).natDegree ≤ X := fun i => by
    obtain ⟨P, a1, a2, a3, hMulLeftLe⟩ := h3 _ L T polynomialGrowthLiftSubring.basis _ (polynomialGrowthLiftSubring.hs i).1
    have hValEstimate := uniformHeightOrSubspace.R.eval_specialization_eq_zero φ (polynomialGrowthLiftSubring.hs i).mem_adjoin (P := P) (by
      rw [← Polynomial.eval_map, a3, Polynomial.eval_map_algebraMap, minpoly.aeval])
    simp only [hT, hValMulN] at hValEstimate
    have := GaloisActionOnDomainPoints.scaled_root_isIntegral_degree_le a1 q0 (fun k => a2 ▸ (p1 _ _ _ _ (hMulLeftLe _ _ (one_le_pow₀ one_le_two) (polynomialGrowthLiftSubring.hs i) k)).1) _ hValEstimate
    exact ⟨this.1, this.2.trans (a2 ▸ uniformHeightOrSubspace.R.filtrationScore_le_genericInner polynomialGrowthLiftSubring i)⟩
  obtain ⟨k, k1_2, k2, hLower8⟩ := GaloisActionOnDomainPoints.exists_finite_field_containing _ (fun i => ⟨(hi i).1.tower_top, (hi i).2⟩) Finset.univ
  have s0 : (q : ℂ) ^ X * N ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (by exact_mod_cast q0.ne')) (by exact_mod_cast polynomialGrowthLiftSubring.pos.ne')
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast q0
  refine ⟨k, _, k1_2, by simpa using k2, s0, fun i => ⟨?_, ?_⟩⟩
  · have := mul_mem (inv_mem (mul_mem (pow_mem (natCast_mem k q) X) (natCast_mem k N))) (hLower8 i (Finset.mem_univ i))
    rwa [← mul_assoc (_ ^ X), inv_mul_cancel_left₀ s0] at this
  rw [mul_assoc]
  refine ⟨hLower8 _ (Finset.mem_univ _), (hi _).1, fun σ => ?_⟩
  have hValCompSigma : ∀ x ∈ integralClosureSubring T, val ((σ : ℂ →+* ℂ).comp φ) x = σ (val φ x) := fun x hx => by
    rw [FrobeniusProjectiveFiltration.val_of_cleared_denominator _ hx, FrobeniusProjectiveFiltration.val_of_cleared_denominator _ hx]; rfl
  have b1 := (polynomialGrowthLiftSubring.hs i).2 ((σ : ℂ →+* ℂ).comp φ) _ (Real.one_le_exp hW) fun i => by
    rw [hValCompSigma _ (FrobeniusProjectiveFiltration.var_mem_rational_hull T i), hT, map_div₀, map_intCast, map_natCast, norm_div, norm_intCast, norm_natCast]
    exact (div_le_self (abs_nonneg _) hq).trans (ha _).1
  rw [hValCompSigma _ (polynomialGrowthLiftSubring.hs _).mem_adjoin, hValMulN] at b1
  have b2 := two_pow_le_exp2 X
  rw [map_mul, map_pow, map_natCast, norm_mul, norm_pow, norm_natCast, two_mul, ← add_assoc, Real.exp_add,
    Real.exp_add, Real.exp_nat_mul, mul_comm]
  exact mul_le_mul (b1.trans (by gcongr)) (by gcongr) (by positivity) (by positivity)

omit [CharZero L] in
theorem isTagged_map (h : Is I C X ξ t) (a1 : ∀ i, ξ i ∈ integralClosureSubring T) (φ : integralClosureSubring T →+* ℂ) : Is I C X (fun i => val φ (ξ i)) t := by
  lift ξ to Fin m → integralClosureSubring T using a1
  have K : ∀ a b : integralClosureSubring T, (a : L) = b → φ a = φ b := fun a b e => congrArg φ (Subtype.ext e)
  simp only [FrobeniusProjectiveFiltration.val_coe]
  obtain ⟨U, c₁⟩ | ⟨Z, a, c₁⟩ := t
  · obtain ⟨q, h1, h2, h3, h4⟩ := h
    exact ⟨q, by simpa using K (ξ I.χ * ∏ c ∈ U, ξ (I.u c)) 1 (by push_cast; exact h1),
      by simpa using K (ξ I.χ' * ∏ c ∈ U, ξ (I.u' c)) 1 (by push_cast; exact h2), by simpa using K _ (_ - _) h3,
      fun c => by simpa using K (_ - _) (_ * _) (h4 c)⟩
  · obtain ⟨cartanForm_map_one, complement_mul_add, theta_structure_properties, h1, h2, h3, h4, q⟩ := h
    exact ⟨cartanForm_map_one, complement_mul_add, theta_structure_properties, K _ _ h1, fun c => K _ _ (h2 c), fun c hc => (K _ 0 (h3 c hc)).trans (map_zero φ), fun c hc =>
      ⟨(map_pow φ _ _).symm.trans ((K _ _ (by exact (h4 c hc).1)).trans ((map_mul φ _ _).trans
        (congrArg (· * _) (map_pow φ _ _)))), by simpa using K (ξ _ * ξ _) 1 (h4 c hc).2⟩, q⟩

theorem exists_uniform_specialization_bounds (D : Datum2 I C t S X Z T ξ ev N) (J : MvPolynomial (Fin (n + 1)) ℤ) : ∃ A : ℝ, ∀ p ∈ uniformHeightOrSubspace.I.specializationData4 T ξ,
    MvPolynomial.eval p.1 (complexify2 (shiftedRenamedPoly J)) ≠ 0 → Is I C X p.2 t ∧ p.2 I.z ≠ 0 ∧ ∀ R, 1 ≤ R → ‖p.1‖ ≤ Real.exp R →
      (∀ i, ‖p.2 i‖ ≤ Real.exp (2 * X * R)) ∧
        (Real.exp (-R) ≤ ‖MvPolynomial.eval p.1 (complexify2 (shiftedRenamedPoly J))‖ → |Real.log ‖p.2 I.z‖| ≤ A * R) := by
  obtain ⟨Y, hY⟩ := (eventually_coeff_bound_pow_two J).exists
  obtain ⟨Q, hQ, e⟩ := D.div
  have a1 := coord_mem_integralClosure D.mod
  refine ⟨2 * X + X * (2 * X) + 2 * Y + 1, ?_⟩
  rintro ⟨_, s⟩ ⟨φ, rfl, h2⟩ h
  obtain rfl : s = _ := funext h2
  rw [eval_reindexed_poly, map_mul, MvPolynomial.aeval_X, e, FrobeniusProjectiveFiltration.val_mul52 φ (a1 _) (FrobeniusProjectiveFiltration.aeval_mem _ a1 Q), FrobeniusProjectiveFiltration.val_aeval6 φ a1] at h ⊢
  have z := left_ne_zero_of_mul (left_ne_zero_of_mul h)
  refine ⟨isTagged_map D.ty a1 φ, z, fun R hR hw => ?_⟩
  have k : ∀ {x y : ℝ} (a : ℕ), x ≤ 2 ^ a * Real.exp y ^ a → x ≤ Real.exp (a * R + a * y) := fun a h => h.trans (by
    rw [Real.exp_add, Real.exp_nat_mul _ a, Real.exp_nat_mul _ a]
    gcongr
    linarith [Real.add_one_le_exp R])
  have hRNonneg := zero_le_one.trans hR
  have t1 : ∀ i, ‖val φ (T i)‖ ≤ Real.exp R := fun i => le_trans (by
    simpa [netParams] using norm_le_pi_norm (netParams fun i => val φ (T i)) (finSuccEquiv n i)) hw
  have t2 : ∀ i, ‖val φ (ξ i)‖ ≤ Real.exp (2 * X * R) := fun i =>
    (k X (norm_eval_coord_le D.mod φ (Real.one_le_exp hRNonneg) t1 i)).trans_eq (by ring_nf)
  refine ⟨t2, fun h' => ?_⟩
  rw [norm_mul, norm_mul] at h'
  replace h' := h'.trans (mul_le_mul (mul_le_mul_of_nonneg_left (k X (hQ _ _ (Real.one_le_exp (by positivity)) t2))
    (norm_nonneg _)) (k Y (hY _ _ (Real.one_le_exp hRNonneg) t1)) (norm_nonneg _) (by positivity))
  rw [← Real.exp_log (norm_pos_iff.2 z), ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp] at h'
  have := (Real.log_le_iff_le_exp (norm_pos_iff.2 z)).2 (t2 _)
  have : 0 ≤ X * R := by positivity
  have : 0 ≤ X * (X * R) := by positivity
  have : 0 ≤ Y * R := by positivity
  exact abs_le.2 ⟨by linarith, by linarith⟩

end

theorem exists_finite_level32_quotient (G : ℕ) : ∃ (R : Type) (_ : Monoid R) (_ : Fintype R) (f : SubFamily G →* R),
    ∀ γ, f γ = 1 → CongruentMod 32 γ.1 1 :=
  ⟨_, _, inferInstance, (GaloisActionOnDomainPoints.rho2 32).toMonoidHom.comp (symplecticGroup (Fin G) ℤ).subtype, fun _ h =>
    GaloisActionOnDomainPoints.congr_iff_limMatrix_eq.2 (h.trans (map_one _).symm)⟩

theorem exists_pow_eval_lower_bound (routing_lower_bound : GramDeterminantBounds) (hSum8 : AnalyticUniformization.hLambdaBounds) (hAuxInput12 : AnalyticUniformization.ActionCocycleIdentities) (hStep53 : AnalyticUniformization.hJCube) (c0 : AnalyticUniformization.ArithmeticComputability) (ci : AnalyticUniformization.InverseFunctionTheorem2) (c2 : AnalyticUniformization.LevelFourPeriodicVectorsFixed) (rho_inv_mul_rho : JacobiGroupLiftStatement)
    (base_ad_cube_mul_vec : MixedCoordinateStatement) (hAuxRel2 : ProductCompatibilityStatement) (b1 : hBOne) {𝒯} (b : ThetaFamilyStructure g r M 𝒯) {R : Type} [Monoid R] [Fintype R]
    {f : SubFamily (augmentedCoordinates g r) →* R} (hf : ∀ γ, f γ = 1 → CongruentMod 32 γ.1 1) {X a : ℕ} {I : RefinementWitness g r M m} {c₀ h}
    {Q : DefiningMatrices (Option (Fin n)) (Fin m)} {𝒟} (theta_structure_properties : Q.h = h ^ (a + 1)) (hDegLe27 : ∀ k, (Q.P k).natDegree ≤ X) (B : AlgebraicBranchCover Q 𝒟)
    (hD : ∀ p ∈ 𝒟, MvPolynomial.eval p.1 h ≠ 0 → ∃ T T', FieldInequalityAt I c₀ T T' p.2) {w s T T'} (h0 : (w, s) ∈ 𝒟)
    (h1 : MvPolynomial.eval w h ≠ 0) (h2 : FieldInequalityAt I c₀ T T' s) : ∃ (𝒮 : Set (TM g r n m)) (Γ : Subgroup (SubFamily (augmentedCoordinates g r)))
      (ρ : Bool → Γ →* SubFamily (g + r)),
      AnalyticUniformization.IsEquivariantSheetCover h 𝒮 Γ ∧ IsConnected 𝒮 ∧ uniformHeightOrSubspace.IsFiniteUpToGroup (X ^ m * Fintype.card R : ℕ) 𝒮 Γ ∧
      (∀ γ : Γ, γ.1.1 = left_auxiliary_condition_proof (ρ false γ).1 (ρ true γ).1 ∧ CongruentMod 4 γ.1.1 1 ∧ ∀ j, HasLocalProductExpansion M (ρ j γ)) ∧
      (∀ p ∈ 𝒮, (p.1, p.2.2) ∈ 𝒟 ∧ sym p.2.1 = reindexedBlockDiagonal (principalSymmetricBlock false p.2.1) (principalSymmetricBlock true p.2.1) ∧
        FieldInequalityAt I c₀ (principalSymmetricBlock false p.2.1) (principalSymmetricBlock true p.2.1) p.2.2) ∧
      ∃ p ∈ 𝒮, p.1 = w ∧ principalSymmetricBlock false p.2.1 = T ∧ principalSymmetricBlock true p.2.1 = T' ∧ p.2.2 = s := by
  obtain ⟨φ, f1, f2, hPhiSpec⟩ := exists_injective_pair_action_hom routing_lower_bound hSum8 rho_inv_mul_rho base_ad_cube_mul_vec hAuxRel2 fun γ h => ((b.mem γ).1 h).1
  have on : ∀ {T T' s}, FieldInequalityAt I c₀ T T' s → ∀ j, IsChartPreimage {v | sym v ∈ siegelBlockMatrices g r} (fun v => MixedShimura2.co M (sym v)) (none, c₀)
      (upperTriangularCoords (cond j T' T)) (s ∘ cond j I.u' I.u) := fun h j => by
    have := cond_mem_grid_and_coords h j
    rwa [← sym_of_isSymm this.1.1] at this
  obtain ⟨c, tr⟩ := orbit_classification (wittVariables routing_lower_bound hSum8 hStep53 rho_inv_mul_rho base_ad_cube_mul_vec b1 b) c0 ci hAuxInput12 B theta_structure_properties analyticAt_spliceInputs (π := fun v j => upperTriangularCoords (principalSymmetricBlock j v))
    (continuous_pi fun j => continuous_sym_submatrix _) (fun v => funext fun j => by rw [diagBlock_spliceInputs hSum8, ((hSum8 _).2.1 _).1]) φ hPhiSpec
    (u := fun j => cond j I.u' I.u) fun p hp h j => (hD p hp h).elim fun _ h => h.elim fun _ h => ⟨_, on h j⟩
  have p0 : (w, pairBlockSum fun j => upperTriangularCoords (cond j T' T), s) ∈ WeightedMaximum _ _ _ pairBlockSum h 𝒟 fun j => cond j I.u' I.u :=
    ⟨h1, h0, _, rfl, on h2⟩
  obtain ⟨Γ, g1, g2, hGammaSpec⟩ := cut2 c2 hAuxInput12 c tr f (N := X ^ m) (fun w => (unmatched_card_bound_of_mixing Q hDegLe27 w).imp fun F h =>
      ⟨by simpa using h.1, fun q hq => h.2 (by rw [theta_structure_properties, map_pow]; exact pow_ne_zero _ hq.1) _ (B.root _ hq.2.1)⟩) p0
  obtain ⟨l, hl⟩ : ∃ l : Γ →* (Bool → degree_closure_realization g r M), ∀ γ, φ (l γ) = γ.1 :=
    ⟨(MonoidHom.ofInjective f1).symm.toMonoidHom.comp (Subgroup.inclusion (g1.trans inf_le_left)),
      fun γ => MonoidHom.apply_ofInjective_symm f1 ⟨γ.1, (g1 γ.2).1⟩⟩
  have e0 := diagBlock_spliceInputs hSum8 fun j => upperTriangularCoords (cond j T' T)
  refine ⟨_, Γ, fun j => (degree_closure_realization g r M).subtype.comp ((Pi.evalMonoidHom _ j).comp l), g2,
    isConnected_connectedComponentIn_iff.2 p0, hGammaSpec, fun γ => ?_, fun p hp => ?_, _, mem_connectedComponentIn p0, rfl,
    (e0 false).trans (sym_of_isSymm h2.1.1), (e0 true).trans (sym_of_isSymm h2.2.1.1), rfl⟩
  · have e : γ.1.1 = left_auxiliary_condition_proof (l γ false).1.1 (l γ true).1.1 :=
      (congrArg Subtype.val (hl γ)).symm.trans (f2 _)
    have k : CongruentMod 32 γ.1.1 1 := hf _ (g1 γ.2).2
    have k' := near_integer_of_combined_pair ((congrArg (CongruentMod 32 · 1) e).mp k)
    exact ⟨e, GaloisActionOnDomainPoints.sameValueAt.of_dvd3 k (by norm_num), Bool.forall_bool.2 ⟨⟨(l γ false).2, k'.1⟩, (l γ true).2, k'.2⟩⟩
  · obtain ⟨a1, a2, v, e, o⟩ := connectedComponentIn_subset _ _ hp
    obtain ⟨_, _, a3⟩ := hD _ a2 a1
    simp only [e, diagBlock_spliceInputs hSum8, sym_spliceInputs hSum8, true_and]
    exact ⟨a2, Set.mem_setOf.1 (o false).1, Set.mem_setOf.1 (o true).1, (o false).2.1, (o true).2.1, a3.2.2.2.2.1, fun c =>
      ⟨(congrFun (o false).2.2 c).symm, (congrFun (o true).2.2 c).symm⟩⟩

theorem uniformization_of_combined_hypotheses (routing_lower_bound : GramDeterminantBounds) (hSum8 : AnalyticUniformization.hLambdaBounds) (hAuxInput12 : AnalyticUniformization.ActionCocycleIdentities) (hStep53 : AnalyticUniformization.hJCube) (c0 : AnalyticUniformization.ArithmeticComputability) (ci : AnalyticUniformization.InverseFunctionTheorem2) (c2 : AnalyticUniformization.LevelFourPeriodicVectorsFixed) (p1 : FrobeniusProjectiveFiltration.hMulBound6)
    (guardedPhi : FrobeniusProjectiveFiltration.ResiduePowerLifting) (h3 : FrobeniusProjectiveFiltration.MinpolyLiftBound) (dq : uniformHeightOrSubspace.galoisClosedDescent) (re : uniformHeightOrSubspace.BoundedSeminormKernelGenerators) (frameEquations : uniformHeightOrSubspace.BoundedDefiningMatrices) (op : uniformHeightOrSubspace.boundedRationalInteriorBall) (hComp11 : ThetaAndLieBounds.hTwoLeShift) (hSizeBound9 : ThetaAndLieBounds.IntegerRelationBound)
    (f2 : ThetaMatrixArithmetic.BinaryField) (c1 : ThetaMatrixArithmetic.PointMorphisms) (rho_inv_mul_rho : JacobiGroupLiftStatement) (base_ad_cube_mul_vec : MixedCoordinateStatement) (hPullData : ComplexStructureEquivariance) (hPullCompat : MumfordTateAlgebraStatement) (hAuxRel2 : ProductCompatibilityStatement) (b1 : hBOne) (coordinate_properties_of_theta_hypotheses : isBoundedMeasurable2)
    (gc : GaloisTransportExists) (cl : uniformThetaSelfBound) : CountingCurveExistenceStatement := fun g r M m n ⟨_, lv, lc⟩ => by
  obtain ⟨c', 𝒯, hRelation3, hT⟩ := lv g (.inl rfl)
  have b := coordinate_properties_of_theta_hypotheses g r M c' 𝒯 hRelation3
  obtain ⟨𝔭, -, hp⟩ := (hPullCompat g r).2.1
  obtain ⟨C, C', C0, lo⟩ := exists_pos_def_im_shift_bound (m := m) base_ad_cube_mul_vec b1 b hT
  obtain ⟨hTwoLeC, hBothBound⟩ := both (m := m) b hT
  obtain ⟨arithConstant, e, ar⟩ := admissible_of_index (m := m) routing_lower_bound hComp11 hSizeBound9 f2 c1 rho_inv_mul_rho base_ad_cube_mul_vec hPullData hAuxRel2 b1 hRelation3 b lc
  obtain ⟨e', he⟩ := uniformHeightOrSubspace.R.exists_exponent_dominating_bounds m 0 arithConstant
  choose 𝓔 hKPow E2 using exists_equations_for_affine_chart dq (Y := siegelBlockMatrices g r) (θ := MixedShimura2.co M) (ζ := Special2.seq2 M)
    (O := fun x => (siegelBlockMatrices g r).Nonempty ∧ IsAdapted 𝒯 x) (fun x ⟨⟨T, h⟩, o⟩ => (hp T h).2.1 ▸
      (cl g r M c' 𝒯 hRelation3 𝔭 T (hp T h).1).2.2.2 x o) fun σ u p v => (gc g r M hRelation3.grading_rep.1 hRelation3.is_galois_of_algebraic_alg_closed σ (by
        rw [IsKeyConsistent.thetaComparison_eq_pow_four, map_pow]; exact congrArg (· ^ 4) u) p v).imp fun _ w => w.elim fun _ w => w.2
  obtain ⟨reductionConstant, R⟩ := re m
  obtain ⟨c, Eq⟩ := frameEquations n m
  obtain ⟨k, hk⟩ := eventually_atTop.1 ((eventually_coeff_bound_pow_two (MvPolynomial.X (none : Option (PreservesUpper g r M)) ^ (8 * M ^ 2) - 1)).and
    (eventually_all.2 fun c₀ => (𝓔 c₀).eventually_all.2 fun f _ => eventually_coeff_bound_pow_two f))
  obtain ⟨R', _, _, f, hf⟩ := exists_finite_level32_quotient (augmentedCoordinates g r)
  obtain ⟨ν, hν⟩ : ∃ ν, ν = n + 2 + (c + 1) + (m + Fintype.card R') + (k + 1) * reductionConstant +
    (C' * 2 + 1) + e' * e + e' := ⟨_, rfl⟩
  refine ⟨C, ν, fun L _ _ _ I c₀ t τ τ' S X Z T ξ ev N D hData hEvalCondition => ?_⟩
  have hTwoLeX := D.two
  have hPowLePowNu : ∀ {a}, a ≤ ν → X ^ a ≤ X ^ ν := Nat.pow_le_pow_right (by omega)
  have a1 := coord_mem_integralClosure D.mod
  have hDataBound := hData.2.2.2.2.1
  obtain ⟨hOneLeY, y2⟩ := hk (X ^ (k + 1)) ((Nat.le_succ k).trans (Nat.lt_pow_self hTwoLeX).le)
  have xl : X ≤ X ^ (k + 1) := Nat.le_self_pow k.succ_ne_zero X
  replace R := fun (u : PreservesUpper g r M → Fin m) f h => R _ L S X _ Z T ξ ev N D.mod (hTwoLeX.trans xl) xl
    (pow_mul X _ reductionConstant ▸ (hPowLePowNu (by omega)).trans hEvalCondition) _ (rename6 (f := f) h fun o => Option.elim o I.ζ u)
  obtain ⟨J, a, Q, cartanForm_map_one, complement_mul_add, theta_structure_properties, hDegLe27, hQCondition, hQRelation⟩ := Eq L T D.mod.basis (Fin m) ξ (fun _ => N) (fun _ => 0) X
    (Fintype.card_fin m).le hTwoLeX fun i => ⟨D.mod.pos, by simpa using D.mod.hs i,
      filtrationScore_le_genericInner D.mod (IntermediateField.subset_adjoin _ _ (Set.mem_range_self i))⟩
  have hOneAddPowLe : 1 + X ^ c ≤ X ^ (c + 1) := by
    have := Nat.mul_le_mul_left (X ^ c) hTwoLeX
    have := Nat.one_le_pow c X (by omega)
    rw [pow_succ]; omega
  have hProductBound := fun Y (h : X ^ (c + 1) ≤ Y) => ((HasPermutationExpansion.X 0).mul complement_mul_add).mono (hOneAddPowLe.trans h) ((one_mul _).trans_le
    (pow_le_pow_right₀ one_le_two (show X ^ c ≤ Y by omega)))
  obtain ⟨A, hASpec⟩ := exists_uniform_specialization_bounds D J
  obtain ⟨𝒮, Γ, ρ, s1, s2, hSetCondition, hFrame, hPointCondition, hEvalLower⟩ := exists_pow_eval_lower_bound routing_lower_bound hSum8 hAuxInput12 hStep53 c0 ci c2 rho_inv_mul_rho base_ad_cube_mul_vec hAuxRel2 b1 b hf theta_structure_properties hDegLe27 (right_independent_of_basis_change guardedPhi op D.mod
    (fun φ i => hQCondition φ i _ (by simp [FrobeniusProjectiveFiltration.val_mul52 φ (natCast_mem _ N) (a1 i)])) (i := I.ζ) (K := 8 * M ^ 2)
    (by have := hRelation3.grading_rep.1; positivity) (sub_eq_zero.1 (by
      simpa using R I.u _ hOneLeY (by
        have : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hRelation3.grading_rep.1.ne'
        simp only [map_sub, map_pow, MvPolynomial.rename_X, map_one, MvPolynomial.aeval_X, Option.elim, hDataBound,
          Special2.seq2, IsKeyConsistent.ex_pow_eq_ex_mul, sub_eq_zero]
        convert GaloisActionOnDomainPoints.ex_intCast 1 using 2
        push_cast
        field_simp)))) (fun p hp h => by
      obtain ⟨n1, neg_one_zpow_mul_self3, -⟩ := hASpec p hp.2 h
      choose U u1 hLeMul3 hLogBound46 using fun j => E2 (none, c₀) (p.2 ∘ cond j I.u' I.u) (fun f hf => by
        obtain ⟨h0, φ, -, h2⟩ := hp
        have := congrArg (val φ) (R (cond j I.u' I.u) f (y2 _ f hf) (by
          rw [MvPolynomial.aeval_rename, ← hKPow _ _ (cond_mem_grid_and_coords hData j).1 (cond_mem_grid_and_coords hData j).2.1 f hf, (cond_mem_grid_and_coords hData j).2.2, ← hDataBound]
          exact congrArg (MvPolynomial.aeval · f) (funext fun o => o.rec rfl fun _ => rfl)))
        rw [FrobeniusProjectiveFiltration.val_aeval6 φ a1, ← funext h2, FrobeniusProjectiveFiltration.val_zero2, MvPolynomial.aeval_rename] at this
        rw [← this, ← hDataBound, ← show p.2 I.ζ = S I.ζ from h0]
        exact congrArg (MvPolynomial.aeval · f) (funext fun o => o.rec rfl fun _ => rfl)) ⟨⟨_, hData.1⟩, by
          obtain ⟨U, μ, ⟨⟨U₀, v1, v2⟩, v3⟩, -, hMuBound, -⟩ := exists_support_and_log_weight_bound n1 C0 neg_one_zpow_mul_self3 (norm_nonneg p.2) (fun i =>
            (norm_le_pi_norm _ i).trans (by linarith [Real.add_one_le_exp ‖p.2‖])) j
          exact ⟨⟨U₀, (hT _).2 v1, Finset.prod_ne_zero_iff.2 fun c hc => (hMuBound _ (v2 c hc)).1⟩,
            fun o => (v3 o).imp fun c hc => (hMuBound _ hc).1⟩⟩
      exact ⟨U false, U true, u1 _, u1 _, hLeMul3 _, hLeMul3 _, hp.1.trans hDataBound, fun c =>
        ⟨(congrFun (hLogBound46 false) c).symm, (congrFun (hLogBound46 true) c).symm⟩⟩)
    ⟨rfl, ev, rfl, fun i => (D.mod.ev_eq_matrix_expression i).symm⟩ (fun h => cartanForm_map_one (by
      rw [(mul_eq_zero.1 (D.mod.indep _ (hProductBound Z ((hPowLePowNu (by omega)).trans hEvalCondition)) ((eval_reindexed_poly _ J).symm.trans
        h))).resolve_left (MvPolynomial.X_ne_zero 0)]
      exact dvd_zero _)) hData
  clear R hOneLeY y2 hKPow E2 hk Eq hQCondition
  replace hASpec := fun p hp => hASpec _ (hPointCondition p hp).1.2 (s1.mem p hp).1
  have hCondEq : ∀ j (v : Point3 (augmentedCoordinates g r)), cond j (principalSymmetricBlock true v) (principalSymmetricBlock false v) = principalSymmetricBlock j v := fun j v => j.rec rfl rfl
  have hPointwiseBound := fun p hp j => hCondEq j _ ▸ cond_mem_grid_and_coords (hPointCondition p hp).2.2 j
  have hTwoLeXReal : (2 : ℝ) ≤ X := Nat.ofNat_le_cast.2 hTwoLeX
  have one : ∀ {R : ℝ}, 1 ≤ R → 1 ≤ 2 * X * R := fun h => one_le_mul_of_one_le_of_one_le (by linarith) h
  refine ⟨J, 𝒮, Γ, ρ, ⟨cartanForm_map_one, ⟨size p1 (rename6 (hProductBound _ le_rfl) _) (le_trans ?_ (hPowLePowNu (a := n + 2 + (c + 1)) (by omega))),
    s1, s2, fun p hp => ⟨(hPointCondition p hp).2.1 ▸ ((hAuxRel2 g r g r).1 _ _).1.2 ⟨(hPointwiseBound p hp _).1, (hPointwiseBound p hp _).1⟩, (hPointCondition p hp).2.1⟩,
    fun γ => ⟨(hFrame γ).1, (hFrame γ).2.1, fun j => ((b.mem _).1 ((hFrame γ).2.2 j).1).1⟩, fun w => (hSetCondition w).imp fun F h =>
      ⟨h.1.trans (Nat.cast_le.2 ((Nat.mul_le_mul_left _ (Nat.lt_pow_self hTwoLeX).le).trans
        ((pow_add _ _ _).ge.trans (hPowLePowNu (by omega))))), h.2⟩, fun p hp R hR hw j => lo I X t _ _ _ j _ _ (hPointwiseBound p hp j).1
      (hASpec p hp).1 (hASpec p hp).2.1 (one hR) ((hASpec p hp).2.2 R hR hw).1 (hPointwiseBound p hp j).2.1 (hPointwiseBound p hp j).2.2 ?_,
    ⟨hTwoLeC * (2 * X + X * A), fun p hp R hR hw hh j i i' => (hBothBound I C X t _ _ _ j _ _ (hPointwiseBound p hp j).1 (hASpec p hp).1 C0
      (hASpec p hp).2.1 (one hR) ((hASpec p hp).2.2 R hR hw).1 (hPointwiseBound p hp j).2.1 (hPointwiseBound p hp j).2.2
      (((hASpec p hp).2.2 R hR hw).2 hh) i i').trans_eq (by ring)⟩, fun W hW p hp h => ?_⟩,
    fun j γ => (hFrame γ).2.2 j, fun p hp => ⟨(hPointCondition p hp).2.2, (hPointCondition p hp).1.2⟩, hQRelation⟩, hEvalLower⟩
  · rw [Fintype.card_option, Fintype.card_fin, pow_add _ (n + 2)]
    exact Nat.mul_le_mul_right _ (Nat.lt_pow_self hTwoLeX).le
  · rw [← mul_assoc, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (zero_le_one.trans hR)
    exact_mod_cast (Nat.mul_le_mul_right X (Nat.lt_pow_self hTwoLeX).le).trans ((pow_succ _ _).ge.trans
      (hPowLePowNu (a := C' * 2 + 1) (by omega)))
  · obtain ⟨⟨-, φ, e1, e2⟩, e3, hPointSpec⟩ := hPointCondition p hp
    obtain ⟨k, d, k1_2, k2, hLower8, hDCondition⟩ := exists_number_field_and_denominator p1 h3 D.mod φ hW (e1 ▸ h)
    have hXLePowNu := (pow_one X).ge.trans (hPowLePowNu (by omega))
    have hOneLePowAddW : (1 : ℝ) ≤ (X ^ ν : ℕ) + W := le_add_of_le_of_nonneg (Nat.one_le_cast.2 (by omega)) hW
    obtain ⟨⟨N', r1, r2⟩, hArithmeticBound⟩ := ar I c₀ _ _ _ k d _ _ hPointSpec hLower8 (le_add_of_le_of_nonneg (by linarith) (by positivity))
      (fun i => (e2 i : p.2.2 i = _).symm ▸ hDCondition i) (he X _ _ W hTwoLeX hXLePowNu hW k2).2
    simp only [hCondEq] at hArithmeticBound
    refine ⟨⟨N', e3 ▸ r1, r2.trans ((pow_mul _ _ _).ge.trans (pow_le_pow_right₀ hOneLePowAddW (by omega)))⟩, fun j =>
      (hArithmeticBound j).imp fun α h => ⟨h.1, fun x y => (h.2 x y).trans ((pow_le_pow_right₀ hOneLePowAddW (by omega)).trans
        ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)))⟩⟩

end MixedShimura2.UniformizationLift
