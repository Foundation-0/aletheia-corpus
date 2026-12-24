/- Reading edition
Bounds heights of coefficients of derivatives of homogeneous combinations specialized at
monomial points, and finds combinations satisfying comparison and nonvanishing conditions
with controlled coefficient heights.
-/

import P.PureShimura.F.FurtherPropertiesHypothesisCatalogue
import P.PureShimura.B.BoundedPrimitiveElementDerivatives

set_option autoImplicit false
noncomputable section
namespace PureShimura2.SubdataAndModularForms.FieldPredicate2.H
export PureShimura2.FurtherProperties (IsBoundedAlgebraic HasBoundedRepresentative siegelKernelSpanBound IntegralBoundedRelation Condition BoundedSeminormKernelGenerators boundedCoordinateWitness thetaHeightFromCommutingMatrices LinearDescentOfTrivialTorsionFiber ComplexStructureAlgebraicBound JointCoefficientBound TransformationBound IntegralBasisChange BoxColumnHeightBound denominatorBound ThetaSpanInductionStep uniformDegreeBoundStatement StructuralData boundedProjectiveInversePolynomials thetaRatioHeightBound existsGradedFamily boundedHeightBasis)
open MvPolynomial Matrix W W.Closure4 ModelValuationsAndHeights.A Filter Topology
variable {A κ : Type} [Fintype κ] {Y : Set A} {z : A → κ → ℂ} {σ τ : Type} {d : ℕ}

theorem hInput5 [Fintype τ] [DecidableEq τ] (M : Option τ × κ → ℕ) (D : ℕ) (hM : ∀ i, M i ≤ D) (w : ExponentOfDegree (Option τ) d → ℂ) {B : ℝ}
    (hw : ∀ μ, IsBoundedAlgebraic B (w μ)) (ν : κ →₀ ℕ) : IsBoundedAlgebraic (Fintype.card (ExponentOfDegree (Option τ) d) + (d + d * (Fintype.card κ * D)) + B)
      ((aeval (L (M ·)) (pderiv none (G w))).coeff ν) := by
  choose c c1 c2 using fun μ : ExponentOfDegree _ d => coeff_aeval_pderiv_monomial_bound M D hM μ ν
  obtain ⟨φ, hφ⟩ : ∃ φ : MvPolynomial (Option τ) ℂ →ₗ[ℂ] ℂ, ∀ F, φ F = (aeval (L (M ·)) (pderiv none F)).coeff ν :=
    ⟨lcoeff ℂ ν ∘ₗ (aeval (L (M ·))).toLinearMap ∘ₗ (pderiv none).toLinearMap, fun _ => rfl⟩
  have ex : ∀ x : ℝ, x ≤ Real.exp x := fun x => by linarith [Real.add_one_le_exp x]
  have := FurtherProperties.P.ratio_scalar_descends (B' := Fintype.card (ExponentOfDegree (Option τ) d) + (d + d * (Fintype.card κ * D))) Finset.univ (fun μ => c μ) w
    (fun μ _ => hw μ) ((Finset.sum_le_card_nsmul _ _ (d * (Fintype.card κ * D + 1) ^ d : ℝ) fun μ _ => by
      rw [Int.cast_natCast, Nat.abs_cast]; exact_mod_cast c1 μ).trans (by
      rw [Finset.card_univ, nsmul_eq_mul, Real.exp_add, Real.exp_add, Real.exp_nat_mul]
      gcongr
      exacts [ex _, ex _, Real.add_one_le_exp _]))
  rw [← hφ, linear_map_combination_eq_dot]
  simpa only [hφ, c2, Int.cast_natCast, dotProduct] using this
theorem joint_consequence_of_inputs [Fintype τ] [DecidableEq τ] {e Δ Q N : ℕ} {B : ℝ} (h : Condition Y 1 z e Δ Q B) (hB : 0 ≤ B) (hQ : d ≤ Q) (M : Option τ × κ → ℕ)
    (D : ℕ) (hM : ∀ i, M i ≤ D) (hN : Fintype.card (ExponentOfDegree (Option τ) d) = N) (v : ExponentOfDegree _ d → ℂ) (hWitness : VanishesOnClosure Y z (M ·) (G v))
    (φ : _ →ₗ[ℂ] ℂ) (h0 : φ (G v) ≠ 0) : ∃ v : ExponentOfDegree _ d → ℂ, VanishesOnClosure Y z (M ·) (G v) ∧ φ (G v) ≠ 0 ∧ ∀ ν,
      IsBoundedAlgebraic (N + (d + d * (Fintype.card κ * D)) + N * (d * (Fintype.card κ * D + B) + N)) ((aeval (L (M ·)) (pderiv none (G v))).coeff ν) := by
  obtain ⟨S, sY, s1, s2⟩ := h.periodPoints2
  choose! l relativeMass l1 using s1
  have ex : ∀ x : ℝ, x ≤ Real.exp x := fun x => by linarith [Real.add_one_le_exp x]
  have zc : ∀ y ∈ S, l y • z y ∈ transport2 Y 1 z := fun y hy P hP => hP _ ⟨y, sY hy, l y, by simp [_root_.funext_iff]⟩
  have sp := FurtherProperties.P.hSizeBound18 S _ (fun y (μ : ExponentOfDegree _ d) => eval (blockProjectionMatrix (M ·) (l y • z y)) (normExponent μ)) (d * (Fintype.card κ * D + B)) N
    (by positivity) (fun y μ => by
      rw [normExponent, eval_monomial, one_mul, Finsupp.prod_pow]
      refine FurtherProperties.P.mono (FurtherProperties.P.abelianProd _ _ (fun o => μ.1 o * (Fintype.card κ * D + B)) fun o _ => FurtherProperties.P.pow ?_ _) ?_
      · simpa [blockProjectionMatrix] using FurtherProperties.P.ratio_scalar_descends Finset.univ (fun i => M (o, i)) _ (fun i _ => l1 y y.2 i) (le_trans (by
          simpa using Finset.sum_le_card_nsmul Finset.univ (fun i => (M (o, i) : ℝ)) D fun i _ => Nat.cast_le.2 (hM _))
          (ex (Fintype.card κ * D)))
      · rw [← Finset.sum_mul, ← Nat.cast_sum, sum_eq_degree])
    ((Submodule.finrank_le _).trans (by simpa using hN.le)) v fun y => (eval_combination_eq_dot _ v).symm.trans (hWitness _ (zc y y.2))
  rw [linear_map_combination_eq_dot] at h0
  obtain ⟨w, ⟨hWidthBound, hPowLe56⟩, hwProp⟩ := representativeOrZero sp h0
  rw [← linear_map_combination_eq_dot] at hwProp
  refine ⟨w, image_aeval_eq_zero_iff_vanishes.1 ((cone_hom_eq_zero_iff_of_weightedHom (aeval_linearForm_isHomogeneous _ (combination_isHomogeneous w))).2 (s2 d hQ _ (aeval_linearForm_isHomogeneous _ (combination_isHomogeneous w)) fun y hy => ?_)), hwProp, fun ν => ?_⟩
  · have := (eval_combination_eq_dot _ w).trans (hWidthBound ⟨y, hy⟩)
    rw [blockProjection_smul, eval_smul_of_isHomogeneous11 (combination_isHomogeneous w)] at this
    rw [eval_aeval_linearForm]
    exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ (relativeMass y hy))
  · have := hInput5 M D hM w hPowLe56 ν
    rwa [hN] at this
theorem degree_bound_statement_holds2 : denominatorBound := by
  classical
  refine fun e => ⟨((e + 1) ^ (e + 1) + 1) * (e + 2) * 9, fun A κ _ Y z Δ B hB h hs => ?_⟩
  generalize hE : (e + 1) ^ (e + 1) = E at h ⊢
  obtain ⟨d, hδ⟩ : ∃ d, (e + 1) * (Δ * (e + 1) ^ e) = d := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N, Fintype.card (ExponentOfDegree (Option (Fin (e + 1))) d) = N := ⟨_, rfl⟩
  have d1 : d + 1 ≤ (Δ + 2) ^ (E + 1) := by
    have : E < (Δ + 2) ^ E := Nat.lt_pow_self (by omega)
    rw [← hδ, mul_left_comm, ← pow_succ', hE, pow_succ]
    nlinarith
  have d2 : ∀ j ≤ e + 2, (d + 1) ^ j ≤ (Δ + 2) ^ ((E + 1) * (e + 2)) := fun j hj =>
    (Nat.pow_le_pow_right (by omega) hj).trans (by rw [pow_mul]; exact Nat.pow_le_pow_left d1 _)
  have d3 := (hN ▸ card_baseFamily_le _ d).trans (d2 _ (by simp))
  have hDOne := d2 1 (by omega)
  have hPowLe := (Nat.pow_le_pow_left (by omega : d - 1 + 1 ≤ d + 1) e).trans (d2 e (by omega))
  have hLeSelfPow : Δ + 2 ≤ (Δ + 2) ^ ((E + 1) * (e + 2)) := Nat.le_self_pow (by positivity) _
  have c0 : (0 : ℝ) ≤ Fintype.card κ := Nat.cast_nonneg _
  have hDeltaNonneg : (0 : ℝ) ≤ Δ := Nat.cast_nonneg _
  have hWidthBound : (Δ + Fintype.card κ + B + 2 : ℝ) ≤ (Δ + Fintype.card κ + B + 2) ^ ((E + 1) * (e + 2)) :=
    le_self_pow₀ (by linarith) (by positivity)
  have hPowLe56 : (((Δ + 2) ^ ((E + 1) * (e + 2)) : ℕ) : ℝ) ≤ (Δ + Fintype.card κ + B + 2) ^ ((E + 1) * (e + 2)) := by
    push_cast
    exact pow_le_pow_left₀ (by positivity) (by linarith) _
  rw [pow_mul] at h
  rw [pow_mul, pow_mul (_ : ℝ)]
  generalize (Δ + 2) ^ ((E + 1) * (e + 2)) = U at *
  generalize (Δ + Fintype.card κ + B + 2 : ℝ) ^ ((E + 1) * (e + 2)) = W at *
  have hUNine : U + U * U ≤ U ^ 9 := le_trans (by nlinarith [Nat.mul_le_mul_right (U * U) (show 2 ≤ U by omega)])
    (Nat.pow_le_pow_right (by omega) (by omega : 3 ≤ 9))
  rw [pow_one] at hDOne
  have hW := poly_le_pow_nine N d _ B W (Nat.cast_nonneg _) (Nat.cast_nonneg _) c0 hB (le_trans (Nat.cast_le.2 d3) hPowLe56)
    (le_trans (Nat.cast_le.2 (by omega : d ≤ U)) hPowLe56) (by linarith) (by linarith) (by linarith)
  choose 𝒟 e1 e2 using fun y : Y => show ∃ 𝒟 : MvPolynomial κ ℂ, eval (z y) 𝒟 ≠ 0 ∧ 𝒟.IsHomogeneous (d - 1) ∧
      (∀ μ, IsBoundedAlgebraic (W ^ 9) (𝒟.coeff μ)) ∧ ∀ k f i (P Q : MvPolynomial κ ℂ), Int Y Set.univ k f z → P.IsHomogeneous (i + k) →
      Q.IsHomogeneous i → (∃ y ∈ Y, eval (z y) Q ≠ 0) → (∀ y ∈ Y, f y * eval (z y) Q = eval (z y) P) → ∃ R : MvPolynomial κ ℂ,
      R.IsHomogeneous (d - 1 + k) ∧ ∀ y ∈ Y, eval (z y) Q ≠ 0 → f y * eval (z y) 𝒟 = eval (z y) R by
    obtain ⟨Φ, p1, p2, hTwoPowAck, hFourSmul, hQuintic⟩ := hs y y.2
    have : IsDomain (CoordinateRing5 Y 1 z) := cone_ring_isDomain h.exists_torsion_mul_eval_ne_zero ⟨y, y.2⟩
    rw [← closure_eq_homogeneous_vanishing, ← p2] at hQuintic
    obtain ⟨M, m1, hRhoInv, hBoundTwo, hMul, v, hStep, hKeyAux⟩ := exists_bounded_projection_with_nonzero_deriv h.deg p1 hFourSmul hQuintic (p2 ▸ hTwoPowAck) (fun P hP => hP _ ⟨y, y.2, 1, by simp [p2]⟩) hδ hN
    obtain ⟨w, t1, t2, hwSpec⟩ := joint_consequence_of_inputs h hB (by omega) M _ m1 hN v hStep _ hKeyAux
    exact ⟨_, by rw [eval_aeval_linearForm, ← p2, ← evalNoneDeriv_apply]; exact t2, aeval_linearForm_isHomogeneous _ (combination_isHomogeneous w).pderiv, fun μ => FurtherProperties.P.mono (hwSpec μ) (by push_cast; exact hW),
      exists_homogeneous_derivative_relation hRhoInv hBoundTwo hMul (combination_isHomogeneous w) t1⟩
  obtain ⟨m, m1, I, ⟨J, hFirstCond⟩, hSum⟩ := exists_max_rank_minor_basis (fun y q : Y => eval (z y) (𝒟 q)) (Δ * (d - 1 + 1) ^ e) fun r J hBound =>
    h.deg (d - 1) r (fun i => 𝒟 (J i)) (fun i => (e2 (J i)).1) hBound
  refine ⟨d - 1, m, 𝒟 ∘ J, le_trans (add_le_add (by omega) (m1.trans (Nat.mul_le_mul (by omega) hPowLe))) hUNine, fun y hy => ?_,
    fun j => e2 (J j)⟩
  obtain ⟨c, hc⟩ := hSum J hFirstCond ⟨y, hy⟩
  obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero ((hc ⟨y, hy⟩).symm.trans_ne (e1 ⟨y, hy⟩))
  exact ⟨j, right_ne_zero_of_mul hj⟩

end PureShimura2.SubdataAndModularForms.FieldPredicate2.H
