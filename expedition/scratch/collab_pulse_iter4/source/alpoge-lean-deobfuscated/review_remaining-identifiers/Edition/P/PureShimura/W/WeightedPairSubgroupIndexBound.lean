/- Reading edition
Combines weighted structural data with spread and descent hypotheses to bound the index of
the compatible pair subgroup polynomially in the input sizes.
-/

import P.PureShimura.C.CongruenceActionPairSubgroup
import P.SpecialPoints.B.BoundedWitnessBlocksForData
import P.PureShimura.W.WeightedBoxConjugationStatements
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PureShimuraBounds2.WeightedTensor.Sc]
set_option autoImplicit false
noncomputable section
namespace PureShimura2.SubdataAndModularForms.R
open Matrix Complex PureShimura2.L
open Siegel2 (CoordinateFamily MatrixFamily SymplecticIndex siegelProof hcLe2 periodGraphQuotient periodGraphInclusion toR intToRat intMatrixToReal2 IsInfinitesimallySymplectic conjugateTauMatrix complex_structure_properties gram_bounds)
open Siegel2.GaloisActionOnDomainPoints (local_rules)
open W (IsBoundedAlgebraic HasBoundedRepresentative IsTrivialOn realSquareMatrix reindexRat IsReduced2 isIrreducibleDatum hasBoundedDenominator)
open EntrywiseAnalyticAt (blockMinGram tensor2 domainActionMatrix)
open Siegel2.ThetaAndLieBounds.T (intMatrixToReal_mul3 intMatrixToReal_inv_mul toR_intCast2 up matrix_congr_iff_exists_smul)
variable {D : Datum2} {g B : ℕ} {q : ℚ} {l : SquareMatrix D.n ℚ} {r : Fin D.n → MatrixFamily g ℚ} {τ : Vec2 D.n ℝ → CoordinateFamily g} {x y v : Vec2 D.n ℝ} {γ : IntGL D.n}
theorem weighted_pair_subgroup_index_bound (gatherAt : PureShimuraBounds2.WeightedTensor.AdaptedPolynomialBasis) (hRate3 : ReductionTheoryBounds) (exceptionRateNNReal : SmallPointNearFixedLocus) : periodMapEquivariance := fun n g q => by
  obtain ⟨c, approximable_families_have_structure⟩ := approximable_families_have_structure gatherAt hRate3 n g q
  obtain ⟨c₁, exceptionRateNNReal⟩ := exceptionRateNNReal n
  refine ⟨((2 * c₁ + 1 + 1) * c * 3 + 1 + 1 + 1 + 1) * ((n + (g + g) * (g + g) + 1) * ((g + g) * (g + g))),
    fun D l r τ B n1 s1 hAdjoint h l1 N hNSpec => ?_⟩
  have fx : ∀ v, realSquareMatrix l *ᵥ v = v := fun v => by rw [l1, show realSquareMatrix 1 = 1 from realMatrix_one, one_mulVec]
  have cm : ∀ γ, queryKey γ * l = l * queryKey γ := fun γ => by rw [l1, one_mul, mul_one]
  obtain ⟨y, hy, hyFix, -⟩ := exceptionRateNNReal D B n1 s1 hAdjoint B l D.y₀ h.inv.1 h.inv.2.2.1 ⟨EntrywiseAnalyticAt.P.base_point_mem_domain, fx _⟩
  obtain ⟨m, V, R, z, approximable_families_have_structure⟩ := approximable_families_have_structure D l r τ B n1 s1 hAdjoint h
  obtain ⟨⟨t, -, t2, -, hTSpec⟩, approximable_families_have_structure⟩ := approximable_families_have_structure ((B + B + 2) ^ c₁)
  obtain ⟨P, -, hP, -⟩ := approximable_families_have_structure y hy hyFix
  choose _ δ hδ using fun a : D.level2 3 => approximable_families_have_structure _ (action_mem_fixed_locus_of_commute a.2 (cm _) hy) (spread_bound_preserved_by_action a.2 hyFix)
  obtain ⟨ζ, Z, hZeta, hZ, hCenterAux⟩ := h.lieCenter
  obtain ⟨f, f1, f2, -⟩ := Submodule.exists_fun_fin_finrank_span_eq ℝ (intMatrixToReal2 '' Z)
  choose W hWidthBound periodVector3 using f1
  have hs := (Submodule.span ℝ (intMatrixToReal2 '' Z)).finrank_le
  have zc : ∀ k, ζ * intMatrixToReal2 (W k) = intMatrixToReal2 (W k) * ζ := fun k => (Commute.span_left (by
    rintro _ ⟨A', a', rfl⟩
    exact (intMatrixToReal_mul3 _ _).symm.trans ((congrArg intMatrixToReal2 ((hZ A' a').2.2.1 _ (hWidthBound k))).trans (intMatrixToReal_mul3 _ _))) ζ hZeta).eq
  rw [← f2, ← funext periodVector3] at hZeta
  clear periodVector3 f2 f
  generalize Module.finrank ℝ (Submodule.span ℝ (intMatrixToReal2 '' Z)) = s at hs W hWidthBound hZeta zc
  let d : D.level2 3 → Option (Fin D.n ⊕ Fin s) → MatrixFamily g ℤ := fun a o => o.elim (of fun i j => (δ a).1 i j % N)
    fun u => (δ a).1 * u.elim (fun i => hControl5 R (a.1.1 *ᵥ P.1ᵀ i)) W * (δ a)⁻¹.1
  obtain ⟨Γ, hΓ⟩ : ∃ Γ : Subgroup (IntGL D.n), ∀ γ, γ ∈ Γ ↔ ∃ δ, (γ, δ) ∈ pairConsistencyIndicator h N := ⟨(pairConsistencyIndicator h N).map (MonoidHom.fst _ _), fun γ =>
    ⟨by rintro ⟨a, m, rfl⟩; exact ⟨a.2, m⟩, fun ⟨δ, m⟩ => ⟨_, m, rfl⟩⟩⟩
  have key : ∀ a b, d a = d b → a.1 * b.1⁻¹ ∈ Γ := fun a b e => by
    let φ : D.level2 3 → MatrixFamily g ℝ →ₗ[ℝ] MatrixFamily g ℝ := fun a => LinearMap.mulRight ℝ (intMatrixToReal2 (δ a)⁻¹.1) ∘ₗ LinearMap.mulLeft ℝ (intMatrixToReal2 (δ a).1)
    have e1 : ∀ u : Fin D.n ⊕ Fin s, φ a (intMatrixToReal2 (u.elim (fun i => hControl5 R (a.1.1 *ᵥ P.1ᵀ i)) W)) =
        φ b (intMatrixToReal2 (u.elim (fun i => hControl5 R (b.1.1 *ᵥ P.1ᵀ i)) W)) := fun u => by
      have := congrArg intMatrixToReal2 (congrFun e (some u))
      simp only [d, Option.elim, intMatrixToReal_mul3] at this
      exact this
    have e2 : φ a ζ = φ b ζ := LinearMap.eqOn_span (by rintro _ ⟨k, rfl⟩; exact e1 (.inr k)) hZeta
    have hPhiActionEq : ∀ x, φ a (rhoLinear r (act2 a x)) = φ b (rhoLinear r (act2 b x)) := fun x => by
      obtain ⟨c, rfl⟩ := exists_coords_in_basis P x
      simp only [act2, mulVec_sum, mulVec_smul, map_sum, map_smul, ← castVec_mulVec2]
      refine Finset.sum_congr rfl fun i _ => congrArg _ (smul_right_injective _ (Nat.cast_ne_zero (R := ℝ).2 z.m0.ne') ?_)
      simpa only [Sum.elim_inl, z.hR, map_smul] using e1 (.inl i)
    refine (hΓ _).2 ⟨(δ a)⁻¹ * δ b, mul_mem a.2 (inv_mem b.2), matrix_congr_iff_exists_smul.2 ?_, cm _, fun x hx => ?_⟩
    · rw [← Siegel2.ThetaAndLieBounds.T.inv_mul2 (δ a), Submonoid.coe_mul, map_mul, map_mul, matrix_congr_iff_exists_smul.1 (show Siegel2.CongruentMod N (δ b).1 (δ a).1 from fun i j =>
        Int.ModEq.dvd (congrFun (congrFun (congrFun e none) i) j))]
    have f := action_mem_fixed_locus_of_commute a.2 (cm _) (action_mem_fixed_locus_of_commute (inv_mem b.2) (cm _) hx)
    have := hPhiActionEq (act2 b.1⁻¹ x)
    rw [← action_mul5 b.1, mul_inv_cancel, action_one8] at this
    rw [action_mul_apply3 _ _ (signMatrix h hx), ← (complex_structure_properties g).2.1 (Siegel2.GaloisActionOnDomainPoints.integral_action_preserves_siegel gram_bounds (δ a) (signMatrix h f)).1 (Siegel2.GaloisActionOnDomainPoints.integral_action_preserves_siegel gram_bounds (δ b) (signMatrix h hx)).1 (by
      rw [Siegel2.ThetaAndLieBounds.T.periodComplexStructure_action gram_bounds _ (signMatrix h f), Siegel2.ThetaAndLieBounds.T.periodComplexStructure_action gram_bounds _ (signMatrix h hx), (hCenterAux _ f).2, (hCenterAux _ hx).2]
      change φ a _ = φ b _
      rw [map_add, map_add, map_smul, map_smul, e2, rho_linear_apply, rho_linear_apply, this]), ← action_mul_apply3 _ _ (signMatrix h f), inv_mul_cancel, symplecticAction_one, action_mul5]
  have q0 : (0 : ℝ) < q := by exact_mod_cast h.inv.2.2.2.2
  obtain ⟨sol, hSol⟩ := stepIndex (ι := Option (Fin D.n ⊕ Fin s) × SymplecticIndex g × SymplecticIndex g) _ _ (((B + (B + B + 2) ^ c₁ + 2) ^ c) ^ 3 + N)
    (fun a i => d a i.1 i.2.1 i.2.2) (fun a => by
    have f := action_mem_fixed_locus_of_commute a.2 (cm _) hy
    push_cast at t t2 hTSpec hP hδ ⊢
    generalize ((B : ℝ) + (B + B + 2) ^ c₁ + 2) ^ c = T at t t2 hTSpec hP hδ
    rintro ⟨_ | u, i, j⟩
    · exact le_add_of_nonneg_of_le (by positivity) (by
        exact_mod_cast (abs_of_nonneg (Int.emod_nonneg _ (by omega))).trans_le (Int.emod_lt_of_pos _ (by omega)).le)
    have k : ∀ A, IsInfinitesimallySymplectic (intMatrixToReal2 A) → digitIndex (hcLe2 (τ (act2 a y))) (intMatrixToReal2 A) ≤ T ^ 5 → |(((δ a).1 * A * (δ a)⁻¹.1) i j : ℝ)| ≤ T ^ 3 + N :=
      fun A s k => le_add_of_le_of_nonneg (abs_le_pow_of_sq_le t (by
        have := (hδ a).hA _ s i j
        rw [← intMatrixToReal_mul3, ← intMatrixToReal_mul3] at this
        exact this.trans ((mul_le_mul_of_nonneg_left k (by positivity)).trans_eq (by ring)))) N.cast_nonneg
    obtain i | i := u
    · obtain ⟨b1, hCoeffMem⟩ := z.digitIndex h f (fx (frameZeroSet (a.1.1 *ᵥ P.1ᵀ i)))
      rw [show hPolar D (act2 a y) (frameZeroSet (a.1.1 *ᵥ P.1ᵀ i)) = hPolar D y (frameZeroSet (P.1ᵀ i)) by rw [castVec_mulVec2]; exact pair_form_invariant_of_congruence a.2 y _] at hCoeffMem
      exact k _ b1 (hCoeffMem.trans ((mul_le_pow_add8 t (hTSpec.trans_eq (pow_one T).symm) (mul_le_pow_add8 t (pow_le_pow_left₀ (Nat.cast_nonneg _) t2 2)
        ((hP i).trans_eq (pow_one T).symm) (domainPairMatrix_nonneg2 hy.1 _)) (mul_nonneg (sq_nonneg _) (domainPairMatrix_nonneg2 hy.1 _))).trans (pow_le_pow_of_le6 t (by omega))))
    · have b1 := symplectic_cast_iff.2 (hZ _ (hWidthBound i)).2.1
      refine k _ b1 ((trace_form_eq_int_of_commute (signMatrix h f) b1 ?_).trans_le (le_trans (by exact_mod_cast (hZ _ (hWidthBound i)).1)
        (le_trans (a := (B : ℝ)) (by linarith) (le_self_pow₀ (one_le_two.trans t) (by omega)))))
      rw [(hCenterAux _ f).2, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, (hZ _ (hWidthBound i)).2.2.2 _ f.2, zc])
    fun a b e => key a b (funext fun o => Matrix.ext fun i j => congrFun e (o, i, j))
  replace hSol := hSol.trans (discriminant_estimates_le_bound B N c c₁ (m := (n + (g + g) * (g + g) + 1) * ((g + g) * (g + g))) (by
    rw [Module.finrank_matrix, Module.finrank_self, mul_one, Fintype.card_sum, Fintype.card_fin] at hs
    simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, Fintype.card_option]
    exact Nat.mul_le_mul_right _ (by omega)))
  generalize (B + N + 2) ^ _ = Y at hSol ⊢
  exact ⟨Γ, ⟨fun γ m => ((hΓ γ).1 m).elim fun _ k => k.1, sol, hSol⟩, fun γ m => ((hΓ γ).1 m).imp fun _ k =>
    ⟨k.2.1, fun y hy => k.2.2.2 y ⟨hy, fx y⟩⟩⟩
end PureShimura2.SubdataAndModularForms.R
