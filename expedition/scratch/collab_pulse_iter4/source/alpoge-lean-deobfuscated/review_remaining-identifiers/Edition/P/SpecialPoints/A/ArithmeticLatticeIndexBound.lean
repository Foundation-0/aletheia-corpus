/- Reading edition
Proves that the lattice of compatible automorphisms has index bounded by an explicit tower
function of the complexity parameter, assuming two auxiliary inputs.
-/

import P.SpecialPoints.S.SiegelConjugationAndCosetBounds

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.B.IndexBound
open Matrix PureShimura2 PureShimura2.L PureShimura2.SubdataAndModularForms PureShimura2.SubdataAndModularForms.R
open Siegel2 (CoordinateFamily MatrixFamily SymplecticIndex siegelProof hcLe2 extendModuli intMatrixToReal2 IsInfinitesimallySymplectic complex_structure_properties gram_bounds)
open GrowthBounds (E Le)
open W (IsTrivialOn realSquareMatrix)
open Siegel2.ThetaAndLieBounds.T (intMatrixToReal_mul3 intMatrixToReal_inv_mul matrix_congr_iff_exists_smul)

theorem defectIdeal (exists_lower_bound_of_four_places : Siegel2.ExplicitReducedMetricBounds) (hFrame7 : Siegel2.ExplicitIntegerTraceBound) : LatticeIndexBound := fun D g r τ B q N R Λ ⟨b, hScaleChain, y, hy, yR⟩ h hGatherAt hLatticeInput hIndexInput hRatMatrixToReal hThetaTranslateNorm reducedFiltrationStepEstimate hLambdaAux3 hΛ => by
  have fx : ∀ v, realSquareMatrix (1 : SquareMatrix D.n ℚ) *ᵥ v = v := fun v => by rw [show realSquareMatrix 1 = 1 from realMatrix_one, one_mulVec]
  have hLevelOnePreserves : ∀ a : D.level2 1, IsAut2 D.L D.y₀ a.1 := fun a => (((canonical_heights_holds3 D 1).1 _).1 a.2).1
  have hActionMem : ∀ (a : D.level2 1) x, x ∈ D.X → act2 a.1 x ∈ IsTrivialOn D (realSquareMatrix 1) := fun a x m => ⟨(hLevelOnePreserves a).2.le ⟨x, m, rfl⟩, fx _⟩
  obtain ⟨m, V, S, z, hm⟩ := exists_bounded_data h
  choose δ hδ using fun a : D.level2 1 => pow_bound_le_counting_bound exists_lower_bound_of_four_places hFrame7 b hGatherAt hLatticeInput _ (signMatrix h (hActionMem a y hy))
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
  rw [Module.finrank_matrix, Module.finrank_self, mul_one, Fintype.card_sum, Fintype.card_fin] at hs
  have hP := scaleParameter hScaleChain yR
  generalize (1 : IntGL D.n) = P at hP
  have m0 := Nat.cast_ne_zero (R := ℝ).2 z.m0.ne'
  let A : D.level2 1 → Fin D.n ⊕ Fin s → MatrixFamily g ℤ := fun a u => u.elim (fun i => hControl5 S (a.1.1 *ᵥ P.1ᵀ i)) W
  let d : D.level2 1 → Option (Fin D.n ⊕ Fin s) → MatrixFamily g ℤ := fun a o => o.elim (of fun i j => (δ a).1 i j % N)
    fun u => (δ a).1 * A a u * (δ a)⁻¹.1
  have key : ∀ a b, d a = d b → (∀ i j, a.1.1 i j % 3 = b.1.1 i j % 3) → a.1 * b.1⁻¹ ∈ Λ := fun a b e e' => by
    let φ : D.level2 1 → MatrixFamily g ℝ →ₗ[ℝ] MatrixFamily g ℝ := fun a => LinearMap.mulRight ℝ (intMatrixToReal2 (δ a)⁻¹.1) ∘ₗ LinearMap.mulLeft ℝ (intMatrixToReal2 (δ a).1)
    have e1 : ∀ u : Fin D.n ⊕ Fin s, φ a (intMatrixToReal2 (A a u)) = φ b (intMatrixToReal2 (A b u)) := fun u => by
      have := congrArg intMatrixToReal2 (congrFun e (some u))
      simp only [d, Option.elim, intMatrixToReal_mul3] at this
      exact this
    have e2 : φ a ζ = φ b ζ := LinearMap.eqOn_span (by rintro _ ⟨k, rfl⟩; exact e1 (.inr k)) hZeta
    have hPhiActionEq : ∀ x, φ a (rhoLinear r (act2 a x)) = φ b (rhoLinear r (act2 b x)) := fun x => by
      obtain ⟨c, rfl⟩ := exists_coords_in_basis P x
      simp only [act2, mulVec_sum, mulVec_smul, map_sum, map_smul, ← castVec_mulVec2]
      refine Finset.sum_congr rfl fun i _ => congrArg _ (smul_right_injective _ m0 ?_)
      simpa only [A, Sum.elim_inl, z.hR, map_smul] using e1 (.inl i)
    refine hΛ _ ((δ a)⁻¹ * δ b) (matrix_congr_iff_exists_smul.2 ?_) ⟨((canonical_heights_holds3 D 3).1 _).2 ⟨hLevelOnePreserves (a * b⁻¹), fun i j => ?_⟩, fun x hx => ?_⟩
    · rw [← Siegel2.ThetaAndLieBounds.T.inv_mul2 (δ a), Submonoid.coe_mul, map_mul, map_mul, matrix_congr_iff_exists_smul.1 (show Siegel2.CongruentMod N (δ b).1 (δ a).1 from fun i j =>
        Int.ModEq.dvd (congrFun (congrFun (congrFun e none) i) j))]
    · rw [Units.val_mul, ← Units.mul_inv b.1, ← sub_mul, mul_apply]
      exact Finset.dvd_sum fun k _ => (Int.ModEq.dvd (e' i k).symm).mul_right _
    have f : act2 a.1 (act2 b.1⁻¹ x) ∈ IsTrivialOn D (realSquareMatrix 1) := hActionMem a _ (hActionMem b⁻¹ x hx).1
    have hx : x ∈ IsTrivialOn D (realSquareMatrix 1) := ⟨hx, fx x⟩
    have := hPhiActionEq (act2 b.1⁻¹ x)
    rw [← action_mul5 b.1, mul_inv_cancel, action_one8] at this
    rw [action_mul_apply3 _ _ (signMatrix h hx), ← (complex_structure_properties g).2.1 (Siegel2.GaloisActionOnDomainPoints.integral_action_preserves_siegel gram_bounds (δ a) (signMatrix h f)).1 (Siegel2.GaloisActionOnDomainPoints.integral_action_preserves_siegel gram_bounds (δ b) (signMatrix h hx)).1 (by
      rw [Siegel2.ThetaAndLieBounds.T.periodComplexStructure_action gram_bounds _ (signMatrix h f), Siegel2.ThetaAndLieBounds.T.periodComplexStructure_action gram_bounds _ (signMatrix h hx), (hCenterAux _ f).2, (hCenterAux _ hx).2]
      change φ a _ = φ b _
      rw [map_add, map_add, map_smul, map_smul, e2, rho_linear_apply, rho_linear_apply, this]), ← action_mul_apply3 _ _ (signMatrix h f), inv_mul_cancel, symplecticAction_one, action_mul5]
  have hThreeLeR : 3 ≤ R := le_trans (by omega) (show 65536 ≤ R from b)
  obtain ⟨ν, hν⟩ : ∃ ν : ℕ, ν = (B + q) * (m ^ 2 * (R ^ 5 * (1 + 2 * R ^ 7))) + R := ⟨_, rfl⟩
  have hLeftSummandLeNu := (Nat.le_add_right _ R).trans hν.ge
  have hRLeNu := (Nat.le_add_left R _).trans hν.ge
  have sp : ∀ (a : D.level2 1) x, (m : ℝ) • rhoLinear r x ∈ Submodule.span ℝ (Set.range fun u => intMatrixToReal2 (A a u)) := fun a x => by
    obtain ⟨c, e⟩ := exists_coords_in_basis P (act2 a.1⁻¹ x)
    replace e := congrArg (act2 a.1) e
    rw [← action_mul5, mul_inv_cancel, action_one8] at e
    rw [e]
    simp only [act2, mulVec_sum, mulVec_smul, map_sum, map_smul, ← castVec_mulVec2, Finset.smul_sum]
    exact sum_mem fun k _ => by
      rw [smul_comm]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨.inl k, z.hR _⟩)
  have sz : ∀ a u i j, |(((δ a).1 * A a u * (δ a)⁻¹.1) i j : ℝ)| ≤ E 7 R * ν := fun a => hδ a _ (A a) ν
    (Nat.cast_pos.2 (by omega)) fun u => by
      have f := hActionMem a y hy
      obtain i | i := u
      · obtain ⟨b1, hSecondCond⟩ := z.digitIndex h f (fx (SubdataAndModularForms.frameZeroSet (a.1.1 *ᵥ P.1ᵀ i)))
        rw [show hPolar D (act2 a y) (SubdataAndModularForms.frameZeroSet (a.1.1 *ᵥ P.1ᵀ i)) = hPolar D y (SubdataAndModularForms.frameZeroSet (P.1ᵀ i)) by
          rw [castVec_mulVec2]; exact PureShimura2.SubdataAndModularForms.A.Is.hPolar (m := D.mem) (m' := D.mem) ⟨(cast_integral_matrix_inv_products a.1).1, cast_matrix_intertwines_ad (hLevelOnePreserves a)⟩ y _, Rat.cast_natCast] at hSecondCond
        refine ⟨b1, hSecondCond.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hP i) (sq_nonneg _)) (by positivity)).trans
          (by exact_mod_cast hLeftSummandLeNu)), ?_⟩
        show _ * intMatrixToReal2 (hControl5 S _) * _ ∈ _
        rw [z.hR, mul_smul_comm, smul_mul_assoc, isActiveSlot h fx f]
        exact sp a _
      · have b1 := symplectic_cast_iff.2 (hZ _ (hWidthBound i)).2.1
        have c : hcLe2 (τ (act2 a y)) * intMatrixToReal2 (W i) = intMatrixToReal2 (W i) * hcLe2 (τ (act2 a y)) := by
          rw [(hCenterAux _ f).2, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, (hZ _ (hWidthBound i)).2.2.2 _ f.2, zc]
        refine ⟨b1, (trace_form_eq_int_of_commute (signMatrix h f) b1 c).trans_le (by exact_mod_cast (hZ _ (hWidthBound i)).1.trans (Nat.cast_le.2 (hIndexInput.trans hRLeNu))), ?_⟩
        show _ * intMatrixToReal2 (W i) * _ ∈ _
        rw [c, mul_assoc, ((complex_structure_properties g).1 _ (signMatrix h f)).1, mul_neg_one]
        exact neg_mem (Submodule.subset_span ⟨.inr i, rfl⟩)
  have hAbsModCastLe : ∀ (x : ℤ) (k : ℕ), 0 < k → k ≤ R → |((x % k : ℤ) : ℝ)| ≤ (E 7 R * ν + R : ℕ) := fun x k hKPos hKLeR => by
    exact_mod_cast (abs_of_nonneg (Int.emod_nonneg x (by omega))).trans_le ((Int.emod_lt_of_pos x (by omega)).le.trans
      (Nat.cast_le.2 (hKLeR.trans (Nat.le_add_left R (E 7 R * ν)))))
  obtain ⟨T, t1, t2⟩ := exists_bounded_coset_cover (ι := (Option (Fin D.n ⊕ Fin s) × SymplecticIndex g × SymplecticIndex g) ⊕ Fin D.n × Fin D.n) Λ (D.level2 1) (E 7 R * ν + R)
    (fun a => Sum.elim (fun i => d a i.1 i.2.1 i.2.2) fun i => a.1.1 i.1 i.2 % 3) (fun a => by
      rintro (⟨_ | u, i, j⟩ | ⟨i, j⟩)
      · exact hAbsModCastLe _ N hThetaTranslateNorm reducedFiltrationStepEstimate
      · exact (sz a u i j).trans (by exact_mod_cast Nat.le_add_right _ _)
      · exact hAbsModCastLe _ 3 three_pos hThreeLeR)
    fun a b e => key a b (funext fun o => Matrix.ext fun i j => congrFun e (.inl (o, i, j))) fun i j => congrFun e (.inr (i, j))
  refine ⟨hLambdaAux3, T, t1.trans (GrowthBounds.up (j := 8) ?_), fun γ a => t2 γ (((canonical_heights_holds3 D 1).1 γ).2 ⟨a, fun i j => by simp⟩)⟩
  have n1 := hScaleChain.1
  have m1 : m ≤ E 7 R := GrowthBounds.up (hm.trans (GrowthBounds.le_E_one_of_Le b (Le.pow (.pairSub hIndexInput) (Le.add (.pairSub n1) .discriminant_estimates_le_bound))))
  have s1 : s ≤ E 7 R := GrowthBounds.up (hs.trans (GrowthBounds.le_E_one_of_Le b (Le.mul (Le.add (.pairSub hLatticeInput) (.pairSub hLatticeInput)) (Le.add (.pairSub hLatticeInput) (.pairSub hLatticeInput)))))
  have a1 := GrowthBounds.le_E_of_le 7 n1
  have a2 := GrowthBounds.le_E_of_le 7 hLatticeInput
  have a3 := GrowthBounds.le_E_of_le 7 hIndexInput
  have hTowerBound := GrowthBounds.le_E_of_le 7 hRatMatrixToReal
  have hTowerGrowth := GrowthBounds.le_E 7 R
  simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, Fintype.card_option, hν]
  refine GrowthBounds.le_E_succ_of_Le b ?_
  generalize E 7 R = X at m1 s1 a1 a2 a3 hTowerBound hTowerGrowth ⊢
  have hXLeSelf := le_refl X
  repeat' first | exact Le.pairSub (by with_reducible assumption) | (apply Le.of_nat2; decide) | apply Le.add | apply Le.mul | apply Le.pow

end PureShimuraBounds2.B.IndexBound
