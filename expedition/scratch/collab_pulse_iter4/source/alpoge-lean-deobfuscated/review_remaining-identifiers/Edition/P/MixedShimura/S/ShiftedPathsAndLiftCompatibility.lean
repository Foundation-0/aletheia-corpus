/- Reading edition
Records identities for corner grid matrices, shows the compatibility map on block lift
components is injective, and assembles a lift statement from arithmetic, height and growth
inputs.
-/

import Mathlib
import P.MixedShimura.S.SiegelBlockDerivativesAndSymmetry
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace MixedShimura2.AnalyticUniformization.SymplecticGrowth
open Matrix Complex Filter Topology Metric Siegel2 Siegel2.AnalyticUniformization
variable {G g r : ℕ}

theorem hermitianDomain2 {S : ReducedFourVertexData r ℝ} (hS : S.IsSymm) {c t : ℝ} (h : ∀ i j, |S i j| ≤ c) (ht : r * c < t) :
    (S + t • (1 : ReducedFourVertexData r ℝ)).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos (hS.add (isSymm_one.smul t)) fun x hx => ?_
  have h1 : 0 < x ⬝ᵥ x := lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg _)
    fun e => hx (dotProduct_self_eq_zero.1 e.symm)
  have h2 : ∑ i, ∑ j, -(c / 2 * (x i * x i + x j * x j)) ≤ x ⬝ᵥ S *ᵥ x := Finset.sum_le_sum fun i _ => by
    rw [mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have a := abs_le.1 (h i j)
    nlinarith [mul_nonneg (sub_nonneg.2 a.1) (sq_nonneg (x i + x j)), mul_nonneg (sub_nonneg.2 a.2) (sq_nonneg (x i - x j))]
  simp only [Finset.sum_neg_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_left_comm _ (r : ℝ)] at h2
  rw [star_trivial, add_mulVec, dotProduct_add, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul]
  have h3 := mul_lt_mul_of_pos_right ht h1
  change -(c / 2 * (r * (x ⬝ᵥ x) + r * (x ⬝ᵥ x))) ≤ _ at h2
  linarith

theorem sym_grid_corner_identities (c : ℂ) : sym (upperTriangularCoords (idempotent_combination_mul g (1 : CoordinateFamily r))) = idempotent_combination_mul g 1 ∧ c • idempotent_combination_mul g (1 : CoordinateFamily r) = idempotent_combination_mul g (c • 1) := by
  constructor
  · exact sym_unsym_of_transpose_eq ((isSymm_zero.fromBlocks transpose_zero isSymm_one).submatrix _)
  · ext i j
    simp only [idempotent_combination_mul, reindex_apply, Matrix.smul_apply, submatrix_apply]
    rcases finSumFinEquiv.symm i with i | i <;> rcases finSumFinEquiv.symm j with j | j <;> simp

theorem shift (base_ad_cube_mul_vec : MixedCoordinateStatement) {β : ℂ → Point3 (g + r)} (hβ : AnalyticOnNhd ℂ β upperHalf) (hm : ∀ u ∈ upperHalf, sym (β u) ∈ siegelBlockMatrices g r) {C : ℝ}
    (hC : ∀ u ∈ upperHalf, ∀ i j, |(hSignSq (sym (β u)) i j).im| ≤ C * (1 + u.im)) : ∃ (N : ℝ) (w : Point3 (g + r)),
      AnalyticOnNhd ℂ (fun u => β u + (N * (u + I)) • w) upperHalf ∧ ∀ u ∈ upperHalf, β u + (N * (u + I)) • w ∈ heightSubmodule (g + r) ∧
        tau2 (sym (β u + (N * (u + I)) • w)) = tau2 (sym (β u)) ∧ lowerUnit (sym (β u + (N * (u + I)) • w)) = lowerUnit (sym (β u)) := by
  refine ⟨r * C + 1, upperTriangularCoords (idempotent_combination_mul g 1), fun u hu => (hβ u hu).add
    ((analyticAt_const.mul (analyticAt_id.add analyticAt_const)).smul analyticAt_const), fun u hu => ?_⟩
  obtain ⟨-, a1, -, a2⟩ := (base_ad_cube_mul_vec g r).1 _ (hm u hu)
  rw [heightSubmodule, Set.mem_setOf_eq, sym_add_smul, (sym_grid_corner_identities 0).1, (sym_grid_corner_identities _).2, a2]
  obtain ⟨hMem, b2, hTermNonneg29, hScaledBound15, -⟩ := (base_ad_cube_mul_vec g r).2.1 _ (hm u hu).2 (lowerUnit (sym (β u))) _
    (a1.add (isSymm_one.smul (((r * C + 1 : ℝ) : ℂ) * (u + I))))
  refine ⟨((base_ad_cube_mul_vec g r).1 _ hMem).2.2.1.2 ?_, b2, hTermNonneg29⟩
  have h0 : 0 < u.im := hu
  rw [hScaledBound15]
  convert hermitianDomain2 (a1.map im) (hC u hu) (t := (r * C + 1) * (1 + u.im)) (by linarith) using 1
  ext i j
  simp only [map_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, add_im, smul_eq_mul]
  split_ifs
  · rw [mul_one, mul_one, im_ofReal_mul, add_im, I_im, add_comm u.im]
  · simp

theorem ackermannBound_nonneg {u : ℂ} (hu : u ∈ upperHalf) : 0 ≤ ackermannBound2 u := div_nonneg (sq_nonneg _) (le_of_lt hu)
theorem lift_components_injective {a a' : MatrixFamily g ℚ} {b b' : IsPowerProductForm g r ℚ} {c c' : ReducedFourVertexData r ℚ} (h : jacobiBlockMatrix a b c = jacobiBlockMatrix a' b' c') :
    a = a' ∧ b = b' ∧ c = c' := by
  obtain ⟨h1, h2, -, h3⟩ := fromBlocks_inj.1 ((reindex (e3 g r) (e3 g r)).injective h)
  obtain rfl := (fromCols_inj h2).2
  exact ⟨h1, rfl, sub_left_injective (fromBlocks_inj.1 h3).2.1⟩
theorem pairing_isSymm (p q : IsPowerProductForm g r ℝ) : (scaledBoxBudget p q).IsSymm := by
  unfold Matrix.IsSymm scaledBoxBudget
  simp only [transpose_sub, transpose_mul, transpose_transpose, J_transpose, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
  abel

theorem lift_assembly_from_inputs : CoordinateModelFromInputs := by
  intro hRouting hRhoInvMul base_ad_cube_mul_vec hSum hLower pa pb g r d e _ _ h S Γ H
  have ex : ∀ γ : Γ, ∃ (γ₀ : SubFamily g) (b : IsPowerProductForm g r ℚ) (c : ReducedFourVertexData r ℚ), γ₀.1 = castBlock γ.1.1 ∧ c.IsSymm ∧
      intToRat γ.1.1 = jacobiBlockMatrix (repMatrix ℚ γ₀) b c := fun γ => by
    obtain ⟨h1, γ₀, b, c, h2, h3⟩ := (hRhoInvMul g r).2.2.1 γ.1 (H.hFixes _ γ.2)
    obtain ⟨a, -, b', c', h4, h5⟩ := (((hRhoInvMul g r).1 ℚ).1 _).1 h1
    exact ⟨γ₀, b', c', h2, h4, h5.trans (by rw [(lift_components_injective (h5.symm.trans h3)).1]; rfl)⟩
  choose π b c e1 e2 e3 using ex
  have sp : ∀ γ : SubFamily g, repMatrix ℚ γ ∈ symplecticGroup (Fin g) ℚ := fun γ => ((hRouting g).2.1 γ).1
  have mu := fun γ δ : Γ => lift_components_injective ((e3 (γ * δ)).symm.trans ((Matrix.map_mul (f := Int.castRingHom ℚ)).trans
    ((congrArg₂ (· * ·) (e3 γ) (e3 δ)).trans ((((hRhoInvMul g r).1 ℚ).2.2 _ (sp _) _ _).2.1 _ _ _))))
  have hc : ∀ y : Point3 (g + r), sym (upperTriangularCoords (tau2 (sym y))) = tau2 (sym y) := fun y => sym_unsym_of_transpose_eq (upper_block_isSymm y)
  have law : ∀ γ : Γ, ∀ p ∈ S, tau2 (sym (act5 γ.1 p.2.1)) = act2 (π γ).1 (tau2 (sym p.2.1)) ∧
      lowerUnit (sym (act5 γ.1 p.2.1)) = repMatrix ℝ (π γ) * lowerUnit (sym p.2.1) + realMatrix (b γ) ∧ hSignSq (sym (act5 γ.1 p.2.1)) = hSignSq (sym p.2.1) +
        local_rules (realMatrix (c γ) + (2 : ℝ)⁻¹ • scaledBoxBudget (realMatrix (b γ)) (repMatrix ℝ (π γ) * lowerUnit (sym p.2.1))) := fun γ p hp => by
    have hm := H.mem p hp
    obtain ⟨a0, a1, -⟩ := (base_ad_cube_mul_vec g r).1 _ hm
    have a2 := ((base_ad_cube_mul_vec g r).2.1 (tau2 _) hm.2 (lowerUnit (sym p.2.1)) _ a1).2.2.2.2 _ (sp (π γ)) (b γ) _ (e2 γ)
    rw [a0, ← e3, show toR (repMatrix ℚ (π γ)) = repMatrix ℝ (π γ) by ext i j; simp [toR, repMatrix]] at a2
    rw [((hSum _ _).2 _ ((H.cast_val_of_dvd.mem p hp).2 _ γ.2)).2.1, (hRouting _).1, a2, (hRouting g).1]
    obtain ⟨-, b2, hTermNonneg29, hScaledBound15, -⟩ := (base_ad_cube_mul_vec g r).2.1 _ (((hRouting g).2.2.2 _ (sp (π γ))).2 (tau2 _) hm.2).1
      (repMatrix ℝ (π γ) * lowerUnit (sym p.2.1) + realMatrix (b γ)) _ (a1.add ((((e2 γ).map (Rat.cast : ℚ → ℝ)).add
        ((pairing_isSymm (realMatrix (b γ)) (repMatrix ℝ (π γ) * lowerUnit (sym p.2.1))).smul (2 : ℝ)⁻¹)).map ofReal))
    exact ⟨b2, hTermNonneg29, hScaledBound15⟩
  refine ⟨{ pr := fun y => upperTriangularCoords (tau2 (sym y))
            π := MonoidHom.mk' π fun γ δ => Subtype.ext (Matrix.map_injective (Int.cast_injective (α := ℚ))
              ((mu γ δ).1.trans (Matrix.map_mul (f := Int.castRingHom ℚ)).symm))
            hAnalytic2 := fun p hp => ⟨upper_block_coords_analytic _, show sym _ ∈ siegelProof g from (hc _).symm ▸ (H.mem p hp).2⟩
            stab := fun γ p hp => congrArg upperTriangularCoords ((law γ p hp).1.trans (congrArg _ (hc _).symm))
            v := fun y => lowerUnit (sym y)
            s₁ := fun y => (hSignSq (sym y)).map re
            s₂ := fun y => (hSignSq (sym y)).map im
            b := b
            c := c
            spliceComm := ⟨e2, fun γ δ => (mu γ δ).2.1, fun γ δ => (mu γ δ).2.2⟩
            ran := fun p hp => ?_
            law := fun γ p hp => ⟨(law γ p hp).2.1, ?_, ?_⟩
            cr := fun p hp z => ?_
            tagCoordMap := fun β hβ => ?_ }, fun x => ⟨rfl, rfl, rfl, rfl⟩, fun γ => ⟨e1 γ, e3 γ⟩⟩
  · obtain ⟨-, a1, a2, a3, -⟩ := pa g r _ (H.mem p hp)
    have hReal := ((base_ad_cube_mul_vec g r).1 _ (H.mem p hp)).2.1
    exact ⟨a1, a2, a3, hReal.map re, hReal.map im⟩
  · rw [(law γ p hp).2.2]; ext i j
    simp only [map_apply, local_rules, Matrix.add_apply (hSignSq _), add_im, ofReal_im, add_zero]
  · rw [(law γ p hp).2.2, add_assoc]; ext i j; rfl
  · rw [imagPartMatrix, hc]; exact (pa g r _ (H.mem p hp)).2.2.2.2 z
  · obtain ⟨C, hC⟩ := H.tagCoordMap β hβ
    obtain ⟨N, w, a1, a2⟩ := shift base_ad_cube_mul_vec (β := fun u => (β u).2.1)
      (fun u hu => analyticAt_fst.comp (analyticAt_snd.comp (hβ.hAnalytic2 u hu))) (fun u hu => H.mem _ (hβ.mem u hu)) hC
    obtain ⟨C', hC'⟩ := hLower _ _ a1 fun u hu => (a2 u hu).1
    refine ⟨max C ((g + r : ℕ) * C'), fun u hu => ⟨?_, fun i j => (hC u hu i j).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (add_nonneg zero_le_one (le_of_lt hu)))⟩⟩
    have a3 := pb g r _ (a2 u hu).1
    rw [(a2 u hu).2.1, (a2 u hu).2.2] at a3
    rw [hodgeMatrix, imagPartMatrix, hc]
    refine a3.trans (le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (ackermannBound_nonneg hu)))
    rw [trace, ← Finset.sum_neg_distrib, mul_assoc]
    refine (Finset.sum_le_sum fun i _ => (neg_le_abs _).trans ((hC' u hu).2 (.inl i) (.inr i))).trans ?_
    simp

end MixedShimura2.AnalyticUniformization.SymplecticGrowth
