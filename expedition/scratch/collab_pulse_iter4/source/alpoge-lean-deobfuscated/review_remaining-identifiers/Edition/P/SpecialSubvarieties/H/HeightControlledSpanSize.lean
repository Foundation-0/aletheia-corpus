/- Reading edition
States that every point whose coordinate ratios have bounded degree and height has an
orbit point whose Lie span size grows at most polynomially in degree plus height, and
proves it from listed hypotheses.
-/

import P.MixedShimura.P.PowerRelationsAndRootFields
import P.SpecialSubvarieties.L.LieAlgebraSizeHeightStatement

set_option autoImplicit false
noncomputable section
namespace ZilberPink3.L
open Matrix Complex Siegel2 MixedShimura2 MixedShimura2.PointedDifferentialAlgebra
open MixedShimura2.Special2 (ComplexSubfield ht coordinateRatio specializationData4 IsPlaneNorm GlobalSections2 beta2 pairIndicatorQuadraticValue weights5)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
def heightSizeBound : Prop := ForAllBoundedModels2 7 fun g r _ 𝔲 D R => ∀ p ∈ siegelBlockMatrices g r, ∀ d (t : ℝ), RelationInput (coordinateRatio (D.θ p)) d t →
  ∃ N : ℕ, (N : ℝ) ≤ (d + t + 2) ^ GrowthBounds.E 45 R ∧ ∃ T ∈ MixedShimura2.lieLocus (modular_uniform_below_budget g 𝔲) p, MixedShimura2.SizeAtMost2 (modular_uniform_below_budget g 𝔲 ⊔ beta2 ⊥ T) N
theorem height_size_bound_holds (G : GeometricAndArithmeticHypotheses) (l : auxiliaryForms) (b : factorization3) (X : MixedArithmeticBounds.Ext) (h0 : GlobalSections2) (hgZero2 : UniformThetaBoundsAndRelations) (lc : lieSizeHeightBound2) : heightSizeBound := by
  classical
  intro g M lv r 𝔲 D R ⟨hBounds, hn, hα, sp⟩
  have hM : M ≤ R := (GrowthBounds.le_E 95 M).trans hBounds.1
  have hR : GrowthBounds.ScaleAtLeast65536 R := le_trans (Nat.le_add_left _ g) ((GrowthBounds.le_E 7 _).trans ((Nat.self_le_factorial _).trans
    ((Nat.le_of_dvd lv.1 lv.2).trans hM)))
  have hg : g ≤ R := (Nat.le_add_right g r).trans hBounds.2
  have hr : r ≤ R := (Nat.le_add_left r g).trans hBounds.2
  have hOneLeR : 1 ≤ R := le_trans (by norm_num) hR
  obtain ⟨_, hSpecial⟩ := Special2.exists_bounded_conjugate_count G l b
    (hgZero2 g M ⟨lv.1, (Nat.factorial_dvd_factorial (GrowthBounds.E_mono_index (by norm_num) _)).trans lv.2⟩).good D
  obtain ⟨e, be, exists_bounded_int_solution⟩ := ParabolicLieAlgebraBounds.integer_solution_bound_explicit (Fin D.n) R hR (by rwa [Fintype.card_fin])
  replace lc := lc g M lv r R hBounds
  have hRLe := le_refl R
  have hELe := le_refl (GrowthBounds.E 40 R)
  obtain ⟨B, eB⟩ : ∃ B, (R + 2) ^ e = B := ⟨_, rfl⟩
  obtain ⟨C, hCDef⟩ : ∃ C, (B + 8 * M ^ 2) ^ Fintype.card (Option (PreservesUpper g r M)) +
    Fintype.card (PreservesUpper g r M × PreservesUpper g r M) * (2 * (D.n * B)) + 1 = C := ⟨_, rfl⟩
  obtain ⟨c, hcRank, hc⟩ := ((((IsPowerBounded.const C).mul IsPowerBounded.id2).pow (GrowthBounds.E 40 R)).add (IsPowerBounded.const R)).outputMatrix (c' := GrowthBounds.E 45 R) (by
    rw [← hCDef, ← eB]; exact (GrowthBounds.le_E_succ_of_Le (k := 44) hR (by repeat' first | (apply GrowthBounds.Le.parameterCoord; with_reducible assumption) | (apply GrowthBounds.Le.of_le_E_mono; with_reducible assumption; decide) | (apply GrowthBounds.Le.of_nat2; decide) | (with_reducible first | apply GrowthBounds.Le.add | apply GrowthBounds.Le.mul | apply GrowthBounds.Le.pow | apply GrowthBounds.Le.factorial3 | apply GrowthBounds.Le.card_fin2 | apply GrowthBounds.Le.card_sum2 | apply GrowthBounds.Le.card_prod2 | apply GrowthBounds.Le.card_option2 | apply GrowthBounds.Le.card_subtype2 | apply GrowthBounds.Le.card_fun3))))
  have M0 := lv.1
  generalize GrowthBounds.E 40 R = c₁ at lc hc
  generalize GrowthBounds.E 45 R = c₂ at hcRank
  clear hELe be hR hBounds lv
  rintro p pm d t ⟨k, _, y, hd, hy, hh⟩
  obtain ⟨T, hTMem, ⟨s, cc, hs, x0, x1⟩, -⟩ := hSpecial p pm
  clear hSpecial
  obtain ⟨i₀, n₀⟩ := Function.ne_iff.1 (D.model.ne T hTMem.1)
  have t0 := (ht_nonneg y).trans hh
  obtain ⟨u, hu⟩ : ∃ u : PreservesUpper g r M → ℂ, ∀ k, MixedShimura2.co M T k = MixedShimura2.co M T (none, cc none) * u k :=
    ⟨_, fun k => (mul_div_cancel₀ _ x0).symm⟩
  have u1 : ∀ k, MixedShimura2.co M T k = MixedShimura2.co M T (none, cc none) → u k = 1 := fun k w =>
    mul_left_cancel₀ x0 ((hu k).symm.trans (w.trans (mul_one _).symm))
  have hCoordEval : ∀ i, MixedShimura2.monomialMap D.α (MixedShimura2.co M T) i = MixedShimura2.co M T (none, cc none) ^ (D.α i₀).degree * ∏ k', u k' ^ D.α i k' := fun i => by
    rw [MixedShimura2.monomialMap, Finsupp.prod_fintype _ _ fun _ => pow_zero _, (D.hom i₀ i).1, Finsupp.degree_eq_sum,
      ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun k' _ => by rw [← mul_pow, ← hu]
  have ry : ∀ i, (∏ k', u k' ^ D.α i k') / ∏ k', u k' ^ D.α i₀ k' = y (i, i₀) := fun i => by
    rw [hy, AsympMonotone.θ, ← PointedDifferentialAlgebra.ratios_eq_of_proportional ((D.sep p pm T hTMem.1).2 ⟨1, one_mem _, T, hTMem, (MixedShimura2.arithmeticAction_one_apply T).symm⟩), coordinateRatio, hCoordEval, hCoordEval,
      mul_div_mul_left _ _ (pow_ne_zero _ x0)]
  have key : ∀ j, ∃ q : ℕ, 0 < q ∧ q ≤ B ∧ u j ^ (q : ℤ) ∈ k ∧ gradingPoly (u j ^ (q : ℤ)) ≤ D.n * B * t := fun j => by
    by_cases z : u j = 0
    · refine ⟨1, one_pos, eB ▸ Nat.one_le_pow _ _ (by omega), by simp [z], ?_⟩
      have := height_eq_logHeight_div_degree h0 k 0
      simp only [ZeroMemClass.coe_zero, Height.logHeight₁_zero, zero_div] at this
      rw [z, Nat.cast_one, zpow_one, this]
      positivity
    obtain ⟨q₀, β, β', q0, hBetaMem, hβ⟩ := exists_exponent_vectors hs cc j
    obtain ⟨γ, f, hfGen, hf⟩ := D.gen T hTMem.1 {β, β'} (by
      simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
      exact ⟨⟨⟨rfl, fun _ _ => rfl⟩, hBetaMem⟩, ⟨hBetaMem.1.symm, fun S x => (hBetaMem.2 S x).symm⟩, rfl, fun _ _ => rfl⟩)
    obtain ⟨j₁, e₁⟩ := hf β (Finset.mem_insert_self _ _)
    obtain ⟨j₂, e₂⟩ := hf β' (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    obtain ⟨q, w, a1, a2, a3, hMulLeftLe⟩ := exists_bounded_power_relation2 (B := B) (fun ι A a x => by rw [← eB]; exact_mod_cast (exists_bounded_int_solution ι R A a x).2) hOneLeR
      (a := fun i k => D.α i k) (fun i k => (Finsupp.le_degree k _).trans (hα i)) z (right_ne_zero_of_mul (hCoordEval i₀ ▸ n₀)) q0
      (γ := γ) (fun k' x => by_contra fun v => hfGen k' (Finsupp.mem_support_iff.2 v) (by rw [hu, x, mul_zero]))
      (j := j₁) (j' := j₂) fun k' x => by
        obtain ⟨v₁, v₂⟩ := hβ k' (fun v => x (u1 _ (v ▸ rfl))) fun m hm v => x (u1 _ (v ▸ x1 m hm))
        rw [← Finsupp.finset_sum_apply, ← Finsupp.finset_sum_apply, ← e₁, ← e₂, Finsupp.add_apply, Finsupp.add_apply, v₁, v₂,
          zero_add]
        exact ⟨rfl, rfl⟩
    simp only [ry] at hMulLeftLe
    refine ⟨q, a1, a2, hMulLeftLe ▸ prod_mem fun i _ => zpow_mem (y _).2 _, ?_⟩
    rw [hMulLeftLe]
    refine (grading_prod_le_sum h0 k _ fun i => zpow_mem (y _).2 _).trans ((Finset.sum_le_card_nsmul _ _ (B * t) fun i _ => ?_).trans
      (by simp [mul_assoc]))
    rw [height_zpow2 h0 k (y _).2]
    exact mul_le_mul (Nat.cast_le.2 (a3 i)) ((height_le_total h0 y _).trans hh) (height_nonneg28 h0 k (y _).2) (Nat.cast_nonneg B)
  obtain ⟨K, _, le, hKBound, hKSpec⟩ := exists_field_containing_roots2 k (x := fun o : Option (PreservesUpper g r M) => o.elim (Special2.seq2 M) u) (B := B + 8 * M ^ 2) (by
    rintro (_ | j)
    · exact ⟨8 * M ^ 2, by positivity, Nat.le_add_left _ _, by
        rw [zpow_natCast]; exact (uniformHeightOrSubspace.AnalyticRigidity.root_of_unity_pow M0).1.symm ▸ one_mem k⟩
    · exact (key j).imp fun q x => ⟨x.1, x.2.1.trans (Nat.le_add_right _ _), x.2.2.1⟩)
  have := binaryEquiv K
  have hU : ∀ j, gradingPoly (u j) ≤ D.n * B * t := fun j => (key j).elim fun q x =>
    (height_le_height_zpow h0 K (hKSpec (some j)) (Int.natCast_ne_zero.2 x.1.ne')).trans x.2.2.2
  obtain ⟨N, sz, hN⟩ := lc T K (fun i => ⟨u i.1 * u i.2 ^ (-1 : ℤ), mul_mem (hKSpec (some _)) (zpow_mem (hKSpec (some _)) _)⟩)
    ⟨hTMem.1, hKSpec none, fun i => by rw [coordinateRatio, hu i.1, hu i.2, mul_div_mul_left _ _ x0, div_eq_mul_inv, ← _root_.zpow_neg_one]⟩
  refine ⟨N + R, ?_, T, hTMem, (Special2.sizeAtMost_sup_of_bound l (assemble_auxiliary_height_bound ((nilpotent_family_of_symmetric X D.symm).2 R sp)) _ N
    (Special2.normalizer_admissible_and_hull_le l Special2.isSymmSub_bot hTMem.1).1.2.1 sz)⟩
  have d0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  rw [Nat.cast_add]
  refine le_trans (add_le_add_left (hN.trans (pow_le_pow_left₀ (add_nonneg (add_nonneg (Nat.cast_nonneg _) (ht_nonneg _))
    zero_le_two) ?_ _)) _) ((hc (d + t + 2) (by linarith)).2.trans (pow_le_pow_right₀ (by linarith) hcRank))
  have a1 : (Module.finrank ℚ K : ℝ) ≤ d * C := by
    exact_mod_cast hKBound.trans (Nat.mul_le_mul hd (by omega))
  have a2 : (1 : ℝ) ≤ C := Nat.one_le_cast.2 (by omega)
  have a3 : (Fintype.card (PreservesUpper g r M × PreservesUpper g r M) : ℝ) * (2 * (D.n * B)) ≤ C := by exact_mod_cast (by omega)
  have hMulLeftLe := Finset.sum_le_card_nsmul Finset.univ (fun i : PreservesUpper g r M × PreservesUpper g r M => gradingPoly (u i.1 * u i.2 ^ (-1 : ℤ)))
    (2 * (D.n * B) * t) fun i _ => (height_mul_le6 h0 K (x := u i.1) (y := u i.2 ^ (-1 : ℤ)) (hKSpec (some _))
      (zpow_mem (hKSpec (some _)) _)).trans (by
      have := height_zpow2 h0 K (x := u i.2) (hKSpec (some _)) (-1)
      simp only [Int.natAbs_neg, Int.natAbs_one, Nat.cast_one, one_mul] at this
      linarith [hU i.1, hU i.2])
  rw [nsmul_eq_mul, Finset.card_univ, ← mul_assoc] at hMulLeftLe
  rw [ht_eq h0]
  have hLeMul := hMulLeftLe.trans (mul_le_mul_of_nonneg_right a3 t0)
  clear * - a1 a2 hLeMul
  change _ + ∑ i : PreservesUpper g r M × PreservesUpper g r M, gradingPoly (u i.1 * u i.2 ^ (-1 : ℤ)) + 2 ≤ C * (d + t + 2)
  linarith
end ZilberPink3.L
