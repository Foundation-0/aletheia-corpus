/- Reading edition
Duplicate excerpt that assembles a combination system from weighted generator sums and
proves that, for p ≥ 7 and small positive η, a system with the fiber identity reproduces
each tower generator.
-/

module

public import P.PrimeCoordinates.W.WeightedGeneratorCombinationsPart2

public import P.PrimeCoordinates.C.CombinationSystemConstraintsPart2

import P.PrimeCoordinates.D.DigitCombinationGramIdentitiesPart2

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace AuxiliaryTheory.PrimeCoordinates

open MetricCone CompleteCATZeroSpace DigitCombination

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} {D : WeightedSupportSystem W} {n : ℕ} {η : ℝ} {Λ : Finset ℝ}

variable [W.IsDense] (h : ∀ l ∈ Λ, WindowParameterBounds p η l) (hd : ∀ l ∈ Λ, ∀ l' ∈ Λ, l < l' → upperWindow η l ≤ lo η l')
  (T : ∀ l : Λ, IntervalDimensionModel D n η l)

include h hd

omit h hd in
private def towerCombinationSystem [NeZero p] (h : SeparatedWindows p η Λ) (hp : 3 ≤ p) : CombinationSystem W n η Λ where
  comb := weightedGeneratorConeSum T
  weightedGeneratorSum_add _ a b hE := cone_add_eq_join T h hE a b
  weighted_sum_smul E t a _ := by
    rw [weightedGeneratorConeSum, weightedGeneratorConeSum, smul_box_sum]
    exact finsetBoxSum_congr fun α _ => weighted_sum_smul T t _ _
  gram _ a b hE := gram_combination T h hE a b
  sub _ i _ hE ha := combination_restrict T h hE i ha
  hEquivariant E a g hE := by
    rw [weightedGeneratorConeSum, smul_finset_box_sum]
    exact finsetBoxSum_congr fun α _ => (equivariant_polar_family_of_weights2 T h _).eqv g _ ((nondegenerate_family_iff.1 hE).1 α)
  familyChange _ _ _ _ _ e := finsetBoxSum_congr fun α _ => weightedGeneratorSum_congr_mod T _ (e α)
  shearMatrix _ a _ _ β χ i e hE ha := cone_update_eq T h hE a β χ i e ha
  independent_shift E Z κ a ϱ hE ind ha := by
    rw [combination_unit, combination_unit]
    exact shift_eq_of_le_partition (equivariant_polar_family_of_weights2 T h _).eqv (weightedGeneratorSum_le_top T h _ ha) hE ind κ
  mass E a hE := by rw [combination_unit, gram_weightedGeneratorSum_top T hE h]
  independent_combination E Z a hE ind := by
    have x := mem_cone_polar_and_fixed hE h (weighted_sum_mem T E fun q => a ((), q))
    have prod := indep_product_formulas ind x.1 (polar_partitionElement hE.1)
      (mem_cone_polar_and_fixed hE h ((cone_flat T hE h).box _ (weighted_sum_mem T E _) _ (top_mem2 T E))).1 x.2
      (partitionElement_fixedByStabilizer hE.1) (stabilizer_fixed_closed_subcone Z).1.zero (partitionElement_fixedByStabilizer ind.2.1)
    rw [combination_unit, (partitionElement_pair_of_indep ind).1, ← gram_weightedGeneratorSum_top T hE h fun q => a ((), q)]
    simpa using prod.2.1
  combination_mem _ _ _ _ := EquivariantModel.IsDense.dense (W := W) Unit ▸ Set.mem_univ _
  prod _ _ a b _ _ hE ind hy hy' := digit_combination_decomposition T h hE ind a b hy.2 hy'.2
  pos E Z a y hE hDataZ hy := by
    rw [combination_unit]
    exact gram_nonneg_of_le_self (equivariant_polar_family_of_weights2 T h _) (weightedGeneratorSum_le_self T h _) hE (hy.2.fixed_by_finite_coord_stabilizer hDataZ)
  moment _ a k hE := gaussian_moment_bound T h hE hp a k
  pointChange E E' a ϱ hE hRenamed ha := by
    rw [combination_unit, combination_unit]
    simpa using AsympMonotone (equivariant_polar_family_of_weights2 T h _).eqv (app_le_app_iff.1 (weightedGeneratorSum_le_top T h _ ha)) hE hRenamed
  mean _ a hE := (combination_inFixedPolar_fixed T h hE a).1.mean2
  unit _ _ β hE := finsetBoxSum_congr fun α _ => weightedGeneratorSum_unit_mul T _ (β α) ((nondegenerate_family_iff.1 hE).1 α)

omit [W.IsDense] h hd in
private theorem mix_rows_one {n : ℕ} (x y : LevelFunction W n) : mixRows x y 1 = y := by
  funext E; simp [mixRows]

open Classical in
theorem exists_system_recovering_tower [NeZero p] (hp : 7 ≤ p) (hη : 0 < η ∧ η < 1 / 4) :
    ∃ 𝒥 : CombinationSystem W n η Λ, 𝒥.SatisfiesFiberIdentity ∧
    ∀ (l : Λ) (j : Fin n) E, Uniform2 E →
      𝒥.comb (fun _ : Unit => E) (fun q => if q.2 = (l, j) then 1 else 0) = (T l).G (j + 1) E := by
  have hw : SeparatedWindows p η Λ := ⟨h, hd⟩
  have hp3 : 3 ≤ p := by omega
  refine ⟨towerCombinationSystem T hw hp3, fun l j E₁ E₂ N s hE hN => ?_, fun l j E hE => ?_⟩
  · have hThreeLeCardN : (3 : ℝ) ≤ N.card := by exact_mod_cast hN
    obtain ⟨h1, h2, -⟩ := (T l).mix_rows_large_set_estimate    j j.2 1 le_rfl N E₁ E₂ s hE (by
      have := (WindowParameterBounds.variance_le_two (h l l.2)).2.2
      push_cast; linarith [hη.2])
    have key : ∀ v,
        (towerCombinationSystem T hw hp3).constrainedValue l j E₁ E₂ v = component2 ((T l).G (j + 1)) ((T l).G j) E₁ E₂ v := by
      intro v
      obtain ⟨u, -⟩ := nondegenerate_shear (p := p) hE v
      have ind : ∀ E, Uniform2 E → ∀ k ≤ n,
          weightedGeneratorSum T (fun q => if q.1 = l ∧ (q.2 : ℕ) + 1 = k then 1 else 0) E = (T l).G k E := by
        rintro E hRenamed (_ | k) hk
        · simpa [weightedGeneratorSum, (T l).generator_zero_level] using
            finsetBoxSum_zero (s := Finset.univ) (u := fun _ : Λ × Fin n => (0 : W.M.F)) fun _ _ => rfl
        · rw [weightedGeneratorSum_single T hRenamed hw (l, ⟨k, by omega⟩) fun q e => if_neg fun h' =>
            e (Prod.ext h'.1 (Fin.ext (by simpa using h'.2)))]
          simp
      have hNondegPair : Uniform2 fun ω α => ![projectiveForm E₁ E₂ v, projectiveCompanion E₁ E₂ v] α ω := by
        convert u.comp (uniform_fibers_equiv (finTwoArrowEquiv (ZMod (p ^ n))).symm) using 2 with ω
        ext α; fin_cases α <;> rfl
      suffices key : weightedGeneratorConeSum T ![projectiveForm E₁ E₂ v, projectiveCompanion E₁ E₂ v]
          (fun q => if q.2.1 = l ∧ (q.2.2 : ℕ) + q.1 = j then 1 else 0) = component2 _ _ E₁ E₂ v by
        cases v <;> exact key
      rw [weighted_sum_split_two_coords T hw hNondegPair (show (0 : Fin 2) ≠ 1 by decide)]
      have e2 : ((Finset.univ : Finset (Fin 2)).erase 0).erase 1 = ∅ := by decide
      simp only [component2, Matrix.cons_val_zero, Matrix.cons_val_one, e2, finsetBoxSum_empty, box_zero,
        ← ind _ (nondegenerate_pair_iff.1 u).1 (j + 1) j.2, ← ind _ (nondegenerate_pair_iff.1 u).2.1 j j.2.le]
      congr 2; funext q; simp
    simp only [key]
    obtain ⟨u, -⟩ := nondegenerate_shear (p := p) hE s
    obtain ⟨hL, hL', hIndep⟩ := nondegenerate_pair_iff.1 u
    rw [mix_rows_one] at h1 h2
    have hLoNonneg : 0 ≤ lo η l := by unfold lo; nlinarith [(h l l.2).routing_lower_bound, (h l l.2).eta_lt_quarter]
    simp only [fibreInterp] at h1 h2
    refine ⟨?_, by rw [mul_smul]; exact h2⟩
    rw [h1, normOf_smul, mul_pow, component2, normOf_box_sq, gram_eq_zero_of_indep hIndep
      (((T l).up_symmetric _ j.2).outputNode _ hL) (((T l).up_symmetric _ j.2).eqv.perm_apply_eq_of_fixes_torsion hL)
      (((T l).up_symmetric _ j.2.le).eqv.perm_apply_eq_of_fixes_torsion hL'), ((T l).gram_partition_generator _ j.2 _ hL).2,
      ((T l).gram_partition_generator _ j.2.le _ hL').2]
    simp [Real.coe_toNNReal _ hLoNonneg]; ring
  · rw [show (towerCombinationSystem T hw hp3).comb = weightedGeneratorConeSum T from rfl, combination_unit]
    exact (weightedGeneratorSum_single T hE hw (l, j) fun q e => if_neg fun h' => e h').trans (by simp)

end AuxiliaryTheory.PrimeCoordinates
