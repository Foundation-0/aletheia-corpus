/- Reading edition
Combines growth, dimension and coordinate hypotheses to find tuples of points in a weakly
special locus whose product has large growth rate relative to the summed Lie dimensions.
-/

import P.MixedShimura.H.HeightBoundsAndTowerArithmetic

set_option autoImplicit false
noncomputable section
namespace MixedShimura2.periodMatrix3
open Siegel2 Matrix MvPolynomial ZilberPink3
open GrowthBounds (ScaleAtLeast65536 E IsCutOutByHomogeneousEquations CoordDual Le le_E_succ_of_Le le_E_one_of_Le le_E E_mono_index E_comp)
open Siegel2.FrobeniusProjectiveFiltration (HasPermutationExpansion)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

theorem chain_of_normal (G : GeometricAndArithmeticHypotheses) (l : auxiliaryForms) (k : Inputs2) (b : factorization3) (bl' : CoordinateProductAndLevelCompatibility) (al : TranscendenceDegreeCompatibility) {j M M' v D : ℕ} (L : RationalPeriodMap g M) (L' : RationalPeriodMap g M')
    (hLevelBound14 : ∀ i ≤ j, RationalPeriodMap (g * i) M') {ι : PreservesUpper g r M → PreservesUpper g r M'} (hι : ∀ T k, co M T k = co M' T (ι k)) {V : Set (CoordinateFamily (g + r))}
    {𝔩 : Lie (g + r)} {τ₀} (n : TorsionMatrixCompatibility 𝔩 τ₀) (hV : V ⊆ orbitSet (degree_closure_realization g r M) (lieLocus 𝔩 τ₀)) (K : Subfield ℂ) [Countable K]
    {y : CoordinateFamily (g + r) → Fin v → ℂ} {ok : CoordinateFamily (g + r) → Prop} (hExistsSub : ∀ φ, ProductDatumExists D φ → (∃ u, φ u ≠ 0) → ∃ W, IsIrreducibleClosed M W ∧ W ⊆ V ∧
      logDetDefect M W < logDetDefect M V ∧ ∃ (Θ : MvPolynomial (PreservesUpper g r M) ℂ) (e : ℕ), Θ.IsHomogeneous e ∧ (∃ T ∈ W, eval (co M T) Θ ≠ 0) ∧
        ∀ T, eval (co M T) Θ ≠ 0 → ok T ∧ φ (y T) ≠ 0) : ∀ m ≤ j, ∀ Φ : (Fin m × Fin v → ℂ) → ℂ, ProductDatumExists D Φ → (∃ u, Φ u ≠ 0) →
      ∃ p : Fin m → CoordinateFamily (g + r), (∀ i, p i ∈ V ∧ p i ∈ lieLocus 𝔩 τ₀ ∧ ok (p i)) ∧ Φ (fun x => y (p x.1) x.2) ≠ 0 ∧
        ∑ i, hFinMod (𝔩 ⊓ partner (p i)) (p i) + m * (complexDimension2 M V + 1) ≤ m * hFinMod 𝔩 τ₀ + growthRate K (co M' (shiftedVertexProduct m p)) := by
  obtain ⟨⟨𝒯, hFamilySpec⟩, -⟩ := b.hDefMatrix g r M _ _ L.good
  obtain ⟨⟨hB1, hB2⟩, -⟩ := b.hDefMatrix g r M' _ _ L'.good
  intro m
  induction m with
  | zero => exact fun _ Φ _ ⟨u, hu⟩ => ⟨Fin.elim0, fun i => i.elim0, (congrArg Φ (funext fun x => x.1.elim0)).trans_ne hu, by simp⟩
  | succ m ih =>
    rintro hm Φ hΦ ⟨u, hu⟩
    obtain ⟨p, p1, p2, hP3⟩ := ih (by omega) _ ((degree_bound_of_split_last hΦ).1 _) ⟨_, (congrArg Φ (splitLast_reassemble u)).trans_ne hu⟩
    obtain ⟨W, hW, hW2, hWeights, Θ, e, t1, ⟨T, t2, hT⟩, hFinal⟩ := hExistsSub _ ((degree_bound_of_split_last hΦ).2 _) ⟨_, p2⟩
    obtain ⟨π, hπ⟩ := (bl' g r m M').1
    have ms := (hπ p fun i => (p1 i).2.1.1).1
    have := C.countable_ratioField K (co M' (shiftedVertexProduct m p))
    have hCountable := countable_algClosureAdjoin (K := kerFixedField K (co M' (shiftedVertexProduct m p))) (Set.countable_range fun d => Θ.coeff d)
    obtain ⟨q', hQ1, hQ2⟩ := (G.f.binaryTag _ _ _ _ _ hFamilySpec).1 W _ hW (Set.countable_coe_iff.1 hCountable)
    obtain ⟨γ, hγ, q, hq, rfl⟩ := hV (hW2 hQ1)
    have pr := (((b.hMLeB2 g r M _ _ L.good).mem γ).1 hγ).2 q hq.1
    rw [locus_eq_of_proportional _ pr] at hQ2
    have hQ := (MixedShimura2.ProjectiveTransfer.mem_closed_of_proportional hW.1 hq.1 (MixedShimura2.ProjectiveTransfer.closed_subset_ambient hW.1 hQ1) pr).1 hQ1
    obtain ⟨hQ1_2, hQ2_2⟩ := hFinal q fun z => hT ((hQ2 t2).2 _ ⟨e, Θ, t1, fun d => mem_algClosureAdjoin_of_mem ⟨d, rfl⟩, rfl⟩ z)
    obtain ⟨-, g2, hGen⟩ := L.gen r (algebraicClosureAdjoin (kerFixedField K (co M' (shiftedVertexProduct m p))) (Set.range fun d => Θ.coeff d)) inferInstance q hq.1
    have r1 := hGen W hQ hQ2
    have r2 : complexDimension2 M W ≤ _ := ((G.f.hNSucc _ _ _ (G.f.hFieldInput _ _ _ _ _ hFamilySpec).1).2.2.2.1 _ _ hQ2).trans (g2.le.trans
      ((((k.hRK _ _ _ _ _ (hFamilySpec.ne q hq.1) (hFamilySpec.ne q hq.1)).2.2.2 _ base_le_algClosureAdjoin).1).trans
      (ratio_rank_le_of_dependence k.hRK (hB2.ne q hq.1) (hFamilySpec.ne q hq.1) fun c c' => isAlgebraic_of_mem2 (by rw [hι, hι]; exact coordinate_ratio_mem _ _ _ _))))
    have hAl := al.2 _ _ g r M' K (hLevelBound14 m (by omega)) L' _ ms q hq.1
    have hIncl := defect_add_dim_add_inf_dim_le l L n hV hq
    refine ⟨Fin.snoc p q, fun i => ?_, ?_, ?_⟩
    · induction i using Fin.lastCases with
      | last => rw [Fin.snoc_last]; exact ⟨hW2 hQ, hq, hQ1_2⟩
      | cast i => rw [Fin.snoc_castSucc]; exact p1 i
    · rw [← splitLast_reassemble fun x => _]
      simpa only [Fin.snoc_last, Fin.snoc_castSucc] using hQ2_2
    · have : shiftedVertexProduct (m + 1) (Fin.snoc p q) = reindexedBlockDiagonal (shiftedVertexProduct m p) q := by rw [shiftedVertexProduct, Fin.init_snoc, Fin.snoc_last]
      have hGrowthAdd : growthRate K (co M' (shiftedVertexProduct m p)) + growthRate (kerFixedField K (co M' (shiftedVertexProduct m p))) (co M' q) ≤ growthRate K (co M' (shiftedVertexProduct (m + 1) (Fin.snoc p q))) := by
        rw [this]; exact hAl
      simp only [Fin.sum_univ_castSucc, Fin.snoc_last, Fin.snoc_castSucc,    Nat.succ_mul]
      omega

end MixedShimura2.periodMatrix3
