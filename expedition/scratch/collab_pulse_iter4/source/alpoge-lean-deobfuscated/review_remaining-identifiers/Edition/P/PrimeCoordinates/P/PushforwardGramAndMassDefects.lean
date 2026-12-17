/- Reading edition
Proves pushforward maps do not decrease Gram pairings with fixed points, so section mass
defects decrease. Combines these bounds for compatible coordinate data to estimate
projective sums and conclude a continuity limit.
-/

module

public import P.PrimeCoordinates.P.PrimeFieldInterpolationProjectiveStar
public import P.PrimeCoordinates.P.ProjectiveLineCoordinateSymmetries

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone CompleteCATZeroSpace
open LocalModels
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable {M N : FiniteRankModel.{0} K} {a : GroupAction2 (finitaryGL p) M}
open EquivariantFiltrationPair
namespace Analytic4
section ImportedGeneralCase
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
theorem dist_pushforward_box_sq_le (d : FiniteRankModel.DimensionPreservingMap M N) (x y : M.F) :
    dist (d.toFiltration3 (x ⊞₂ y)) (d.toFiltration3 x ⊞₂ d.toFiltration3 y) ^ 2 ≤ 2 * (pairing2 (d.toFiltration3 x) (d.toFiltration3 y) - pairing2 x y) := by
  simp only [dist_sq_eq_norm_sq_sub_inner, FiniteRankModel.DimensionPreservingMap.normOf_transfer, normOf_box_sq]
  linarith [inner_box_left_of_compatible (d.toFiltration3 (x ⊞₂ y)) (d.toFiltration3 x) (d.toFiltration3 y), d.inner_add_inner_nonpos (x ⊞₂ y) x, d.inner_add_inner_nonpos (x ⊞₂ y) y,
    inner_box_left_of_compatible x x y, inner_box_left_of_compatible y x y, inner_self x, inner_self y, inner_comm x (x ⊞₂ y), inner_comm y (x ⊞₂ y),
    inner_comm x y]
variable (c : CellDecomposition M) {x x' : M.F} (hx : Filtration2.CancelsOnSteps c.z c.z' x) (hx' : Filtration2.CancelsOnSteps c.z c.z' x')
  (y : M.F)
include hx
theorem gram_le_pushforward_gram : pairing2 y x ≤ pairing2 (c.pushforward2.toFiltration3 y) x := by
  simpa only [pushforward_eq_of_cancels_on_steps c hx] using c.pushforward2.inner_add_inner_nonpos y x
include hx'
theorem defect_pushforward_le : sectionMassDefect x x' (c.pushforward2.toFiltration3 y) ≤ sectionMassDefect x x' y := by
  unfold sectionMassDefect; linarith [gram_le_pushforward_gram c hx y, gram_le_pushforward_gram c hx' y]
omit hx in
theorem pushforward_gram_le_add_defect (of_equiv2 : Filtration2.IsOpposite x x') : pairing2 (c.pushforward2.toFiltration3 y) x ≤ pairing2 y x + sectionMassDefect x x' y := by
  unfold sectionMassDefect; linarith [gram_le_pushforward_gram c hx' y, inner_add_nonpos_of_box_eq_zero of_equiv2 (c.pushforward2.toFiltration3 y)]
end ImportedGeneralCase
structure InvariantCancellingPair (X : EquivariantFiltrationPair a) (c : CellDecomposition M) : Prop where
  inv : ∀ g, a.toFiltration3 (reindexHom p succEmbedding g) c.z = c.z ∧ a.toFiltration3 (reindexHom p succEmbedding g) c.z' = c.z'
  eval_pairing_cancels : ∀ i ≤ 1, Filtration2.CancelsOnSteps c.z c.z' (X.f i) ∧ Filtration2.CancelsOnSteps c.z c.z' (X.h i)
namespace InvariantCancellingPair
variable {X : EquivariantFiltrationPair a} {c : CellDecomposition M} (h : InvariantCancellingPair X c) {η : ℝ} (Φ : EquivariantFamilyData X η)
include h
omit [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
theorem action_pushforward_comm (g : finitaryGL p) (y : M.F) :
    a.toFiltration3 (reindexHom p succEmbedding g) (c.pushforward2.toFiltration3 y) = c.pushforward2.toFiltration3 (a.toFiltration3 (reindexHom p succEmbedding g) y) :=
  pushforward_filtration_map c (a.hom _) (a.size2 _ Unit) c (h.inv g).1.symm (h.inv g).2.symm y
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
theorem cancels_on_steps_le_two (i : ℕ) (hi : i ≤ 2) :
    Filtration2.CancelsOnSteps c.z c.z' (X.f i) ∧ Filtration2.CancelsOnSteps c.z c.z' (X.h i) := by
  interval_cases i
  · exact h.eval_pairing_cancels 0 (by norm_num)
  · exact h.eval_pairing_cancels 1 le_rfl
  have hz := h.inv (swapCoords p 0 1)
  rw [reindexHom_swapCoords, succEmbedding_apply, succEmbedding_apply] at hz
  have k := h.eval_pairing_cancels 1 le_rfl
  rw [← Equiv.swap_apply_left 1 2, ← swap_action_f, ← swap_action_h, ← hz.1, ← hz.2]
  exact ⟨(mapFiltration_cancelsOnSteps_iff _ _).2 k.1, (mapFiltration_cancelsOnSteps_iff _ _).2 k.2⟩
theorem admissibleMultiplicityFamilies (i : ℕ) (hi : i ≤ 2) : sectionMassDefect (X.f i) (X.h i) (c.pushforward2.toFiltration3 Φ.H₀) ≤ η :=
  (defect_pushforward_le c (h.cancels_on_steps_le_two i hi).1 (h.cancels_on_steps_le_two i hi).2 Φ.H₀).trans (Φ.admissibleMultiplicityFamilies i hi)
theorem vectorJet_gram_sum_error_le :
    |pairing2 (c.pushforward2.toFiltration3 Φ.H₀) (X.f 0) + pairing2 (c.pushforward2.toFiltration3 Φ.H₀) (X.f 1) - (p + 1) * norm2 (X.f 0) ^ 2| ≤
      3 * η := by
  have hK6 := h.eval_pairing_cancels 0 (by norm_num)
  have hAtOne := h.eval_pairing_cancels 1 le_rfl
  have hSwapRel : Filtration2.IsOpposite (X.f 1) (X.h 1) := by
    rw [← Equiv.swap_apply_left 0 1, ← swap_action_f, ← swap_action_h]
    exact (isoTransfer_equiv _ _).2 X.of_equiv2
  have := abs_le.1 Φ.tendsto_bound2; rw [abs_le]
  constructor <;> linarith [gram_le_pushforward_gram c hK6.1 Φ.H₀, gram_le_pushforward_gram c hAtOne.1 Φ.H₀,
    pushforward_gram_le_add_defect c hK6.2 Φ.H₀ X.of_equiv2, pushforward_gram_le_add_defect c hAtOne.2 Φ.H₀ hSwapRel, Φ.admissibleMultiplicityFamilies 0 (by norm_num),
    Φ.admissibleMultiplicityFamilies 1 (by norm_num), (abs_nonneg _).trans Φ.tendsto_bound2]
omit h in
theorem line_defect_and_norm_bounds (s) :
    sectionMassDefect (X.f 0) (X.h 0) (Φ.H (projectiveVector s)) ≤ η ∧ norm2 (Φ.H (projectiveVector s)) ≤ norm2 X.vectorStarAtInfinity + η := by
  obtain ⟨g, hg⟩ := exists_map_basis_zero_standard_line s
  rw [← hg, ← Φ.H_equivariant g _ (e_ne_zero2 0)]
  have e : ∀ u w, pairing2 (a.toFiltration3 (reindexHom p succEmbedding g) u) (a.toFiltration3 (reindexHom p succEmbedding g) w) = pairing2 u w :=
    fun u w => gram_mapFiltration _ _ u w
  have n : norm2 (a.toFiltration3 (reindexHom p succEmbedding g) Φ.H₀) = norm2 Φ.H₀ := norm_mapFiltration _ _ _
  refine ⟨?_, n ▸ by linarith [(abs_le.1 Φ.norm).2]⟩
  conv_lhs => rw [← shift_action_f_zero X g, ← shift_action_h_zero X g]
  simpa only [sectionMassDefect, e] using Φ.admissibleMultiplicityFamilies 0 (by norm_num)
theorem dist_pushforward_line_box_le {t : ℝ≥0} (ht : t ≤ 1) (s) :
    dist (c.pushforward2.toFiltration3 (Φ.H (projectiveVector s) ⊞₂ t • X.h 0)) (c.pushforward2.toFiltration3 (Φ.H (projectiveVector s)) ⊞₂ t • X.h 0) ≤
      √(2 * η) := by
  have hK6 := h.eval_pairing_cancels 0 (by norm_num)
  have key := dist_pushforward_box_sq_le c.pushforward2 (Φ.H (projectiveVector s)) (t • X.h 0)
  rw [FiniteRankModel.DimensionPreservingMap.transfer_smul, pushforward_eq_of_cancels_on_steps c hK6.2, inner_smul_right2, inner_smul_right2] at key
  have up := pushforward_gram_le_add_defect c hK6.1 (Φ.H (projectiveVector s)) ((box_comm _ _).trans X.of_equiv2)
  have hd := (line_defect_and_norm_bounds Φ s).1
  unfold sectionMassDefect at up hd
  have m := mul_le_mul_of_nonneg_right (show (t : ℝ) ≤ 1 from ht)
    (sub_nonneg.2 (gram_le_pushforward_gram c hK6.2 (Φ.H (projectiveVector s))))
  exact (le_abs_self _).trans (Real.abs_le_sqrt (by linarith))
variable [IsAlgClosed K]
theorem projectiveStarNormBound (hM : M.mass2 = 1) : (p ^ 2 + p + 1) * (X.doubleLowerThreshold - p * norm2 (X.f 0) ^ 2) ≤
    projectiveStarNorm (fun s => c.pushforward2.toFiltration3 (Φ.H (projectiveVector s)) ⊞₂ ((p : ℝ≥0) / (p + 1)) • X.h 0) ^ 2 +
      (η + 2 * ((p + 1) * √(2 * η)) * ((p + 1) * (norm2 X.vectorStarAtInfinity + η + norm2 (X.f 0)))) := by
  have hP := Φ.projectiveStarNormBound
  set t : ℝ≥0 := (p : ℝ≥0) / (p + 1)
  have ht : t ≤ 1 := div_le_one_of_le₀ (by simp) (by positivity)
  have hNormTriangle : ∀ u v : M.F, norm2 (u ⊞₂ v) ≤ norm2 u + norm2 v := fun u v => by
    simpa only [norm2, box_zero] using dist_box_eq_of_compatible u v 0 0
  have nb : ∀ s, norm2 (Φ.H (projectiveVector s)) + norm2 (t • X.h 0) ≤ norm2 X.vectorStarAtInfinity + η + norm2 (X.f 0) :=
    fun s => by
    rw [normOf_smul, (norm_inner_dist_of_box_eq_zero X.of_equiv2).1]
    nlinarith [(line_defect_and_norm_bounds Φ s).2, normOf_nonneg (X.f 0), (show (t : ℝ) ≤ 1 from ht)]
  set F := fun s => Φ.H (projectiveVector s) ⊞₂ t • X.h 0
  set G := fun s => c.pushforward2.toFiltration3 (Φ.H (projectiveVector s)) ⊞₂ t • X.h 0
  have hA := (projectiveStarNorm_le_map hM c.pushforward2 F).trans ((fiber_norm_le_add_sum_dist _ G).trans
    (add_le_add le_rfl ((Finset.sum_le_sum fun s _ => dist_pushforward_line_box_le h Φ ht s).trans
      (sum_const_prime_projective_line _).le)))
  have hAC := (fiber_norm_le_sum_norm F).trans ((Finset.sum_le_sum fun s _ => (hNormTriangle _ _).trans (nb s)).trans
    (sum_const_prime_projective_line _).le)
  have hBC := (fiber_norm_le_sum_norm G).trans ((Finset.sum_le_sum fun s _ => (hNormTriangle _ _).trans
    (by rw [FiniteRankModel.DimensionPreservingMap.normOf_transfer]; exact nb s)).trans (sum_const_prime_projective_line _).le)
  have hFNonneg : 0 ≤ projectiveStarNorm F := normOf_nonneg _
  have hB0 : 0 ≤ projectiveStarNorm G := normOf_nonneg _
  have hδ : 0 ≤ ((p : ℝ) + 1) * √(2 * η) := by positivity
  nlinarith [mul_le_mul_of_nonneg_right hA (add_nonneg hFNonneg hB0), mul_le_mul_of_nonneg_left hAC hδ,
    mul_le_mul_of_nonneg_left hBC hδ]
end InvariantCancellingPair
theorem pushforward_hom_compatibility (c : CellDecomposition M) (φ : M.toSubmoduleModel.Hom N.toSubmoduleModel)
    (hφ : ∀ A : M.Sub Unit, FiniteRankModel.size2 (M := N) (φ.app Unit A) = FiniteRankModel.size2 A) {n n' : N.F}
    (hn : Filtration2.IsOpposite n n')
    (hk : ∀ x, Filtration2.CancelsOnSteps n n' (FiniteRankModel.mapFiltration φ hφ x)) (y : M.F) :
    pairing2 (FiniteRankModel.mapFiltration φ hφ y) n ≤ pairing2 (FiniteRankModel.mapFiltration φ hφ (c.pushforward2.toFiltration3 y)) n := by
  obtain ⟨c', hz, hz'⟩ := pushforward_map_compatibility c φ hφ
  rw [pushforward_filtration_map c φ hφ c' hz hz' y]
  exact gram_le_pushforward_gram c' (cancelsOnSteps_swap_opposite_pairs c'.of_equiv2 hn (by rw [hz]; exact hk c.z)
    (by rw [hz']; exact hk c.z')).1 _
theorem eventually_le_of_continuous_zero {E : ℝ → ℝ} (hE : Continuous E) (h0 : E 0 = 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ η in 𝓝[>] 0, E η ≤ ε := by
  have : Tendsto E (𝓝 0) (𝓝 0) := by simpa [h0] using hE.tendsto 0
  exact nhdsWithin_le_nhds (this.eventually (eventually_le_nhds hε))
end Analytic4
end AuxiliaryTheory.PrimeCoordinates
