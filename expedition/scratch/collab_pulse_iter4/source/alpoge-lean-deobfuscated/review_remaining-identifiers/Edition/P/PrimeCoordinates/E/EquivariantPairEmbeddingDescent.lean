/- Reading edition
Proves a closed-cone criterion for Y.f 0 and Y.h 0, with nonneg-pairing cone,
projective-pairing vanishing, and swap-vanishing lemmas. Pulls back any filtration
pair whose projective values lie in an equivariant embedding's range up to Eqv.
-/

module

public import P.PrimeCoordinates.P.ProjectiveMixedBoxRigidity

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.PairDescent
open MetricCone CompleteCATZeroSpace EquivariantFiltrationPair ProjectiveComparison
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M N : FiniteRankModel.{0} K} {a : GroupAction2 (finitaryGL p) M} {b : GroupAction2 (finitaryGL p) N}

theorem exists_finitaryGL_map_coordForm {d : CoordSpace p} {φ : CoordDual p} (hφ : IsAdmissibleForm p φ) (hd : φ d ≠ 0) :
    ∃ g : finitaryGL p, g.1 (e p 0) = (φ d)⁻¹ • d ∧ dualAction g (coordForm2 p 0) = φ := by
  obtain ⟨g, hg⟩ := finitaryGL.exists_map_dual_frame ![(φ d)⁻¹ • d] ![φ] (by simpa using hφ) (by simp [hd])
  exact ⟨g, hg 0⟩

theorem f_zero_and_h_zero_mem_of_cone (Y : EquivariantFiltrationPair a) {𝒦 : Set M.F} (hc : IsClosed 𝒦) (hs : ∀ (c : ℝ≥0), ∀ x ∈ 𝒦, c • x ∈ 𝒦)
    (hb : ∀ x ∈ 𝒦, ∀ y ∈ 𝒦, x ⊞₂ y ∈ 𝒦) (n : ℕ) (h : ∀ l > n, ∀ s, a.toFiltration3 (swapCoords p 1 l) (Y.projectiveHalfBoxSum s) ∈ 𝒦) :
    Y.f 0 ∈ 𝒦 ∧ Y.h 0 ∈ 𝒦 := by
  have lim : ∀ s z, Tendsto (runningMean fun l => a.toFiltration3 (swapCoords p 1 (l + n + 1)) (Y.projectiveHalfBoxSum s)) atTop
      (𝓝 ((1 / 2 : ℝ≥0) • z)) → z ∈ 𝒦 := fun s z hz => by
    have hLimitMem := hc.mem_of_tendsto hz (.of_forall fun k =>
      iterMean_mem_convex (convex_of_smul_box_mem hs hb) k fun l _ => h _ (by omega) s)
    simpa [← mul_smul] using hs 2 _ hLimitMem
  exact ⟨lim _ _ (Y.tendsto_swap_midpoint_averages n).1, lim _ _ (Y.tendsto_swap_midpoint_averages n).2⟩

theorem nonneg_gram_smul_mem (u : M.F) (c : ℝ≥0) : ∀ z ∈ {z | 0 ≤ pairing2 z u}, c • z ∈ {z | 0 ≤ pairing2 z u} := fun z hz => by
  rw [Set.mem_ofPred_eq, inner_smul_left2]
  exact mul_nonneg c.2 hz
theorem nonneg_gram_box_mem (u : M.F) : ∀ z ∈ {z | 0 ≤ pairing2 z u}, ∀ w ∈ {z | 0 ≤ pairing2 z u}, z ⊞₂ w ∈ {z | 0 ≤ pairing2 z u} :=
  fun _ hz _ hw => box_mem_of_convex_smul (inner_nonneg_closed_convex u).2 (nonneg_gram_smul_mem u) hz hw

theorem gram_coordinate_eq_zero (X : EquivariantFiltrationPair a) (g : finitaryGL p) {u : M.F}
    (h : ∀ s t, s ≠ t → pairing2 u (X.F (g.1 (projectiveVector s))) + pairing2 u (X.H (dualAction g (projectiveForm2 t))) = 0) (s) :
    pairing2 u (a.toFiltration3 g (X.projectiveHalfBoxSum s)) = 0 := by
  have pair : ∀ s t, s ≠ t → pairing2 u (a.toFiltration3 g (X.projectiveHalfBoxSum s)) + pairing2 u (a.toFiltration3 g (X.projectiveHalfBoxSum t)) = 0 := fun s t hst => by
    refine le_antisymm (Filtration2.IsOpposite.inner_add_inner_nonpos ((mapFiltration_isOpposite_iff _ _).2 (X.opposite_projective_midpoints hst)) u) ?_
    rw [action_coordinate_formula, action_coordinate_formula, inner_smul_right2, inner_smul_right2, ← mul_add]
    refine mul_nonneg (NNReal.coe_nonneg _) ?_
    linarith [h s t hst, h t s hst.symm, inner_add_le_inner_box u (X.F (g.1 (projectiveVector s))) (X.H (dualAction g (projectiveForm2 s))),
      inner_add_le_inner_box u (X.F (g.1 (projectiveVector t))) (X.H (dualAction g (projectiveForm2 t)))]
  obtain ⟨t, v, h₁, h₂, h₃⟩ := exists_two_other_projective_points s
  linarith [pair _ _ h₁, pair _ _ h₂, pair _ _ h₃]

theorem exists_swap_projectiveForm_zero (g : finitaryGL p) {n : ℕ} (hn : ∀ i < n, dualAction g (coordForm2 p 0) (e p i) = 0) :
    ∃ N, ∀ l > N, ∀ s, ∀ i < n, dualAction (g * swapCoords p 1 l) (projectiveForm2 s) (e p i) = 0 := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (finitaryGL.eventually_fix_coordForm g)
  refine ⟨N + n, fun l hl s i hi => ?_⟩
  have mul : ∀ j, dualAction (g * swapCoords p 1 l) (coordForm2 p j) = dualAction g (coordForm2 p (Equiv.swap 1 l j)) := fun j => by
    rw [← dualAction_ofFinitaryPerm_coordForm _ (eventually_swap_eq_self2 1 l)]
    rfl
  have h₀ : dualAction (g * swapCoords p 1 l) (coordForm2 p 0) (e p i) = 0 := by
    rw [mul, Equiv.swap_apply_of_ne_of_ne zero_ne_one (by omega), hn i hi]
  have h₁ : dualAction (g * swapCoords p 1 l) (coordForm2 p 1) (e p i) = 0 := by
    rw [mul, Equiv.swap_apply_left, hN l (by omega), coordForm_e, ite_eq_right (by omega)]
  rcases s with _ | s
  · exact h₀
  · change s • dualAction (g * swapCoords p 1 l) (coordForm2 p 0) (e p i) - dualAction (g * swapCoords p 1 l) (coordForm2 p 1) (e p i) = 0
    rw [h₀, h₁, _root_.smul_zero, sub_zero]

section Descent
variable (i : EquivariantEmbedding a b)
theorem toFiltration_injective : Function.Injective i.toFiltration3 := (isometry_mapFiltration _ _).injective
theorem action_mem_range_toFiltration {z : N.F} (h : z ∈ Set.range i.toFiltration3) (g : finitaryGL p) : b.toFiltration3 g z ∈ Set.range i.toFiltration3 := by
  obtain ⟨x, rfl⟩ := h
  exact ⟨_, i.toFiltration_equivariant g x⟩
theorem isClosed_range_toFiltration : IsClosed (Set.range i.toFiltration3) := (isometry_mapFiltration _ _).isClosedEmbedding.isClosed_range
theorem smul_mem_range_toFiltration (c : ℝ≥0) : ∀ z ∈ Set.range i.toFiltration3, c • z ∈ Set.range i.toFiltration3 := by
  rintro _ ⟨x, rfl⟩
  exact ⟨_, isoTransfer_smul _ _ c x⟩
theorem box_mem_range_toFiltration : ∀ z ∈ Set.range i.toFiltration3, ∀ w ∈ Set.range i.toFiltration3, z ⊞₂ w ∈ Set.range i.toFiltration3 := by
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
  exact ⟨_, isoTransfer_add _ _ x y⟩
variable {Y : EquivariantFiltrationPair b} (hf : Y.f 0 ∈ Set.range i.toFiltration3) (hh : Y.h 0 ∈ Set.range i.toFiltration3)
include hf in
theorem F_mem_range_toFiltration {v : CoordSpace p} (hWitness : v ≠ 0) : Y.F v ∈ Set.range i.toFiltration3 := by
  obtain ⟨j, hj⟩ := Finsupp.ne_iff.1 hWitness
  obtain ⟨g, hg, -⟩ := exists_finitaryGL_map_coordForm (d := v) (admissible_coordForm j) hj
  rw [← Y.F_smul_invariant _ v (inv_ne_zero hj), show (v j)⁻¹ • v = g.1 (e p 0) from hg.symm, ← Y.F_equivariant g _ (e_ne_zero2 0)]
  exact action_mem_range_toFiltration i hf g
include hh in
theorem H_mem_range_toFiltration {φ : CoordDual p} (hφ : IsAdmissibleForm p φ) : Y.H φ ∈ Set.range i.toFiltration3 := by
  obtain ⟨v, hWitness⟩ := DFunLike.ne_iff.1 hφ.1
  obtain ⟨g, -, hg⟩ := exists_finitaryGL_map_coordForm (d := v) hφ hWitness
  rw [← hg, ← Y.G_equivariant g _ (admissible_coordForm 0)]
  exact action_mem_range_toFiltration i hh g
include hf hh in
theorem filtrationPairAxioms_invFun :
    FiltrationPairAxioms a (fun v => Function.invFun i.toFiltration3 (Y.F v)) fun φ => Function.invFun i.toFiltration3 (Y.H φ) := by
  have F : ∀ {v}, v ≠ 0 → i.toFiltration3 (Function.invFun i.toFiltration3 (Y.F v)) = Y.F v := fun hWitness =>
    Function.invFun_eq (F_mem_range_toFiltration i hf hWitness)
  have H : ∀ {φ}, IsAdmissibleForm p φ → i.toFiltration3 (Function.invFun i.toFiltration3 (Y.H φ)) = Y.H φ := fun hφ =>
    Function.invFun_eq (H_mem_range_toFiltration i hh hφ)
  have hGramPreserved : ∀ x y, pairing2 x y = pairing2 (i.toFiltration3 x) (i.toFiltration3 y) := fun x y => (gram_mapFiltration _ _ x y).symm
  have box : ∀ x y, i.toFiltration3 (x ⊞₂ y) = i.toFiltration3 x ⊞₂ i.toFiltration3 y := isoTransfer_add _ _
  have F₀ := F (e_ne_zero2 0)
  have F₁ := F (e_ne_zero2 1)
  have H₀ := H (admissible_coordForm 0)
  have H₁ := H (admissible_coordForm 1)
  have F₀₁ : e p 0 + e p 1 ≠ 0 := projectiveVector_one (p := p) ▸ projectiveVector_ne_zero _
  have hSumCoord2 : IsAdmissibleForm p (coordForm2 p 0 + coordForm2 p 1) := by simpa [vectorToForm_add] using admissible_vectorToForm F₀₁
  refine ⟨fun g d hd => toFiltration_injective i ?_, fun g φ hφ => toFiltration_injective i ?_, fun c d hc => by rw [Y.F_smul_invariant c d hc],
    fun c φ hc => by rw [Y.H_smul_invariant c φ hc], ?_, ?_, ?_, ?_, ?_, toFiltration_injective i ?_, toFiltration_injective i ?_⟩
  · rw [i.toFiltration_equivariant, F hd, F (g.1.map_ne_zero_iff.2 hd), Y.F_equivariant g d hd]
  · rw [i.toFiltration_equivariant, H hφ, H (hφ.dualAction g), Y.G_equivariant g φ hφ]
  · exact (firstMoment_mapFiltration _ (i.size2 Unit) _).symm.trans (F₀.symm ▸ Y.mean :)
  · exact (mapFiltration_isOpposite_iff _ (i.size2 Unit)).1 (F₀.symm ▸ H₀.symm ▸ Y.isOpposite_base :)
  · rw [hGramPreserved, F₀, F₁, Y.inner_zero_left3]
  · rw [hGramPreserved, F₀, H₁, Y.inner_zero_middle]
  · rw [hGramPreserved, H₀, H₁, Y.inner_zero_right3]
  · rw [box, box, F F₀₁, F₀, F₁, Y.F_add_box_eq]
  · rw [box, box, H hSumCoord2, H₀, H₁, Y.G_add_box_eq]
end Descent
theorem exists_pullback_of_range_mem (i : EquivariantEmbedding a b) {Y : EquivariantFiltrationPair b} (h : ∀ s, Y.projectiveHalfBoxSum s ∈ Set.range i.toFiltration3) :
    ∃ Z : EquivariantFiltrationPair a, (Z.transfer3 i).Eqv Y := by
  obtain ⟨hf, hh⟩ := f_zero_and_h_zero_mem_of_cone Y (isClosed_range_toFiltration i) (smul_mem_range_toFiltration i) (box_mem_range_toFiltration i) 0
    fun l _ s => action_mem_range_toFiltration i (h s) _
  exact ⟨(filtrationPairAxioms_invFun i hf hh).toPair, Function.invFun_eq hf, Function.invFun_eq hh⟩

end AuxiliaryTheory.PrimeCoordinates.PairDescent
