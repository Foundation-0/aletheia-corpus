/- Reading edition
Proves that bivariate polynomials over algebraic numbers descend to subfields preserving
admissible specializations, then assembles ingredients to show adapted data forces an
approximate Möbius relation between embeddings.
-/

import P.AdditionalResults.T.TorsionProofIngredientAssembly

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace TwoEmbeddingInterpolation.Resultant3
open Polynomial NumberField Finset Module Height
open Polynomial.Bivariate (swap)
open scoped Classical

private theorem swap_map_comm {L M : Type} [Field L] [Field M] (j : L →+* M) (H : L[X][X]) :
    swap (H.map (mapRingHom j)) = (swap H).map (mapRingHom j) := by
  induction H using Polynomial.induction_on' with
  | add a b ha hb => simp only [Polynomial.map_add, map_add, ha, hb]
  | monomial n f =>
    induction f using Polynomial.induction_on' with
    | add a b ha hb => simp only [Polynomial.map_add, map_add, ha, hb]
    | monomial m r => simp only [map_monomial, coe_mapRingHom, Bivariate.swap_monomial_monomial]

private theorem genericFiber_map {L M : Type} [Field L] [Field M] (j : L →+* M) (H : L[X][X]) (v : L) :
    eval2 (H.map (mapRingHom j)) (j v) = (eval2 H v).map j := by
  ext n
  simp [eval2, eval_map]

private theorem splits_and_maps_roots_of_mem_range {L : Type} [Field L] (j : L →+* AlgNumbers) (H : L[X][X]) (v : L)
    (h : ∀ y ∈ periodPoints2 (H.map (mapRingHom j)) (j v), y ∈ j.range) :
    (eval2 H v).Splits ∧ ∀ r ∈ periodPoints2 H v, j r ∈ periodPoints2 (H.map (mapRingHom j)) (j v) := by
  unfold periodPoints2 at h ⊢
  rw [genericFiber_map] at h ⊢
  have hs : (eval2 H v).Splits := (IsAlgClosed.splits _).of_splits_map j fun a ha => h a (Multiset.mem_toFinset.2 ha)
  refine ⟨hs, fun r hr => ?_⟩
  rw [Multiset.mem_toFinset, hs.roots_map_of_injective j.injective]
  exact Multiset.mem_map_of_mem _ (Multiset.mem_toFinset.1 hr)

theorem polynomial_descent_holds : PolynomialDescentToSubfield := by
  intro G V n
  have main : ∀ V : Finset AlgNumbers, ∃ Y : Finset AlgNumbers, ∀ (L : Type) [Field L] (j : L →+* AlgNumbers), (∀ y ∈ Y, y ∈ j.range) →
      ∀ H : L[X][X], H.map (mapRingHom j) = G → ∀ v, j v ∈ V → SplitsToDepth H n v := by
    induction n with
    | zero => exact fun V => ⟨∅, fun _ _ _ _ H _ v _ => admissibleSpec_zero H v⟩
    | succ n ih =>
      intro V
      obtain ⟨Y, hY⟩ := ih (V.biUnion (periodPoints2 G) ∪ V.biUnion (periodPoints2 (swap G)))
      refine ⟨Y ∪ (V.biUnion (periodPoints2 G) ∪ V.biUnion (periodPoints2 (swap G))), fun L _ j hj H hH v hWitness => ?_⟩
      have hSwapMap : (swap H).map (mapRingHom j) = swap G := by rw [← swap_map_comm, hH]
      have m₁ : ∀ y ∈ periodPoints2 G (j v), y ∈ V.biUnion (periodPoints2 G) ∪ V.biUnion (periodPoints2 (swap G)) := fun y hy =>
        mem_union_left _ (mem_biUnion.2 ⟨_, hWitness, hy⟩)
      have m₂ : ∀ y ∈ periodPoints2 (swap G) (j v), y ∈ V.biUnion (periodPoints2 G) ∪ V.biUnion (periodPoints2 (swap G)) := fun y hy =>
        mem_union_right _ (mem_biUnion.2 ⟨_, hWitness, hy⟩)
      obtain ⟨a₁, a₂⟩ := splits_and_maps_roots_of_mem_range j H v (by rw [hH]; exact fun y hy => hj y (mem_union_right _ (m₁ y hy)))
      obtain ⟨b₁, b₂⟩ := splits_and_maps_roots_of_mem_range j (swap H) v (by rw [hSwapMap]; exact fun y hy => hj y (mem_union_right _ (m₂ y hy)))
      rw [hH] at a₂
      rw [hSwapMap] at b₂
      have := hY L j (fun y hy => hj y (mem_union_left _ hy)) H hH
      exact (admissibleSpec_succ_iff H n v).2 ⟨a₁, b₁, fun r hr => this r (m₁ _ (a₂ r hr)), fun r hr => this r (m₂ _ (b₂ r hr))⟩
  obtain ⟨Y, hY⟩ := main V
  refine ⟨Y ∪ G.support.biUnion fun a => (G.coeff a).support.image (G.coeff a).coeff, fun L _ j hj => ?_⟩
  obtain ⟨H, hH⟩ : G ∈ lifts (mapRingHom j) := by
    rw [lifts_iff_coeff_lifts]
    intro a
    have : G.coeff a ∈ lifts j := by
      rw [lifts_iff_coeff_lifts]
      intro b
      by_cases h : (G.coeff a).coeff b = 0
      · exact ⟨0, by rw [h, map_zero]⟩
      · exact hj _ (mem_union_right _ (mem_biUnion.2 ⟨a, mem_support_iff.2 fun h' => h (by rw [h', coeff_zero]),
          mem_image.2 ⟨b, mem_support_iff.2 h, rfl⟩⟩))
    exact this
  exact ⟨H, hH, hY L j (fun y hy => hj y (mem_union_left _ hy)) H hH⟩

theorem height_bound_of_local_estimates4 : BoxPolynomialBasics → ExistsBalancedSubset → BalancedSubsetGivesVanishingRelation → MobiusRelationOfAdapted → PolynomialDescentToSubfield → SpreadGainImpliesEmbeddingRelation := by
  intro hMain s1 s2 hMobius polynomial_descent_holds K _ _ σ σ' P U X t hD hU hT hS
  have hm := P.m_ge_three
  by_cases hX : P.m + 1 ≤ X.card
  swap
  · refine ⟨1, 0, 0, 0, fun h => one_ne_zero h.1, ∅, empty_subset _, ?_, fun x hx => absurd hx (notMem_empty x)⟩
    have hM' : 0 < P.M' := lt_of_lt_of_le (by have := P.hQ; have := P.hD; positivity) P.hM'
    have hN : 0 < P.N := lt_of_lt_of_le (by positivity) P.hN
    have : 2 * P.m ≤ 2 * P.m * P.N := Nat.le_mul_of_pos_right _ hN
    omega
  have mk : ∀ Y : Finset AlgNumbers, ∃ (L : Type) (_ : Field L) (_ : NumberField L) (j : L →+* AlgNumbers) (S : PairedEmbeddingData K L),
      (∀ y ∈ Y, y ∈ j.range) ∧ S.P = P ∧ S.X = X ∧ S.t = t ∧ (∀ x, j (S.s x) = σ x) ∧ ∀ x, j (S.s' x) = σ' x := by
    intro Y
    obtain ⟨L, _, _, j, s, s', hs, hs', hY, Λ, hΛ⟩ := hT Y
    obtain ⟨A, hA⟩ := hS L s
    obtain ⟨A', hA'⟩ := hS L s'
    have hQPos : (0 : ℝ) < P.Q := by exact_mod_cast P.hQ
    refine ⟨L, inferInstance, inferInstance, j, ⟨P, U * finrank ℚ L, s, s', Λ, A, A', X, t, hD,
      le_mul_of_one_le_left (Nat.cast_nonneg _) hU, ?_, hX, hA, hA'⟩, hY, rfl, rfl, rfl,
      fun x => DFunLike.congr_fun hs x, fun x => DFunLike.congr_fun hs' x⟩
    rw [div_mul_eq_mul_div, div_le_iff₀ hQPos] at hΛ
    linarith
  have eval_map_comp_ringHom : ∀ (L : Type) [Field L] (j : L →+* AlgNumbers) (H : L[X][X]) (x y : L),
      ev (H.map (mapRingHom j)) (j x, j y) = 0 ↔ ev H (x, y) = 0 := fun L _ j H x y => by
    simp only [ev, map_mapRingHom_evalEval, map_eq_zero]
  have inj : ∀ (L : Type) [Field L] (j : L →+* AlgNumbers), Function.Injective (mapRingHom j) := fun L _ j =>
    Polynomial.map_injective j j.injective
  have hPolynomialMap : ∀ (L : Type) [Field L] (j : L →+* AlgNumbers) (H : L[X][X]),
      H.map (mapRingHom j) ∈ box P.m P.m ↔ H ∈ box P.m P.m := fun L _ j H => by
    rw [(hMain AlgNumbers P.m P.m 0 0 _ 0).2.2.2.2.2.1, (hMain L P.m P.m 0 0 _ 0).2.2.2.2.2.1,
      natDegree_map_eq_of_injective (inj L j)]
    simp only [coeff_map, coe_mapRingHom, natDegree_map]
  obtain ⟨L₁, _, _, j₁, S₁, -, rfl, rfl, rfl, k₁, k₁'⟩ := mk ∅
  obtain ⟨τ, A, hA⟩ := s1 K L₁ S₁
  obtain ⟨coeffs, h0, hb, hWitness⟩ := s2 K L₁ S₁ τ A hA
  obtain ⟨Y, hY⟩ := polynomial_descent_holds (coeffs.map (mapRingHom j₁)) (S₁.X.image σ ∪ S₁.X.image σ') (2 * S₁.P.m + 2)
  obtain ⟨L, _, _, j, S, hj, hSpec, firstStandardForm, hSecondForm, k, k'⟩ := mk Y
  obtain ⟨H, hH, hEvalH⟩ := hY L j hj
  have tr : ∀ x, ev coeffs (S₁.pairedImage x) = 0 → ev H (S.pairedImage x) = 0 := fun x h => by
    refine (eval_map_comp_ringHom L j H _ _).1 ?_
    rw [hH, k, k', ← k₁, ← k₁']
    exact (eval_map_comp_ringHom L₁ j₁ coeffs _ _).2 h
  have hp : S.IsSplittingRelation H := by
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · rintro rfl
      exact (Polynomial.map_ne_zero_iff (inj L₁ j₁)).2 h0 (by rw [← hH, Polynomial.map_zero])
    · rw [hSpec, ← hPolynomialMap L j, hH, hPolynomialMap]; exact hb
    · rw [firstStandardForm, hSecondForm]; exact fun x hx => ⟨tr _ (hWitness x hx).1, tr _ (hWitness x hx).2⟩
    · rw [firstStandardForm, hSpec]
      exact fun x hx => ⟨hEvalH _ (by rw [k]; exact mem_union_left _ (mem_image_of_mem _ hx)),
        hEvalH _ (by rw [k']; exact mem_union_right _ (mem_image_of_mem _ hx))⟩
  obtain ⟨a, b, c, e, hRelation, X', hX', hc, hr⟩ := hMobius K L S H hp
  · rw [hSpec, firstStandardForm] at hc
    rw [firstStandardForm] at hX'
    refine ⟨j a, j b, j c, j e, by simpa only [map_eq_zero] using hRelation, X', hX', hc, fun x hx => ?_⟩
    have := congrArg j (hr x hx)
    simpa only [map_add, map_mul, map_zero, k, k'] using this

end TwoEmbeddingInterpolation.Resultant3
