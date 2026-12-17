/- Reading edition
Shows that linear relations among holomorphic-type functions holding at dyadic points of a
lattice-shifted line persist on the whole witness set. It uses an antitone chain of
relation spaces that must stabilize.
-/

import P.MixedShimura.T.ThetaHeightAndDependencePrinciples
import P.AdditionalResults.T.TranslationOperatorRules
import P.AdditionalResults.N.NonDiscreteLatticeClosureLines

set_option autoImplicit false
noncomputable section
namespace MixedShimura2.RepSubgroupConjAndIndex
open Matrix Complex Filter Topology
open ThetaMatrixArithmetic (twistedTranslate hIdem4 augmentedCoords IsHolomorphicAtIdentity rationalInvariantSubspaces normSq2)

private theorem augmentedCoords_zero {ι : Type} : augmentedCoords (0 : ι → ℤ) = 0 := by
  funext i; simp [augmentedCoords]

private theorem augmentedCoords_add {ι : Type} (a b : ι → ℤ) : augmentedCoords (a + b) = augmentedCoords a + augmentedCoords b := by
  funext i; simp [augmentedCoords]

variable {ι : Type} [Fintype ι]

private theorem vanish_at_jordan_shift {E : Matrix ι ι ℤ} {J : Matrix ι ι ℝ} {f : (ι → ℝ) → ℂ}
    (hf : IsHolomorphicAtIdentity E J f) (q w : ι → ℝ) (h : ∀ t : ℝ, f (t • w + q) = 0) : f (J *ᵥ w + q) = 0 := by
  set g : ℂ → ℂ := fun t =>
    twistedTranslate E q f (ThetaMatrixArithmetic.degreeBlock J t w) * exp ((Real.pi * ‖t‖ ^ 2 * normSq2 E J w / 2 : ℝ) : ℂ) with hg
  have hd : Differentiable ℂ g := hf.partitionEntropy q w
  have hgZero : ∀ t : ℝ, g t = 0 := by
    intro t
    simp [hg, twistedTranslate, ThetaMatrixArithmetic.degreeBlock, h]
  have hFrequent : ∃ᶠ z in 𝓝[≠] (0 : ℂ), g z = 0 := by
    have ht : Tendsto (fun n : ℕ => ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => ?_⟩
      · simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
      · simp only [Set.mem_compl_iff, Set.mem_singleton_iff, Complex.ofReal_eq_zero]
        positivity
    exact ht.frequently (Frequently.of_forall fun n => hgZero _)
  have hI : g I = 0 :=
    AnalyticOnNhd.eqOn_zero_of_preconnected_of_frequently_eq_zero (f := g) (fun z _ => hd.analyticAt z)
      isPreconnected_univ (Set.mem_univ 0) hFrequent (Set.mem_univ I)
  simpa [hg, twistedTranslate, ThetaMatrixArithmetic.degreeBlock, ThetaMatrixArithmetic.hIdem4, Complex.exp_ne_zero] using hI

private theorem vanish_on_line_of_dyadic {E : Matrix ι ι ℤ} {J : Matrix ι ι ℝ} {f : (ι → ℝ) → ℂ}
    (hf : IsHolomorphicAtIdentity E J f) (q w : ι → ℝ) (h : ∀ n : ℕ, f ((1 / 2 ^ n : ℝ) • w + q) = 0) (t : ℝ) :
    f (t • w + q) = 0 := by
  set g : ℂ → ℂ := fun t =>
    twistedTranslate E q f (ThetaMatrixArithmetic.degreeBlock J t w) * exp ((Real.pi * ‖t‖ ^ 2 * normSq2 E J w / 2 : ℝ) : ℂ) with hg
  have hd : Differentiable ℂ g := hf.partitionEntropy q w
  have hDyadic2 : ∀ n : ℕ, g ((1 / 2 ^ n : ℝ) : ℂ) = 0 := by
    intro n
    simp only [hg, twistedTranslate, ThetaMatrixArithmetic.degreeBlock, Complex.ofReal_re, Complex.ofReal_im, zero_smul, add_zero]
    rw [h n]
    simp
  have hFrequent : ∃ᶠ z in 𝓝[≠] (0 : ℂ), g z = 0 := by
    have ht : Tendsto (fun n : ℕ => ((1 / 2 ^ n : ℝ) : ℂ)) atTop (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => ?_⟩
      · have h0 : Tendsto (fun n : ℕ => (1 / 2 ^ n : ℝ)) atTop (𝓝 0) := by
          have h2 := tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt (one_lt_two (α := ℝ)))
          simpa [one_div, Function.comp_def] using h2
        simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto 0).comp h0
      · simp only [Set.mem_compl_iff, Set.mem_singleton_iff, Complex.ofReal_eq_zero]
        positivity
    exact ht.frequently (Frequently.of_forall hDyadic2)
  have hgT : g (t : ℂ) = 0 :=
    AnalyticOnNhd.eqOn_zero_of_preconnected_of_frequently_eq_zero (f := g) (fun z _ => hd.analyticAt z)
      isPreconnected_univ (Set.mem_univ 0) hFrequent (Set.mem_univ _)
  simp only [hg, twistedTranslate, ThetaMatrixArithmetic.degreeBlock, Complex.ofReal_re, Complex.ofReal_im, zero_smul, add_zero] at hgT
  simpa [ThetaMatrixArithmetic.hIdem4, Complex.exp_ne_zero] using hgT

variable [DecidableEq ι]

private theorem exists_witness_vanishing {E : Matrix ι ι ℤ} {J : Matrix ι ι ℝ} {f : (ι → ℝ) → ℂ}
    (L : AddSubgroup (ι → ℤ)) (N : ℕ) (w : ι → ℝ) (hN : 0 < N) (hL : ∀ a : ι → ℤ, N • a ∈ L)
    (hf : IsHolomorphicAtIdentity E J f) (hz : ∀ n : ℕ, ∀ a ∈ L, f ((1 / 2 ^ n : ℝ) • w + augmentedCoords a) = 0) :
    ∃ W ∈ rationalInvariantSubspaces J w, ∀ x ∈ W, f x = 0 := by
  let P : Set (Submodule ℝ (ι → ℝ)) := {U | w ∈ U ∧ ∀ u ∈ U, ∀ a ∈ L, f (u + augmentedCoords a) = 0}
  have hSpanMem : Submodule.span ℝ {w} ∈ P := by
    refine ⟨Submodule.mem_span_singleton_self _, fun u hu a ha => ?_⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hu
    exact vanish_on_line_of_dyadic hf (augmentedCoords a) w (fun n => hz n a ha) c
  obtain ⟨U, hUMem, hmax⟩ := set_has_maximal_iff_noetherian.2 inferInstance P ⟨_, hSpanMem⟩
  have hMaximal : ∀ V ∈ P, U ≤ V → V ≤ U := fun V hV hUV => by
    by_contra hVU
    exact hmax V hV (lt_of_le_of_ne hUV fun e => hVU (e ▸ le_rfl))
  have hInvariant : ∀ x ∈ U, J *ᵥ x ∈ U := by
    intro x hx
    let V := U ⊔ U.map (Matrix.mulVecLin J)
    have hV : V ∈ P := by
      refine ⟨Submodule.mem_sup_left hUMem.1, fun v hv a ha => ?_⟩
      obtain ⟨u, hu, y, hy, rfl⟩ := Submodule.mem_sup.1 hv
      obtain ⟨u', hu', rfl⟩ := Submodule.mem_map.1 hy
      have := vanish_at_jordan_shift hf (u + augmentedCoords a) u' fun t => by
        rw [← add_assoc]
        exact hUMem.2 _ (U.add_mem (U.smul_mem t hu') hu) a ha
      rwa [Matrix.mulVecLin_apply, show u + J *ᵥ u' + augmentedCoords a = J *ᵥ u' + (u + augmentedCoords a) by abel]
    exact hMaximal V hV le_sup_left
      (Submodule.mem_sup_right (Submodule.mem_map_of_mem (f := Matrix.mulVecLin J) hx))
  rcases ThetaMatrixArithmetic.transcendence_derivations ι U L N hN hL with hCase | ⟨v, hvU, hv⟩
  · refine ⟨U, ⟨hCase, hInvariant, hUMem.1⟩, fun x hx => ?_⟩
    simpa [augmentedCoords_zero] using hUMem.2 x hx 0 L.zero_mem
  · exfalso
    let S : Set (ι → ℝ) := {x | ∃ u ∈ U, ∃ a ∈ L, x = u + augmentedCoords a}
    have hS : ∀ x ∈ closure S, f x = 0 := by
      have hsub : S ⊆ f ⁻¹' {0} := by
        rintro _ ⟨u, hu, a, ha, rfl⟩
        exact hUMem.2 u hu a ha
      exact fun x hx => closure_minimal hsub (isClosed_singleton.preimage hf.cont) hx
    have hAddClosure : ∀ y ∈ S, ∀ x ∈ closure S, x + y ∈ closure S := by
      rintro _ ⟨u, hu, a, ha, rfl⟩ x hx
      refine map_mem_closure (f := fun x => x + (u + augmentedCoords a)) (by fun_prop) hx ?_
      rintro _ ⟨u', hu', a', ha', rfl⟩
      refine ⟨u' + u, U.add_mem hu' hu, a' + a, L.add_mem ha' ha, ?_⟩
      simp only [augmentedCoords_add]
      abel
    let V := U ⊔ Submodule.span ℝ {v}
    have hV : V ∈ P := by
      refine ⟨Submodule.mem_sup_left hUMem.1, fun x hx a ha => ?_⟩
      obtain ⟨u, hu, y, hy, rfl⟩ := Submodule.mem_sup.1 hx
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hy
      have := hS _ (hAddClosure _ ⟨u, hu, a, ha, rfl⟩ _ (hv c))
      rwa [show c • v + (u + augmentedCoords a) = u + c • v + augmentedCoords a by abel] at this
    exact hvU (hMaximal V hV le_sup_left
      (Submodule.mem_sup_right (Submodule.mem_span_singleton_self v)))

private def dyadicRelationSpace {ι : Type} (r : ℕ) (f : Fin r → (ι → ℝ) → ℂ) (L : AddSubgroup (ι → ℤ))
    (w : ι → ℝ) (n : ℕ) : Submodule ℂ (Fin r → ℂ) where
  carrier := {ξ | ∀ j : ℤ, |j| ≤ 2 ^ n → ∀ a ∈ L, ∑ i, ξ i * f i (((j : ℝ) / 2 ^ n) • w + augmentedCoords a) = 0}
  add_mem' := by
    intro ξ ζ hξ hζ j hj a ha
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, hξ j hj a ha, hζ j hj a ha, add_zero]
  zero_mem' := by
    intro j _ a ha
    simp
  smul_mem' := by
    intro c ξ hξ j hj a ha
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, hξ j hj a ha, mul_zero]

private lemma dyadicRelationSpace_antitone {ι : Type} (r : ℕ) (f : Fin r → (ι → ℝ) → ℂ)
    (L : AddSubgroup (ι → ℤ)) (w : ι → ℝ) (n : ℕ) :
    dyadicRelationSpace r f L w (n + 1) ≤ dyadicRelationSpace r f L w n := by
  intro ξ hξ j hj a ha
  have hj2 : |2 * j| ≤ 2 ^ (n + 1) := by
    rw [abs_mul, pow_succ]
    have : |(2 : ℤ)| = 2 := by norm_num
    rw [this]
    linarith
  have h := hξ (2 * j) hj2 a ha
  have hDyadic2 : ((2 * j : ℤ) : ℝ) / 2 ^ (n + 1) = (j : ℝ) / 2 ^ n := by
    push_cast
    rw [pow_succ]
    field_simp
  rw [hDyadic2] at h
  exact h

theorem dyadic_dependence_extension : MixedShimura2.Special2.hProductNonneg2 := by
  intro ι _ _ E J r f L N w W hN hL hf hW hξ
  set V := dyadicRelationSpace r f L w
  have hanti : Antitone V := antitone_nat_of_succ_le (dyadicRelationSpace_antitone r f L w)
  have hVNeBot : ∀ n, V n ≠ ⊥ := by
    intro n h
    obtain ⟨ξ, hXiNe2, hXiNe⟩ := hξ n
    have hmem : ξ ∈ V n := hXiNe
    rw [h, Submodule.mem_bot] at hmem
    exact hXiNe2 hmem
  obtain ⟨n₀, hn₀⟩ : ∃ n₀, ∀ n, Module.finrank ℂ (V n₀) ≤ Module.finrank ℂ (V n) := by
    obtain ⟨n₀, h⟩ := Nat.sInf_mem (Set.range_nonempty fun n => Module.finrank ℂ (V n))
    refine ⟨n₀, fun n => ?_⟩
    have h' : Module.finrank ℂ (V n₀) = _ := h
    rw [h']
    exact Nat.sInf_le ⟨n, rfl⟩
  have hVMono : ∀ n, V n₀ ≤ V n := by
    intro n
    have hmax : V (max n n₀) = V n₀ :=
      Submodule.eq_of_le_of_finrank_le (hanti (le_max_right n n₀)) (hn₀ _)
    exact hmax ▸ hanti (le_max_left n n₀)
  obtain ⟨ξ, hXiNeZero2, hXiNe2⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (hVNeBot n₀)
  have hF : IsHolomorphicAtIdentity E J fun p => ∑ i, ξ i * f i p := (ThetaMatrixArithmetic.translation_rules_hold ι E J).2.2 r ξ f hf
  have hz : ∀ n : ℕ, ∀ a ∈ L, (fun p => ∑ i, ξ i * f i p) ((1 / 2 ^ n : ℝ) • w + augmentedCoords a) = 0 := by
    intro n a ha
    have h1 : |(1 : ℤ)| ≤ 2 ^ n := by
      rw [abs_one]; exact one_le_pow₀ (by norm_num)
    have := hVMono n hXiNeZero2 1 h1 a ha
    simpa using this
  obtain ⟨W', hW', hW2⟩ := exists_witness_vanishing L N w hN hL hF hz
  exact ⟨ξ, hXiNe2, fun x hx => hW2 x (hW.2 hW' hx)⟩

end MixedShimura2.RepSubgroupConjAndIndex
