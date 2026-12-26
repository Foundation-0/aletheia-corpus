/- Reading edition
Shows integer coordinate inclusion is additive, continuous functions vanishing on dyadic
rationals vanish identically, and holomorphic vanishing along a real line propagates, then
deduces the descent statement from a density alternative.
-/

import Mathlib
import P.AdditionalResults.T.ThetaTranscendenceProofStatements
set_option autoImplicit false

namespace ThetaMatrixArithmetic
open Matrix Complex Filter Topology

private theorem intCoords_zero {ι : Type} : augmentedCoords (0 : ι → ℤ) = 0 := by
  funext i; simp [augmentedCoords]

private theorem intCoords_add {ι : Type} (a b : ι → ℤ) : augmentedCoords (a + b) = augmentedCoords a + augmentedCoords b := by
  funext i; simp [augmentedCoords]

variable {ι : Type} [Fintype ι]

private theorem eq_zero_of_dyadic_zeros {g : ℝ → ℂ} (hg : Continuous g)
    (h : ∀ (n : ℕ) (j : ℤ), g ((j : ℝ) / 2 ^ n) = 0) (c : ℝ) : g c = 0 := by
  have ht : Tendsto (fun n : ℕ => ((⌊c * 2 ^ n⌋ : ℤ) : ℝ) / 2 ^ n) atTop (𝓝 c) := by
    have h0 : Tendsto (fun n : ℕ => ((2 : ℝ) ^ n)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using h0.const_sub c)
      tendsto_const_nhds (fun n => ?_) (fun n => ?_)
    · have hp : (0 : ℝ) < 2 ^ n := by positivity
      rw [le_div_iff₀ hp, sub_mul, inv_mul_cancel₀ hp.ne']
      linarith [Int.sub_one_lt_floor (c * 2 ^ n)]
    · have hp : (0 : ℝ) < 2 ^ n := by positivity
      rw [div_le_iff₀ hp]
      exact Int.floor_le _
  exact tendsto_nhds_unique ((hg.tendsto c).comp ht)
    (tendsto_const_nhds.congr fun n => (h n _).symm)

private theorem vanish_complex_direction_of_real_line {E : Matrix ι ι ℤ} {J : Matrix ι ι ℝ} {f : (ι → ℝ) → ℂ}
    (hf : IsHolomorphicAtIdentity E J f) (q w : ι → ℝ) (h : ∀ t : ℝ, f (t • w + q) = 0) : f (J *ᵥ w + q) = 0 := by
  set g : ℂ → ℂ := fun t =>
    twistedTranslate E q f (degreeBlock J t w) * exp ((Real.pi * ‖t‖ ^ 2 * normSq2 E J w / 2 : ℝ) : ℂ) with hg
  have hd : Differentiable ℂ g := hf.partitionEntropy q w
  have hgZero : ∀ t : ℝ, g t = 0 := by
    intro t
    simp [hg, twistedTranslate, degreeBlock, h]
  have hFreqZero : ∃ᶠ z in 𝓝[≠] (0 : ℂ), g z = 0 := by
    have ht : Tendsto (fun n : ℕ => ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => ?_⟩
      · simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
      · simp only [Set.mem_compl_iff, Set.mem_singleton_iff, Complex.ofReal_eq_zero]
        positivity
    exact ht.frequently (Frequently.of_forall fun n => hgZero _)
  have hI : g I = 0 :=
    AnalyticOnNhd.eqOn_zero_of_preconnected_of_frequently_eq_zero (f := g) (fun z _ => hd.analyticAt z)
      isPreconnected_univ (Set.mem_univ 0) hFreqZero (Set.mem_univ I)
  simpa [hg, twistedTranslate, degreeBlock, hIdem4, Complex.exp_ne_zero] using hI

theorem vanishing_descent_of_density : hFamily7 → hFamilyBound2 := by
  intro numVars ι _ _ E J f L N ω hN hL hf hz
  let P : Set (Submodule ℝ (ι → ℝ)) := {U | augmentedCoords ω ∈ U ∧ ∀ u ∈ U, ∀ a ∈ L, f (u + augmentedCoords a) = 0}
  have hSpanMem : Submodule.span ℝ {augmentedCoords ω} ∈ P := by
    refine ⟨Submodule.mem_span_singleton_self _, fun u hu a ha => ?_⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hu
    exact eq_zero_of_dyadic_zeros (g := fun c : ℝ => f (c • augmentedCoords ω + augmentedCoords a))
      (by have := hf.cont; fun_prop)
      (fun n j => hz n j a ha) c
  obtain ⟨U, hUMem, hmax⟩ := set_has_maximal_iff_noetherian.2 inferInstance P ⟨_, hSpanMem⟩
  have hMaximal : ∀ V ∈ P, U ≤ V → V ≤ U := fun V hV hUV => by
    by_contra hVU
    exact hmax V hV (lt_of_le_of_ne hUV fun e => hVU (e ▸ le_rfl))
  have hInvariant : ∀ x ∈ U, J *ᵥ x ∈ U := by
    intro x hx
    let V := U ⊔ U.map (Matrix.mulVecLin J)
    have hV : V ∈ P := by
      refine ⟨Submodule.mem_sup_left hUMem.1, fun v hWitness a ha => ?_⟩
      obtain ⟨u, hu, y, hy, rfl⟩ := Submodule.mem_sup.1 hWitness
      obtain ⟨u', hu', rfl⟩ := Submodule.mem_map.1 hy
      have := vanish_complex_direction_of_real_line hf (u + augmentedCoords a) u' fun t => by
        rw [← add_assoc]
        exact hUMem.2 _ (U.add_mem (U.smul_mem t hu') hu) a ha
      rwa [Matrix.mulVecLin_apply, show u + J *ᵥ u' + augmentedCoords a = J *ᵥ u' + (u + augmentedCoords a) by abel]
    exact hMaximal V hV le_sup_left
      (Submodule.mem_sup_right (Submodule.mem_map_of_mem (f := Matrix.mulVecLin J) hx))
  rcases numVars ι U L N hN hL with hEmpty | ⟨w, hNotMem49, hw⟩
  · refine ⟨U, ⟨hEmpty, hInvariant, hUMem.1⟩, fun x hx => ?_⟩
    simpa [intCoords_zero] using hUMem.2 x hx 0 L.zero_mem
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
      simp only [intCoords_add]
      abel
    let V := U ⊔ Submodule.span ℝ {w}
    have hV : V ∈ P := by
      refine ⟨Submodule.mem_sup_left hUMem.1, fun v hWitness a ha => ?_⟩
      obtain ⟨u, hu, y, hy, rfl⟩ := Submodule.mem_sup.1 hWitness
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hy
      have := hS _ (hAddClosure _ ⟨u, hu, a, ha, rfl⟩ _ (hw c))
      rwa [show c • w + (u + augmentedCoords a) = u + c • w + augmentedCoords a by abel] at this
    exact hNotMem49 (hMaximal V hV le_sup_left
      (Submodule.mem_sup_right (Submodule.mem_span_singleton_self w)))

end ThetaMatrixArithmetic
