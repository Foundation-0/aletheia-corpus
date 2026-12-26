/- Reading edition
Shows that multiplying by a nonzero element's power shifts the valuation bound in a
height-conductor condition by the inverse power, and assembles the bounded-family equation
replacement from frame and limit hypotheses.
-/

import P.AdditionalResults.M.ModPReductionAndFiberPowerSteps
import P.AdditionalResults.A.AlgebraicNumbersStripAndConstancyAssembly
import P.AdditionalResults.U.UniformizerValuationInequalities

set_option autoImplicit false
noncomputable section
namespace UniformBounds2.UniformizerShiftReplacement
open IntermediateField GT BoundContext Submodule Set Filter
open DerivationHeights.Frame2 (Frame2 IsCartierOperator2 primesAtTop upperThreshold residueImage2 Corresponds residueImageSpan)
open DerivationHeights.ModPReduction (boundedStrip ValuationFamily IntegralChangeOfBasis)
open DerivationHeights.ModPReduction.GradedModuleValuations (eventually_reduceSpan_span_pow algebraMap_reduce reduce_surjective2 reduce_one3 eventually_prime2)
open Coordinates4 (Qbar)
open UniformBounds2.FieldTensorLift (boundedStrip_of_fg semilinear_mem_of_pbasis_span pow_mul_pow_combine)
theorem heightConductorBound_mul_pow_iff {k K σ : Type} [Field k] [Field K] [Algebra k K] [Fintype σ] [DecidableEq σ] {D : σ → Derivation k K K} {O : ValuationSubring K} {m q : ℕ} {g π : K} (n : π ≠ 0) :
    HasLogJacobianValuationBound D O m (g * π ^ q) 1 ↔ HasLogJacobianValuationBound D O m g (O.valuation (π⁻¹ ^ q)) := exists_congr fun _ => and_congr_right fun _ => valuation_mul_uniformizer_pow_le_iff _ n g q _
theorem equationReplacement_of_bounds (hDualDerivations : UniformBounds2.DualDerivationsAndJacobianChange) (hSeminormGens : UniformBounds2.BoundedSeminormKernelGenerators) (lim : UniformBounds2.ExistsGrowthSubmodule) : UniformBounds2.FrobeniusPowerStability := by
  intro Ω R τ κ _ _ _ _ _ _ _ _ _ _ t y D μ hBaseInput tb hFinFamily _ _ W hW m m1 N ρ V K hVFg hV hK
  have reductionAxioms_holds : DerivationHeights.ModPReduction.ReductionAxioms Qbar := DerivationHeights.ModPReduction.reductionAxioms_holds
  have hFgTrans : FinitelyGeneratedExtension Qbar R := hBaseInput.trans hFinFamily.fg
  have _b := boundedStrip_of_fg hBaseInput
  have _c := boundedStrip_of_fg hFgTrans
  obtain ⟨D', hDSupp, -⟩ := (hDualDerivations Qbar R hFgTrans (τ ⊕ κ) _ (isTranscendenceBasis_sum_elim tb hFinFamily.tb)).1
  obtain ⟨D₀, f₀, -⟩ := (hDualDerivations Qbar Ω hBaseInput τ t tb).1
  have rel := (hSeminormGens Qbar Ω R (τ ⊕ κ) κ _ D' D Function.Embedding.inr hDSupp hFinFamily (Sum.forall.2 ⟨fun i _ => ⟨t i, rfl⟩, fun i h => absurd ⟨i, rfl⟩ h⟩)).2
  obtain ⟨a, rfl⟩ : ∃ a, m = a + 1 := ⟨m - 1, by omega⟩
  obtain ⟨v, hvFinite, rfl⟩ := Submodule.fg_def.1 hVFg
  have hFinRange := (finite_range (algebraMap Ω R ∘ t)).insert 1
  have key : ∀ i ∈ Iic ρ, ∀ᶠ p in primesAtTop, ∀ [Corresponds (W Ω p) (W R p)] C j J, IsCartierOperator2 p (residueImage2 (W R p) ∘ Sum.elim (algebraMap Ω R ∘ t) y) C → p = (a + 1) * j + 1 → J + N = (a + 1 - 1) * j + 1 →
      ∀ g ∈ residueImageSpan (W Ω p) (W R p) (span Ω v) ^ (J - i) * residueImageSpan _ _ (K i), C g ∈ residueImageSpan (W Ω p) (W R p) (span Ω v) := fun i hi => by
    obtain ⟨w, hwFinite, hw⟩ := Submodule.fg_def.1 (hK i hi).1
    obtain ⟨e, he⟩ : ∃ e, e + (N + i) = a * (N + ρ) + 1 := by
      have h1 : N + ρ ≤ a * (N + ρ) := Nat.le_mul_of_pos_left _ (by omega)
      have h2 : i ≤ ρ := hi
      exact ⟨a * (N + ρ) + 1 - (N + i), by omega⟩
    generalize N + ρ = A at he
    obtain ⟨r, hr⟩ : ∃ r, r = (a + 1) * A + 1 := ⟨_, rfl⟩
    have f1 := fun n => (fg_span (R := Qbar) hFinRange).pow n
    have f2 := fun n => (fg_span (R := Qbar) hvFinite).pow n
    have hProdFg := (f2 e).mul (fg_span hwFinite)
    obtain ⟨M, -, hMFinite, -, hM⟩ := lim W hW R (τ ⊕ κ) _ (a + 1) r _ _ (Nat.succ_pos a) ((f1 (Fintype.card τ * (a + 1))).mul (f2 a)) ((f1 (Fintype.card τ * r)).mul hProdFg) D' hDSupp
    have hMSubSpan : ∀ g ∈ M, g ∈ span Ω v := fun g hg => (hV g).2 fun O o π u => (heightConductorBound_mul_pow_iff u.1).2 ((rel O o _ _ _).1 (by
      have o' : IsDiscreteValuationRingOver Qbar O := o.dropUnit
      have t0 : span Qbar (insert 1 (range (algebraMap Ω R ∘ t))) ≤ boundedSubmodule2 D' 0 1 Qbar o'.2 := span_le.2 (by
        rintro _ (rfl | ⟨l, rfl⟩)
        exacts [heightConductorBound_zero_iff.2 (map_one _).le, heightConductorBound_zero_iff.2 ((O.valuation_le_one_iff _).2 (o.2 _))])
      have v0 : span Qbar v ≤ boundedSubmodule2 D' (a + 1) (O.valuation (π⁻¹ ^ (a + 1 - (a + 1) ⌈/⌉ μ.one2 O))) Qbar o'.2 := span_le.2 fun x hx => (rel O o _ _ _).2 ((heightConductorBound_mul_pow_iff u.1).1 ((hV x).1 (subset_span hx) O o π u))
      have hSpanLe : span Qbar w ≤ boundedSubmodule2 D' ((a + 1) * (N + i)) (O.valuation (π⁻¹ ^ ((a + 1) * (N + i) - ((a + 1) * (N + i)) ⌈/⌉ μ.one2 O))) Qbar o'.2 := span_le.2 fun x hx => (rel O o _ _ _).2 ((heightConductorBound_mul_pow_iff u.1).1 ((hK i hi).2 x (hw.le (subset_span hx)) O o π u))
      have g1 := mul_le_boundedSubmodule (pow_le_boundedSubmodule t0 (Fintype.card τ * (a + 1))) (pow_le_boundedSubmodule v0 a)
      have g2 := mul_le_boundedSubmodule (pow_le_boundedSubmodule t0 (Fintype.card τ * r)) (mul_le_boundedSubmodule (pow_le_boundedSubmodule v0 e) hSpanLe)
      simp only [mul_zero, zero_add, one_pow, one_mul] at g1 g2
      rw [mul_comm a] at g1
      rw [show e * (a + 1) + (a + 1) * (N + i) = r * a + 1 by rw [mul_comm e, ← mul_add, he, hr]; ring] at g2
      refine hM O o' a _ (pow_ne_zero _ (inv_ne_zero u.1)) ?_ g hg
      by_cases z : a + 1 - (a + 1) ⌈/⌉ μ.one2 O = 0
      · simp only [sub_ceilDiv_eq_zero (by omega) z, pow_zero, map_one, one_pow, one_mul] at g1 g2 ⊢
        exact .inr ⟨fun x hx => g1 hx, fun x hx => g2 hx⟩
      · exact .inl ⟨_, valuation_pow_lt_pow_succ _ u.1 u.2.1 z a, fun x hx => g1 hx⟩))
    filter_upwards [hMFinite, (reductionAxioms_holds W hW Qbar R).1, (reductionAxioms_holds W hW Qbar Ω).1, (DerivationHeights.ModPReduction.residue_degree_trace_compat W hW Ω R).2 τ t D₀ ⟨f₀.dual, f₀.tb.1, f₀.fin, f₀.sector_and_auxiliary_inputs⟩, eventually_prime2,
      (eventually_ge_atTop r).filter_mono (inf_le_left : primesAtTop ≤ atTop), ((reductionAxioms_holds W hW Qbar R).2.2.2 _ _ (f1 (Fintype.card τ * (a + 1))) (f2 a)).1,
      ((reductionAxioms_holds W hW Qbar R).2.2.2 _ _ (f1 (Fintype.card τ * r)) hProdFg).1, ((reductionAxioms_holds W hW Qbar R).2.2.2 _ _ (f2 e) (fg_span hwFinite)).1, eventually_reduceSpan_span_pow reductionAxioms_holds hW Qbar hFinRange (Fintype.card τ * (a + 1)),
      eventually_reduceSpan_span_pow reductionAxioms_holds hW Qbar hFinRange (Fintype.card τ * r), eventually_reduceSpan_span_pow reductionAxioms_holds hW Qbar hvFinite a, eventually_reduceSpan_span_pow reductionAxioms_holds hW Qbar hvFinite e, (reductionAxioms_holds W hW Qbar R).2.2.1 w hwFinite, (reductionAxioms_holds W hW Ω R).2.2.1 v hvFinite,
      (reductionAxioms_holds W hW Ω R).2.2.1 w hwFinite] with p hMFinite one_mem_pow2 hIntegral80 fr hp pr b1 b2 first_index_card_le_two_pow_T first_construction_cost_le_size hNoInfinite hBoundRest hTagEq3 hCostEq c1 c2 _ C j J hC hj hIndexJ g hg
    obtain ⟨⟨_⟩, _, _⟩ := one_mem_pow2
    obtain ⟨⟨_⟩, -⟩ := hIntegral80
    obtain ⟨D₁, fr, -⟩ := fr
    obtain ⟨C₀, hC₀⟩ := DerivationHeights.Frame2.exists_cartier_operator p _ _ τ _ D₁ hp fr
    obtain ⟨j, rfl⟩ : ∃ j', j = j' + A := ⟨j - A, (Nat.sub_add_cancel (Nat.le_of_mul_le_mul_left (show (a + 1) * A ≤ (a + 1) * j by omega) (Nat.succ_pos a))).symm⟩
    have p1 : p = (a + 1) * j + r := by rw [hj, hr]; ring
    have hSubEq : J - i = a * j + e := by
      rw [Nat.add_sub_cancel, mul_add] at hIndexJ
      omega
    have e1 : residueImage2 (W R p) '' insert 1 (range (algebraMap Ω R ∘ t)) = insert 1 (range (algebraMap (upperThreshold (W Ω p)) (upperThreshold (W R p)) ∘ residueImage2 _ ∘ t)) := by
      rw [image_insert_eq, reduce_one3, ← range_comp]
      exact congrArg (fun f => insert 1 (range f)) (funext fun l => (algebraMap_reduce _ _).symm)
    rw [← hw, c1.1, c2.1] at hg
    refine semilinear_mem_of_pbasis_span (k := upperThreshold (W Qbar p)) p C hC.lin (residueImage2 _ ∘ t) hC₀.gen _ _ _ _ (fun x hx => ?_) g hg
    obtain ⟨x', hx', ex⟩ := hMFinite C hC j r (Finset.mem_singleton_self _) p1 x (by
      rw [b1.1, b2.1, first_index_card_le_two_pow_T.1, first_construction_cost_le_size, hNoInfinite, hBoundRest, hTagEq3, hCostEq.1, pow_mul_pow_combine, e1, ← p1, ← hSubEq]
      exact hx)
    exact subset_span ⟨x', hMSubSpan x' hx', ex⟩
  exact ((eventually_all_finite (finite_Iic ρ)).2 key).mono fun p h _ C j J a b c i hi => h i hi C j J a b c
end UniformBounds2.UniformizerShiftReplacement
