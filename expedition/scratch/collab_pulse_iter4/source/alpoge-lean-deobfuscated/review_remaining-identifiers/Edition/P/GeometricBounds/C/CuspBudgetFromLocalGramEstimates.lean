/- Reading edition
Shows that each cusp chart is an adapted lift and combines local coordinate and Gram
determinant estimates to obtain the cusp growth budget.
-/

import P.GeometricBounds.C.CuspGrowthAndMarkedMassInterfaces

noncomputable section

namespace ArithmeticCore.MilnorWood2.StepBounds.Size2

open Set Filter Topology Metric
open Genus2 (small PowerConditionProperties)
open FiltrationDifferentials (columnMinor nthGap IsDifferentialGramMatrix)
open Genus2 (small PowerConditionProperties)
open FiltrationDifferentials (columnMinor nthGap IsDifferentialGramMatrix)

theorem cusp_chart_is_adapted_lift {B : Type} [TopologicalSpace B] {U : BranchedDomain B 1} {k : ℕ}
    {β : Fin k → Option ℂ} {e : Fin k → ℕ} {σ : Fin k → ℂ → B} {r : ℝ} (hE : U.HasCuspCharts β e σ r)
    (i : Fin k) : U.IsMeromorphicPuncturedDisk (σ i) := by
  obtain ⟨hr, -, hσ, -⟩ := hE
  obtain ⟨he, -, hcont, hmem⟩ := hσ i
  have hopen : IsOpen (puncturedRootDisc (e i) r) :=
    isOpen_ne.inter (isOpen_lt (continuous_norm.pow _) continuous_const)
  have hEvMemDisc : ∀ᶠ s in 𝓝[≠] (0 : ℂ), s ∈ puncturedRootDisc (e i) r := by
    have h0 : ∀ᶠ s in 𝓝 (0 : ℂ), ‖s‖ ^ (e i) < r :=
      ((continuous_norm.pow (e i)).continuousAt).eventually_lt continuousAt_const
        (by simpa [zero_pow he.ne'] using hr)
    filter_upwards [nhdsWithin_le_nhds h0, self_mem_nhdsWithin] with s hs hs'
    exact ⟨hs', hs⟩
  refine ⟨?_, ?_⟩
  · filter_upwards [hEvMemDisc] with s hs
    exact ⟨hcont.continuousAt (hopen.mem_nhds hs), (hmem s hs).1⟩
  · intro j
    rw [Fin.fin_one_eq_zero j]
    have hMero : MeromorphicAt (fun s => puiseuxCoord (β i) (e i) s) 0 := by
      cases hb : β i with
      | none =>
        simp only [puiseuxCoord, Option.elim]
        exact ((analyticAt_id.pow (e i)).meromorphicAt).inv
      | some b =>
        simp only [puiseuxCoord, Option.elim]
        exact (analyticAt_const.add (analyticAt_id.pow (e i))).meromorphicAt
    refine hMero.congr ?_
    filter_upwards [hEvMemDisc] with s hs
    exact ((hmem s hs).2).symm

theorem size_estimate_of_etale : CuspGrowthOfDeterminantEstimates := by
  intro _ hEtale hAB g n S₀ X _ U M ψ hg hU hMinConjHeight hCorrelation hImported k β e σ r hE
  have hEach := cusp_chart_is_adapted_lift hE
  choose N E M' hM hMEq15 using fun i => hImported (σ i) (hEach i)
  have hBaseEq : ∀ x, (M x).order_nonpos_and_gap_encard_eq = S₀ := fun x => (hCorrelation x).1.1.2.2.2
  choose v hvProp3 hEntryBound c hc0 hEstimate2 using fun i =>
    hAB g n (N i) (E i) (M ∘ σ i) (M' i) hg (hM i) (fun s => by
      refine ⟨?_, (hCorrelation (σ i s)).2⟩
      have h := (hCorrelation (σ i s)).1
      simp only [Function.comp_apply, hBaseEq]
      exact h)
  choose H hH using fun x =>
    ((hEtale.jointEstimate g (M x).toSaturatedFiltration (hCorrelation x).1.1.1 (hCorrelation x).2).1)
  have hwt : ∀ x, ((∑ a, nthGap (M x).toSaturatedFiltration a : ℕ) : ℝ) = ((∑ i ∈ S₀, i : ℕ) : ℝ) := by
    intro x
    rw [(hEtale.formNormalization2 g (M x).toSaturatedFiltration (hCorrelation x).1.1.1).2.2.1.1]
    exact_mod_cast congrArg (fun G => ∑ i ∈ G, i) (hBaseEq x)
  obtain ⟨T, h, hT, hTProp, hbasis⟩ := hEtale.towerInput4 g X U (fun x => (M x).toSaturatedFiltration) S₀ hg hU
    (fun x => ⟨(hCorrelation x).1.1.1, (hCorrelation x).1.1.2.2.1, hBaseEq x, (hCorrelation x).2⟩)
    (fun j w => hMinConjHeight (Sum.inl (j, w)))
  have hBump : ∀ (l : ℕ) t, ∃ ξ, U.IsRegularAlong ξ ∧ (∀ x ∈ U.stableLead t, ξ x = 1) ∧
      U.mass2 (fun x => ENNReal.ofReal (‖ξ x‖ ^ 2 * (H x).det.re ^ l /
        (1 + Hyperbolic2.normSq2 (U.p x)) ^ 2)) < ⊤ :=
    fun l => hEtale.localEstimate g l X (X × ℂ × ℂ) U T Prod.fst h H hT hTProp
      (fun x hx => hbasis x hx (H x) (hH x))
  set b : Fin k → ℝ := fun i => (E i : ℝ) / N i with hb
  have hLocalBound : ∀ i, ∃ c > (0 : ℝ), ∀ᶠ s in 𝓝[≠] (0 : ℂ),
      c * ‖s‖ ^ (2 * (((∑ i ∈ S₀, i : ℕ) : ℝ) * b i - v i)) ≤ (H (σ i s)).det.re := by
    intro i
    refine ⟨c i, hc0 i, ?_⟩
    filter_upwards [hEstimate2 i] with s hs
    have := hs (H (σ i s)) (hH (σ i s))
    simpa [hwt, hb] using this
  have hP := hEtale.positive X U k β e σ r (fun x => (H x).det.re)
    (fun i => ((∑ i ∈ S₀, i : ℕ) : ℝ) * b i - v i) hU hE hLocalBound hBump
  refine ⟨b, v, ?_, fun i => ⟨hvProp3 i, ?_, fun p => ?_⟩⟩
  · rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at hP
    push_cast at hP ⊢
    linarith
  · have := hMEq15 i
    simpa [hb, neg_div] using this
  · simpa [hb] using hEntryBound i p

end ArithmeticCore.MilnorWood2.StepBounds.Size2
